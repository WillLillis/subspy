//! The IPC wire format: little-endian integers, `u32` lengths, and a 0 or 1
//! byte before an `Option`'s value.

use thiserror::Error;

use crate::{StatusSummary, git::path::GitPath};

/// Bytes that are not a valid encoding.
#[derive(Debug, Error, PartialEq, Eq, Clone, Copy)]
#[error("malformed IPC message")]
pub struct Malformed;

/// A destination for encoded bytes.
pub trait Sink {
    fn put(&mut self, bytes: &[u8]);
}

impl Sink for Vec<u8> {
    fn put(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}
/// A value that can be sent over the IPC socket.
pub trait Wire: Sized {
    /// Why decoding can fail.
    type Error: From<Malformed>;

    /// Writes `self`'s encoding to `out`.
    fn encode(&self, out: &mut impl Sink);

    /// Decodes a value from the start of `input` and advances `input` past it.
    ///
    /// # Errors
    ///
    /// Returns [`Self::Error`] if `input` does not start with a valid encoding.
    fn decode(input: &mut &[u8]) -> Result<Self, Self::Error>;

    /// Returns `self`'s encoding.
    #[must_use]
    fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.encode(&mut out);
        out
    }

    /// Decodes a value from the start of `bytes`, ignoring any bytes after it.
    ///
    /// # Errors
    ///
    /// Returns [`Self::Error`] if `bytes` does not start with a valid encoding.
    fn from_bytes(mut bytes: &[u8]) -> Result<Self, Self::Error> {
        Self::decode(&mut bytes)
    }
}

/// Takes the first `N` bytes of `input`.
fn take<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], Malformed> {
    let (head, rest) = input.split_first_chunk().ok_or(Malformed)?;
    *input = rest;
    Ok(*head)
}

impl Wire for u8 {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        out.put(&self.to_le_bytes());
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        take(input).map(Self::from_le_bytes)
    }
}

impl Wire for u32 {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        out.put(&self.to_le_bytes());
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        take(input).map(Self::from_le_bytes)
    }
}

fn encode_len(len: usize, out: &mut impl Sink) {
    // Nothing in a message can be longer than its frame's own `u32` length prefix.
    out.put(&(len as u32).to_le_bytes());
}

fn decode_len(input: &mut &[u8]) -> Result<usize, Malformed> {
    take(input).map(|len| u32::from_le_bytes(len) as usize)
}

fn encode_bytes(bytes: &[u8], out: &mut impl Sink) {
    encode_len(bytes.len(), out);
    out.put(bytes);
}

fn decode_bytes<'a>(input: &mut &'a [u8]) -> Result<&'a [u8], Malformed> {
    let len = decode_len(input)?;
    let (bytes, rest) = input.split_at_checked(len).ok_or(Malformed)?;
    *input = rest;
    Ok(bytes)
}

impl Wire for String {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        encode_bytes(self.as_bytes(), out);
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        let bytes = decode_bytes(input)?;
        Self::from_utf8(bytes.to_vec()).map_err(|_| Malformed)
    }
}

impl Wire for GitPath {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        encode_bytes(self.as_bytes(), out);
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        decode_bytes(input).map(Self::from)
    }
}

impl Wire for StatusSummary {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        self.bits().encode(out);
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        u8::decode(input).map(Self::from_bits_retain)
    }
}

impl<T: Wire<Error = Malformed>> Wire for Option<T> {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        match self {
            None => out.put(&[0]),
            Some(value) => {
                out.put(&[1]);
                value.encode(out);
            }
        }
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        match u8::decode(input)? {
            0 => Ok(None),
            1 => T::decode(input).map(Some),
            _ => Err(Malformed),
        }
    }
}

impl<T: Wire<Error = Malformed>> Wire for Vec<T> {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        encode_len(self.len(), out);
        for item in self {
            item.encode(out);
        }
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        let len = decode_len(input)?;
        // Every item takes at least one byte, which bounds a corrupt length.
        let mut items = Self::with_capacity(len.min(input.len()));
        for _ in 0..len {
            items.push(T::decode(input)?);
        }
        Ok(items)
    }
}

impl<A: Wire<Error = Malformed>, B: Wire<Error = Malformed>> Wire for (A, B) {
    type Error = Malformed;

    fn encode(&self, out: &mut impl Sink) {
        self.0.encode(out);
        self.1.encode(out);
    }

    fn decode(input: &mut &[u8]) -> Result<Self, Malformed> {
        Ok((A::decode(input)?, B::decode(input)?))
    }
}
