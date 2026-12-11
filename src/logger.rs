//! A minimal `log` backend. The watch server logs to a file of its own, and
//! every other command logs to stderr.

use std::{
    fs::File,
    io::{IsTerminal as _, Write},
    path::{Path, PathBuf},
    sync::{Mutex, OnceLock, PoisonError},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use anstyle::{AnsiColor, Color, Style};
use log::{Level, LevelFilter, Log, Metadata, Record, SetLoggerError};
use thiserror::Error;

use crate::paint::no_color;

/// The global logger.
static LOGGER: OnceLock<Logger> = OnceLock::new();

/// Why the watch server's log file could not be set up.
#[derive(Debug, Error)]
pub enum LogFileError {
    #[error("no cache directory to hold log files")]
    NoLogDir,
    #[error("failed to create log directory {}: {error}", path.display())]
    CreateDir {
        path: PathBuf,
        error: std::io::Error,
    },
    #[error("failed to create log file {}: {error}", path.display())]
    CreateFile {
        path: PathBuf,
        error: std::io::Error,
    },
    #[error("{0}")]
    AlreadySet(SetLoggerError),
}

/// Where log lines go.
enum Logger {
    File(Mutex<File>),
    Stderr { colored: bool },
}

impl Logger {
    /// Writes `record` as one line.
    fn write(&self, record: &Record) -> std::io::Result<()> {
        let mut line = Vec::with_capacity(128);
        match self {
            Self::File(file) => {
                write!(line, "{} ", UtcTime::now())?;
                write_record(&mut line, record, Style::new())?;
                file.lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .write_all(&line)
            }
            Self::Stderr { colored } => {
                let style = if *colored {
                    level_style(record.level())
                } else {
                    Style::new()
                };
                write_record(&mut line, record, style)?;
                std::io::stderr().write_all(&line)
            }
        }
    }
}

impl Log for Logger {
    fn enabled(&self, metadata: &Metadata) -> bool {
        metadata.level() <= log::max_level()
    }

    fn log(&self, record: &Record) {
        if self.enabled(record.metadata()) {
            // A failed log write has nowhere to be reported.
            let _ = self.write(record);
        }
    }

    // Lines are written through, so nothing is ever buffered.
    fn flush(&self) {}
}

/// A UTC time to the millisecond, displayed as RFC 3339: `YYYY-MM-DDThh:mm:ss.sssZ`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct UtcTime {
    year: u64,
    month: u64,
    day: u64,
    hour: u64,
    minute: u64,
    second: u64,
    millis: u32,
}

impl UtcTime {
    fn now() -> Self {
        Self::since_epoch(
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default(),
        )
    }

    /// The UTC time `elapsed` after 1970-01-01T00:00:00Z.
    fn since_epoch(elapsed: Duration) -> Self {
        let secs = elapsed.as_secs();
        // Howard Hinnant's `civil_from_days`, counting days from 0000-03-01:
        // <https://howardhinnant.github.io/date_algorithms.html#civil_from_days>
        let days = secs / 86_400 + 719_468;
        let era = days / 146_097;
        let day_of_era = days % 146_097;
        let year_of_era =
            (day_of_era - day_of_era / 1_460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
        let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
        let month_from_march = (5 * day_of_year + 2) / 153;
        let month = if month_from_march < 10 {
            month_from_march + 3
        } else {
            month_from_march - 9
        };
        Self {
            year: era * 400 + year_of_era + u64::from(month <= 2),
            month,
            day: day_of_year - (153 * month_from_march + 2) / 5 + 1,
            hour: secs / 3_600 % 24,
            minute: secs / 60 % 60,
            second: secs % 60,
            millis: elapsed.subsec_millis(),
        }
    }

    fn file_stamp(self) -> String {
        #[rustfmt::skip]
        let Self { year, month, day, hour, minute, second, .. } = self;
        format!("{year:04}-{month:02}-{day:02}_{hour:02}-{minute:02}-{second:02}")
    }
}

impl std::fmt::Display for UtcTime {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        #[rustfmt::skip]
        let Self { year, month, day, hour, minute, second, millis } = self;
        write!(
            f,
            "{year:04}-{month:02}-{day:02}T{hour:02}:{minute:02}:{second:02}.{millis:03}Z"
        )
    }
}

/// Logs to a new file in [`log_dir`] at `level` and above, named for the
/// binary, the UTC start time and the process ID.
///
/// # Errors
///
/// Returns [`LogFileError`] if there is no cache directory, the log file can't be
/// created, or a logger is already set.
pub fn install_file_logger(level: LevelFilter) -> Result<(), LogFileError> {
    let dir = log_dir().ok_or(LogFileError::NoLogDir)?;
    std::fs::create_dir_all(&dir).map_err(|error| LogFileError::CreateDir {
        path: dir.clone(),
        error,
    })?;
    let path = dir.join(format!(
        "{}_{}_{}.log",
        binary_name(),
        UtcTime::now().file_stamp(),
        std::process::id()
    ));
    let file = File::options()
        .create(true)
        .append(true)
        .open(&path)
        .map_err(|error| LogFileError::CreateFile { path, error })?;
    install(Logger::File(Mutex::new(file)), level).map_err(LogFileError::AlreadySet)
}

/// Logs to stderr at `level` and above, colored by level on a terminal.
///
/// # Errors
///
/// Returns [`SetLoggerError`] if a logger is already set.
pub fn install_stderr_logger(level: LevelFilter) -> Result<(), SetLoggerError> {
    let colored = !no_color() && std::io::stderr().is_terminal();
    install(Logger::Stderr { colored }, level)
}

/// Writes `LEVEL [target] message` and a newline, with the level and message
/// in `style`.
fn write_record(out: &mut impl Write, record: &Record, style: Style) -> std::io::Result<()> {
    writeln!(
        out,
        "{style}{}{style:#} [{}] {style}{}{style:#}",
        record.level(),
        record.target(),
        record.args()
    )
}

/// The color of a level's lines on a terminal.
const fn level_style(level: Level) -> Style {
    let color = match level {
        Level::Error => AnsiColor::Red,
        Level::Warn => AnsiColor::Yellow,
        Level::Info | Level::Debug | Level::Trace => return Style::new(),
    };
    Style::new().fg_color(Some(Color::Ansi(color)))
}

/// Makes `logger` the global logger, unless one is already set.
fn install(logger: Logger, level: LevelFilter) -> Result<(), SetLoggerError> {
    log::set_logger(LOGGER.get_or_init(|| logger))?;
    log::set_max_level(level);
    Ok(())
}

/// Where the watch server's log files go: `%LOCALAPPDATA%\subspy` on Windows,
/// `$XDG_CACHE_HOME/subspy` or `~/.cache/subspy` elsewhere.
fn log_dir() -> Option<PathBuf> {
    #[cfg(windows)]
    let base =
        env_dir("LOCALAPPDATA").or_else(|| Some(std::env::home_dir()?.join(r"AppData\Local")));
    #[cfg(not(windows))]
    let base = env_dir("XDG_CACHE_HOME").or_else(|| Some(std::env::home_dir()?.join(".cache")));
    Some(base?.join("subspy"))
}

/// The absolute directory the environment variable `var` names, if any.
fn env_dir(var: &str) -> Option<PathBuf> {
    std::env::var_os(var)
        .map(PathBuf::from)
        .filter(|dir| dir.is_absolute())
}

/// The running binary's name.
fn binary_name() -> String {
    std::env::args_os()
        .next()
        .and_then(|arg0| Some(Path::new(&arg0).file_stem()?.to_string_lossy().into_owned()))
        .unwrap_or_else(|| "subspy".to_owned())
}
