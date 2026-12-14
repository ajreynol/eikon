//! eikon only: the C library's `getopt_long` (`<getopt.h>`), which
//! main/options.cpp calls to read the command line. eikon calls no C
//! (docs/porting.md, "Where Rust forces a difference"), so this is a
//! reimplementation of what cvc5's `parseInternal` relies on, with the C
//! library's names. It behaves as the safe build's `getopt_long` does on the
//! option string cvc5 gives it, `"+:"` and the short options, whose `+` stops
//! at the first non-option and whose `:` reports a missing argument as `':'`
//! instead of printing a message:
//!
//! - `optind` 0 starts a new scan, at `argv[1]`; `-` and a word that does
//!   not start with `-` are non-options, at which it returns -1; `--` is
//!   skipped, and it returns -1.
//! - `--name` matches a long option of that name, or, if there is none, the
//!   one long option that `name` is a prefix of; two or more such options
//!   make it ambiguous, `'?'`, as do none.
//! - `--name=value` gives `value` to an option that takes an argument, and
//!   is `'?'` for one that does not; `--name value` takes the next word,
//!   whatever it is, and `':'` if there is none.
//! - `-abc` is a cluster of short options; one that takes an argument takes
//!   the rest of the cluster, or the next word, or is `':'`.
//!
//! `getopt_long`'s globals (`optind`, `optarg`, `optopt`, and the position
//! in a cluster that the C library keeps to itself) are the fields of
//! [`getopt_state`], which the caller owns. `opterr` and `longindex` are
//! left out, as cvc5's option string turns the messages off and it passes no
//! `longindex`.

/// `no_argument`, `has_arg` of an option that takes no argument.
pub const no_argument: i32 = 0;
/// `required_argument`, `has_arg` of an option that takes one.
pub const required_argument: i32 = 1;

/// `struct option`, a long option. cvc5 passes no `flag`, so `getopt_long`
/// returns `val`.
pub struct option {
    pub name: &'static str,
    pub has_arg: i32,
    pub val: i32,
}

/// The globals of `<getopt.h>`.
#[derive(Default)]
pub struct getopt_state {
    /// `optind`: the index in `argv` of the next word to read.
    pub optind: usize,
    /// `optarg`: the argument of the option just returned, if it has one.
    pub optarg: Option<String>,
    /// `optopt`: the short option just found to be unknown or to miss its
    /// argument.
    pub optopt: i32,
    /// The C library's position in a cluster of short options: the index of
    /// the next character in `argv[optind]`, or 0 when not in a cluster.
    nextchar: usize,
}

/// `getopt_long(argc, argv, optstring, longopts, nullptr)`.
pub fn getopt_long(
    st: &mut getopt_state,
    argv: &[String],
    optstring: &str,
    longopts: &[option],
) -> i32 {
    st.optarg = None;
    // The leading `+` and `:` change the behaviour; they are not options.
    let shortopts = optstring.trim_start_matches('+').trim_start_matches(':');
    if st.optind == 0 {
        // A new scan.
        st.optind = 1;
        st.nextchar = 0;
    }
    if st.nextchar == 0 {
        if st.optind >= argv.len() {
            return -1;
        }
        let arg = &argv[st.optind];
        if !arg.starts_with('-') || arg == "-" {
            // A non-option: stop, as `+` asks.
            return -1;
        }
        if arg == "--" {
            st.optind += 1;
            return -1;
        }
        if let Some(rest) = arg.strip_prefix("--") {
            return long_option(st, argv, rest, longopts);
        }
        st.nextchar = 1;
    }
    short_option(st, argv, shortopts)
}

/// A long option, `rest` being the word without its `--`.
fn long_option(st: &mut getopt_state, argv: &[String], rest: &str, longopts: &[option]) -> i32 {
    st.optind += 1;
    st.optopt = 0;
    let (name, value) = match rest.find('=') {
        Some(i) => (&rest[..i], Some(&rest[i + 1..])),
        None => (rest, None),
    };
    let found = match longopts.iter().find(|o| o.name == name) {
        Some(o) => o,
        None => {
            let mut prefixed = longopts.iter().filter(|o| o.name.starts_with(name));
            match (prefixed.next(), prefixed.next()) {
                (Some(o), None) => o,
                // Unknown or ambiguous.
                _ => return '?' as i32,
            }
        }
    };
    if found.has_arg == no_argument {
        if value.is_some() {
            return '?' as i32;
        }
    } else if let Some(v) = value {
        st.optarg = Some(v.to_string());
    } else if st.optind < argv.len() {
        st.optarg = Some(argv[st.optind].clone());
        st.optind += 1;
    } else {
        return ':' as i32;
    }
    found.val
}

/// The next short option of the cluster `argv[optind]`.
fn short_option(st: &mut getopt_state, argv: &[String], shortopts: &str) -> i32 {
    let arg = argv[st.optind].as_bytes();
    let c = arg[st.nextchar];
    st.nextchar += 1;
    let at_end = st.nextchar >= arg.len();
    let spec = shortopts.as_bytes();
    let pos = (c != b':')
        .then(|| spec.iter().position(|&s| s == c))
        .flatten();
    let Some(pos) = pos else {
        st.optopt = c as i32;
        if at_end {
            st.optind += 1;
            st.nextchar = 0;
        }
        return '?' as i32;
    };
    if spec.get(pos + 1) == Some(&b':') {
        // It takes an argument.
        if !at_end {
            st.optarg = Some(String::from_utf8_lossy(&arg[st.nextchar..]).into_owned());
            st.optind += 1;
        } else if st.optind + 1 < argv.len() {
            st.optarg = Some(argv[st.optind + 1].clone());
            st.optind += 2;
        } else {
            st.optopt = c as i32;
            st.optind += 1;
            st.nextchar = 0;
            return ':' as i32;
        }
        st.nextchar = 0;
    } else if at_end {
        st.optind += 1;
        st.nextchar = 0;
    }
    c as i32
}
