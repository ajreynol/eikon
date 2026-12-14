// Port of src/main/options.h and src/main/options_template.cpp: the template
// that mkoptions.py fills to make main/options.rs. It is not compiled as it
// stands; the package's build.rs writes the filled template to
// $OUT_DIR/src/main/options.rs, which main.rs includes as the module
// `options`.
//
// eikon: `getopt_long` and its globals are those of src/main/getopt.rs,
// which replaces the C library's, and `argc`/`argv` are a slice of the
// arguments. The MinGW and BSD preliminaries (`optreset`) are left out:
// getopt.rs starts a new scan when `optind` is 0. `cmdlineOptions` has no
// terminating entry, as a slice knows its length. The `Trace("options")`
// statements are not ported (eikon is not a tracing build).

use eikon::base::ostream::{endl, ostream};
use eikon::include::cvc5::cvc5::Solver;
use eikon::include::cvc5::cvc5_types::modes;
use eikon::options::options_public;
use eikon::util::didyoumean::DidYouMean;
use eikon::{Assert, OptionException, stream, throw};

use crate::getopt::{getopt_long, getopt_state, no_argument, option, required_argument};

static commonOptionsDescription: &str = concat!(
    "Most commonly-used cvc5 options:\n",
    ${help_common}$,
    "\n"
);

static additionalOptionsDescription: &str = concat!(
    "Additional cvc5 options:\n",
    ${help_others}$,
    "\n"
);

static regularOptionsDescription: &str = concat!(
    "Regular cvc5 options:\n",
    ${help_regular}$,
    "\n"
);

static optionsFootnote: &str = "\n\
[*] Each of these options has a --no-OPTIONNAME variant, which reverses the\n\
\x20   sense of the option.\n\
";

/// Print overall command-line option usage message to the given output stream
/// with binary being the command to run cvc5.
pub fn printUsage(binary: &str, os: &mut dyn ostream, printRegular: Option<bool>) {
    let printRegular = printRegular.unwrap_or(false);
    stream!(
        os,
        "usage: ",
        binary,
        " [options] [input-file]",
        endl,
        endl,
        "Without an input file, or with `-', cvc5 reads from standard input.",
        endl,
        endl,
        "cvc5 options:",
        endl,
        commonOptionsDescription,
        endl,
        endl
    );

    if printRegular {
        stream!(os, regularOptionsDescription, endl);
    } else {
        stream!(os, additionalOptionsDescription, endl);
    }
    stream!(os, optionsFootnote, endl);
}

/// Print overall command-line options, partitioned into categories.
pub fn printUsageCategories(solver: &Solver, os: &mut dyn ostream) {
    let mut ssCommon = String::new();
    let mut ssRegular = String::new();
    let mut ssRegularNoSupport = String::new();
    let mut ssExpert = String::new();
    for name in options_public::getNames() {
        let info = solver.getOptionInfo(&name);
        if info.category == modes::OptionCategory::EXPERT {
            ssExpert += &format!("- {name}\n");
        } else if info.category == modes::OptionCategory::REGULAR {
            if info.noSupports.is_empty() {
                ssRegular += &format!("- {name}\n");
            } else {
                ssRegularNoSupport += &format!("- {name} [");
                let mut firstTime = true;
                for ns in &info.noSupports {
                    if !firstTime {
                        ssRegularNoSupport += ", ";
                    }
                    firstTime = false;
                    ssRegularNoSupport += ns;
                }
                ssRegularNoSupport += "]\n";
            }
        } else if info.category == modes::OptionCategory::COMMON {
            ssCommon += &format!("- {name}\n");
        } else {
            Assert!(info.category == modes::OptionCategory::UNDOCUMENTED);
        }
    }
    stream!(os, "Common options:", endl);
    stream!(os, ssCommon);
    stream!(os, "Regular options:", endl);
    stream!(os, ssRegular);
    stream!(os, "Regular options with a no-support restriction:", endl);
    stream!(os, ssRegularNoSupport);
    stream!(os, "Expert options:", endl);
    stream!(os, ssExpert);
}

/// This is a table of long options.  By policy, each short option
/// should have an equivalent long option (but the reverse isn't the
/// case), so this table should thus contain all command-line options.
///
/// Each option in this array has three elements (eikon: cvc5's third,
/// `flag`, is always null, and is left out):
///
/// 1. the long option string
/// 2. argument behavior for the option:
///    no_argument - no argument permitted
///    required_argument - an argument is expected
/// 3. the return value for getopt_long() when this long option is found
static cmdlineOptions: &[option] = &[
    ${cmdoptions_long}$
];

pub fn suggestCommandLineOptions(optionName: &str) -> String {
    let mut didYouMean = DidYouMean::default();

    for o in cmdlineOptions {
        didYouMean.addWord(&format!("--{}", o.name));
    }

    let end = optionName.find('=').unwrap_or(optionName.len());
    didYouMean.getMatchAsString(&optionName[..end])
}

fn parseInternal(solver: &Solver, argv: &[String], nonoptions: &mut Vec<String>) {
    let argc = argv.len();
    let mut g = getopt_state::default();

    // Reset getopt(), in the case of multiple calls to parse().
    g.optind = 0;

    // We must parse the binary name, which is manually ignored below. Setting
    // this to 1 leads to incorrect behavior on some platforms.
    let mut main_optind = 0;
    let mut old_optind;

    loop {
        // Repeat Forever

        g.optopt = 0;

        g.optind = main_optind;
        old_optind = main_optind;

        // If we encounter an element that is not at zero and does not start
        // with a "-", this is a non-option. We consume this element as a
        // non-option.
        if main_optind > 0 && main_optind < argc && !argv[main_optind].starts_with('-') {
            nonoptions.push(argv[main_optind].clone());
            main_optind += 1;
            continue;
        }

        let c = getopt_long(&mut g, argv, "+:${cmdoptions_short}$", cmdlineOptions);

        main_optind = g.optind;

        // The initial getopt_long call should always determine that argv[0]
        // is not an option and returns -1. We always manually advance beyond
        // this element.
        if old_optind == 0 && c == -1 {
            Assert!(main_optind > 0);
            continue;
        }

        if c == -1 {
            break;
        }

        let option = argv[if old_optind == 0 { 1 } else { old_optind }].clone();
        let optionarg = g.optarg.clone().unwrap_or_default();

        match c {
            ${parseinternal_impl}$

            // ':'
            58 => {
                // This can be a long or short option, and the way to get at the
                // name of it is different.
                throw!(OptionException::new(format!(
                    "option `{option}' missing its required argument"
                )))
            }
            // '?' and the rest
            _ => throw!(OptionException::new(format!(
                "can't understand option `{option}'{}",
                suggestCommandLineOptions(&option)
            ))),
        }
    }
}

/// Initialize the Options object options based on the given
/// command-line arguments given in argc and argv.  The return value
/// is what's left of the command line (that is, the non-option
/// arguments).
///
/// This function uses getopt_long() and is not thread safe.
///
/// Throws OptionException on failures.
///
/// Preconditions: options and argv must be non-null.
///
/// eikon: `argv` is the arguments, the program's name first.
pub fn parse(solver: &Solver, argv: &[String], binaryName: &mut String) -> Vec<String> {
    let progName = argv.first().map(String::as_str).unwrap_or("");

    // Find the base name of the program.
    let progName = match progName.rfind('/') {
        Some(x) => &progName[x + 1..],
        None => progName,
    };
    *binaryName = progName.to_string();

    let mut nonoptions = Vec::new();
    parseInternal(solver, argv, &mut nonoptions);

    nonoptions
}
