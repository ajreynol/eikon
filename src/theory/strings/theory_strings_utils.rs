//! Port of src/theory/strings/theory_strings_utils.{h,cpp}.
//!
//! Util functions for theory strings.
//!
//! eikon: cvc5's namespace `strings::utils` is the module `utils` here,
//! which `crate::theory::strings` re-exports.
//!
//! Not yet ported: all but `getDefaultAlphabetCardinality`, which the string
//! enumerators use.

pub mod utils {
    use crate::Assert;
    use crate::util::string::String;

    /// get the default cardinality of the alphabet used
    pub fn getDefaultAlphabetCardinality() -> u32 {
        // 3*16^4 = 196608 values in the SMT-LIB standard for Unicode strings
        const _: () = assert!(String::smtlibNumCodes() == 196608);
        Assert!(String::smtlibNumCodes() <= String::num_codes());
        String::smtlibNumCodes()
    }
}
