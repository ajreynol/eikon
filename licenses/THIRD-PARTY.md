# Third-party software in eikon

eikon is covered by the modified BSD license in [LICENSE](../LICENSE). It is
a port of cvc5, whose notice and licence are in [cvc5-COPYING](cvc5-COPYING)
and whose authors are in [cvc5-AUTHORS](cvc5-AUTHORS). This file lists the
software of others that eikon's source follows or that an eikon binary is
linked against, with its licence. `eikon --copyright` prints the notices
for the ported third-party code and registry dependencies in brief
(`Configuration::copyright()` in
[src/base/configuration.rs](../src/base/configuration.rs)).

## Libraries an eikon binary is linked against

Cargo links these crates into eikon statically, at the versions in
[Cargo.lock](../Cargo.lock). The unit test `base::third_party` checks that
this list names every registry package there, at its version.

### Under the BSD 3-Clause license

The [pathos](https://github.com/daniel-larraz/pathos) CPC checker
(`pathos-compiled-checker`, version 0.1.0) is linked as a path dependency
from the revision pinned in [scripts/deps.lock](../scripts/deps.lock).
It is copyright (C) 2026 by its authors and contributors and their
institutional affiliations. Its license is in [pathos-LICENSE](pathos-LICENSE).

### Under the GNU Lesser General Public License, version 3

| Crate | Version | Copyright |
|---|---|---|
| malachite-base | 0.14.0 | © 2026 Mikhail Hogrefe, and the other authors named in its source files |
| malachite-nz | 0.14.0 | the same |
| malachite-q | 0.14.0 | the same |

[Malachite](https://github.com/mhogrefe/malachite) provides eikon's
arbitrary-precision integers and rationals. Some of its source files adapt
code of the GNU MP Library (© Free Software Foundation, Inc.) and of FLINT (©
William Hart, Fredrik Johansson and others), and name those authors. The
LGPLv3 is in [lgpl-3.0.txt](lgpl-3.0.txt), and the GPLv3, whose terms it
incorporates, in [gpl-3.0.txt](gpl-3.0.txt).

The LGPL lets eikon, and eikon combined with Malachite, keep eikon's BSD
license. Malachite is linked statically, so the LGPL asks that a user can
link eikon with a modified Malachite: eikon's complete source is available,
and building it with Cargo with the malachite crates replaced (for example
by a `[patch.crates-io]` section in Cargo.toml) does that.

### Under permissive licenses

Each crate below offers one or more licenses; eikon uses the one named, whose
text, with the crate's copyright notice, is the file in [crates/](crates/).

| Crate | Version | License used | Copyright | Text |
|---|---|---|---|---|
| bytemuck | 1.25.2 | Zlib | © 2019 Daniel "Lokathor" Gee | [crates/bytemuck-LICENSE-ZLIB](crates/bytemuck-LICENSE-ZLIB) |
| either | 1.19.0 | MIT | © 2015 | [crates/either-LICENSE-MIT](crates/either-LICENSE-MIT) |
| foldhash | 0.2.0 | Zlib | © 2024 Orson Peters | [crates/foldhash-LICENSE](crates/foldhash-LICENSE) |
| hashbrown | 0.16.1 | MIT | © 2016 Amanieu d'Antras | [crates/hashbrown-LICENSE-MIT](crates/hashbrown-LICENSE-MIT) |
| itertools | 0.14.0 | MIT | © 2015 | [crates/itertools-LICENSE-MIT](crates/itertools-LICENSE-MIT) |
| libm | 0.2.16 | MIT | © 2018 Jorge Aparicio; and musl's and FreeBSD's authors, as its license file lists | [crates/libm-LICENSE.txt](crates/libm-LICENSE.txt) |
| ryu | 1.0.23 | BSL-1.0 | © 2018 Ulf Adams | [crates/ryu-LICENSE-BOOST](crates/ryu-LICENSE-BOOST) |
| safe_arch | 1.2.0 | Zlib | © 2020 Daniel "Lokathor" Gee | [crates/safe_arch-LICENSE-ZLIB.md](crates/safe_arch-LICENSE-ZLIB.md) |
| wide | 1.7.1 | Zlib | © 2020 Daniel "Lokathor" Gee | [crates/wide-LICENSE-ZLIB.txt](crates/wide-LICENSE-ZLIB.txt) |

`safe_arch` is linked only on x86 and x86-64, where `wide` uses it.

Every Rust program is also linked against the Rust standard library, under
the MIT license or the Apache License 2.0; its notices come with the Rust
toolchain (`share/doc/rust/COPYRIGHT-library.html` in a rustup toolchain).

## Code that eikon's source follows

- [src/base/std_random.rs](../src/base/std_random.rs) computes what libc++'s
  `<random>` distributions and `std::shuffle` compute, with their
  algorithms, so that eikon's random choices are those of cvc5's reference
  build. libc++ is part of the LLVM Project, under the Apache License v2.0
  with LLVM Exceptions, in
  [apache-2.0-with-llvm-exceptions.txt](apache-2.0-with-llvm-exceptions.txt).
- [src/base/std_map.rs](../src/base/std_map.rs) builds the red-black tree
  of libc++'s `std::map` with its algorithms, so that eikon frees a map's
  nodes in the order cvc5's reference build does; under the same license.
- [src/prop/minisat/](../src/prop/minisat/) follows the copy of MiniSat in
  cvc5. MiniSat is copyright 2003–2006 Niklas Een and Niklas Sorensson and
  2007–2010 Niklas Sorensson, under the [MIT license](minisat-LICENSE).

cvc5 itself includes third-party code ([cvc5-COPYING](cvc5-COPYING)). Of
what safe mode keeps, eikon has not yet ported the CaDiCaL SAT solver, which
cvc5 links against under the MIT license.

## Test inputs from SMT-LIB

Some of eikon's own regressions ([test/regress/cli](../test/regress/cli))
are benchmarks of the [SMT-LIB](https://smt-lib.org) library, unchanged
below a comment that eikon adds, each with the `:source` that credits its
authors. SMT-LIB distributes its library under the Creative Commons
Attribution 4.0 International license (CC BY 4.0), unless a benchmark names
another with `:license`; these name none.

- [sat-proof-backtracked-reason-open.smt2](../test/regress/cli/regress0/proofs/sat-proof-backtracked-reason-open.smt2)
  is `QF_NIA/AProVE/aproveSMT233295163504864559.smt2`, by the AProVE team.
- [sat-proof-backtracked-reason-cycle.smt2](../test/regress/cli/regress0/proofs/sat-proof-backtracked-reason-cycle.smt2)
  is `QF_UFLIA/wisas/xs_12_22.smt2`, of the Wisconsin Safety Analyzer
  benchmarks, translated to SMT-LIB by Hossein Sheini.
