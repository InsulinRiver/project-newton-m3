# Attribution

This formalization builds on:

- **Lionel Levine**, *Math for AI safety: an invitation for mathematicians*, arXiv:2609.15289 (2026), and the MAIS research agenda MAIS-A1, which poses **MAIS-O20 (parametric bounded Payor)**. Milestone 3 addresses MAIS-O20 in the arithmetized action theory `TAct`, not in the MAIS default theory `PA_bin`.
- **Colomban Duclaux, Riccardo Formenti, Pepijn Cobben, Bernhard Schölkopf, Zhijing Jin**, `ColombanD/open-source-game-theory`, branch `colomban-route-b`, commit `3f994641ad0d28728ea0a282631c1a09abbc765a`: the arithmetized action theory `TAct`, the length-bounded provability predicate, the proof-length machinery, and the FairBot-side family results used as the M3.3 baseline (`family_found`, `poly_size_le_eventually`, `chainBoundF_PLE`, `exists_psiF_instance_length` in `ArithS/Assembly/Family.lean`; `boundedInnerNec_sixteen` in `ArithS/Necessitation/Package.lean:185`, cited for the numeral 16). **route-b is unlicensed (all rights reserved) and is not redistributed here.**
- **FormalizedFormalLogic / Foundation** (`58c76ac8b26cfda45d0d5430511750489d39b25a`), Apache-2.0.
- **Mathlib4** (`0df444a360eaa60ab8c11dca51a86af692955474`), Apache-2.0.
- **Lean 4** v4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Apache-2.0.
- **lean4export** (`15f6055e299ad5b89345e533cc2192f4cc00f659`) and **nanoda_lib** (`0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`), Apache-2.0, used for independent second-kernel checking.

Background results used or respected, none claimed as new here: Gödel's second incompleteness theorem; Löb's theorem (1955); Kleene's recursion theorem; Critch, *A Parametric Resource Bound for Löb's Theorem*, Journal of Symbolic Logic 84(4):1368–1381 (2019).

The new Lean files in `ArithS/` were written by Project Newton. M3.1 and M3.2 do not import route-b's diagonalization or inner-necessitation modules. M3.3 imports `ArithS.Assembly.Family` only for the attributed FairBot baseline.
