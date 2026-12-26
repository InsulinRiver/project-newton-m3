# Project Newton — Milestone 3 (M3.1–M3.3): Explicit Bounded Payor, Gapped PayorBot, and the PayorBot vs. FairBot Cutoff Comparison in `TAct`

> **STATUS: PUBLISHED CLEAN-ROOM RELEASE (2026-12-26).** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).
> Every file in this package was written by Project Newton. No file from upstream `ColombanD/open-source-game-theory` (branch `colomban-route-b`, commit `3f994641ad0d28728ea0a282631c1a09abbc765a`) is included. That upstream has no license (all rights reserved) and is referenced only by commit and SHA-256 pins, so reproducers fetch it themselves. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE) and [`ATTRIBUTION.md`](ATTRIBUTION.md).

## What Milestone 3 proves

Milestone 3 works on **MAIS-O20 (parametric bounded Payor)**, posed in Lionel Levine's MAIS research agenda (companion agenda MAIS-A1 to *Math for AI safety: an invitation for mathematicians*, arXiv:2609.15289). It is formalized in Lean 4 on the arithmetized action theory `TAct` of Duclaux et al. (`route-b`), which builds on FormalizedFormalLogic's `Foundation` and on Mathlib. It has three parts, each checked by two independent kernels (Lean 4.33.1 and `nanoda_bin-0da9f98`):

- **M3.1 — Explicit syntactic parametric bounded Payor** (`ArithS/M3_1_Payor.lean`, v2). A proof-length-tracked Payor reflection theorem in `TAct` that uses only the four bookkeeping rules (external bounded necessitation, quantifier distribution, implication distribution, provable monotonicity), with no diagonalization and no bounded inner necessitation. It gives computable `ℕ`-valued bound functions (`N5_bound`, `kHat`, `kHat_univ`, ...), the sharp finite-constant theorem, the universal-constant corollary, the no-gap obstruction for `f = g`, and a non-tautological witness `witP := (0 < k)`.
- **M3.2 — Gapped PayorBot `PB_{f,g}` mutual cooperation** (`ArithS/M3_2_PayorBot.lean`). Builds the self-play cooperation predicate `pbCoopP` as a clean-room Kleene fixed point, proves its behavioral rule, derives cooperation above the explicit cutoff `kHatStarP` (both inside `TAct` and in the standard model), proves the single-budget `f = g` obstruction, and gives a non-vacuous concrete witness `pbWitP` with budgets `f(k) = k`, `g(k) = k·λ(k)`.
- **M3.3 — Head-to-head PayorBot vs. FairBot cutoff comparison** (`ArithS/M3_3_Comparison.lean`). Compares the explicit computable cutoff functions of gapped PayorBot and of FairBot (the `route-b` family baseline, `family_found`) inside the same `TAct` system, and separates the single-budget, gapped-win, loss and tie regimes.

The six Lean files are **byte-identical** to the dual-kernel-verified originals (SHA-256 values in [`SHA256SUMS`](SHA256SUMS) and [`REPRODUCE.md`](REPRODUCE.md)).

## Caveats (please read first)

1. **Constructed upper bound, not a least threshold.** M3.3 compares explicit computable cutoff **functions**. The FairBot number `kHat_FB` / `kHat_FB_sixteen` is the threshold **constructed in the proof** of Duclaux et al.'s `family_found`. `family_found` only states an existential `k₀`. Nothing here claims that this value is FairBot's least cooperation threshold, and a smaller FairBot threshold is not ruled out.
2. **Single budget `f = g`: FairBot succeeds, PayorBot cannot.** `m3_3_payor_single_budget_obstruction` (`M3_3_Comparison.lean:180`) shows that four-rule PayorBot cannot meet its side condition at `f = g`. `m3_3_fairbot_single_budget_found` (`:188`) shows FairBot's family is found within budget `k` for all large `k`, given `BoundedInnerNec d` and the family's `LoebSound` premise.
3. **Gapped budget.** PayorBot cooperates above `kHatStarP` / `kHatStarP_univ` (`m3_3_payor_gapped_cooperation`, `:197`) using the four bookkeeping rules, without inner necessitation or diagonalization on the Payor side. Its sharp cutoff equals its gap-certificate modulus (`payor_kHatStarP K₂ = K₂`, `:40`). It is **strictly below** FairBot's constructed threshold whenever that modulus (or the universal cutoff) is at most FairBot's polynomial exponent `E` (`payor_lt_fairbot_of_le_exponent`, `:249`; `payor_univ_lt_fairbot_of_le_exponent`, `:261`). It is **strictly larger** if the gap certificate only starts working past a modulus above FairBot's constructed threshold (`fairbot_lt_payor_of_threshold_lt`, `:274`; `exists_payor_modulus_above_fairbot`, `:335`). A tie happens exactly when the modulus equals the comparison value (`payor_ties_iff`, `:282`).
4. **Illustrative demo grid.** The matched grid `11,604` vs. `2^(207-digit E)` (`demo_payor_univ_lt_fairbot`, `:323`) evaluates the parametric cutoff functions on **illustrative** proof-length and formula-length inputs (the same inputs as M3.1 v2 / M3.2). These are not closed-form proof lengths of the witness derivations. The six object-level `TActLen` inputs on the Payor side stay parametric in the parametric theorems and existential in the witness instantiations, because Foundation's `Arithmetic.complete 𝗣𝗔` proves `𝗣𝗔 ⊢ φ` semantically rather than building an explicit derivation tree. The constructed FairBot threshold itself was not evaluated; the comparison is proved through its exponent.
5. **`d = 16` is cited, not imported.** `d = 16` comes from `boundedInnerNec_sixteen` (`ArithS/Necessitation/Package.lean:185` in `route-b`). It is used as the numeral `16` in `fairbot_innerDegree` (`:65`) and `kHat_FB_sixteen` (`:117`). `Package.lean` is not imported, and `m3_3_fairbot_single_budget_found` is proved for a general `d` under `BoundedInnerNec d`.
6. **Witness gap shape.** The M3.2 witness uses a λ-linear gap `g(k) = k·λ(k)`, not the pure linear gap `g = 2k`. `formulaLenMeta pbWitP` is well defined but was deliberately not unfolded, because `kFix` embeds a unary Gödel numeral.
7. **Theory scope.** Everything is proved for `TAct`, not for the MAIS default `PA_bin`.
8. **Scope disclaimer.** This is strictly Track-A resource-bounded reflection and Kleene self-play in `TAct`/`Foundation`, inside the regime allowed by Gödel II, Löb (1955) and Critch (JSL 84(4):1368–81, 2019). It does **not** settle P vs NP, does **not** prove general self-verification, does **not** give a general law "X" of computation, and does **not** build AGI or self-improving AI. No novelty is claimed for the upstream results it builds on (Gödel, Löb, Kleene's recursion theorem, Critch 2019, Duclaux et al.).

## Theorem map

Line numbers refer to the byte-identical files in `ArithS/`.

### M3.1 v2 — `ArithS/M3_1_Payor.lean` (namespace `ArithS.M3_1`)

| Name | Line | Role |
|---|---|---|
| `b₁_nat`, `b₂_nat` | 151, 155 | Computable overhead constants (no axioms) |
| `tactLen_mp`, `tactLen_all_imp_trans`, `tactLen_all_guard_imp_trans`, `tactLen_all_case_split` | 735, 747, 788, 833 | Syntactic `Derivation2` proof-length combinators |
| `N1_chi1_bound`, `tactLen_chi1` | 877, 881 | Length bound for `χ₁` |
| `tact_proves_payorStep1`, `tact_proves_payorStep2`, `tact_proves_dichot` | 1017, 1091, 1126 | Four-rule Payor bridge sentences in `TAct` |
| `exists_tactLen_of_provable` | 1141 | Existential `TActLen` witness for provable sentences |
| `tact_proves_psi_at_nat`, `tact_proves_fin_psi` | 1250, 1359 | Unconditional finite-case discharge |
| `N5_guarded_bound`, `N5_bound`, `kHat`, `kHat_univ`, `N_final_bound` | 1404, 1414, 1423, 1427, 1431 | Computable bound and cutoff functions (no axioms) |
| `m3_1_guarded_reflection`, `m3_1_unguarded_reflection`, `m3_1_guard` | 1444, 1482, 1515 | Intermediate reflection steps |
| `m3_1_sharp_finite_constant` (Theorem 1) | 1553 | Sharp finite-constant parametric bounded Payor |
| `tact_certC2_of_certUnivLambda` | 1595 | Certificate conversion |
| `m3_1_universal_constant_corollary` (Theorem 2a) | 1623 | MAIS-O20 universal-constant corollary |
| `m3_1_universal_constant_corollary_exists` (Theorem 2b) | 1651 | Existential-length form |
| `tact_consistent`, `tact_proves_no_gap_refutation` | 1686, 1694 | Consistency and no-gap refutation |
| `m3_1_no_gap_obstruction`, `m3_1_no_gap_obstruction_TAct` (Theorem 3) | 1717, 1736 | No-gap overshoot obstruction for `f = g` |
| `witP`, `witP_not_provably_all`, `witP_len_eq`, `wit_hSent` | 1745, 1748, 1756, 1812 | Non-tautological witness `witP := (0 < k)`, length 3 |
| `wit_nonvacuity_theorem1`, `wit_nonvacuity_theorem2a` | 1831, 1859 | Witness instantiations |
| `wit_nonvacuity_theorem1_uncond`, `wit_nonvacuity_theorem2` | 1886, 1917 | Unconditional witness instantiations |
| `demo_N5_eq` (11284), `demo_kHat_eq` (25), `demo_kHat_univ_eq` (11604), `demo_N_final_eq` (4143) | 1930–1933 | Illustrative evaluations, `rfl` |
| `wit_reflection_at_eval_cutoff` | 1937 | Witness reflection at the evaluated cutoff |

### M3.2 v2 — `ArithS/M3_2_PayorBot.lean` (namespace `ArithS.M3_2`)

The diagonal block of this file (numeral substitution, semantic completeness of `TAct`, and the Kleene fixed point) was rewritten for this staging package. The exported theorem statements, the non-vacuity witness, and the zero-axiom computable cutoffs are unchanged. `kDiag` is now written in existential form, so the internal formula of `kDiag`, `kFix` and `pbCoopP` differs from the previous staging copy, while `kFix` is still the unary substitution of `kDiag` by its own Gödel numeral.

| Name | Line | Role |
|---|---|---|
| `m32_tact_complete` | 236 | Clean-room semantic completeness of `TAct` over its models |
| `kDiag`, `kFix`, `kleene_diagonal` | 264, 268, 316 | Clean-room Kleene diagonal construction and fixed-point equation |
| `pbTheta`, `pbCoopP` | 362, 368 | Self-play cooperation predicate of `PB_{f,g}` |
| `pb_behavior`, `pb_hSent` | 396, 416 | Behavioral rule; yields the Payor premise (H) |
| `pbFG`, `pbGG` | 432, 435 | Witness budgets `f(k) = k`, `g(k) = k·λ(k)` |
| `kHatStarP`, `kHatStarP_univ`, `N5_PB_bound` | 507, 510, 513 | PayorBot cutoffs, from M3.1 (no axioms) |
| `nat_models_of_tact_above` | 528 | Soundness transfer to the standard model |
| `m3_2_1_parametric_sharp_cooperation` | 557 | Cooperation above `kHatStarP K₂`, object level and standard model |
| `m3_2_2_universal_constant_cooperation` | 592 | Universal-constant cooperation, `∃ kHatP` |
| `m3_2_3_no_gap_obstruction`, `m3_2_3_no_gap_obstruction_general` | 610, 618 | Single-budget `f = g` obstruction |
| `pbWitP`, `pbWit_behavior` | 629, 632 | Concrete witness |
| `pbWit_false_at_zero`, `pbWit_not_provably_all` | 643, 661 | Witness is not tautological |
| `pbWit_univ`, `pbWit_cooperation`, `pbWit_cooperation_sharp`, `pbWit_cooperation_nat` | 669, 674, 683, 718 | Witness cooperation through M3.2-2 / M3.2-1 |
| `demo_N5_PB_eq` (11284), `demo_kHatStarP_eq` (25), `demo_kHatStarP_univ_eq` (11604) | 736–738 | Illustrative evaluations, `rfl` |
| `kHatStarP_eq_kHat` | 739 | `kHatStarP` equals M3.1 `kHat` |

### M3.3 — `ArithS/M3_3_Comparison.lean` (namespace `ArithS.M3_3`)

| Name | Line | Role |
|---|---|---|
| `payor_N5_bound`, `payor_kHatStarP`, `payor_kHatStarP_univ` | 31, 34, 37 | PayorBot bounds, verbatim from M3.2 |
| `payor_kHatStarP_eq`, `payor_kHatStarP_univ_id` | 40, 42 | Sharp cutoff equals its modulus; universal cutoff is `N₅ + b₂` |
| `powRec` | 60 | Axiom-free power |
| `fairbot_innerDegree`, `fairbot_chainDegree`, `fairbot_chainCoeff` | 65, 68, 73 | `16` (cited); `m = 3d+3`; chain coefficient from `chainBoundF_PLE` |
| `fairbot_polyExponent`, `fairbot_polyThreshold` | 91, 95 | Explicit `poly_size_le_eventually` witness |
| `fairbot_K0`, `fairbot_K1`, `fairbot_K2` | 100, 104, 108 | Coefficients from `exists_psiF_instance_length` |
| `kHat_FB`, `kHat_FB_sixteen` | 112, 117 | Constructed `family_found` threshold (general `d`; `d = 16`) |
| `payor_kFix_unary`, `fairbot_tactFixedpoint_unary` | 123, 130 | Both self-codes use unary Gödel numerals |
| `fairbot_actT_zero_is_cC`, `fairbot_guardTemplate_uses_cC`, `fairbot_qDupoc_is_guard_cC` | 138, 142, 148 | FairBot self-play uses the action constant `c_C` |
| `eq_cC_length`, `payor_coop_iff_behavior`, `action_constant_overhead` | 159, 167, 173 | `t = c_C` adds a constant 2 symbols; `c(k)` vs `= c_C` alignment |
| `m3_3_payor_single_budget_obstruction` | 180 | `f = g`: PayorBot side condition fails |
| `m3_3_fairbot_single_budget_found` | 188 | `f = g`: FairBot family found (general `d`) |
| `m3_3_payor_gapped_cooperation` | 197 | Gapped PayorBot cooperation through M3.2-1 |
| `fairbot_polyThreshold_le_kHat_FB`, `exponent_lt_two_pow` | 228, 241 | `E < 2^E ≤ kHat_FB` |
| `payor_lt_fairbot_of_le_exponent`, `payor_univ_lt_fairbot_of_le_exponent` | 249, 261 | PayorBot cutoff strictly smaller when modulus / universal cutoff `≤ E` |
| `fairbot_lt_payor_of_threshold_lt` | 274 | PayorBot cutoff strictly larger when modulus exceeds `kHat_FB` |
| `payor_ties_iff` | 282 | Tie criterion |
| `fairbot_chainDegree_sixteen` | 285 | `m = 51` at `d = 16` |
| `demo_payor_N5_eq`, `demo_payor_kHatStarP_eq`, `demo_payor_kHatStarP_univ_eq` | 315–317 | 11284, 25, 11604 |
| `demo_payor_univ_le_exponent`, `demo_payor_univ_lt_fairbot` | 319, 323 | Illustrative grid: `11604 ≤ E`, hence below `kHat_FB_sixteen` |
| `exists_payor_modulus_above_fairbot` | 335 | Some modulus makes PayorBot's cutoff larger |

The `*_Check.lean` files are verification harnesses (`#print axioms`, `#eval`, and a transitive dependency walk with `allowOpaque := true`). They are not part of the theorem statements.

## Layout

- `ArithS/` — the six byte-identical Lean files.
- `REPRODUCE.md` — step-by-step dual-kernel reproduction and the recorded verification results.
- `pins/` — `pins59.sorted.txt` and `pins_all65.sorted.txt` (SHA-256 pin manifests for the upstream files; hashes and paths only, no upstream source), `toolchain_pins.txt`, and `nanoda_config.template.json`.
- `LICENSE` — Apache-2.0 license. `NOTICE`, `ATTRIBUTION.md`, `CITATION.cff` — third-party notices, attribution, and citation.
- `SHA256SUMS` — SHA-256 of every file in this package except itself.

## Reproduction in brief

Place the six files in `arith/ArithS/` of a checkout of `route-b` at commit `3f994641`, check the pins, then for each module run `lake build`, `lake env lean -DmaxHeartbeats=400000 -DwarningAsError=true`, the `M3_*_Check.lean` harness, `lean4export` (`15f6055e`) and `nanoda_bin-0da9f98`. Full commands are in [`REPRODUCE.md`](REPRODUCE.md).
