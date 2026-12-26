# Reproducing Milestone 3 (M3.1 v2, M3.2 v2, M3.3 v2)

All commands are local. Nothing in this package contacts a network except the dependency fetches that `elan`, `lake` and `git` do when you set up the pinned upstream yourself.

## 1. Obtain the pinned upstream (not included here)

`route-b` is unlicensed (all rights reserved) and is **not** redistributed in this package. Obtain it yourself:

```bash
git clone --branch colomban-route-b https://github.com/ColombanD/open-source-game-theory route-b
cd route-b && git checkout 3f994641ad0d28728ea0a282631c1a09abbc765a && cd ..
```

Install Lean through `elan`. The project's `arith/lean-toolchain` selects `leanprover/lean4:v4.33.1`.

## 2. Check the pins

Run from the root of the `route-b` checkout, with `PKG` pointing at this package:

```bash
sha256sum -c "$PKG/pins/pins59.sorted.txt"        # expect 59 lines ending in ": OK"
sha256sum -c "$PKG/pins/pins_all65.sorted.txt"    # expect 65 lines ending in ": OK"
cd arith && sha256sum lean-toolchain lakefile.toml lake-manifest.json
#   lean-toolchain     3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71
#   lakefile.toml      1ff502797d9635b0e24308d1fe0e522d8c85c3564bad3a98ceef5eded5040bab
#   lake-manifest.json c47a3c73a5d3ebdbc0b597876b3d64225737909a995ff99e3fab5d6316ca8d47
lean --version   # Lean (version 4.33.1, ..., commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

**Pin-coverage note.** The recorded verification runs checked `pins59` before and after each milestone (59/59 OK). `pins59` does **not** list `arith/ArithS/Assembly/Family.lean`, which `M3_3_Comparison.lean` imports for the FairBot baseline, nor `arith/ArithS/Necessitation/Package.lean`, which is cited for `d = 16`. Both are listed in `pins_all65.sorted.txt`:

- `arith/ArithS/Assembly/Family.lean` `86f5a8c77e8fc51452c147c063a6968f1b1627461557fbf22fa852f4c103c007`
- `arith/ArithS/Necessitation/Package.lean` `98b0631c6b29dd4f7af5939e4942ef85c1678bab88805698ad3380661ae61864`

Reproducers should run both manifests. The commit pin `3f994641` fixes every upstream file in any case.

Then check this package itself:

```bash
cd "$PKG" && sha256sum -c SHA256SUMS
```

## 3. Place the sources

```bash
cp "$PKG"/ArithS/M3_1_Payor.lean "$PKG"/ArithS/M3_1_Check.lean \
   "$PKG"/ArithS/M3_2_PayorBot.lean "$PKG"/ArithS/M3_2_Check.lean \
   "$PKG"/ArithS/M3_3_Comparison.lean "$PKG"/ArithS/M3_3_Check.lean route-b/arith/ArithS/
cd route-b/arith
lake exe cache get   # optional Mathlib cache
```

Import order: `M3_1_Payor` imports `route-b` modules only; `M3_2_PayorBot` imports `ArithS.M3_1_Payor`; `M3_3_Comparison` imports `ArithS.M3_2_PayorBot` and `ArithS.Assembly.Family`. Each `M3_*_Check.lean` imports its module and `Lean`.

## 4. Build and strict check (Lean 4.33.1)

```bash
lake build ArithS.M3_1_Payor ArithS.M3_1_Check
lake env lean -DmaxHeartbeats=400000 -DwarningAsError=true ArithS/M3_1_Payor.lean
lake env lean -DmaxHeartbeats=400000 -DwarningAsError=true ArithS/M3_1_Check.lean   # ends with: M3_1_CHECK PASS: ALL AUDITS SUCCEEDED (allowOpaque=true)

lake build ArithS.M3_2_PayorBot ArithS.M3_2_Check
lake env lean -DmaxHeartbeats=400000 -DwarningAsError=true ArithS/M3_2_PayorBot.lean
lake env lean -DmaxHeartbeats=400000 -DwarningAsError=true ArithS/M3_2_Check.lean   # ends with: M3_2_CHECK PASS: ALL AUDITS SUCCEEDED (allowOpaque=true)

lake build ArithS.M3_3_Comparison ArithS.M3_3_Check
lake env lean -DmaxHeartbeats=400000 -DwarningAsError=true ArithS/M3_3_Comparison.lean
lake env lean -DmaxHeartbeats=400000 -DwarningAsError=true ArithS/M3_3_Check.lean   # ends with: M3_3_CHECK PASS: PAYOR SIDE 0 FORBIDDEN; FAIRBOT SIDE SEPARATED
```

The check harnesses print `#print axioms` results. The computable bound and cutoff functions report `does not depend on any axioms`. Theorems use only `propext`, `Classical.choice` and `Quot.sound`. They also run a transitive dependency walk with `allowOpaque := true`. In M3.3 the PayorBot-side roots must have 0 hits for diagonalization and inner-necessitation constants. The FairBot-side root `m3_3_fairbot_single_budget_found` depends on `family_found`, `tactFixedpoint` and `TAct_complete_of_readings`, as expected for the cited baseline, and is reported separately.

Static audit regex used on the sources: `sorry|admit|axiom |native_decide|implemented_by|extern |csimp|unsafe`. The proof files have no code hits. Hits inside the `*_Check.lean` harnesses are names in their own forbidden-name lists (for example `sorryAx`).

## 5. Second kernel: lean4export + nanoda

Build `lean4export` at commit `15f6055e299ad5b89345e533cc2192f4cc00f659` against Lean 4.33.1, and obtain `nanoda_bin` built from `nanoda_lib` commit `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` (the binary used in the recorded runs has SHA-256 `3b33b5cfd55af05f4c2b61e65d1bc10ede1f36cc307eb0343474fdf78c094ff8`).

Exact build commands (run by the reproducer; this package does not include either tool):

```bash
# lean4export 15f6055e, Lean 4.33.1
git clone https://github.com/leanprover/lean4export.git
cd lean4export
git checkout 15f6055e299ad5b89345e533cc2192f4cc00f659
# Compile Export.lean with Lean 4.33.1. EXPORT_SRC is this checkout directory,
# which then contains both Export.olean and Main.lean.
lean -o Export.olean Export.lean
cd ..

# nanoda_lib 0da9f98
git clone https://github.com/ammkrn/nanoda_lib.git
cd nanoda_lib
git checkout 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
cargo build --release
# binary: target/release/nanoda_bin
cd ..
```

From `route-b/arith`, with `EXPORT_SRC` the directory holding the compiled `lean4export` `Export.olean` and `Main.lean`:

```bash
LP="$(lake env printenv LEAN_PATH)"

# M3.1 v2 (24 roots)
LEAN_PATH="$LP:$EXPORT_SRC" lake env lean --run "$EXPORT_SRC/Main.lean" ArithS.M3_1_Payor -- \
  ArithS.M3_1.N5_guarded_bound ArithS.M3_1.N5_bound ArithS.M3_1.kHat ArithS.M3_1.kHat_univ ArithS.M3_1.N_final_bound \
  ArithS.M3_1.tact_proves_psi_at_nat ArithS.M3_1.tact_proves_fin_psi ArithS.M3_1.m3_1_sharp_finite_constant \
  ArithS.M3_1.m3_1_universal_constant_corollary ArithS.M3_1.m3_1_universal_constant_corollary_exists \
  ArithS.M3_1.m3_1_no_gap_obstruction ArithS.M3_1.m3_1_no_gap_obstruction_TAct ArithS.M3_1.witP_not_provably_all \
  ArithS.M3_1.witP_len_eq ArithS.M3_1.wit_hSent ArithS.M3_1.wit_nonvacuity_theorem1 ArithS.M3_1.wit_nonvacuity_theorem1_uncond \
  ArithS.M3_1.wit_nonvacuity_theorem2a ArithS.M3_1.wit_nonvacuity_theorem2 ArithS.M3_1.wit_reflection_at_eval_cutoff \
  ArithS.M3_1.demo_N5_eq ArithS.M3_1.demo_kHat_eq ArithS.M3_1.demo_kHat_univ_eq ArithS.M3_1.demo_N_final_eq \
  > m3_1_v2_export.ndjson

# M3.2 (23 roots)
LEAN_PATH="$LP:$EXPORT_SRC" lake env lean --run "$EXPORT_SRC/Main.lean" ArithS.M3_2_PayorBot -- \
  ArithS.M3_2.kHatStarP ArithS.M3_2.kHatStarP_univ ArithS.M3_2.N5_PB_bound ArithS.M3_2.kleene_diagonal \
  ArithS.M3_2.pbCoopP ArithS.M3_2.pb_behavior ArithS.M3_2.pb_hSent ArithS.M3_2.nat_models_of_tact_above \
  ArithS.M3_2.m3_2_1_parametric_sharp_cooperation ArithS.M3_2.m3_2_2_universal_constant_cooperation \
  ArithS.M3_2.m3_2_3_no_gap_obstruction ArithS.M3_2.m3_2_3_no_gap_obstruction_general ArithS.M3_2.pbWitP \
  ArithS.M3_2.pbWit_behavior ArithS.M3_2.pbWit_false_at_zero ArithS.M3_2.pbWit_not_provably_all ArithS.M3_2.pbWit_univ \
  ArithS.M3_2.pbWit_cooperation ArithS.M3_2.pbWit_cooperation_sharp ArithS.M3_2.pbWit_cooperation_nat \
  ArithS.M3_2.demo_N5_PB_eq ArithS.M3_2.demo_kHatStarP_eq ArithS.M3_2.demo_kHatStarP_univ_eq \
  > m3_2_export.ndjson

# M3.3 (28 roots)
LEAN_PATH="$LP:$EXPORT_SRC" lake env lean --run "$EXPORT_SRC/Main.lean" ArithS.M3_3_Comparison -- \
  ArithS.M3_3.payor_N5_bound ArithS.M3_3.payor_kHatStarP ArithS.M3_3.payor_kHatStarP_univ ArithS.M3_3.kHat_FB \
  ArithS.M3_3.kHat_FB_sixteen ArithS.M3_3.fairbot_chainCoeff ArithS.M3_3.fairbot_polyExponent ArithS.M3_3.fairbot_polyThreshold \
  ArithS.M3_3.m3_3_payor_single_budget_obstruction ArithS.M3_3.m3_3_fairbot_single_budget_found \
  ArithS.M3_3.m3_3_payor_gapped_cooperation ArithS.M3_3.payor_lt_fairbot_of_le_exponent \
  ArithS.M3_3.payor_univ_lt_fairbot_of_le_exponent ArithS.M3_3.fairbot_lt_payor_of_threshold_lt ArithS.M3_3.payor_ties_iff \
  ArithS.M3_3.exists_payor_modulus_above_fairbot ArithS.M3_3.payor_kFix_unary ArithS.M3_3.fairbot_tactFixedpoint_unary \
  ArithS.M3_3.fairbot_actT_zero_is_cC ArithS.M3_3.fairbot_guardTemplate_uses_cC ArithS.M3_3.fairbot_qDupoc_is_guard_cC \
  ArithS.M3_3.eq_cC_length ArithS.M3_3.payor_coop_iff_behavior ArithS.M3_3.action_constant_overhead \
  ArithS.M3_3.demo_payor_univ_lt_fairbot ArithS.M3_3.demo_payor_N5_eq ArithS.M3_3.demo_payor_kHatStarP_eq \
  ArithS.M3_3.demo_payor_kHatStarP_univ_eq \
  > m3_3_export.ndjson
```

For each export, copy `pins/nanoda_config.template.json` to `nanoda_config.json`, set `export_file_path` to that NDJSON file, and run:

```bash
nanoda_bin nanoda_config.json
```

Expected: exit 0 and `Checked N declarations with no typechecker errors`. The recorded runs also printed a pretty-printer note, `1 pretty printer errors: ["Unable to print axioms"]`, which does not affect type checking.

The NDJSON SHA-256 can change if a different build of the exporter is used. Compare the declaration count and the nanoda result first, then compare the recorded hashes below.

## 6. Recorded dual-kernel results

| Milestone | Source files (SHA-256) | lean4export roots | NDJSON lines / bytes | NDJSON SHA-256 | nanoda result |
|---|---|---|---|---|---|
| M3.1 v2 | `M3_1_Payor.lean` `0fec579bf704b9df2bdf6ceed8999941f723186bf315bb0e44b347c8d161ee90`; `M3_1_Check.lean` `aa4f923b67274ddc9b7c6eaa795b5eeed896c6646e6c0b00f07052c2afeff49e` | 24 | 2,204,228 / 116,584,571 | `1e6dea6822b8464c828da858e7c0213a983d16a0c39e7ce1893c11f7515d8bf3` | `Checked 16651 declarations with no typechecker errors`, exit 0 |
| M3.2 v2 | `M3_2_PayorBot.lean` `ca92cbffdde57716a01e250948f213b589cb12be9b7b2b5beabdab1fde5256a1`; `M3_2_Check.lean` `40c59dcd2a2d99019851be9778b73f03f4a527fa6d6540f84791c92d740c458b` | 23 | 2,223,862 / 117,499,194 | `9eb1138a1e3610975fe9817b8e2261ed8050c4b7b7539da7c802291db091da21` | `Checked 16744 declarations with no typechecker errors`, exit 0 |
| M3.3 v2 | `M3_3_Comparison.lean` `0fbae34855821d52704ee64241aab2dbf4b2ddec8fb1b77b70e0d9cd65edf6ae`; `M3_3_Check.lean` `2dd205f4c1a06e995f45465e8d1eb293dac1ad03b23f09c08b28162fd1a9f902` | 28 | 2,535,257 / 133,926,879 | `ad9a290256badae20ed680281d382c14b1d7f73c0c154cc3be18e41f765e2b55` | `Checked 18713 declarations with no typechecker errors`, exit 0 |

In every recorded run: `pins59` 59/59 OK before and after, `lake build` exit 0, both `-DwarningAsError=true` checks exit 0 with no diagnostics, and `lean4export` exit 0 with 0 stderr bytes.

M3.2 v2 and M3.3 v2 were re-run through Lean, `lean4export` and `nanoda` after the M3.2 diagonal block was rewritten. M3.1 v2 is unchanged from the previous staging package; its recorded result is repeated here.

## 7. Scope

Strictly Track-A resource-bounded reflection in `TAct`/`Foundation`. Nothing here settles P vs NP, proves general self-verification, or builds AGI.
