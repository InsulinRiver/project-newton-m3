import ArithS.M3_2_PayorBot
import Lean

/-!
# Milestone 3.2 Verification & Anti-Cheating Harness (`ArithS.M3_2_Check`)

1. `#check` of the M3.2 cooperation predicate, behavioral rule, bounds, theorems and witness.
2. `#print axioms`: computable bounds must report no axioms; theorems must use only
   `propext`, `Classical.choice`, `Quot.sound`.
3. `#eval` of `demo_N5_PB`, `demo_kHatStarP`, `demo_kHatStarP_univ` on concrete `ℕ` inputs.
   `formulaLenMeta pbWitP` is NOT evaluated: `kFix` embeds a unary Gödel numeral.
4. Transitive dependency walk with `info.value? (allowOpaque := true)` over all exported
   M3.2 roots, checking 0 forbidden constants (same list as `M3_1_Check.lean`).
-/

namespace ArithS.M3_2.Check

open ArithS.M3_2

#check @ArithS.M3_2.pbCoopP
#check @ArithS.M3_2.pb_behavior
#check @ArithS.M3_2.pb_hSent
#check @ArithS.M3_2.kHatStarP
#check @ArithS.M3_2.kHatStarP_univ
#check @ArithS.M3_2.N5_PB_bound
#check @ArithS.M3_2.nat_models_of_tact_above
#check @ArithS.M3_2.m3_2_1_parametric_sharp_cooperation
#check @ArithS.M3_2.m3_2_2_universal_constant_cooperation
#check @ArithS.M3_2.m3_2_3_no_gap_obstruction
#check @ArithS.M3_2.m3_2_3_no_gap_obstruction_general
#check @ArithS.M3_2.pbWitP
#check @ArithS.M3_2.pbWit_false_at_zero
#check @ArithS.M3_2.pbWit_not_provably_all
#check @ArithS.M3_2.pbWit_cooperation
#check @ArithS.M3_2.pbWit_cooperation_sharp
#check @ArithS.M3_2.pbWit_cooperation_nat

-- Computable bounds: expect no axioms
#print axioms ArithS.M3_2.kHatStarP
#print axioms ArithS.M3_2.kHatStarP_univ
#print axioms ArithS.M3_2.N5_PB_bound
#print axioms ArithS.M3_2.demo_N5_PB
#print axioms ArithS.M3_2.demo_kHatStarP
#print axioms ArithS.M3_2.demo_kHatStarP_univ
#print axioms ArithS.M3_2.demo_N5_PB_eq
#print axioms ArithS.M3_2.demo_kHatStarP_eq
#print axioms ArithS.M3_2.demo_kHatStarP_univ_eq
#print axioms ArithS.M3_2.kHatStarP_eq_kHat

-- Theorems and witness
#print axioms ArithS.M3_2.kleene_diagonal
#print axioms ArithS.M3_2.pb_behavior
#print axioms ArithS.M3_2.pb_hSent
#print axioms ArithS.M3_2.nat_models_of_tact_above
#print axioms ArithS.M3_2.m3_2_1_parametric_sharp_cooperation
#print axioms ArithS.M3_2.m3_2_2_universal_constant_cooperation
#print axioms ArithS.M3_2.m3_2_3_no_gap_obstruction
#print axioms ArithS.M3_2.m3_2_3_no_gap_obstruction_general
#print axioms ArithS.M3_2.pbWit_behavior
#print axioms ArithS.M3_2.pbWit_false_at_zero
#print axioms ArithS.M3_2.pbWit_not_provably_all
#print axioms ArithS.M3_2.pbWit_univ
#print axioms ArithS.M3_2.pbWit_cooperation
#print axioms ArithS.M3_2.pbWit_cooperation_sharp
#print axioms ArithS.M3_2.pbWit_cooperation_nat

#eval s!"demo_N5_PB = {ArithS.M3_2.demo_N5_PB}"
#eval s!"demo_kHatStarP = {ArithS.M3_2.demo_kHatStarP}"
#eval s!"demo_kHatStarP_univ = {ArithS.M3_2.demo_kHatStarP_univ}"

section DepAudit

open Lean

private partial def collectDeps (env : Environment) (worklist : List Name)
    (visited : Std.HashSet Name) : Std.HashSet Name :=
  match worklist with
  | [] => visited
  | n :: rest =>
    if visited.contains n then
      collectDeps env rest visited
    else
      let visited' := visited.insert n
      match env.find? n with
      | none => collectDeps env rest visited'
      | some info =>
        let next1 := info.type.getUsedConstants.foldl
          (fun acc c => if visited'.contains c then acc else c :: acc) rest
        let next2 := match info.value? (allowOpaque := true) with
          | none => next1
          | some v => v.getUsedConstants.foldl
              (fun acc c => if visited'.contains c then acc else c :: acc) next1
        collectDeps env next2 visited'

private def forbiddenNames : List Name :=
  [ `ArithS.TAct_complete_of_readings
  , `ArithS.lenBoxUnbounded_of_proof
  , `ArithS.exists_lenBoxUnbounded_V_of_proof
  , `ArithS.tactFixedpoint
  , `ArithS.lenGödel
  , `ArithS.def_lenGödel
  , `ArithS.provable_lenGödel
  , `ArithS.lower_bound_proof_lenGödel
  , `ArithS.boundedInnerNec_sixteen
  , `ArithS.closedInnerNec_sixteen
  , `ArithS.family_found
  , `sorryAx
  , `Lean.ofReduceBool
  , `Lean.trustCompiler
  ]

private def auditedRoots : List Name :=
  [ `ArithS.M3_2.kHatStarP
  , `ArithS.M3_2.kHatStarP_univ
  , `ArithS.M3_2.N5_PB_bound
  , `ArithS.M3_2.kleene_diagonal
  , `ArithS.M3_2.pbCoopP
  , `ArithS.M3_2.pb_behavior
  , `ArithS.M3_2.pb_hSent
  , `ArithS.M3_2.nat_models_of_tact_above
  , `ArithS.M3_2.m3_2_1_parametric_sharp_cooperation
  , `ArithS.M3_2.m3_2_2_universal_constant_cooperation
  , `ArithS.M3_2.m3_2_3_no_gap_obstruction
  , `ArithS.M3_2.m3_2_3_no_gap_obstruction_general
  , `ArithS.M3_2.pbWitP
  , `ArithS.M3_2.pbWit_behavior
  , `ArithS.M3_2.pbWit_false_at_zero
  , `ArithS.M3_2.pbWit_not_provably_all
  , `ArithS.M3_2.pbWit_univ
  , `ArithS.M3_2.pbWit_cooperation
  , `ArithS.M3_2.pbWit_cooperation_sharp
  , `ArithS.M3_2.pbWit_cooperation_nat
  , `ArithS.M3_2.demo_N5_PB_eq
  , `ArithS.M3_2.demo_kHatStarP_eq
  , `ArithS.M3_2.demo_kHatStarP_univ_eq
  ]

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

#eval show MetaM Unit from do
  let env ← getEnv
  for root in auditedRoots do
    let deps := collectDeps env [root] {}
    let hits := forbiddenNames.filter (fun f => deps.contains f)
    if !hits.isEmpty then
      throwError "FORBIDDEN DEPENDENCY HIT in {root}: {hits}"
    let mut badModHits : List Name := []
    for d in deps do
      let s := d.toString
      if s.startsWith "ArithS.Diag" || s.startsWith "ArithS.Prep" ||
         s.startsWith "ArithS.Family" || s.startsWith "ArithS.Necessitation" ||
         s.startsWith "ArithS.Loeb.Diag" || s.startsWith "ArithS.Loeb.Prep" ||
         s.startsWith "ArithS.Loeb.Family" || s.startsWith "ArithS.Loeb.Necessitation" ||
         containsSubstr s "lenGödel" || containsSubstr s "tactFixedpoint" ||
         containsSubstr s "TAct_complete_of_readings" || containsSubstr s "boundedInnerNec_sixteen" then
        badModHits := d :: badModHits
    if !badModHits.isEmpty then
      throwError "FORBIDDEN MODULE/SUBSTRING DEPENDENCY HIT in {root}: {badModHits}"
    IO.println s!"DEP_AUDIT PASS (allowOpaque=true): {root} ({deps.size} transitive constants, 0 forbidden)"
  IO.println "M3_2_CHECK PASS: ALL AUDITS SUCCEEDED (allowOpaque=true)"

end DepAudit

end ArithS.M3_2.Check
