import ArithS.M3_3_Comparison
import Lean

/-!
# Milestone 3.3 verification harness (`ArithS.M3_3_Check`)

* `#print axioms` on computable bound and comparison functions: expect no axioms.
* `#eval` of the matched illustrative grid. The FairBot constructed threshold itself is
  not evaluated: at degree 51 it is a power of two whose exponent is enormous.
  The exponent is evaluated instead.
* Transitive dependency walk with `allowOpaque := true`.
  PayorBot-side roots must have 0 forbidden diagonalization / inner-necessitation constants.
  FairBot-side roots are audited separately and are allowed to depend on the cited
  `route-b` baseline.
-/

namespace ArithS.M3_3.Check

#check @ArithS.M3_3.payor_N5_bound
#check @ArithS.M3_3.payor_kHatStarP
#check @ArithS.M3_3.payor_kHatStarP_univ
#check @ArithS.M3_3.fairbot_chainCoeff
#check @ArithS.M3_3.kHat_FB
#check @ArithS.M3_3.kHat_FB_sixteen
#check @ArithS.M3_3.m3_3_payor_single_budget_obstruction
#check @ArithS.M3_3.m3_3_fairbot_single_budget_found
#check @ArithS.M3_3.m3_3_payor_gapped_cooperation
#check @ArithS.M3_3.payor_lt_fairbot_of_le_exponent
#check @ArithS.M3_3.fairbot_lt_payor_of_threshold_lt
#check @ArithS.M3_3.eq_cC_length
#check @ArithS.M3_3.payor_kFix_unary
#check @ArithS.M3_3.fairbot_tactFixedpoint_unary

#print axioms ArithS.M3_3.payor_N5_bound
#print axioms ArithS.M3_3.payor_kHatStarP
#print axioms ArithS.M3_3.payor_kHatStarP_univ
#print axioms ArithS.M3_3.payor_kHatStarP_eq
#print axioms ArithS.M3_3.payor_kHatStarP_univ_id
#print axioms ArithS.M3_3.fairbot_innerDegree
#print axioms ArithS.M3_3.fairbot_chainDegree
#print axioms ArithS.M3_3.fairbot_chainCoeff
#print axioms ArithS.M3_3.fairbot_polyExponent
#print axioms ArithS.M3_3.fairbot_polyThreshold
#print axioms ArithS.M3_3.fairbot_K0
#print axioms ArithS.M3_3.fairbot_K1
#print axioms ArithS.M3_3.fairbot_K2
#print axioms ArithS.M3_3.kHat_FB
#print axioms ArithS.M3_3.kHat_FB_sixteen
#print axioms ArithS.M3_3.demo_payor_N5
#print axioms ArithS.M3_3.demo_payor_kHatStarP
#print axioms ArithS.M3_3.demo_payor_kHatStarP_univ
#print axioms ArithS.M3_3.demo_fairbot_C
#print axioms ArithS.M3_3.demo_fairbot_exponent
#print axioms ArithS.M3_3.demo_fairbot_K0
#print axioms ArithS.M3_3.demo_fairbot_K1
#print axioms ArithS.M3_3.demo_fairbot_K2

#print axioms ArithS.M3_3.payor_kFix_unary
#print axioms ArithS.M3_3.fairbot_tactFixedpoint_unary
#print axioms ArithS.M3_3.fairbot_actT_zero_is_cC
#print axioms ArithS.M3_3.fairbot_guardTemplate_uses_cC
#print axioms ArithS.M3_3.fairbot_qDupoc_is_guard_cC
#print axioms ArithS.M3_3.cterm_C_termLen
#print axioms ArithS.M3_3.eq_cC_length
#print axioms ArithS.M3_3.payor_coop_iff_behavior
#print axioms ArithS.M3_3.action_constant_overhead
#print axioms ArithS.M3_3.m3_3_payor_single_budget_obstruction
#print axioms ArithS.M3_3.m3_3_fairbot_single_budget_found
#print axioms ArithS.M3_3.m3_3_payor_gapped_cooperation
#print axioms ArithS.M3_3.payor_lt_fairbot_of_le_exponent
#print axioms ArithS.M3_3.payor_univ_lt_fairbot_of_le_exponent
#print axioms ArithS.M3_3.fairbot_lt_payor_of_threshold_lt
#print axioms ArithS.M3_3.payor_ties_iff
#print axioms ArithS.M3_3.fairbot_chainDegree_sixteen
#print axioms ArithS.M3_3.demo_payor_N5_eq
#print axioms ArithS.M3_3.demo_payor_kHatStarP_eq
#print axioms ArithS.M3_3.demo_payor_kHatStarP_univ_eq
#print axioms ArithS.M3_3.demo_payor_univ_le_exponent
#print axioms ArithS.M3_3.demo_payor_univ_lt_fairbot
#print axioms ArithS.M3_3.exists_payor_modulus_above_fairbot

#eval s!"demo_payor_N5 = {ArithS.M3_3.demo_payor_N5}"
#eval s!"demo_payor_kHatStarP = {ArithS.M3_3.demo_payor_kHatStarP}"
#eval s!"demo_payor_kHatStarP_univ = {ArithS.M3_3.demo_payor_kHatStarP_univ}"
#eval s!"demo_fairbot_C = {ArithS.M3_3.demo_fairbot_C}"
#eval s!"demo_fairbot_exponent = {ArithS.M3_3.demo_fairbot_exponent}"
#eval s!"demo_fairbot_K0 = {ArithS.M3_3.demo_fairbot_K0}"
#eval s!"demo_fairbot_K1 = {ArithS.M3_3.demo_fairbot_K1}"
#eval s!"demo_fairbot_K2 = {ArithS.M3_3.demo_fairbot_K2}"
#eval s!"fairbot_chainDegree_sixteen = {ArithS.M3_3.fairbot_chainDegree ArithS.M3_3.fairbot_innerDegree}"
#eval s!"demo_payor_univ_le_exponent = {decide (ArithS.M3_3.demo_payor_kHatStarP_univ ≤ ArithS.M3_3.demo_fairbot_exponent)}"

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

private def payorRoots : List Name :=
  [ `ArithS.M3_3.payor_N5_bound
  , `ArithS.M3_3.payor_kHatStarP
  , `ArithS.M3_3.payor_kHatStarP_univ
  , `ArithS.M3_3.payor_kHatStarP_eq
  , `ArithS.M3_3.payor_kHatStarP_univ_id
  , `ArithS.M3_3.m3_3_payor_single_budget_obstruction
  , `ArithS.M3_3.m3_3_payor_gapped_cooperation
  , `ArithS.M3_3.payor_coop_iff_behavior
  , `ArithS.M3_3.payor_kFix_unary
  , `ArithS.M3_3.demo_payor_N5
  , `ArithS.M3_3.demo_payor_kHatStarP
  , `ArithS.M3_3.demo_payor_kHatStarP_univ
  ]

private def fairbotRoots : List Name :=
  [ `ArithS.M3_3.kHat_FB
  , `ArithS.M3_3.kHat_FB_sixteen
  , `ArithS.M3_3.fairbot_chainCoeff
  , `ArithS.M3_3.fairbot_polyThreshold
  , `ArithS.M3_3.m3_3_fairbot_single_budget_found
  , `ArithS.M3_3.fairbot_tactFixedpoint_unary
  , `ArithS.M3_3.fairbot_guardTemplate_uses_cC
  , `ArithS.M3_3.fairbot_qDupoc_is_guard_cC
  ]

private def comparisonRoots : List Name :=
  [ `ArithS.M3_3.payor_lt_fairbot_of_le_exponent
  , `ArithS.M3_3.payor_univ_lt_fairbot_of_le_exponent
  , `ArithS.M3_3.fairbot_lt_payor_of_threshold_lt
  , `ArithS.M3_3.payor_ties_iff
  , `ArithS.M3_3.demo_payor_univ_lt_fairbot
  , `ArithS.M3_3.exists_payor_modulus_above_fairbot
  , `ArithS.M3_3.eq_cC_length
  ]

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def forbiddenHits (deps : Std.HashSet Name) : List Name :=
  Id.run do
    let mut hits := forbiddenNames.filter (fun f => deps.contains f)
    for d in deps do
      let s := d.toString
      if s.startsWith "ArithS.Diag" || s.startsWith "ArithS.Prep" ||
         s.startsWith "ArithS.Family" || s.startsWith "ArithS.Necessitation" ||
         s.startsWith "ArithS.Loeb.Diag" || s.startsWith "ArithS.Loeb.Prep" ||
         s.startsWith "ArithS.Loeb.Family" || s.startsWith "ArithS.Loeb.Necessitation" ||
         s.startsWith "ArithS.Assembly.Family" || s.startsWith "ArithS.Assembly.Prep" ||
         containsSubstr s "lenGödel" || containsSubstr s "tactFixedpoint" ||
         containsSubstr s "TAct_complete_of_readings" || containsSubstr s "boundedInnerNec_sixteen" ||
         containsSubstr s "family_found" then
        hits := d :: hits
    return hits

#eval show MetaM Unit from do
  let env ← getEnv
  for root in payorRoots do
    let deps := collectDeps env [root] {}
    let hits := forbiddenHits deps
    if !hits.isEmpty then
      throwError "PAYOR FORBIDDEN DEPENDENCY HIT in {root}: {hits}"
    IO.println s!"PAYOR DEP_AUDIT PASS (allowOpaque=true): {root} ({deps.size} transitive constants, 0 forbidden)"
  for root in fairbotRoots do
    let deps := collectDeps env [root] {}
    let hits := forbiddenHits deps
    IO.println s!"FAIRBOT SIDE (allowOpaque=true, baseline permitted): {root} ({deps.size} transitive constants, baseline hits {hits.length})"
    for h in hits do
      IO.println s!"  FAIRBOT BASELINE DEP: {h}"
  for root in comparisonRoots do
    let deps := collectDeps env [root] {}
    let hits := forbiddenHits deps
    IO.println s!"COMPARISON (allowOpaque=true): {root} ({deps.size} transitive constants, forbidden-or-baseline hits {hits.length})"
  IO.println "M3_3_CHECK PASS: PAYOR SIDE 0 FORBIDDEN; FAIRBOT SIDE SEPARATED"

end DepAudit

end ArithS.M3_3.Check
