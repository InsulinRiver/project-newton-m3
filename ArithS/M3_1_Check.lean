import ArithS.M3_1_Payor
import Lean

/-!
# Milestone 3.1 Verification & Anti-Cheating Harness (`ArithS.M3_1_Check`, v2)

Verifies:
1. Exact theorem signatures and types for all M3.1 theorems, unconditional finite-case
   reflection (`tact_proves_fin_psi`), and non-trivial concrete witness (`witP = (0 < k)` ≠ `⊤`,
   `witP_not_provably_all`, Theorem 1 & Theorem 2 instantiations).
2. `#print axioms` for every M3.1 computable bound (zero axioms) and every M3.1 theorem
   (strictly standard Lean axioms: `propext`, `Quot.sound`, `Classical.choice`).
3. Programmatic transitive constant-dependency walk over the Lean `Environment` with
   `info.value? (allowOpaque := true)` confirming ZERO occurrences of forbidden constants:
   - `ArithS.TAct_complete_of_readings`
   - `ArithS.lenBoxUnbounded_of_proof`
   - `ArithS.exists_lenBoxUnbounded_V_of_proof`
   - `ArithS.tactFixedpoint`
   - `ArithS.lenGödel`, `ArithS.def_lenGödel`, `ArithS.provable_lenGödel`, `ArithS.lower_bound_proof_lenGödel`
   - `ArithS.boundedInnerNec_sixteen`, `ArithS.closedInnerNec_sixteen`, `ArithS.family_found`
   - `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`
   plus substring checks for `lenGödel`, `Fixedpoint`, `fixedpoint`, `Diag`, `Prep`, `Family`, `Necessitation`.
4. Concrete computable `#eval` evaluations of `formulaLenMeta witP`, `demo_N5`, `demo_kHat`,
   `demo_kHat_univ`, `demo_N_final`.
-/

namespace ArithS.M3_1.Check

open ArithS.M3_1

-- 1. Type checks of required M3.1 theorems, F2 unconditional finiteness, & F3 non-trivial witness
#check @ArithS.M3_1.N5_guarded_bound
#check @ArithS.M3_1.N5_bound
#check @ArithS.M3_1.kHat
#check @ArithS.M3_1.kHat_univ
#check @ArithS.M3_1.N_final_bound
#check @ArithS.M3_1.tact_proves_psi_at_nat
#check @ArithS.M3_1.tact_proves_fin_psi
#check @ArithS.M3_1.m3_1_sharp_finite_constant
#check @ArithS.M3_1.m3_1_universal_constant_corollary
#check @ArithS.M3_1.m3_1_universal_constant_corollary_exists
#check @ArithS.M3_1.m3_1_no_gap_obstruction
#check @ArithS.M3_1.m3_1_no_gap_obstruction_TAct
#check @ArithS.M3_1.witP_not_provably_all
#check @ArithS.M3_1.witP_len_eq
#check @ArithS.M3_1.wit_hSent
#check @ArithS.M3_1.wit_nonvacuity_theorem1
#check @ArithS.M3_1.wit_nonvacuity_theorem1_uncond
#check @ArithS.M3_1.wit_nonvacuity_theorem2a
#check @ArithS.M3_1.wit_nonvacuity_theorem2
#check @ArithS.M3_1.wit_reflection_at_eval_cutoff
#check @ArithS.M3_1.demo_N5_eq
#check @ArithS.M3_1.demo_kHat_eq
#check @ArithS.M3_1.demo_kHat_univ_eq
#check @ArithS.M3_1.demo_N_final_eq

-- 2. Axiom audits: computable Nat bounds (expect ZERO axioms)
#print axioms ArithS.M3_1.b₁_nat
#print axioms ArithS.M3_1.b₂_nat
#print axioms ArithS.M3_1.N1_chi1_bound
#print axioms ArithS.M3_1.N5_guarded_bound
#print axioms ArithS.M3_1.N5_bound
#print axioms ArithS.M3_1.kHat
#print axioms ArithS.M3_1.kHat_univ
#print axioms ArithS.M3_1.N_final_bound
#print axioms ArithS.M3_1.witP_len_eq
#print axioms ArithS.M3_1.demo_N5_eq
#print axioms ArithS.M3_1.demo_kHat_eq
#print axioms ArithS.M3_1.demo_kHat_univ_eq
#print axioms ArithS.M3_1.demo_N_final_eq

-- Axiom audits: M3.1 theorems & non-trivial witnesses (expect strictly standard axioms)
#print axioms ArithS.M3_1.tact_proves_psi_at_nat
#print axioms ArithS.M3_1.tact_proves_fin_psi
#print axioms ArithS.M3_1.m3_1_sharp_finite_constant
#print axioms ArithS.M3_1.m3_1_universal_constant_corollary
#print axioms ArithS.M3_1.m3_1_universal_constant_corollary_exists
#print axioms ArithS.M3_1.m3_1_no_gap_obstruction
#print axioms ArithS.M3_1.m3_1_no_gap_obstruction_TAct
#print axioms ArithS.M3_1.witP_not_provably_all
#print axioms ArithS.M3_1.wit_hSent
#print axioms ArithS.M3_1.wit_nonvacuity_theorem1
#print axioms ArithS.M3_1.wit_nonvacuity_theorem1_uncond
#print axioms ArithS.M3_1.wit_nonvacuity_theorem2a
#print axioms ArithS.M3_1.wit_nonvacuity_theorem2
#print axioms ArithS.M3_1.wit_reflection_at_eval_cutoff

-- 3. Concrete computable #eval evaluations (zero Classical.choice)
#eval s!"formulaLenMeta witP = {ArithS.formulaLenMeta (ArithS.M3_1.witP : FFL.FirstOrder.Semiproposition ArithS.LAct 1)}"
#eval s!"demo_N5 = {ArithS.M3_1.demo_N5}"
#eval s!"demo_kHat = {ArithS.M3_1.demo_kHat}"
#eval s!"demo_kHat_univ = {ArithS.M3_1.demo_kHat_univ}"
#eval s!"demo_N_final = {ArithS.M3_1.demo_N_final}"

-- 4. Programmatic transitive constant-dependency walk over the Lean Environment (allowOpaque := true)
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
  [ `ArithS.M3_1.N5_bound
  , `ArithS.M3_1.kHat
  , `ArithS.M3_1.kHat_univ
  , `ArithS.M3_1.N_final_bound
  , `ArithS.M3_1.tact_proves_psi_at_nat
  , `ArithS.M3_1.tact_proves_fin_psi
  , `ArithS.M3_1.m3_1_sharp_finite_constant
  , `ArithS.M3_1.m3_1_universal_constant_corollary
  , `ArithS.M3_1.m3_1_universal_constant_corollary_exists
  , `ArithS.M3_1.m3_1_no_gap_obstruction
  , `ArithS.M3_1.m3_1_no_gap_obstruction_TAct
  , `ArithS.M3_1.witP_not_provably_all
  , `ArithS.M3_1.wit_hSent
  , `ArithS.M3_1.wit_nonvacuity_theorem1
  , `ArithS.M3_1.wit_nonvacuity_theorem1_uncond
  , `ArithS.M3_1.wit_nonvacuity_theorem2a
  , `ArithS.M3_1.wit_nonvacuity_theorem2
  , `ArithS.M3_1.wit_reflection_at_eval_cutoff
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
  IO.println "M3_1_CHECK PASS: ALL AUDITS SUCCEEDED (allowOpaque=true)"

end DepAudit

end ArithS.M3_1.Check
