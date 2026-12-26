import ArithS.M3_1_Payor

/-!
# ArithS.M3_2_PayorBot — Deliverable M3.2: Gapped PayorBot `PB_{f,g}` Mutual Cooperation

Clean-room formalization on `TAct` / `Foundation` (Track A), importing `ArithS.M3_1_Payor`.

* `pbCoopP fG gG` is the self-play cooperation predicate of the gapped PayorBot: the Kleene
  fixed point `c` of `θ(y, k) = □_{g(k)} ψ_y(k)`, where `ψ_y` is `□_{f(k)} p → p` for the
  formula `p` with code `y`. The fixed point is built clean-room (`kDiag`, `kFix`,
  `kleene_diagonal`) and its fixed-point equation is proved by semantic completeness of
  `TAct` over models (`m32_tact_complete`), not by any imported diagonalization module.
* `pb_behavior`: `TAct ⊢ ∀ k, c(k) ↔ □_{g(k)} (□_{f(k)} c(k) → c(k))`.
* `pb_hSent`: the behavioral rule yields the Payor premise `(H)`.
* Witness budgets: `f(k) = k` (`pbFG`), `g(k) = k · λ(k)` (`pbGG`), a λ-linear gap.
* Theorems M3.2-1, M3.2-2, M3.2-3 and the witness cooperation go through M3.1's Payor theorems.
-/


namespace ArithS
namespace M3_2

open FFL
open FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus
open ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Numeral substitution on codes of `LAct` formulas

`substNumA φ x` substitutes the numeral of `x` for the first free variable of the formula
coded by `φ`, and leaves the next variable in place as the surviving parameter.
The graph `ssnumA` describes this operation by the length and the two entries of the
substitution vector, rather than by a chain of adjunction witnesses. -/

noncomputable def substNumA (φ x : V) : V := subst LAct (numeral x ∷ ^#0 ∷ 0) φ

noncomputable def ssnumA : 𝚺₁.Semisentence 3 := .mkSigma
  “out code arg. ∃ vec, !lenDef 2 vec ∧
    (∃ num, !numeralGraph num arg ∧ !nthDef num vec 0) ∧
    (∃ bv, !qqBvarDef bv 0 ∧ !nthDef bv vec 1) ∧
    !(substsGraph LAct) out vec code”

lemma op_numeral_val (e : Fin 0 → V) (z : ℕ) :
    (Semiterm.Operator.val (s := standardModel V) e (Semiterm.Operator.numeral ℒₒᵣ z) : V) = (z : V) := by
  have : e = ![] := Subsingleton.elim _ _
  rw [this]
  simp [Structure.numeral_eq_numeral, numeral_eq_natCast]

lemma len_pair_vec (a b : V) : len (a ∷ b ∷ (0 : V)) = 2 := by simp [one_add_one_eq_two]

instance substNumA.defined : 𝚺₁-Function₂ (substNumA : V → V → V) via ssnumA := .mk fun v ↦ by
  simp only [ssnumA, substNumA]
  simp [Semiformula.eval_ex, Semiformula.eval_substs, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton, Function.comp_def]
  simp only [op_numeral_val]
  constructor
  · rintro ⟨vec, hlen, hnth0, hnth1, hsub⟩
    obtain ⟨x, hx1, hx2⟩ := hnth1
    have hvec : vec = numeral (v 2) ∷ ^#0 ∷ (0 : V) := by
      apply nth_ext' 2 hlen.symm (len_pair_vec _ _)
      intro i hi
      rcases eq_fin_of_lt_nat hi with ⟨j, rfl⟩
      fin_cases j
      · simpa using hnth0.symm
      · simp only [Nat.cast_one] at hx1 hx2 ⊢
        rw [← hx2, hx1]
        simp
    rw [hsub, hvec]
  · intro h
    refine ⟨numeral (v 2) ∷ ^#0 ∷ (0 : V), ?_, ?_, ?_, h⟩
    · rw [len_pair_vec]; norm_num
    · simp
    · simp

lemma lMap_emb_rew_emb {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) :
    (Rew.emb (Semiterm.lMap emb t) : SyntacticSemiterm LAct n) =
      Semiterm.lMap emb (Rew.emb t) := by
  induction t with
  | bvar _ => rfl
  | fvar x => exact x.elim
  | func f v ih => simp [Semiterm.lMap_func, Function.comp_def, ih]

/-- The code of the embedded Gödel numeral of `τ` is the numeral of the code of `τ`. -/
lemma code_of_quote_term {n m : ℕ} (τ : Semisentence LAct m) :
    (⌜(Semiterm.lMap emb (⌜τ⌝ : ArithmeticSemiterm Empty n) : ClosedSemiterm LAct n)⌝ : V) =
      numeral (⌜τ⌝ : V) := by
  have h1 : (⌜(Semiterm.lMap emb (⌜τ⌝ : ArithmeticSemiterm Empty n) : ClosedSemiterm LAct n)⌝ : V) =
      (⌜(Rew.emb (Semiterm.lMap emb (⌜τ⌝ : ArithmeticSemiterm Empty n)) : SyntacticSemiterm LAct n)⌝ : V) :=
    Semiterm.empty_quote_def _
  rw [h1, lMap_emb_rew_emb, quote_term_lMap_emb, rew_gödelNumber']
  exact congrArg Bootstrapping.Semiterm.val
    (Sentence.quote_quote_eq_numeral (V := V) (m := n) τ)

theorem substNumA_app_quote {m : ℕ} (σ : Semisentence LAct 2) (τ : Semisentence LAct m) :
    substNumA (⌜σ⌝ : V) ⌜τ⌝ =
      ⌜(σ ⇜ ![Semiterm.lMap emb (⌜τ⌝ : ArithmeticSemiterm Empty 1), #0] : Semisentence LAct 1)⌝ := by
  simp only [substNumA]
  have hq :
      (⌜(σ ⇜ ![Semiterm.lMap emb (⌜τ⌝ : ArithmeticSemiterm Empty 1), #0] : Semisentence LAct 1)⌝ : V) =
        subst LAct
          (⌜(Rew.emb (Semiterm.lMap emb (⌜τ⌝ : ArithmeticSemiterm Empty 1)) : SyntacticSemiterm LAct 1)⌝ ∷
            ⌜(Rew.emb (#0 : Semiterm LAct Empty 1) : SyntacticSemiterm LAct 1)⌝ ∷ 0)
          ⌜σ⌝ := by
    rw [Sentence.quote_def, Semiformula.coe_subst_eq_subst_coe, Semiformula.quote_def,
      Semiformula.typed_quote_substs, Bootstrapping.Semiformula.val_substs,
      ← Semiformula.quote_def, ← Sentence.quote_def]
    congr 1
  rw [hq]
  show subst LAct (numeral (⌜τ⌝ : V) ∷ ^#0 ∷ 0) ⌜σ⌝ =
    subst LAct ((⌜(Semiterm.lMap emb (⌜τ⌝ : ArithmeticSemiterm Empty 1) : ClosedSemiterm LAct 1)⌝ : V) ∷ ^#0 ∷ 0) ⌜σ⌝
  rw [code_of_quote_term (n := 1) τ]

/-! ### Equality axioms of `LAct` hold in every model of `TAct`

The argument is semantic and uniform: a model of `TAct` satisfies the translations of the
equality laws of `PA`, and each equality law of `LAct` is either such a translation or,
for the two action constants, an instance of reflexivity. Completeness then turns this into
provability, which supplies `𝗘𝗤 LAct ⪯ TAct` for completeness on equality models. -/

lemma pa_eq_axiom_in_TAct {τ : Sentence ℒₒᵣ} (hτ : τ ∈ 𝗘𝗤 ℒₒᵣ) :
    TAct ⊢ Semiformula.lMap emb τ :=
  tact_proves_lMap_emb (Arithmetic.complete 𝗣𝗔 _ fun (M : Type) _ _ ↦
    Semantics.modelsSet_iff.mp (show M↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ from inferInstance) hτ)

lemma lMap_emb_eq_formula {n : ℕ} (t₁ t₂ : Semiterm ℒₒᵣ Empty n) :
    Semiformula.lMap emb (“!!t₁ = !!t₂” : Semiformula ℒₒᵣ Empty n) =
      (“!!(Semiterm.lMap emb t₁) = !!(Semiterm.lMap emb t₂)” : Semiformula LAct Empty n) := by
  rw [Semiformula.Operator.operator, Semiformula.Operator.operator, Semiformula.lMap_subst]
  simp [Semiformula.Operator.Eq.sentence_eq, Semiformula.lMap_rel, emb]
  funext i
  simp [Function.comp_def]

lemma models_eqAxiom_of_models_TAct (M : Type) [Nonempty M] [Structure LAct M]
    [M↓[LAct] ⊧* TAct] {σ : Sentence LAct} (hσ : σ ∈ 𝗘𝗤 LAct) : M↓[LAct] ⊧ σ := by
  have transfer : ∀ {τ : Sentence ℒₒᵣ}, τ ∈ 𝗘𝗤 ℒₒᵣ →
      M↓[LAct] ⊧ Semiformula.lMap emb τ := fun hτ ↦
    Semantics.consequence_iff.mp (Theory.Proof.sound (pa_eq_axiom_in_TAct hτ)) inferInstance
  have hrefl : ∀ x : M, Semiformula.Operator.val (s := (inferInstance : Structure LAct M)) ![x, x] (op(=)) := by
    have H := transfer Theory.eqAxiom.refl
    simp [models_iff, Theory.Eq.refl] at H
    intro x
    have hx := H x
    simpa [Semiformula.eval_lMap, lMap_emb_eq_formula] using hx
  cases hσ with
  | refl =>
    simpa [models_iff, Theory.Eq.refl] using hrefl
  | symm =>
    have H := transfer Theory.eqAxiom.symm
    simp [models_iff, Theory.Eq.symm] at H ⊢
    intro x y hxy
    have := H x y
    simp [lMap_emb_eq_formula] at this
    exact this hxy
  | trans =>
    have H := transfer Theory.eqAxiom.trans
    simp [models_iff, Theory.Eq.trans] at H ⊢
    intro x y z hxy hyz
    have := H x y z
    simp [lMap_emb_eq_formula] at this
    exact this hxy hyz
  | funcExt f =>
    cases f with
    | inl f =>
      have H := transfer (Theory.eqAxiom.funcExt f)
      have key : Semiformula.lMap emb (Theory.Eq.funcExt f) = Theory.Eq.funcExt (Sum.inl f : LAct.Func _) := by
        simp [Theory.Eq.funcExt, Semiterm.lMap_func, lMap_emb_eq_formula, emb, Function.comp_def]
        exact ⟨rfl, rfl⟩
      rw [key] at H
      exact H
    | inr f =>
      cases f with
      | const a =>
        simp only [models_iff, Theory.Eq.funcExt, Matrix.conj]
        simp
        convert hrefl _ using 2; simp [Matrix.empty_eq]
  | relExt r =>
    cases r with
    | inl r =>
      have H := transfer (Theory.eqAxiom.relExt r)
      have key : Semiformula.lMap emb (Theory.Eq.relExt r) = Theory.Eq.relExt (Sum.inl r : LAct.Rel _) := by
        simp [Theory.Eq.relExt, lMap_emb_eq_formula, emb, Function.comp_def]
        exact ⟨rfl, rfl⟩
      rw [key] at H
      exact H
    | inr e => exact PEmpty.elim e

set_option linter.style.haveILetI false in
lemma m32_tact_proves_eqAxiom : ∀ {σ}, σ ∈ 𝗘𝗤 LAct → TAct ⊢ σ := fun hσ ↦
  by
  refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
  letI : s.Dom↓[LAct] ⊧* TAct := hs
  exact models_eqAxiom_of_models_TAct s.Dom hσ

noncomputable instance m32_tact_eq_weaker : 𝗘𝗤 LAct ⪯ TAct :=
  Entailment.WeakerThan.ofAxm! fun hφ ↦ m32_tact_proves_eqAxiom hφ

/-! ### Completeness of `TAct` via the arithmetic reduct -/

section reduct

variable {M : Type*} [Structure LAct M] [Structure.Eq LAct M]

/-- Arithmetic operations read off an `LAct`-structure through the inclusion of `ℒₒᵣ`. -/
@[instance_reducible] def arithReduct : ORingStructure M where
  zero := Structure.func (L := LAct) (Language.Zero.zero : LAct.Func 0) ![]
  one := Structure.func (L := LAct) (Language.One.one : LAct.Func 0) ![]
  add a b := Structure.func (L := LAct) (Language.Add.add : LAct.Func 2) ![a, b]
  mul a b := Structure.func (L := LAct) (Language.Mul.mul : LAct.Func 2) ![a, b]
  lt a b := Structure.rel (L := LAct) (Language.LT.lt : LAct.Rel 2) ![a, b]

set_option linter.style.haveILetI false in
lemma reduct_is_standard :
    letI := arithReduct (M := M)
    Structure.lMap emb (inferInstance : Structure LAct M) = standardModel M := by
  letI := arithReduct (M := M)
  letI : Structure ℒₒᵣ M := Structure.lMap emb (inferInstance : Structure LAct M)
  apply standardModel_unique' M (s := Structure.lMap emb (inferInstance : Structure LAct M))
  · refine ⟨?_⟩
    simp [Semiterm.Operator.val, Semiterm.Operator.Zero.zero, Matrix.empty_eq]
    rfl
  · refine ⟨?_⟩
    simp [Semiterm.Operator.val, Semiterm.Operator.One.one, Matrix.empty_eq]
    rfl
  · exact ⟨fun _ _ ↦ rfl⟩
  · exact ⟨fun _ _ ↦ rfl⟩
  · exact ⟨fun a b ↦ (Structure.Eq.eq (L := LAct) (M := M) a b)⟩
  · exact ⟨fun _ _ ↦ Iff.rfl⟩

end reduct

set_option linter.style.haveILetI false in
theorem m32_tact_complete (σ : Sentence LAct)
    (H : ∀ (M : Type) [ORingStructure M] (S : Structure LAct M),
      Structure.lMap emb S = standardModel M →
      [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] → (M↓[LAct] ⊧* TAct) →
        Semiformula.Eval (s := S) ![] Empty.elim σ) :
    TAct ⊢ σ :=
  Theory.Proof.complete_on_eq_models σ fun M _ S _ hT ↦ by
  letI : ORingStructure M := arithReduct (M := M)
  have hstd : Structure.lMap emb S = standardModel M := reduct_is_standard (M := M)
  have hPA : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
    constructor
    intro τ hτ
    have hmem : Semiformula.lMap emb τ ∈ TAct := lMap_emb_mem_TAct hτ
    have hm : M↓[LAct] ⊧ Semiformula.lMap emb τ := hT.models_set hmem
    have := (Semiformula.models_lMap (s₂ := S) (Φ := emb) (σ := τ)).mp hm
    rwa [hstd] at this
  letI : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA
  exact H M S hstd hT

/-! ### Parametric diagonalization, existential form

`kDiag θ` says that some `y` is the result of substituting the code of `kDiag θ` into itself
and that `θ` holds of that `y`. Since the substitution graph is functional, this is equivalent
to `θ` holding of the substituted code. `kFix θ` then plugs the Gödel numeral of `kDiag θ`
into the code slot. -/

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def kDiag (θ : Semisentence LAct 2) : Semisentence LAct 2 :=
  ∃¹ ((Semiformula.lMap emb (ssnumA.val : Semisentence ℒₒᵣ 3)) ⇜ ![#0, #1, #1] ⋏ θ ⇜ ![#0, #2])

/-- Kleene fixed-point formula: `kDiag θ` with its own Gödel numeral in the code slot. -/
noncomputable def kFix (θ : Semisentence LAct 2) : Semisentence LAct 1 :=
  (kDiag θ) ⇜ ![Semiterm.lMap emb (⌜kDiag θ⌝ : ArithmeticSemiterm Empty 1), #0]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma eval_ssnumA (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    (v : Fin 3 → M) :
    Semiformula.Eval (s := S) v Empty.elim (Semiformula.lMap emb (ssnumA.val : Semisentence ℒₒᵣ 3)) ↔
      v 0 = substNumA (v 1) (v 2) := by
  rw [Semiformula.eval_lMap, hS]
  exact (substNumA.defined (V := M)).iff

lemma val_lMap_godel (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    {n m : ℕ} (σ : Semisentence LAct m) (b : Fin n → M) :
    Semiterm.val (s := S) b Empty.elim
      (Semiterm.lMap emb (⌜σ⌝ : ArithmeticSemiterm Empty n)) = (⌜σ⌝ : M) := by
  rw [Semiterm.val_lMap]
  rw [hS]
  simp only [Sentence.val_quote]

lemma val_vec_godel (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    {m : ℕ} (σ : Semisentence LAct m) (p : M) :
    (Semiterm.val (s := S) (p :> ![]) Empty.elim ∘
      ![Semiterm.lMap emb (⌜σ⌝ : ArithmeticSemiterm Empty 1), #0]) = ![(⌜σ⌝ : M), p] := by
  apply funext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · exact val_lMap_godel S hS σ _
  · rfl

lemma eval_kDiag (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    (θ : Semisentence LAct 2) (x p : M) :
    Semiformula.Eval (s := S) ![x, p] Empty.elim (kDiag θ) ↔
      Semiformula.Eval (s := S) ![substNumA x x, p] Empty.elim θ := by
  unfold kDiag
  simp only [Semiformula.eval_ex, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiformula.eval_substs, eval_ssnumA S hS]
  constructor
  · rintro ⟨y, hy, hθ⟩
    simp at hy hθ ⊢
    rw [← hy]
    exact hθ
  · intro hθ
    refine ⟨substNumA x x, ?_, ?_⟩
    · simp
    · simpa using hθ

/-- **Kleene diagonal lemma over `TAct`**:
`TAct ⊢ ∀ k, kFix θ (k) ↔ θ(⌜kFix θ⌝, k)`. -/
theorem kleene_diagonal (θ : Semisentence LAct 2) :
    TAct ⊢ ∀¹ (kFix θ 🡘 θ ⇜ ![Semiterm.lMap emb (⌜kFix θ⌝ : ArithmeticSemiterm Empty 1), #0]) := by
  refine m32_tact_complete _ fun M _ S hS _ hT ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have ht : substNumA (⌜kDiag θ⌝ : M) ⌜kDiag θ⌝ = ⌜kFix θ⌝ :=
    substNumA_app_quote (V := M) (kDiag θ) (kDiag θ)
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq]
  intro p
  have hL : Semiformula.Eval (s := S) (p :> ![]) Empty.elim (kFix θ) ↔
      Semiformula.Eval (s := S) ![(⌜kDiag θ⌝ : M), p] Empty.elim (kDiag θ) := by
    unfold kFix
    rw [Semiformula.eval_substs, val_vec_godel S hS (kDiag θ) p]
  rw [hL, Semiformula.eval_substs, val_vec_godel S hS (kFix θ) p, eval_kDiag S hS, ht]

/-! ### The PayorBot Kleene sentence -/

/-- Code of `ψ_p = □_{f} p → p` as a function of the code `y` of `p` (and of `fG`). -/
noncomputable def psiCode (fG : 𝚺₁.Semisentence 2) (y : V) : V :=
  Bootstrapping.imp LAct (substNumA (⌜(M3_1.boxCoreAtA fG)⌝ : V) y) y

/-- Graph of `psiCode fG` (`s y`). -/
noncomputable def psiCodeGraph (fG : 𝚺₁.Semisentence 2) : 𝚺₁.Semisentence 2 := .mkSigma
  “s y. ∃ b, !ssnumA b ⌜(M3_1.boxCoreAtA fG)⌝ y ∧ !(impGraph LAct) s b y”

lemma eval_psiCodeGraph (fG : 𝚺₁.Semisentence 2) (s y : V) :
    (psiCodeGraph fG).val.Evalb (M := V) ![s, y] ↔ s = psiCode fG y := by
  simp [psiCodeGraph, psiCode, Semiformula.eval_substs]



lemma quote_imp_semisentence (φ ψ : Semisentence LAct 1) :
    (⌜(φ 🡒 ψ : Semisentence LAct 1)⌝ : V) = Bootstrapping.imp LAct (⌜φ⌝ : V) (⌜ψ⌝ : V) := by
  rw [Sentence.quote_def, Sentence.quote_def, Sentence.quote_def,
    Semiformula.quote_def, Semiformula.quote_def, Semiformula.quote_def]
  simp

lemma psiCode_quote (fG : 𝚺₁.Semisentence 2) (p : Semisentence LAct 1) :
    psiCode (V := V) fG (⌜p⌝ : V) = (⌜(M3_1.psiM p fG)⌝ : V) := by
  unfold psiCode
  rw [substNumA_app_quote (m := 1) (M3_1.boxCoreAtA fG) p]
  unfold M3_1.psiM M3_1.BoxAt
  rw [quote_imp_semisentence]


/-- `θ(y, k) := □_{g(k)} ψ_y(k)`, i.e. the outer bounded-provability search of the gapped
PayorBot applied to the sentence `□_{f(k)} p(k) → p(k)` for the formula `p` with code `y`. -/
noncomputable def pbTheta (fG gG : 𝚺₁.Semisentence 2) : Semisentence LAct 2 :=
  Semiformula.lMap emb ((.mkSigma
    “y k. ∃ s, !(psiCodeGraph fG) s y ∧ ∃ a, !gG a k ∧ !bewBDef a s k” : 𝚺₁.Semisentence 2).val)

/-- The cooperation predicate of the gapped PayorBot `PB_{f,g}` in self-play: the Kleene
fixed-point sentence `c` of `θ`, so that `c(k) ↔ □_{g(k)} (□_{f(k)} c(k) → c(k))`. -/
noncomputable def pbCoopP (fG gG : 𝚺₁.Semisentence 2) : Semisentence LAct 1 :=
  kFix (pbTheta fG gG)

lemma eval_pbTheta (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    (fG gG : 𝚺₁.Semisentence 2) (y k : M) :
    Semiformula.Eval (s := S) ![y, k] Empty.elim (pbTheta fG gG) ↔
      ∃ a : M, gG.val.Evalb (M := M) ![a, k] ∧
        LenBoxUnbounded TAct a (instB (psiCode fG y) k) := by
  unfold pbTheta
  rw [Semiformula.eval_lMap, hS]
  simp [eval_psiCodeGraph, bewB]


lemma eval_BoxAt_model (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    (F : 𝚺₁.Semisentence 2) (χ : Semisentence LAct 1) (k : M) :
    Semiformula.Eval (s := S) ![k] Empty.elim (M3_1.BoxAt F χ) ↔
      ∃ a : M, F.val.Evalb (M := M) ![a, k] ∧ LenBoxUnbounded TAct a (instB (⌜χ⌝ : M) k) := by
  rw [← M3_1.lMap_emb_boxAtArith, Semiformula.eval_lMap, hS]
  exact M3_1.eval_boxAtArith_iff F χ k

lemma eval_theta_quote (S : Structure LAct M) (hS : Structure.lMap emb S = standardModel M)
    (fG gG : 𝚺₁.Semisentence 2) (p : Semisentence LAct 1) (k : M) :
    Semiformula.Eval (s := S) ![(⌜p⌝ : M), k] Empty.elim (pbTheta fG gG) ↔
      Semiformula.Eval (s := S) ![k] Empty.elim (M3_1.BoxAt gG (M3_1.psiM p fG)) := by
  rw [eval_pbTheta S hS, eval_BoxAt_model S hS, psiCode_quote]

/-- **Behavioral rule of the gapped PayorBot (Kleene recursion equation):**
`TAct ⊢ ∀ k, pbCoopP(k) ↔ □_{g(k)} (□_{f(k)} pbCoopP(k) → pbCoopP(k))`. -/
theorem pb_behavior (fG gG : 𝚺₁.Semisentence 2) :
    TAct ⊢ ∀¹ (pbCoopP fG gG 🡘 M3_1.BoxAt gG (M3_1.psiM (pbCoopP fG gG) fG)) := by
  refine m32_tact_complete _ fun M _ S hS _ hT ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have hk := kleene_diagonal (pbTheta fG gG)
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq]
  intro p
  have hs := Semantics.consequence_iff.mp (Theory.Proof.sound hk) hT
  simp only [models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq, Semiformula.eval_substs] at hs
  have h1 := hs p
  have hv : (Semiterm.val (s := S) ![p] Empty.elim ∘
      ![Semiterm.lMap emb (⌜kFix (pbTheta fG gG)⌝ : ArithmeticSemiterm Empty 1), #0]) =
      ![(⌜kFix (pbTheta fG gG)⌝ : M), p] := val_vec_godel S hS _ p
  rw [hv] at h1
  rw [pbCoopP]
  exact h1.trans (eval_theta_quote S hS fG gG (kFix (pbTheta fG gG)) p)


/-- The behavioral rule yields the Payor premise `(H)` for `p := pbCoopP fG gG`. -/
theorem pb_hSent (fG gG : 𝚺₁.Semisentence 2) :
    TAct ⊢ M3_1.hSent (pbCoopP fG gG) fG gG := by
  have h := pb_behavior fG gG
  unfold M3_1.hSent
  refine Theory.Proof.complete_on_eq_models _ fun (M : Type) _ _ _ hM ↦ ?_
  have hs := Semantics.consequence_iff.mp (Theory.Proof.sound h) hM
  simp only [models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq, LogicalConnective.HomClass.map_imply,
    LogicalConnective.Prop.arrow_eq] at hs ⊢
  intro k hb
  exact (hs k).mpr hb


/-! ### Concrete budgets `f(k) = k`, `g(k) = k · λ(k)` -/

/-- Inner budget graph `f(k) = k`. -/
noncomputable def pbFG : 𝚺₁.Semisentence 2 := .mkSigma “y k. y = k”

/-- Outer budget graph `g(k) = k · λ(k) = k · (|binNumeral k| + 1)`. -/
noncomputable def pbGG : 𝚺₁.Semisentence 2 := M3_1.witGG

lemma eval_pbFG_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y k : V) :
    pbFG.val.Evalb (M := V) ![y, k] ↔ y = k := by
  simp [pbFG]

theorem pbFG_rep : M3_1.Rep pbFG := by
  constructor
  · apply tact_proves_lMap_emb
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    simp [M3_1.totalSent, pbFG, models_iff]
  · apply tact_proves_lMap_emb
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    simp [M3_1.funcSent, pbFG, models_iff]

theorem pbGG_rep : M3_1.Rep pbGG := M3_1.witGG_rep

/-- `b · λ ≤_S* g` for every `b`, with modulus `K = b`. -/
theorem pbGG_certUnivLambda (b : ℕ) :
    TAct ⊢ Semiformula.lMap emb (M3_1.certUnivLambda pbGG b b) := M3_1.witGG_certUnivLambda b

/-- `f + b · λ ≤_S* g` for every `b`, with modulus `K = 2b + 2`:
for `k > 2b + 2`, `λ(k) ≥ 2`, so `k + b·λ(k) ≤ λ(k) + b·λ(k) ≤ k·λ(k)`. -/
theorem pb_certC1 (b : ℕ) :
    TAct ⊢ Semiformula.lMap emb (M3_1.certC1 pbFG pbGG b (2 * b + 2)) := by
  apply tact_proves_lMap_emb
  refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  simp [M3_1.certC1, models_iff, numeral_eq_natCast, eval_pbFG_iff, pbGG, M3_1.eval_witGG_iff]
  intro k hk
  have hk2 : (2 : V) ≤ k := by
    have h2 : ((2 : ℕ) : V) ≤ ((2 * b + 2 : ℕ) : V) := by exact_mod_cast (by omega : 2 ≤ 2 * b + 2)
    have hk' : ((2 * b + 2 : ℕ) : V) < k := by exact_mod_cast hk
    exact_mod_cast le_trans h2 (le_of_lt hk')
  set L := termLen LAct (binNumeral k) + 1 with hL
  have hL2 : (2 : V) ≤ L := by
    have h1 := one_le_termLen (binNumeral_term_LAct k)
    calc (2 : V) = 1 + 1 := by norm_num
      _ ≤ termLen LAct (binNumeral k) + 1 := by gcongr
  have hbk : 2 * (b : V) ≤ k := by
    have h1 : 2 * (b : V) ≤ ((2 * b + 2 : ℕ) : V) := by exact_mod_cast (by omega : 2 * b ≤ 2 * b + 2)
    have hk' : ((2 * b + 2 : ℕ) : V) < k := by exact_mod_cast hk
    exact le_trans h1 (le_of_lt hk')
  -- 2·(b·L) ≤ k·L ≤ 2·(k·L − k), hence b·L ≤ k·L − k.
  have hA : 2 * ((b : V) * L) ≤ k * L := by
    rw [← mul_assoc]; gcongr
  have hB : k * L ≤ 2 * (k * L - k) := by
    have hsub : k * L - k = k * (L - 1) := by
      rw [mul_tsub, mul_one]
    rw [hsub]
    have : L ≤ 2 * (L - 1) := by
      have h1 : L - 1 + 1 = L := tsub_add_cancel_of_le (le_trans one_le_two hL2)
      have h2 : (1 : V) ≤ L - 1 := by
        have : (1 : V) + 1 ≤ (L - 1) + 1 := by rw [h1, show (1:V) + 1 = 2 by norm_num]; exact hL2
        exact le_of_add_le_add_right this
      calc L = (L - 1) + 1 := h1.symm
        _ ≤ (L - 1) + (L - 1) := by gcongr
        _ = 2 * (L - 1) := by ring
    calc k * L ≤ k * (2 * (L - 1)) := by gcongr
      _ = 2 * (k * (L - 1)) := by ring
  have hC : (b : V) * L ≤ k * L - k :=
    le_of_mul_le_mul_left (le_trans hA hB) (by simp)
  have hkle : k ≤ k * L := by
    calc k = k * 1 := by simp
      _ ≤ k * L := by gcongr; exact le_trans one_le_two hL2
  calc k + (b : V) * L ≤ k + (k * L - k) := by gcongr
    _ = k * L := add_tsub_cancel_of_le hkle


/-! ### Computable cutoffs (zero axioms, zero `Classical.choice`) -/

/-- Parametric cooperation cutoff `kHatStarP := kHat K₂ = K₂`. -/
def kHatStarP (K₂ : ℕ) : ℕ := M3_1.kHat K₂

/-- Universal-constant cooperation cutoff. -/
def kHatStarP_univ (K_univ : ℕ → ℕ) (N₅ b₂_val : ℕ) : ℕ := M3_1.kHat_univ K_univ N₅ b₂_val

/-- Intermediate bound reused from M3.1. -/
def N5_PB_bound := M3_1.N5_bound

/-! ### Soundness transfer: object-level cooperation implies standard-model cooperation -/

lemma val_numeral_stdReadingNat (K : ℕ) :
    (Semiterm.val (s := stdReadingNat) ![] Empty.elim (↑K : Semiterm LAct Empty 0) : ℕ) = K := by
  rw [← lMap_emb_numeral, Semiterm.val_lMap, stdReadingNat_lMap_emb]
  rw [show ((↑K : Semiterm ℒₒᵣ Empty 0)) = Semiterm.Operator.numeral ℒₒᵣ K from rfl]
  simp only [Semiterm.Operator.const, Semiterm.val_operator]
  have e0 : (FirstOrder.Semiterm.val (s := standardModel ℕ) ![] Empty.elim ∘ ![] : Fin 0 → ℕ) = ![] := Subsingleton.elim _ _
  rw [e0]
  rw [Structure.numeral_eq_numeral (L := ℒₒᵣ) (M := ℕ) K, numeral_eq_natCast]
  simp

/-- If `TAct ⊢ ∀ k > K, p(k)`, then for every standard `k > K` the instance `p(k)` holds in `ℕ`. -/
theorem nat_models_of_tact_above (p : Semisentence LAct 1) (K : ℕ)
    (h : TAct ⊢ ∀¹ (ltF (↑K) #0 🡒 p)) :
    ∀ k : ℕ, K < k → Semiformula.Eval (s := stdReadingNat) ![k] Empty.elim p := by
  have hall : ℕ↓[LAct] ⊧ (∀¹ (ltF (↑K) #0 🡒 p) : Sentence LAct) :=
    Semantics.consequence_iff.mp (Theory.Proof.sound h) models_TAct
  simp [models_iff, ltF] at hall
  intro k hk
  apply hall k
  show (stdReadingNat.rel (Sum.inl Language.LT.lt) ![Semiterm.Operator.val ![] (Semiterm.Operator.numeral LAct K), k])
  show ((standardModel ℕ).rel Language.LT.lt ![Semiterm.Operator.val ![] (Semiterm.Operator.numeral LAct K), k])
  rw [Structure.lt_lang]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hn : (Semiterm.Operator.val (s := stdReadingNat) ![] (Semiterm.Operator.numeral LAct K) : ℕ) =
      Semiterm.val (s := stdReadingNat) ![] Empty.elim (↑K : Semiterm LAct Empty 0) := by
    simp [Semiterm.numeral, Semiterm.Operator.const, Semiterm.val_operator]
  rw [hn]
  rw [val_numeral_stdReadingNat]
  exact hk

/-! ### Theorem M3.2-1: parametric sharp cooperation of `PB_{f,g}` vs `PB_{f,g}` -/

/-- **THEOREM M3.2-1 (Parametric Sharp Cooperation).**
For ANY gapped budgets `fG, gG`, the self-play cooperation predicate `pbCoopP fG gG`
(the clean-room Kleene fixed point) satisfies the Payor premise `(H)` by `pb_hSent`.
Given the internal `TAct`-provable comparison certificates of M3.1 Theorem 1, M3.1's
`m3_1_sharp_finite_constant` yields BOTH
  * object level: `TAct ⊢ ∀ k > kHatStarP K₂, pbCoopP fG gG (k)`, and
  * standard model: for every `k > kHatStarP K₂`, `pbCoopP fG gG (k)` holds in `ℕ`
    (i.e. `PB_{f,g}(PB_{f,g}, k) = C`). -/
theorem m3_2_1_parametric_sharp_cooperation
    (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ)
    (L_step1 : ℕ) (hStep1 : M3_1.TActLen L_step1 (M3_1.payorStep1Sent (pbCoopP fG gG) fG gG N₁ K₁))
    (N_totG : ℕ) (hTotG : M3_1.TActLen N_totG (Semiformula.lMap emb (M3_1.totalSent gG)))
    (L₁ : ℕ) (hC1 : M3_1.TActLen L₁ (Semiformula.lMap emb
      (M3_1.certC1 fG gG (M3_1.b₁ N₁ (pbCoopP fG gG) (M3_1.psiM (pbCoopP fG gG) fG)) K₁)))
    (N_H : ℕ) (hH : M3_1.TActLen N_H (M3_1.hSent (pbCoopP fG gG) fG gG))
    (L_dichot : ℕ) (hDichot : M3_1.TActLen L_dichot (M3_1.dichotSent K₁))
    (M_fin : ℕ) (hFin : M3_1.TActLen M_fin (∀¹ (leF #0 (↑K₁) 🡒 M3_1.psiM (pbCoopP fG gG) fG)))
    (K₂ : ℕ)
    (hC2 : TAct ⊢ Semiformula.lMap emb (M3_1.certC2 gG
      (M3_1.N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
        (formulaLenMeta ((Semiformula.lMap emb (M3_1.totalSent gG) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((Semiformula.lMap emb (M3_1.certC1 fG gG
          (M3_1.b₁ N₁ (pbCoopP fG gG) (M3_1.psiM (pbCoopP fG gG) fG)) K₁) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta (M3_1.BoxAt fG (pbCoopP fG gG) : Semiproposition LAct 1))
        (formulaLenMeta (M3_1.BoxAt gG (M3_1.psiM (pbCoopP fG gG) fG) : Semiproposition LAct 1))
        (formulaLenMeta (pbCoopP fG gG : Semiproposition LAct 1)))
      (M3_1.b₂ (M3_1.psiM (pbCoopP fG gG) fG)) K₂)) :
    (TAct ⊢ ∀¹ (ltF (↑(kHatStarP K₂)) #0 🡒 pbCoopP fG gG)) ∧
    (∀ k : ℕ, kHatStarP K₂ < k →
      Semiformula.Eval (s := stdReadingNat) ![k] Empty.elim (pbCoopP fG gG)) := by
  have h := (M3_1.m3_1_sharp_finite_constant (pbCoopP fG gG) fG gG N₁ K₁ L_step1 hStep1
    N_totG hTotG L₁ hC1 N_H hH L_dichot hDichot M_fin hFin K₂ hC2).2
  exact ⟨h, nat_models_of_tact_above _ _ h⟩

/-! ### Theorem M3.2-2: universal-constant linear-gap corollary -/

/-- **THEOREM M3.2-2 (Universal-Constant Linear-Gap Cooperation).**
If `fG` is represented, `gG` is total, and `∀ b, b·λ ≤_S* g ∧ f + b·λ ≤_S* g`, then
`PB_{f,g}` cooperates with itself above some cutoff, both in `TAct` and in `ℕ`.
Proved through `M3_1.m3_1_universal_constant_corollary_exists` (no `hFin`). -/
theorem m3_2_2_universal_constant_cooperation
    (fG gG : 𝚺₁.Semisentence 2)
    (hf : M3_1.Rep fG)
    (hTotG : TAct ⊢ Semiformula.lMap emb (M3_1.totalSent gG))
    (hUniv : ∀ b : ℕ, M3_1.MulLambdaLeStar gG b ∧ M3_1.AddLambdaLeStar fG gG b) :
    ∃ kHatP : ℕ,
      (TAct ⊢ ∀¹ (ltF (↑kHatP) #0 🡒 pbCoopP fG gG)) ∧
      (∀ k : ℕ, kHatP < k →
        Semiformula.Eval (s := stdReadingNat) ![k] Empty.elim (pbCoopP fG gG)) := by
  obtain ⟨kHatP, h⟩ := M3_1.m3_1_universal_constant_corollary_exists (pbCoopP fG gG) fG gG
    hf hTotG (pb_hSent fG gG) hUniv
  exact ⟨kHatP, h, nat_models_of_tact_above _ _ h⟩

/-! ### Theorem M3.2-3: no-gap obstruction for single-budget `PB_f` -/

/-- **THEOREM M3.2-3 (No-Gap Obstruction for single-budget `PB_f`, i.e. `f = g`).**
The four-rule Payor side condition `f + b₁·λ ≤_S* f` is unsatisfiable for the
single-budget self-play predicate `pbCoopP fG fG`, via `M3_1.m3_1_no_gap_obstruction_TAct`. -/
theorem m3_2_3_no_gap_obstruction
    (fG : 𝚺₁.Semisentence 2) (hf : M3_1.Rep fG) (N₁ : ℕ) :
    ¬ M3_1.AddLambdaLeStar fG fG
      (M3_1.b₁ N₁ (pbCoopP fG fG) (M3_1.psiM (pbCoopP fG fG) fG)) :=
  M3_1.m3_1_no_gap_obstruction_TAct (pbCoopP fG fG) fG hf N₁

/-- General form: for any consistent extension `S ⊇ TAct`, any `b ≥ 1`, `f = g` cannot
satisfy `f + b·λ ≤_S* g`. -/
theorem m3_2_3_no_gap_obstruction_general
    (S : Theory LAct) (hSub : TAct ⊆ S) (hCons : ¬ (S ⊢ (⊥ : Sentence LAct)))
    (fG : 𝚺₁.Semisentence 2) (hTot : S ⊢ Semiformula.lMap emb (M3_1.totalSent fG))
    (b : ℕ) (hb : 1 ≤ b) :
    ¬ M3_1.AddLambdaLeStarIn S fG fG b :=
  M3_1.m3_1_no_gap_obstruction S hSub hCons fG hTot b hb


/-! ### Concrete witness: `f(k) = k`, `g(k) = k · λ(k)`, `PB_{f,g}` vs `PB_{f,g}` -/

/-- Concrete self-play cooperation predicate of the witness gapped PayorBot. -/
noncomputable def pbWitP : Semisentence LAct 1 := pbCoopP pbFG pbGG

/-- The witness behavioral rule. -/
theorem pbWit_behavior :
    TAct ⊢ ∀¹ (pbWitP 🡘 M3_1.BoxAt pbGG (M3_1.psiM pbWitP pbFG)) :=
  pb_behavior pbFG pbGG

/-- `g(0) = 0` for the witness outer budget. -/
lemma pbGG_zero : pbGG.val.Evalb (M := ℕ) ![(0 : ℕ), 0] := by
  rw [pbGG, M3_1.eval_witGG_iff]
  simp

/-- **Non-tautology:** the witness cooperation predicate is FALSE at `k = 0` in `ℕ`,
because `g(0) = 0` and no `TAct`-proof has length `≤ 0`. -/
theorem pbWit_false_at_zero :
    ¬ Semiformula.Eval (s := stdReadingNat) ![(0 : ℕ)] Empty.elim pbWitP := by
  intro hp
  have hb := pbWit_behavior
  have hs : ℕ↓[LAct] ⊧ (∀¹ (pbWitP 🡘 M3_1.BoxAt pbGG (M3_1.psiM pbWitP pbFG)) : Sentence LAct) :=
    Semantics.consequence_iff.mp (Theory.Proof.sound hb) models_TAct
  simp only [models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at hs
  have hbox := (hs 0).mp hp
  have hS : Structure.lMap emb stdReadingNat = standardModel ℕ := stdReadingNat_lMap_emb
  rw [eval_BoxAt_model stdReadingNat hS] at hbox
  obtain ⟨a, ha, hlen⟩ := hbox
  rw [pbGG, M3_1.eval_witGG_iff] at ha
  have ha0 : a = 0 := by simpa using ha
  subst ha0
  exact M3_1.not_lenBoxUnbounded_zero_V _ hlen

/-- **Non-tautology (provability form):** `TAct` does not prove `∀ k, pbWitP(k)`. -/
theorem pbWit_not_provably_all : ¬ (TAct ⊢ (∀¹ pbWitP : Sentence LAct)) := by
  intro h
  have hs : ℕ↓[LAct] ⊧ (∀¹ pbWitP : Sentence LAct) :=
    Semantics.consequence_iff.mp (Theory.Proof.sound h) models_TAct
  simp only [models_iff, Semiformula.eval_all] at hs
  exact pbWit_false_at_zero (hs 0)

/-- Universal-constant gap hypotheses hold for the witness budgets. -/
theorem pbWit_univ : ∀ b : ℕ, M3_1.MulLambdaLeStar pbGG b ∧ M3_1.AddLambdaLeStar pbFG pbGG b :=
  fun b ↦ ⟨⟨b, pbGG_certUnivLambda b⟩, ⟨2 * b + 2, pb_certC1 b⟩⟩

/-- **Witness cooperation through Theorem M3.2-2** (hence through
`M3_1.m3_1_universal_constant_corollary_exists`), NOT through a direct arithmetic shortcut. -/
theorem pbWit_cooperation :
    ∃ kHatP : ℕ,
      (TAct ⊢ ∀¹ (ltF (↑kHatP) #0 🡒 pbWitP)) ∧
      (∀ k : ℕ, kHatP < k →
        Semiformula.Eval (s := stdReadingNat) ![k] Empty.elim pbWitP) :=
  m3_2_2_universal_constant_cooperation pbFG pbGG pbFG_rep pbGG_rep.1 pbWit_univ

/-- Witness cooperation instantiated through Theorem M3.2-1 (parametric sharp form),
with all length hypotheses discharged existentially from proved sentences. -/
theorem pbWit_cooperation_sharp :
    ∃ K₂ : ℕ,
      (TAct ⊢ ∀¹ (ltF (↑(kHatStarP K₂)) #0 🡒 pbWitP)) ∧
      (∀ k : ℕ, kHatStarP K₂ < k →
        Semiformula.Eval (s := stdReadingNat) ![k] Empty.elim pbWitP) := by
  let p := pbWitP
  let N₁ := M3_1.N1_chi1_bound
    (formulaLenMeta (p : Semiproposition LAct 1))
    (formulaLenMeta (M3_1.BoxAt pbFG p : Semiproposition LAct 1))
  have hN₁ : M3_1.TActLen N₁ (∀¹ (M3_1.chi1 p pbFG)) := M3_1.tactLen_chi1 p pbFG
  let K₁ := 2 * M3_1.b₁ N₁ p (M3_1.psiM p pbFG) + 2
  obtain ⟨L₁, hC1⟩ := M3_1.exists_tactLen_of_provable (pb_certC1 (M3_1.b₁ N₁ p (M3_1.psiM p pbFG)))
  obtain ⟨N_totG, hTotG⟩ := M3_1.exists_tactLen_of_provable pbGG_rep.1
  obtain ⟨N_H, hH⟩ := M3_1.exists_tactLen_of_provable (pb_hSent pbFG pbGG)
  obtain ⟨L_step1, hStep1⟩ := M3_1.exists_tactLen_of_provable (M3_1.tact_proves_payorStep1 p pbFG pbGG N₁ K₁ hN₁)
  obtain ⟨L_dichot, hDichot⟩ := M3_1.exists_tactLen_of_provable (M3_1.tact_proves_dichot K₁)
  obtain ⟨M_fin, hFin⟩ := M3_1.exists_tactLen_of_provable (M3_1.tact_proves_fin_psi p pbFG pbFG_rep K₁)
  let N₅ := M3_1.N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
    (formulaLenMeta ((Semiformula.lMap emb (M3_1.totalSent pbGG) : Sentence LAct) : Proposition LAct))
    (formulaLenMeta ((Semiformula.lMap emb (M3_1.certC1 pbFG pbGG
      (M3_1.b₁ N₁ p (M3_1.psiM p pbFG)) K₁) : Sentence LAct) : Proposition LAct))
    (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
    (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
    (formulaLenMeta (M3_1.BoxAt pbFG p : Semiproposition LAct 1))
    (formulaLenMeta (M3_1.BoxAt pbGG (M3_1.psiM p pbFG) : Semiproposition LAct 1))
    (formulaLenMeta (p : Semiproposition LAct 1))
  let K₂ := N₅ + M3_1.b₂ (M3_1.psiM p pbFG)
  have hC2 := M3_1.tact_certC2_of_certUnivLambda pbGG N₅ (M3_1.b₂ (M3_1.psiM p pbFG)) K₂
    (pbGG_certUnivLambda K₂)
  exact ⟨K₂, m3_2_1_parametric_sharp_cooperation pbFG pbGG N₁ K₁ L_step1 hStep1
    N_totG hTotG L₁ hC1 N_H hH L_dichot hDichot M_fin hFin K₂ hC2⟩



/-- Standard-model projection of the witness cooperation theorem. -/
theorem pbWit_cooperation_nat :
    ∃ kHatP : ℕ, ∀ k : ℕ, kHatP < k →
      Semiformula.Eval (s := stdReadingNat) ![k] Empty.elim pbWitP := by
  obtain ⟨kHatP, -, hnat⟩ := pbWit_cooperation
  exact ⟨kHatP, hnat⟩

/-! ### Concrete computable evaluations of the bound functions with no axioms

These evaluate `N5_PB_bound`, `kHatStarP`, `kHatStarP_univ` on concrete `ℕ` inputs.
The six `TActLen` proof-length slots `(100, 50, 80, 40, 30, 60)` are illustrative inputs
(as in M3.1 v2), and the formula-length slots are illustrative as well: the exact
`formulaLenMeta pbWitP` is a well-defined finite `ℕ`, but it is deliberately NOT unfolded,
because `kFix` embeds the unary Gödel numeral of `kDiag θ`. -/

def demo_N5_PB : ℕ := N5_PB_bound 100 50 80 40 30 60 12 45 8 5 35 42 3
def demo_kHatStarP : ℕ := kHatStarP 25
def demo_kHatStarP_univ : ℕ := kHatStarP_univ (fun b ↦ b) demo_N5_PB (M3_1.b₂_nat 39)

theorem demo_N5_PB_eq : demo_N5_PB = 11284 := rfl
theorem demo_kHatStarP_eq : demo_kHatStarP = 25 := rfl
theorem demo_kHatStarP_univ_eq : demo_kHatStarP_univ = 11604 := rfl
theorem kHatStarP_eq_kHat (K₂ : ℕ) : kHatStarP K₂ = M3_1.kHat K₂ := rfl

end M3_2
end ArithS
