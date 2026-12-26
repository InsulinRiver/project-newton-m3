import ArithS.Box.CutV
import ArithS.Box.ProperBound
import ArithS.Loeb.NumeralFacts

/-!
# ArithS.M3_1_Payor — Deliverable M3.1: Explicit Syntactic Parametric Bounded Payor (MAIS-O20)

Clean-room formalization of Project Newton Milestone 3.1 on `TAct` / `Foundation`
(Track A, frozen spec `M3_MAIS_O20_SPEC_FROZEN.md`).

## Summary of proved results
1. **Purely syntactic `Derivation2` proof-length combinators** (`tactLen_mp`, `tactLen_all_imp_trans`,
   `tactLen_all_guard_imp_trans`, `tactLen_all_case_split`, `tactLen_chi1`) with exact computable
   `proofLenMeta` upper bounds.
2. **Four-rule Payor arithmetic bridge sentences** (`payorStep1Sent`, `payorStep2Sent`) proved
   in `PA ⊆ TAct` using ONLY external bounded necessitation, quantifier distribution,
   implication distribution, and provable monotonicity (zero `TAct_complete_of_readings`,
   zero `lenBoxUnbounded_of_proof`, zero `d_S`, zero `boundedInnerNec_sixteen`).
3. **Computable `Nat`-valued bounds** (`N5_guarded_bound`, `N5_bound`, `kHat`, `kHat_univ`,
   `N_final_bound`, `b₁_nat`, `b₂_nat`, `N1_chi1_bound`) with zero `Classical.choice`.
4. **Theorem 1 (`m3_1_sharp_finite_constant`)**: Sharp Finite-Constant Parametric Bounded Payor
   with internal `TAct`-provable comparison certificates `certC1` / `certC2`.
5. **Theorem 2 (`m3_1_universal_constant_corollary` & `m3_1_universal_constant_corollary_exists`)**:
   MAIS-O20 Universal-Constant Corollary from internal `∀ b, b·λ ≤_S* g ∧ f + b·λ ≤_S* g`.
6. **Theorem 3 (`m3_1_no_gap_obstruction` & `m3_1_no_gap_obstruction_TAct`)**: No-Gap Overshoot
   Obstruction for `f = g` in any consistent extension `S ⊇ TAct`.
7. **Concrete non-trivial non-vacuity witness** (`p = (0 < k)` ≠ `⊤`, `witP_not_provably_all`, `f(k) = 0`, `g(k) = k · λ(k)`) instantiating
   both Theorem 1 and Theorem 2 with jointly machine-checked hypotheses and concrete `Nat` evaluations.
-/

namespace ArithS
namespace M3_1

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

/-! ### 1. Core formulas, bounded provability at `ℕ`, and internal `≤_S*` certificates -/

/-- `n k ↦ ∃ a, F(a, k) ∧ bewB a n k`: bounded provability at a Σ₁-represented budget `F`. -/
noncomputable def boxCoreAt (F : 𝚺₁.Semisentence 2) : Semisentence ℒₒᵣ 2 :=
  “n k. ∃ a, !F a k ∧ !bewBDef a n k”

/-- `boxCoreAt` embedded into `LAct`. -/
noncomputable def boxCoreAtA (F : 𝚺₁.Semisentence 2) : Semisentence LAct 2 :=
  Semiformula.lMap emb (boxCoreAt F)

/-- `BoxAt F χ (k)` := `□_{F(k)} χ(k)`. -/
noncomputable def BoxAt (F : 𝚺₁.Semisentence 2) (χ : Semisentence LAct 1) : Semisentence LAct 1 :=
  boxCoreAtA F ⇜ ![Semiterm.lMap emb (⌜χ⌝ : ArithmeticSemiterm Empty 1), #0]

/-- `ψ(k) := □_{f(k)} p(k) → p(k)`. -/
noncomputable def psiM (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2) : Semisentence LAct 1 :=
  BoxAt fG p 🡒 p

/-- `χ₁(k) := p(k) → ψ(k)`. -/
noncomputable def chi1 (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2) : Semisentence LAct 1 :=
  p 🡒 psiM p fG

/-- The Payor reflection premise `(H) := ∀ k, (□_{g(k)} ψ(k) → p(k))`. -/
noncomputable def hSent (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2) : Sentence LAct :=
  ∀¹ (BoxAt gG (psiM p fG) 🡒 p)

/-- `TAct ⊢_{≤N} σ`: there is a `TAct`-proof code of `⌜σ⌝` at `ℕ` of `proofLen ≤ N`. -/
def TActLen (N : ℕ) (σ : Sentence LAct) : Prop :=
  LenBoxUnbounded TAct N (⌜σ⌝ : ℕ)

/-- Purely syntactic bridge: a meta `Derivation2` of `{σ}` with `proofLenMeta ≤ N` gives `TActLen N σ`. -/
theorem tactLen_of_derivation {N : ℕ} {σ : Sentence LAct}
    (d : TAct ⟹₂ {(σ : Proposition LAct)}) (hd : proofLenMeta d ≤ N) :
    TActLen N σ := by
  refine ⟨⌜d⌝, ⟨?_, derivation_quote d⟩, ?_⟩
  · rw [fstIdx_quote d, Sentence.quote_def]
    exact Derivation2.Sequent.quote_singleton _
  · rw [proofLen_quote]
    exact le_def.mpr (Nat.lt_or_eq_of_le hd).symm

/-- Converse syntactic decoding: `TActLen N σ` yields a meta `Derivation2` of `{σ}` with `proofLenMeta ≤ N`. -/
theorem derivation_of_tactLen {N : ℕ} {σ : Sentence LAct} (h : TActLen N σ) :
    ∃ d : TAct ⟹₂ {(σ : Proposition LAct)}, proofLenMeta d ≤ N := by
  rcases h with ⟨c, hc, hlen⟩
  rw [Sentence.quote_def] at hc
  obtain ⟨d, rfl⟩ := Proof.sound' hc
  rw [proofLen_quote] at hlen
  refine ⟨d, ?_⟩
  rcases le_def.mp hlen with heq | hlt
  · exact Nat.le_of_eq heq
  · exact Nat.le_of_lt hlt

/-- Decoding `TActLen N σ` to `TAct ⊢ σ`. -/
lemma TActLen.provable {N : ℕ} {σ : Sentence LAct} (h : TActLen N σ) : TAct ⊢ σ := by
  obtain ⟨d, hd, -⟩ := h
  exact FFL.FirstOrder.Arithmetic.Bootstrapping.Provable.sound ⟨d, hd⟩

/-- Upward monotonicity of `TActLen`. -/
lemma TActLen.mono {N M : ℕ} {σ : Sentence LAct} (hNM : N ≤ M) (h : TActLen N σ) :
    TActLen M σ :=
  lenBoxUnbounded_mono_V (le_def.mpr (Nat.lt_or_eq_of_le hNM).symm) h

/-- `F` is total: `∀ k, ∃ y, F(y, k)`. -/
noncomputable def totalSent (F : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “∀ k, ∃ y, !F y k”

/-- `F` is single-valued: `∀ k y z, F(y, k) → F(z, k) → y = z`. -/
noncomputable def funcSent (F : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “∀ k y z, !F y k → !F z k → y = z”

/-- Internal representability of a budget graph `F` in a theory `S`. -/
def RepIn (S : Theory LAct) (F : 𝚺₁.Semisentence 2) : Prop :=
  (S ⊢ Semiformula.lMap emb (totalSent F)) ∧ (S ⊢ Semiformula.lMap emb (funcSent F))

/-- Internal representability in `TAct`. -/
abbrev Rep (F : 𝚺₁.Semisentence 2) : Prop := RepIn TAct F

/-- Internal `TAct`-provable comparison certificate `(C1)`:
`∀ k > K, f(k) + b · λ(k) ≤ g(k)`, where `λ(k) = |binNumeral k| + 1`. -/
noncomputable def certC1 (fG gG : 𝚺₁.Semisentence 2) (b K : ℕ) : ArithmeticSentence :=
  “∀ k, ↑K < k → ∀ t, !binNumeralGraph t k → ∀ lt, !(termLenGraph LAct) lt t →
     ∀ u, !fG u k → ∀ v, !gG v k → u + ↑b * (lt + 1) ≤ v”

/-- Internal `TAct`-provable comparison certificate `(C2)`:
`∀ k > K, N + b · λ(k) ≤ g(k)`. -/
noncomputable def certC2 (gG : 𝚺₁.Semisentence 2) (N b K : ℕ) : ArithmeticSentence :=
  “∀ k, ↑K < k → ∀ t, !binNumeralGraph t k → ∀ lt, !(termLenGraph LAct) lt t →
     ∀ v, !gG v k → ↑N + ↑b * (lt + 1) ≤ v”

/-- Internal `TAct`-provable universal-constant certificate `b · λ ≤_S* g`:
`∀ k > K, b · λ(k) ≤ g(k)`. -/
noncomputable def certUnivLambda (gG : 𝚺₁.Semisentence 2) (b K : ℕ) : ArithmeticSentence :=
  “∀ k, ↑K < k → ∀ t, !binNumeralGraph t k → ∀ lt, !(termLenGraph LAct) lt t →
     ∀ v, !gG v k → ↑b * (lt + 1) ≤ v”

/-- Internal asymptotic comparison `f + b·λ ≤_S* g` in `S`. -/
def AddLambdaLeStarIn (S : Theory LAct) (fG gG : 𝚺₁.Semisentence 2) (b : ℕ) : Prop :=
  ∃ K : ℕ, S ⊢ Semiformula.lMap emb (certC1 fG gG b K)

/-- Internal asymptotic comparison `b·λ ≤_S* g` in `S`. -/
def MulLambdaLeStarIn (S : Theory LAct) (gG : 𝚺₁.Semisentence 2) (b : ℕ) : Prop :=
  ∃ K : ℕ, S ⊢ Semiformula.lMap emb (certUnivLambda gG b K)

/-- Internal asymptotic comparison `N + b·λ ≤_S* g` in `S`. -/
def ConstAddLambdaLeStarIn (S : Theory LAct) (gG : 𝚺₁.Semisentence 2) (N b : ℕ) : Prop :=
  ∃ K : ℕ, S ⊢ Semiformula.lMap emb (certC2 gG N b K)

abbrev AddLambdaLeStar := AddLambdaLeStarIn TAct
abbrev MulLambdaLeStar := MulLambdaLeStarIn TAct
abbrev ConstAddLambdaLeStar := ConstAddLambdaLeStarIn TAct

/-- Computable Payor linear coefficient `b₁` (pure `Nat` function of lengths). -/
def b₁_nat (N₁ len_chi1 len_p len_ψ : ℕ) : ℕ :=
  N₁ + 8 * len_chi1 + 10 * (len_p + len_ψ) + 17

/-- Computable QD linear coefficient `b₂` (pure `Nat` function of `|ψ|`). -/
def b₂_nat (len_ψ : ℕ) : ℕ :=
  8 * len_ψ + 8

/-- `b₁` applied to concrete `LAct` semisentences. -/
def b₁ (N₁ : ℕ) (p ψ : Semisentence LAct 1) : ℕ :=
  b₁_nat N₁
    (formulaLenMeta ((p 🡒 ψ : Semisentence LAct 1) : Semiproposition LAct 1))
    (formulaLenMeta (p : Semiproposition LAct 1))
    (formulaLenMeta (ψ : Semiproposition LAct 1))

/-- `b₂` applied to a concrete `LAct` semisentence. -/
def b₂ (ψ : Semisentence LAct 1) : ℕ :=
  b₂_nat (formulaLenMeta (ψ : Semiproposition LAct 1))

lemma b₁_pos (N₁ : ℕ) (p ψ : Semisentence LAct 1) : 1 ≤ b₁ N₁ p ψ := by
  unfold b₁ b₁_nat; omega

lemma qd_overhead_le {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (N c L : V) :
    N + 5 * (c * L) + 3 * c + L + 7 ≤ N + (8 * c + 8) * (L + 1) := by
  have h : N + (8 * c + 8) * (L + 1) =
      (N + 5 * (c * L) + 3 * c + L + 7) + (3 * (c * L) + 5 * c + 7 * L + 1) := by
    ring
  rw [h]
  exact le_self_add

/-! ### 2. Purely syntactic `Derivation2` combinators with exact computable `proofLenMeta` bounds -/

section VarShrink

variable {L : Language}

/-- Variable-shrinking rewrite invariant: every bound variable `#x` maps to a variable of index `≤ x`. -/
def VarShrink {m n : ℕ} (ω : Rew L Empty m ℕ n) : Prop :=
  ∀ x : Fin m, (∃ y : Fin n, ω #x = #y ∧ (y : ℕ) ≤ (x : ℕ)) ∨
               (∃ z : ℕ, ω #x = &z ∧ z ≤ (x : ℕ))

lemma varShrink_q {m n : ℕ} {ω : Rew L Empty m ℕ n} (hω : VarShrink ω) :
    VarShrink ω.q := by
  intro x
  cases x using Fin.cases with
  | zero => exact Or.inl ⟨0, by simp, le_rfl⟩
  | succ i =>
    rcases hω i with ⟨y, hy, hle⟩ | ⟨z, hz, hle⟩
    · left
      refine ⟨y.succ, ?_, Nat.succ_le_succ hle⟩
      simp [hy]
    · right
      refine ⟨z, ?_, Nat.le_succ_of_le hle⟩
      simp [hz]

lemma termLenMeta_varShrink {m n : ℕ} {ω : Rew L Empty m ℕ n} (hω : VarShrink ω)
    (t : Semiterm L Empty m) :
    termLenMeta (ω t) ≤ termLenMeta (Rew.emb t : SyntacticSemiterm L m) := by
  induction t with
  | bvar x =>
    rcases hω x with ⟨y, hy, hle⟩ | ⟨z, hz, hle⟩
    · rw [hy]; simp only [Rew.emb_bvar, termLenMeta]; omega
    · rw [hz]; simp only [Rew.emb_bvar, termLenMeta]; omega
  | fvar e => exact e.elim
  | func f v ih =>
    simp only [Rew.func, termLenMeta]
    exact Nat.succ_le_succ (Finset.sum_le_sum fun i _ ↦ ih i)

lemma formulaLenMeta_varShrink {m n : ℕ} (φ : Semisentence L m)
    {ω : Rew L Empty m ℕ n} (hω : VarShrink ω) :
    formulaLenMeta (ω ▹ φ) ≤ formulaLenMeta (φ : Semiproposition L m) := by
  induction φ generalizing n with
  | rel R v =>
    change formulaLenMeta (Semiformula.rel R fun i ↦ ω (v i)) ≤
      formulaLenMeta (Semiformula.rel R fun i ↦ Rew.emb (v i))
    simp only [formulaLenMeta]
    exact Nat.succ_le_succ (Finset.sum_le_sum fun i _ ↦ termLenMeta_varShrink hω (v i))
  | nrel R v =>
    change formulaLenMeta (Semiformula.nrel R fun i ↦ ω (v i)) ≤
      formulaLenMeta (Semiformula.nrel R fun i ↦ Rew.emb (v i))
    simp only [formulaLenMeta]
    exact Nat.succ_le_succ (Finset.sum_le_sum fun i _ ↦ termLenMeta_varShrink hω (v i))
  | verum => exact le_rfl
  | falsum => exact le_rfl
  | and φ ψ ih₁ ih₂ =>
    have h1 := ih₁ hω
    have h2 := ih₂ hω
    change formulaLenMeta ((ω ▹ φ).and (ω ▹ ψ)) ≤
      formulaLenMeta ((Rewriting.emb φ).and (Rewriting.emb ψ))
    simp only [formulaLenMeta]
    omega
  | or φ ψ ih₁ ih₂ =>
    have h1 := ih₁ hω
    have h2 := ih₂ hω
    change formulaLenMeta ((ω ▹ φ).or (ω ▹ ψ)) ≤
      formulaLenMeta ((Rewriting.emb φ).or (Rewriting.emb ψ))
    simp only [formulaLenMeta]
    omega
  | all φ ih =>
    have h1 := ih (varShrink_q hω)
    have hq : ∀ k, (Rew.emb : Rew L Empty k ℕ k).q = Rew.emb := fun k => by
      ext x
      · cases x using Fin.cases <;> simp
      · exact x.elim
    change formulaLenMeta (ω.q ▹ φ).all ≤ formulaLenMeta (Rew.emb.q ▹ φ).all
    rw [hq]
    change formulaLenMeta (ω.q ▹ φ).all ≤ formulaLenMeta (Rewriting.emb φ).all
    simp only [formulaLenMeta]
    omega
  | exs φ ih =>
    have h1 := ih (varShrink_q hω)
    have hq : ∀ k, (Rew.emb : Rew L Empty k ℕ k).q = Rew.emb := fun k => by
      ext x
      · cases x using Fin.cases <;> simp
      · exact x.elim
    change formulaLenMeta (ω.q ▹ φ).exs ≤ formulaLenMeta (Rew.emb.q ▹ φ).exs
    rw [hq]
    change formulaLenMeta (ω.q ▹ φ).exs ≤ formulaLenMeta (Rewriting.emb φ).exs
    simp only [formulaLenMeta]
    omega

private lemma rew_comp_semiformula {L : Language} {ξ₁ ξ₂ ξ₃ : Type*} {n₁ n₂ n₃ : ℕ}
    (ω₁ : Rew L ξ₂ n₂ ξ₃ n₃) (ω₂ : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    ω₁ ▹ (ω₂ ▹ φ) = (ω₁.comp ω₂) ▹ φ := by
  induction φ generalizing n₂ n₃ ξ₂ ξ₃ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    change Semiformula.rel r (fun i => ω₁ (ω₂ (v i))) = Semiformula.rel r (fun i => (ω₁.comp ω₂) (v i))
    rfl
  | nrel r v =>
    change Semiformula.nrel r (fun i => ω₁ (ω₂ (v i))) = Semiformula.nrel r (fun i => (ω₁.comp ω₂) (v i))
    rfl
  | and φ ψ ih₁ ih₂ =>
    change (ω₁ ▹ (ω₂ ▹ φ)).and (ω₁ ▹ (ω₂ ▹ ψ)) = ((ω₁.comp ω₂) ▹ φ).and ((ω₁.comp ω₂) ▹ ψ)
    rw [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    change (ω₁ ▹ (ω₂ ▹ φ)).or (ω₁ ▹ (ω₂ ▹ ψ)) = ((ω₁.comp ω₂) ▹ φ).or ((ω₁.comp ω₂) ▹ ψ)
    rw [ih₁, ih₂]
  | all φ ih =>
    change (ω₁.q ▹ (ω₂.q ▹ φ)).all = ((ω₁.comp ω₂).q ▹ φ).all
    rw [ih, Rew.q_comp]
  | exs φ ih =>
    change (ω₁.q ▹ (ω₂.q ▹ φ)).exs = ((ω₁.comp ω₂).q ▹ φ).exs
    rw [ih, Rew.q_comp]

/-- Replacing `#0` by `&0` (`Rewriting.free`) on a closed 1-var semisentence never increases `formulaLenMeta`. -/
lemma formulaLenMeta_free_le (φ : Semisentence L 1) :
    formulaLenMeta (Rewriting.free (φ : Semiproposition L 1)) ≤
      formulaLenMeta (φ : Semiproposition L 1) := by
  have hcomp : Rewriting.free (φ : Semiproposition L 1) = (Rew.free.comp Rew.emb) ▹ φ :=
    rew_comp_semiformula Rew.free Rew.emb φ
  rw [hcomp]
  apply formulaLenMeta_varShrink
  intro x
  fin_cases x
  exact Or.inr ⟨0, by simp [Rew.comp_app], le_rfl⟩

/-- `Rewriting.shift` on any closed-fvar semisentence is the identity. -/
lemma shift_semisentence {n : ℕ} (φ : Semisentence L n) :
    Rewriting.shift (φ : Semiproposition L n) = (φ : Semiproposition L n) := by
  change Rew.shift ▹ (Rew.emb ▹ φ) = Rew.emb ▹ φ
  rw [rew_comp_semiformula]
  have hrew : (Rew.shift.comp (Rew.emb : Rew L Empty n ℕ n)) = Rew.emb := by
    ext x
    · simp
    · exact x.elim
  rw [hrew]

/-- On a closed 1-var semisentence `χ`, substituting `&0` equals `Rewriting.free`. -/
lemma subst_fvar0_eq_free (χ : Semisentence L 1) :
    (χ : Semiproposition L 1)/[&0] = Rewriting.free (χ : Semiproposition L 1) := by
  change (Rew.subst ![&0]) ▹ (Rew.emb ▹ χ) = Rew.free ▹ (Rew.emb ▹ χ)
  rw [rew_comp_semiformula, rew_comp_semiformula]
  have hrew : ((Rew.subst ![&0]).comp (Rew.emb : Rew L Empty 1 ℕ 1)) = Rew.free.comp Rew.emb := by
    ext x
    · fin_cases x; simp [Rew.comp_app]
    · exact x.elim
  rw [hrew]

end VarShrink

section SyntacticCombinators

variable {L : Language} [L.DecidableEq]
variable {T : Theory L}

/-- Syntactic universal instantiation at `&0` (`Rewriting.free`):
from `T ⟹₂ {∀¹ χ}`, build `T ⟹₂ {Rewriting.free χ}`. -/
noncomputable def instFreeDeriv {χ : Semisentence L 1}
    (d : T ⟹₂ {((∀¹ χ : Sentence L) : Proposition L)}) :
    T ⟹₂ {Rewriting.free (χ : Semiproposition L 1)} :=
  let φ : Proposition L := Rewriting.free (χ : Semiproposition L 1)
  have hsubst : (χ : Semiproposition L 1)/[&0] = φ := subst_fvar0_eq_free χ
  Derivation2.cut (Γ := {φ}) (φ := ∀¹ (χ : Semiproposition L 1))
    (Derivation2.wk d (by simp))
    (Derivation2.exs (φ := ∼(χ : Semiproposition L 1)) (by simp) (&0)
      (Derivation2.closed _ φ (by simp) (by
        have hn : (∼(χ : Semiproposition L 1))/[&0] = ∼φ := by
          rw [← hsubst]; simp
        rw [hn]; simp)))

/-- Exact computable `proofLenMeta` bound for `instFreeDeriv`:
`proofLenMeta (instFreeDeriv d) ≤ proofLenMeta d + 8 * |χ| + 11`. -/
theorem proofLenMeta_instFreeDeriv {χ : Semisentence L 1}
    (d : T ⟹₂ {((∀¹ χ : Sentence L) : Proposition L)}) :
    proofLenMeta (instFreeDeriv d) ≤
      proofLenMeta d + 8 * formulaLenMeta (χ : Semiproposition L 1) + 11 := by
  unfold instFreeDeriv
  dsimp only
  simp only [proofLenMeta]
  set φ : Proposition L := Rewriting.free (χ : Semiproposition L 1)
  have hφ : formulaLenMeta φ ≤ formulaLenMeta (χ : Semiproposition L 1) :=
    formulaLenMeta_free_le χ
  have h0 : sequentLenMeta ({φ} : Finset (Proposition L)) = formulaLenMeta φ :=
    sequentLenMeta_singleton φ
  have h1 : sequentLenMeta (insert (∀¹ (χ : Semiproposition L 1)) {φ}) ≤
      formulaLenMeta (χ : Semiproposition L 1) + 1 + formulaLenMeta φ := by
    have := sequentLenMeta_insert_le (∀¹ (χ : Semiproposition L 1)) {φ}
    rwa [formulaLenMeta_all, h0] at this
  have h2 : sequentLenMeta (insert (∼(∀¹ (χ : Semiproposition L 1))) {φ}) ≤
      formulaLenMeta (χ : Semiproposition L 1) + 1 + formulaLenMeta φ := by
    have := sequentLenMeta_insert_le (∼(∀¹ (χ : Semiproposition L 1))) {φ}
    rwa [formulaLenMeta_neg, formulaLenMeta_all, h0] at this
  have h3 : sequentLenMeta (insert ((∼(χ : Semiproposition L 1))/[&0])
        (insert (∼(∀¹ (χ : Semiproposition L 1))) {φ})) ≤
      formulaLenMeta φ + sequentLenMeta (insert (∼(∀¹ (χ : Semiproposition L 1))) {φ}) := by
    have hn : (∼(χ : Semiproposition L 1))/[&0] = ∼φ := by
      have hsub : (χ : Semiproposition L 1)/[&0] = φ := subst_fvar0_eq_free χ
      rw [← hsub]; simp
    rw [hn]
    have := sequentLenMeta_insert_le (∼φ) (insert (∼(∀¹ (χ : Semiproposition L 1))) {φ})
    rwa [formulaLenMeta_neg] at this
  have ht : termLenMeta (&0 : SyntacticTerm L) = 1 := by simp [termLenMeta]
  omega

/-- Syntactic universal generalization: from `T ⟹₂ {Rewriting.free χ}`, build `T ⟹₂ {∀¹ χ}`. -/
noncomputable def allIntroDeriv {χ : Semisentence L 1}
    (d : T ⟹₂ {Rewriting.free (χ : Semiproposition L 1)}) :
    T ⟹₂ {((∀¹ χ : Sentence L) : Proposition L)} :=
  Derivation2.all (Γ := {((∀¹ χ : Sentence L) : Proposition L)})
    (φ := (χ : Semiproposition L 1)) (by simp)
    (Derivation2.wk d (by simp))

/-- Exact computable `proofLenMeta` bound for `allIntroDeriv`:
`proofLenMeta (allIntroDeriv d) ≤ proofLenMeta d + 3 * |χ| + 4`. -/
theorem proofLenMeta_allIntroDeriv {χ : Semisentence L 1}
    (d : T ⟹₂ {Rewriting.free (χ : Semiproposition L 1)}) :
    proofLenMeta (allIntroDeriv d) ≤
      proofLenMeta d + 3 * formulaLenMeta (χ : Semiproposition L 1) + 4 := by
  unfold allIntroDeriv
  simp only [proofLenMeta]
  have hφ : formulaLenMeta (Rewriting.free (χ : Semiproposition L 1)) ≤
      formulaLenMeta (χ : Semiproposition L 1) := formulaLenMeta_free_le χ
  have h0 : sequentLenMeta ({((∀¹ χ : Sentence L) : Proposition L)} : Finset (Proposition L)) =
      formulaLenMeta (χ : Semiproposition L 1) + 1 := by
    rw [sequentLenMeta_singleton]
    simp [formulaLenMeta_all]
  have himg : ({((∀¹ χ : Sentence L) : Proposition L)} : Finset (Proposition L)).image Rewriting.shift =
      {((∀¹ χ : Sentence L) : Proposition L)} := by
    simp [shift_semisentence]
  rw [himg]
  have h1 : sequentLenMeta (insert (Rewriting.free (χ : Semiproposition L 1))
      {((∀¹ χ : Sentence L) : Proposition L)}) ≤
      formulaLenMeta (χ : Semiproposition L 1) + (formulaLenMeta (χ : Semiproposition L 1) + 1) := by
    have := sequentLenMeta_insert_le (Rewriting.free (χ : Semiproposition L 1))
      {((∀¹ χ : Sentence L) : Proposition L)}
    rw [h0] at this
    omega
  omega

/-- Syntactic implication transitivity on free propositions:
from `T ⟹₂ {α 🡒 β}` and `T ⟹₂ {β 🡒 γ}`, derive `T ⟹₂ {α 🡒 γ}`. -/
noncomputable def impTransDeriv {α β γ : Proposition L}
    (d₁ : T ⟹₂ {α 🡒 β}) (d₂ : T ⟹₂ {β 🡒 γ}) :
    T ⟹₂ {α 🡒 γ} :=
  let Γ₀ : Finset (Proposition L) := insert (∼α) (insert γ {α 🡒 γ})
  Derivation2.or (Γ := {α 🡒 γ}) (φ := ∼α) (ψ := γ) (by simp [Semiformula.imp_eq]) <|
    Derivation2.cut (Γ := Γ₀) (φ := α 🡒 β)
      (Derivation2.wk d₁ (by simp [Γ₀]))
      (Derivation2.and (φ := α) (ψ := ∼β) (by simp [Semiformula.imp_eq])
        (Derivation2.closed _ α (by simp [Γ₀]) (by simp [Γ₀]))
        (Derivation2.cut (Γ := insert (∼β) (insert (∼(α 🡒 β)) Γ₀)) (φ := β 🡒 γ)
          (Derivation2.wk d₂ (by simp))
          (Derivation2.and (φ := β) (ψ := ∼γ) (by simp [Semiformula.imp_eq])
            (Derivation2.closed _ β (by simp) (by simp))
            (Derivation2.closed _ γ (by simp [Γ₀]) (by simp [Γ₀])))))

/-- Exact computable `proofLenMeta` bound for `impTransDeriv`. -/
theorem proofLenMeta_impTransDeriv {α β γ : Proposition L}
    (d₁ : T ⟹₂ {α 🡒 β}) (d₂ : T ⟹₂ {β 🡒 γ}) :
    proofLenMeta (impTransDeriv d₁ d₂) ≤
      proofLenMeta d₁ + proofLenMeta d₂ +
        30 * formulaLenMeta α + 25 * formulaLenMeta β + 30 * formulaLenMeta γ + 35 := by
  unfold impTransDeriv
  dsimp only
  simp only [proofLenMeta]
  set a := formulaLenMeta α
  set b := formulaLenMeta β
  set c := formulaLenMeta γ
  have hS0 : sequentLenMeta ({α 🡒 γ} : Finset (Proposition L)) = a + c + 1 := by
    rw [sequentLenMeta_singleton, formulaLenMeta_imply]
  set Γ₀ : Finset (Proposition L) := insert (∼α) (insert γ {α 🡒 γ})
  have hG0 : sequentLenMeta Γ₀ ≤ 2 * a + 2 * c + 1 := by
    have h1 := sequentLenMeta_insert_le (∼α) (insert γ {α 🡒 γ})
    have h2 := sequentLenMeta_insert_le γ {α 🡒 γ}
    rw [formulaLenMeta_neg] at h1
    rw [hS0] at h2
    change sequentLenMeta (insert (∼α) (insert γ {α 🡒 γ})) ≤ _
    omega
  have hA : sequentLenMeta (insert (α 🡒 β) Γ₀) ≤ 3 * a + b + 2 * c + 2 := by
    have := sequentLenMeta_insert_le (α 🡒 β) Γ₀
    rw [formulaLenMeta_imply] at this; omega
  have hB : sequentLenMeta (insert (∼(α 🡒 β)) Γ₀) ≤ 3 * a + b + 2 * c + 2 := by
    have := sequentLenMeta_insert_le (∼(α 🡒 β)) Γ₀
    rw [formulaLenMeta_neg, formulaLenMeta_imply] at this; omega
  have hC : sequentLenMeta (insert α (insert (∼(α 🡒 β)) Γ₀)) ≤ 4 * a + b + 2 * c + 2 := by
    have := sequentLenMeta_insert_le α (insert (∼(α 🡒 β)) Γ₀); omega
  have hD : sequentLenMeta (insert (∼β) (insert (∼(α 🡒 β)) Γ₀)) ≤ 3 * a + 2 * b + 2 * c + 2 := by
    have := sequentLenMeta_insert_le (∼β) (insert (∼(α 🡒 β)) Γ₀)
    rw [formulaLenMeta_neg] at this; omega
  set Γ₁ : Finset (Proposition L) := insert (∼β) (insert (∼(α 🡒 β)) Γ₀)
  have hE : sequentLenMeta (insert (β 🡒 γ) Γ₁) ≤ 3 * a + 3 * b + 3 * c + 3 := by
    have := sequentLenMeta_insert_le (β 🡒 γ) Γ₁
    rw [formulaLenMeta_imply] at this; omega
  have hF : sequentLenMeta (insert (∼(β 🡒 γ)) Γ₁) ≤ 3 * a + 3 * b + 3 * c + 3 := by
    have := sequentLenMeta_insert_le (∼(β 🡒 γ)) Γ₁
    rw [formulaLenMeta_neg, formulaLenMeta_imply] at this; omega
  have hG : sequentLenMeta (insert β (insert (∼(β 🡒 γ)) Γ₁)) ≤ 3 * a + 4 * b + 3 * c + 3 := by
    have := sequentLenMeta_insert_le β (insert (∼(β 🡒 γ)) Γ₁); omega
  have hH : sequentLenMeta (insert (∼γ) (insert (∼(β 🡒 γ)) Γ₁)) ≤ 3 * a + 3 * b + 4 * c + 3 := by
    have := sequentLenMeta_insert_le (∼γ) (insert (∼(β 🡒 γ)) Γ₁)
    rw [formulaLenMeta_neg] at this; omega
  omega

/-- Syntactic guarded implication transitivity:
from `T ⟹₂ {g 🡒 (α 🡒 β)}` and `T ⟹₂ {β 🡒 γ}`, derive `T ⟹₂ {g 🡒 (α 🡒 γ)}`. -/
noncomputable def guardImpTransDeriv {g α β γ : Proposition L}
    (d₁ : T ⟹₂ {g 🡒 (α 🡒 β)}) (d₂ : T ⟹₂ {β 🡒 γ}) :
    T ⟹₂ {g 🡒 (α 🡒 γ)} :=
  let Γ₀ : Finset (Proposition L) := insert (∼g) (insert (α 🡒 γ) {g 🡒 (α 🡒 γ)})
  let Γ₁ : Finset (Proposition L) := insert (∼α) (insert γ Γ₀)
  Derivation2.or (Γ := {g 🡒 (α 🡒 γ)}) (φ := ∼g) (ψ := α 🡒 γ) (by simp [Semiformula.imp_eq]) <|
    Derivation2.or (Γ := Γ₀) (φ := ∼α) (ψ := γ) (by simp [Γ₀, Semiformula.imp_eq]) <|
      Derivation2.cut (Γ := Γ₁) (φ := g 🡒 (α 🡒 β))
        (Derivation2.wk d₁ (by simp [Γ₁]))
        (Derivation2.and (φ := g) (ψ := ∼(α 🡒 β)) (by simp [Semiformula.imp_eq])
          (Derivation2.closed _ g (by simp [Γ₁, Γ₀]) (by simp [Γ₁, Γ₀]))
          (Derivation2.and (φ := α) (ψ := ∼β) (by simp [Semiformula.imp_eq])
            (Derivation2.closed _ α (by simp [Γ₁]) (by simp [Γ₁]))
            (Derivation2.cut
              (Γ := insert (∼β) (insert (∼(α 🡒 β)) (insert (∼(g 🡒 (α 🡒 β))) Γ₁)))
              (φ := β 🡒 γ)
              (Derivation2.wk d₂ (by simp))
              (Derivation2.and (φ := β) (ψ := ∼γ) (by simp [Semiformula.imp_eq])
                (Derivation2.closed _ β (by simp) (by simp))
                (Derivation2.closed _ γ (by simp [Γ₁]) (by simp [Γ₁]))))))

/-- Exact computable `proofLenMeta` bound for `guardImpTransDeriv`. -/
theorem proofLenMeta_guardImpTransDeriv {g α β γ : Proposition L}
    (d₁ : T ⟹₂ {g 🡒 (α 🡒 β)}) (d₂ : T ⟹₂ {β 🡒 γ}) :
    proofLenMeta (guardImpTransDeriv d₁ d₂) ≤
      proofLenMeta d₁ + proofLenMeta d₂ +
        50 * formulaLenMeta g + 70 * formulaLenMeta α +
        40 * formulaLenMeta β + 60 * formulaLenMeta γ + 90 := by
  unfold guardImpTransDeriv
  dsimp only
  simp only [proofLenMeta]
  set lg := formulaLenMeta g
  set la := formulaLenMeta α
  set lb := formulaLenMeta β
  set lc := formulaLenMeta γ
  have hS : sequentLenMeta ({g 🡒 (α 🡒 γ)} : Finset (Proposition L)) = lg + la + lc + 2 := by
    rw [sequentLenMeta_singleton, formulaLenMeta_imply, formulaLenMeta_imply]; omega
  set Γ₀ : Finset (Proposition L) := insert (∼g) (insert (α 🡒 γ) {g 🡒 (α 🡒 γ)})
  have hG0 : sequentLenMeta Γ₀ ≤ 2 * lg + 2 * la + 2 * lc + 3 := by
    have h1 := sequentLenMeta_insert_le (∼g) (insert (α 🡒 γ) {g 🡒 (α 🡒 γ)})
    have h2 := sequentLenMeta_insert_le (α 🡒 γ) {g 🡒 (α 🡒 γ)}
    rw [formulaLenMeta_neg] at h1
    rw [formulaLenMeta_imply, hS] at h2
    change sequentLenMeta (insert (∼g) (insert (α 🡒 γ) {g 🡒 (α 🡒 γ)})) ≤ _
    omega
  set Γ₁ : Finset (Proposition L) := insert (∼α) (insert γ Γ₀)
  have hG1 : sequentLenMeta Γ₁ ≤ 2 * lg + 3 * la + 3 * lc + 3 := by
    have h1 := sequentLenMeta_insert_le (∼α) (insert γ Γ₀)
    have h2 := sequentLenMeta_insert_le γ Γ₀
    rw [formulaLenMeta_neg] at h1
    change sequentLenMeta (insert (∼α) (insert γ Γ₀)) ≤ _
    omega
  have h1 : sequentLenMeta (insert (g 🡒 (α 🡒 β)) Γ₁) ≤ 3 * lg + 4 * la + lb + 3 * lc + 5 := by
    have := sequentLenMeta_insert_le (g 🡒 (α 🡒 β)) Γ₁
    rw [formulaLenMeta_imply, formulaLenMeta_imply] at this; omega
  have h2 : sequentLenMeta (insert (∼(g 🡒 (α 🡒 β))) Γ₁) ≤ 3 * lg + 4 * la + lb + 3 * lc + 5 := by
    have := sequentLenMeta_insert_le (∼(g 🡒 (α 🡒 β))) Γ₁
    rw [formulaLenMeta_neg, formulaLenMeta_imply, formulaLenMeta_imply] at this; omega
  have h3 : sequentLenMeta (insert g (insert (∼(g 🡒 (α 🡒 β))) Γ₁)) ≤ 4 * lg + 4 * la + lb + 3 * lc + 5 := by
    have := sequentLenMeta_insert_le g (insert (∼(g 🡒 (α 🡒 β))) Γ₁); omega
  have h4 : sequentLenMeta (insert (∼(α 🡒 β)) (insert (∼(g 🡒 (α 🡒 β))) Γ₁)) ≤
      3 * lg + 5 * la + 2 * lb + 3 * lc + 6 := by
    have := sequentLenMeta_insert_le (∼(α 🡒 β)) (insert (∼(g 🡒 (α 🡒 β))) Γ₁)
    rw [formulaLenMeta_neg, formulaLenMeta_imply] at this; omega
  set Γ₂ : Finset (Proposition L) := insert (∼(α 🡒 β)) (insert (∼(g 🡒 (α 🡒 β))) Γ₁)
  have h5 : sequentLenMeta (insert α Γ₂) ≤ 3 * lg + 6 * la + 2 * lb + 3 * lc + 6 := by
    have := sequentLenMeta_insert_le α Γ₂; omega
  have h6 : sequentLenMeta (insert (∼β) Γ₂) ≤ 3 * lg + 5 * la + 3 * lb + 3 * lc + 6 := by
    have := sequentLenMeta_insert_le (∼β) Γ₂
    rw [formulaLenMeta_neg] at this; omega
  set Γ₃ : Finset (Proposition L) := insert (∼β) Γ₂
  have h7 : sequentLenMeta (insert (β 🡒 γ) Γ₃) ≤ 3 * lg + 5 * la + 4 * lb + 4 * lc + 7 := by
    have := sequentLenMeta_insert_le (β 🡒 γ) Γ₃
    rw [formulaLenMeta_imply] at this; omega
  have h8 : sequentLenMeta (insert (∼(β 🡒 γ)) Γ₃) ≤ 3 * lg + 5 * la + 4 * lb + 4 * lc + 7 := by
    have := sequentLenMeta_insert_le (∼(β 🡒 γ)) Γ₃
    rw [formulaLenMeta_neg, formulaLenMeta_imply] at this; omega
  have h9 : sequentLenMeta (insert β (insert (∼(β 🡒 γ)) Γ₃)) ≤ 3 * lg + 5 * la + 5 * lb + 4 * lc + 7 := by
    have := sequentLenMeta_insert_le β (insert (∼(β 🡒 γ)) Γ₃); omega
  have h10 : sequentLenMeta (insert (∼γ) (insert (∼(β 🡒 γ)) Γ₃)) ≤ 3 * lg + 5 * la + 4 * lb + 5 * lc + 7 := by
    have := sequentLenMeta_insert_le (∼γ) (insert (∼(β 🡒 γ)) Γ₃)
    rw [formulaLenMeta_neg] at this; omega
  omega

/-- Syntactic disjunction elimination (case split):
from `T ⟹₂ {α ⋎ β}`, `T ⟹₂ {α 🡒 ψ}`, and `T ⟹₂ {β 🡒 ψ}`, derive `T ⟹₂ {ψ}`. -/
noncomputable def caseSplitDeriv {α β ψ : Proposition L}
    (dOr : T ⟹₂ {α ⋎ β}) (dL : T ⟹₂ {α 🡒 ψ}) (dR : T ⟹₂ {β 🡒 ψ}) :
    T ⟹₂ {ψ} :=
  Derivation2.cut (Γ := {ψ}) (φ := α ⋎ β)
    (Derivation2.wk dOr (by simp))
    (Derivation2.and (φ := ∼α) (ψ := ∼β) (by simp)
      (Derivation2.cut (Γ := insert (∼α) (insert (∼(α ⋎ β)) {ψ})) (φ := α 🡒 ψ)
        (Derivation2.wk dL (by simp))
        (Derivation2.and (φ := α) (ψ := ∼ψ) (by simp [Semiformula.imp_eq])
          (Derivation2.closed _ α (by simp) (by simp))
          (Derivation2.closed _ ψ (by simp) (by simp))))
      (Derivation2.cut (Γ := insert (∼β) (insert (∼(α ⋎ β)) {ψ})) (φ := β 🡒 ψ)
        (Derivation2.wk dR (by simp))
        (Derivation2.and (φ := β) (ψ := ∼ψ) (by simp [Semiformula.imp_eq])
          (Derivation2.closed _ β (by simp) (by simp))
          (Derivation2.closed _ ψ (by simp) (by simp)))))

/-- Exact computable `proofLenMeta` bound for `caseSplitDeriv`. -/
theorem proofLenMeta_caseSplitDeriv {α β ψ : Proposition L}
    (dOr : T ⟹₂ {α ⋎ β}) (dL : T ⟹₂ {α 🡒 ψ}) (dR : T ⟹₂ {β 🡒 ψ}) :
    proofLenMeta (caseSplitDeriv dOr dL dR) ≤
      proofLenMeta dOr + proofLenMeta dL + proofLenMeta dR +
        30 * formulaLenMeta α + 30 * formulaLenMeta β + 30 * formulaLenMeta ψ + 40 := by
  unfold caseSplitDeriv
  simp only [proofLenMeta]
  set la := formulaLenMeta α
  set lb := formulaLenMeta β
  set lp := formulaLenMeta ψ
  have hS : sequentLenMeta ({ψ} : Finset (Proposition L)) = lp := sequentLenMeta_singleton ψ
  have h1 : sequentLenMeta (insert (α ⋎ β) {ψ}) ≤ la + lb + lp + 1 := by
    have := sequentLenMeta_insert_le (α ⋎ β) {ψ}
    rw [formulaLenMeta_or, hS] at this; omega
  have h2 : sequentLenMeta (insert (∼(α ⋎ β)) {ψ}) ≤ la + lb + lp + 1 := by
    have := sequentLenMeta_insert_le (∼(α ⋎ β)) {ψ}
    rw [formulaLenMeta_neg, formulaLenMeta_or, hS] at this; omega
  set ΓL : Finset (Proposition L) := insert (∼α) (insert (∼(α ⋎ β)) {ψ})
  have hL0 : sequentLenMeta ΓL ≤ 2 * la + lb + lp + 1 := by
    have := sequentLenMeta_insert_le (∼α) (insert (∼(α ⋎ β)) {ψ})
    rw [formulaLenMeta_neg] at this
    change sequentLenMeta (insert (∼α) (insert (∼(α ⋎ β)) {ψ})) ≤ _
    omega
  have hL1 : sequentLenMeta (insert (α 🡒 ψ) ΓL) ≤ 3 * la + lb + 2 * lp + 2 := by
    have := sequentLenMeta_insert_le (α 🡒 ψ) ΓL
    rw [formulaLenMeta_imply] at this; omega
  have hL2 : sequentLenMeta (insert (∼(α 🡒 ψ)) ΓL) ≤ 3 * la + lb + 2 * lp + 2 := by
    have := sequentLenMeta_insert_le (∼(α 🡒 ψ)) ΓL
    rw [formulaLenMeta_neg, formulaLenMeta_imply] at this; omega
  have hL3 : sequentLenMeta (insert α (insert (∼(α 🡒 ψ)) ΓL)) ≤ 4 * la + lb + 2 * lp + 2 := by
    have := sequentLenMeta_insert_le α (insert (∼(α 🡒 ψ)) ΓL); omega
  have hL4 : sequentLenMeta (insert (∼ψ) (insert (∼(α 🡒 ψ)) ΓL)) ≤ 3 * la + lb + 3 * lp + 2 := by
    have := sequentLenMeta_insert_le (∼ψ) (insert (∼(α 🡒 ψ)) ΓL)
    rw [formulaLenMeta_neg] at this; omega
  set ΓR : Finset (Proposition L) := insert (∼β) (insert (∼(α ⋎ β)) {ψ})
  have hR0 : sequentLenMeta ΓR ≤ la + 2 * lb + lp + 1 := by
    have := sequentLenMeta_insert_le (∼β) (insert (∼(α ⋎ β)) {ψ})
    rw [formulaLenMeta_neg] at this
    change sequentLenMeta (insert (∼β) (insert (∼(α ⋎ β)) {ψ})) ≤ _
    omega
  have hR1 : sequentLenMeta (insert (β 🡒 ψ) ΓR) ≤ la + 3 * lb + 2 * lp + 2 := by
    have := sequentLenMeta_insert_le (β 🡒 ψ) ΓR
    rw [formulaLenMeta_imply] at this; omega
  have hR2 : sequentLenMeta (insert (∼(β 🡒 ψ)) ΓR) ≤ la + 3 * lb + 2 * lp + 2 := by
    have := sequentLenMeta_insert_le (∼(β 🡒 ψ)) ΓR
    rw [formulaLenMeta_neg, formulaLenMeta_imply] at this; omega
  have hR3 : sequentLenMeta (insert β (insert (∼(β 🡒 ψ)) ΓR)) ≤ la + 4 * lb + 2 * lp + 2 := by
    have := sequentLenMeta_insert_le β (insert (∼(β 🡒 ψ)) ΓR); omega
  have hR4 : sequentLenMeta (insert (∼ψ) (insert (∼(β 🡒 ψ)) ΓR)) ≤ la + 3 * lb + 3 * lp + 2 := by
    have := sequentLenMeta_insert_le (∼ψ) (insert (∼(β 🡒 ψ)) ΓR)
    rw [formulaLenMeta_neg] at this; omega
  omega

/-- Syntactic tautology derivation of `∀¹ (p 🡒 (φ 🡒 p))`. -/
noncomputable def tautKDeriv (p φ : Semisentence L 1) :
    T ⟹₂ {((∀¹ (p 🡒 (φ 🡒 p)) : Sentence L) : Proposition L)} :=
  let pf : Proposition L := Rewriting.free (p : Semiproposition L 1)
  let qf : Proposition L := Rewriting.free (φ : Semiproposition L 1)
  let inner : T ⟹₂ {pf 🡒 (qf 🡒 pf)} :=
    Derivation2.or (Γ := {pf 🡒 (qf 🡒 pf)}) (φ := ∼pf) (ψ := qf 🡒 pf) (by simp [Semiformula.imp_eq]) <|
      Derivation2.or (φ := ∼qf) (ψ := pf) (by simp [Semiformula.imp_eq]) <|
        Derivation2.closed _ pf (by simp) (by simp)
  allIntroDeriv (χ := p 🡒 (φ 🡒 p)) (inner.cast (by simp [pf, qf]))

/-- Computable `proofLenMeta` bound for `tautKDeriv`. -/
def tautK_bound (len_p len_φ : ℕ) : ℕ :=
  20 * len_p + 15 * len_φ + 30

theorem proofLenMeta_tautKDeriv [L.Encodable] [L.LORDefinable] [T.Δ₁] (p φ : Semisentence L 1) :
    proofLenMeta (tautKDeriv (T := T) p φ) ≤
      tautK_bound (formulaLenMeta (p : Semiproposition L 1)) (formulaLenMeta (φ : Semiproposition L 1)) := by
  unfold tautKDeriv tautK_bound
  dsimp only
  refine le_trans (proofLenMeta_allIntroDeriv _) ?_
  rw [proofLenMeta_cast]
  set lp := formulaLenMeta (p : Semiproposition L 1)
  set lq := formulaLenMeta (φ : Semiproposition L 1)
  have hχ : formulaLenMeta (((p 🡒 (φ 🡒 p) : Semisentence L 1) : Semiproposition L 1)) =
      2 * lp + lq + 2 := by
    simp [formulaLenMeta_imply, lp, lq]; omega
  rw [hχ]
  simp only [proofLenMeta]
  set pf : Proposition L := Rewriting.free (p : Semiproposition L 1)
  set qf : Proposition L := Rewriting.free (φ : Semiproposition L 1)
  have hpf : formulaLenMeta pf ≤ lp := formulaLenMeta_free_le p
  have hqf : formulaLenMeta qf ≤ lq := formulaLenMeta_free_le φ
  have hS : sequentLenMeta ({pf 🡒 (qf 🡒 pf)} : Finset (Proposition L)) ≤ 2 * lp + lq + 2 := by
    rw [sequentLenMeta_singleton, formulaLenMeta_imply, formulaLenMeta_imply]; omega
  have h1 : sequentLenMeta (insert (∼pf) (insert (qf 🡒 pf) {pf 🡒 (qf 🡒 pf)})) ≤ 4 * lp + 2 * lq + 3 := by
    have ha := sequentLenMeta_insert_le (∼pf) (insert (qf 🡒 pf) {pf 🡒 (qf 🡒 pf)})
    have hb := sequentLenMeta_insert_le (qf 🡒 pf) {pf 🡒 (qf 🡒 pf)}
    rw [formulaLenMeta_neg] at ha
    rw [formulaLenMeta_imply] at hb
    omega
  have h2 : sequentLenMeta (insert (∼qf) (insert pf (insert (∼pf) (insert (qf 🡒 pf) {pf 🡒 (qf 🡒 pf)})))) ≤
      5 * lp + 3 * lq + 3 := by
    have ha := sequentLenMeta_insert_le (∼qf) (insert pf (insert (∼pf) (insert (qf 🡒 pf) {pf 🡒 (qf 🡒 pf)})))
    have hb := sequentLenMeta_insert_le pf (insert (∼pf) (insert (qf 🡒 pf) {pf 🡒 (qf 🡒 pf)}))
    rw [formulaLenMeta_neg] at ha
    omega
  omega

/-- Syntactic tautology derivation of `∀¹ (φ 🡒 ⊤)`. -/
noncomputable def impVerumDeriv (φ : Semisentence L 1) :
    T ⟹₂ {((∀¹ (φ 🡒 ⊤) : Sentence L) : Proposition L)} :=
  let qf : Proposition L := Rewriting.free (φ : Semiproposition L 1)
  let inner : T ⟹₂ {qf 🡒 ⊤} :=
    Derivation2.or (Γ := {qf 🡒 ⊤}) (φ := ∼qf) (ψ := ⊤) (by simp [Semiformula.imp_eq]) <|
      Derivation2.verum (by simp)
  allIntroDeriv (χ := φ 🡒 ⊤) (inner.cast (by simp [qf]))

/-- Computable `proofLenMeta` bound for `impVerumDeriv`. -/
def impVerum_bound (len_φ : ℕ) : ℕ :=
  8 * len_φ + 20

theorem proofLenMeta_impVerumDeriv [L.Encodable] [L.LORDefinable] [T.Δ₁] (φ : Semisentence L 1) :
    proofLenMeta (impVerumDeriv (T := T) φ) ≤
      impVerum_bound (formulaLenMeta (φ : Semiproposition L 1)) := by
  unfold impVerumDeriv impVerum_bound
  dsimp only
  refine le_trans (proofLenMeta_allIntroDeriv _) ?_
  rw [proofLenMeta_cast]
  set lq := formulaLenMeta (φ : Semiproposition L 1)
  have hχ : formulaLenMeta (((φ 🡒 ⊤ : Semisentence L 1) : Semiproposition L 1)) = lq + 2 := by
    simp [formulaLenMeta_imply, formulaLenMeta_verum, lq]
  rw [hχ]
  simp only [proofLenMeta]
  set qf : Proposition L := Rewriting.free (φ : Semiproposition L 1)
  have hqf : formulaLenMeta qf ≤ lq := formulaLenMeta_free_le φ
  have hS : sequentLenMeta ({qf 🡒 ⊤} : Finset (Proposition L)) ≤ lq + 2 := by
    rw [sequentLenMeta_singleton, formulaLenMeta_imply, formulaLenMeta_verum]; omega
  have h1 : sequentLenMeta (insert (∼qf) (insert ⊤ {qf 🡒 ⊤})) ≤ 2 * lq + 3 := by
    have ha := sequentLenMeta_insert_le (∼qf) (insert ⊤ {qf 🡒 ⊤})
    have hb := sequentLenMeta_insert_le ⊤ {qf 🡒 ⊤}
    rw [formulaLenMeta_neg] at ha
    rw [formulaLenMeta_verum] at hb
    omega
  omega

end SyntacticCombinators

/-! ### 3. `TActLen` syntactic rules (built purely from `Derivation2` combinators above) -/

/-- `TActLen` modus ponens via `cutMP`. -/
theorem tactLen_mp {N₁ N₂ : ℕ} {φ ψ : Sentence LAct}
    (h₁ : TActLen N₁ (φ 🡒 ψ)) (h₂ : TActLen N₂ φ) :
    TActLen (N₁ + N₂ + 5 * formulaLenMeta (φ : Proposition LAct) +
      10 * formulaLenMeta (ψ : Proposition LAct) + 9) ψ := by
  obtain ⟨d₁, hd₁⟩ := derivation_of_tactLen h₁
  obtain ⟨d₂, hd₂⟩ := derivation_of_tactLen h₂
  let d₁' : TAct ⟹₂ {(φ : Proposition LAct) 🡒 (ψ : Proposition LAct)} := d₁.cast (by simp)
  have hlen := proofLenMeta_cutMP d₁' d₂
  rw [proofLenMeta_cast] at hlen
  exact tactLen_of_derivation (cutMP d₁' d₂) (by omega)

/-- `TActLen` universal implication transitivity. -/
theorem tactLen_all_imp_trans {N₁ N₂ : ℕ} {α β γ : Semisentence LAct 1}
    (h₁ : TActLen N₁ (∀¹ (α 🡒 β))) (h₂ : TActLen N₂ (∀¹ (β 🡒 γ))) :
    TActLen (N₁ + N₂ +
      41 * formulaLenMeta (α : Semiproposition LAct 1) +
      41 * formulaLenMeta (β : Semiproposition LAct 1) +
      41 * formulaLenMeta (γ : Semiproposition LAct 1) + 80)
      (∀¹ (α 🡒 γ)) := by
  obtain ⟨d₁, hd₁⟩ := derivation_of_tactLen h₁
  obtain ⟨d₂, hd₂⟩ := derivation_of_tactLen h₂
  let f₁ := (instFreeDeriv d₁).cast (by simp : ({Rewriting.free (((α 🡒 β : Semisentence LAct 1) : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (α : Semiproposition LAct 1) 🡒 Rewriting.free (β : Semiproposition LAct 1)})
  let f₂ := (instFreeDeriv d₂).cast (by simp : ({Rewriting.free (((β 🡒 γ : Semisentence LAct 1) : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (β : Semiproposition LAct 1) 🡒 Rewriting.free (γ : Semiproposition LAct 1)})
  let mid := (impTransDeriv f₁ f₂).cast (by simp : ({Rewriting.free (α : Semiproposition LAct 1) 🡒 Rewriting.free (γ : Semiproposition LAct 1)} : Finset (Proposition LAct)) =
    {Rewriting.free (((α 🡒 γ : Semisentence LAct 1) : Semiproposition LAct 1))})
  let d := allIntroDeriv (χ := α 🡒 γ) mid
  refine tactLen_of_derivation d ?_
  have h0 := proofLenMeta_allIntroDeriv (χ := α 🡒 γ) mid
  have h1 := proofLenMeta_impTransDeriv f₁ f₂
  have h2 := proofLenMeta_instFreeDeriv d₁
  have h3 := proofLenMeta_instFreeDeriv d₂
  dsimp only [mid, f₁, f₂] at h0 h1
  rw [proofLenMeta_cast] at h0
  rw [proofLenMeta_cast, proofLenMeta_cast] at h1
  have hfa := formulaLenMeta_free_le α
  have hfb := formulaLenMeta_free_le β
  have hfc := formulaLenMeta_free_le γ
  have hab : formulaLenMeta (((α 🡒 β : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (α : Semiproposition LAct 1) + formulaLenMeta (β : Semiproposition LAct 1) + 1 := by
    simp [formulaLenMeta_imply]
  have hbc : formulaLenMeta (((β 🡒 γ : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (β : Semiproposition LAct 1) + formulaLenMeta (γ : Semiproposition LAct 1) + 1 := by
    simp [formulaLenMeta_imply]
  have hac : formulaLenMeta (((α 🡒 γ : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (α : Semiproposition LAct 1) + formulaLenMeta (γ : Semiproposition LAct 1) + 1 := by
    simp [formulaLenMeta_imply]
  rw [hab] at h2; rw [hbc] at h3; rw [hac] at h0
  dsimp only [d, mid, f₁, f₂] at h0 ⊢
  omega

/-- `TActLen` universal guarded implication transitivity. -/
theorem tactLen_all_guard_imp_trans {N₁ N₂ : ℕ} {g α β γ : Semisentence LAct 1}
    (h₁ : TActLen N₁ (∀¹ (g 🡒 (α 🡒 β)))) (h₂ : TActLen N₂ (∀¹ (β 🡒 γ))) :
    TActLen (N₁ + N₂ +
      61 * formulaLenMeta (g : Semiproposition LAct 1) +
      81 * formulaLenMeta (α : Semiproposition LAct 1) +
      56 * formulaLenMeta (β : Semiproposition LAct 1) +
      71 * formulaLenMeta (γ : Semiproposition LAct 1) + 146)
      (∀¹ (g 🡒 (α 🡒 γ))) := by
  obtain ⟨d₁, hd₁⟩ := derivation_of_tactLen h₁
  obtain ⟨d₂, hd₂⟩ := derivation_of_tactLen h₂
  let f₁ := (instFreeDeriv d₁).cast (by simp : ({Rewriting.free (((g 🡒 (α 🡒 β) : Semisentence LAct 1) : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (g : Semiproposition LAct 1) 🡒 (Rewriting.free (α : Semiproposition LAct 1) 🡒 Rewriting.free (β : Semiproposition LAct 1))})
  let f₂ := (instFreeDeriv d₂).cast (by simp : ({Rewriting.free (((β 🡒 γ : Semisentence LAct 1) : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (β : Semiproposition LAct 1) 🡒 Rewriting.free (γ : Semiproposition LAct 1)})
  let mid := (guardImpTransDeriv f₁ f₂).cast (by simp : ({Rewriting.free (g : Semiproposition LAct 1) 🡒 (Rewriting.free (α : Semiproposition LAct 1) 🡒 Rewriting.free (γ : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (((g 🡒 (α 🡒 γ) : Semisentence LAct 1) : Semiproposition LAct 1))})
  let d := allIntroDeriv (χ := g 🡒 (α 🡒 γ)) mid
  refine tactLen_of_derivation d ?_
  have h0 := proofLenMeta_allIntroDeriv (χ := g 🡒 (α 🡒 γ)) mid
  have h1 := proofLenMeta_guardImpTransDeriv f₁ f₂
  have h2 := proofLenMeta_instFreeDeriv d₁
  have h3 := proofLenMeta_instFreeDeriv d₂
  dsimp only [mid, f₁, f₂] at h0 h1
  rw [proofLenMeta_cast] at h0
  rw [proofLenMeta_cast, proofLenMeta_cast] at h1
  have hfg := formulaLenMeta_free_le g
  have hfa := formulaLenMeta_free_le α
  have hfb := formulaLenMeta_free_le β
  have hfc := formulaLenMeta_free_le γ
  have h1len : formulaLenMeta (((g 🡒 (α 🡒 β) : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (g : Semiproposition LAct 1) + formulaLenMeta (α : Semiproposition LAct 1) +
      formulaLenMeta (β : Semiproposition LAct 1) + 2 := by
    simp [formulaLenMeta_imply]; omega
  have h2len : formulaLenMeta (((β 🡒 γ : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (β : Semiproposition LAct 1) + formulaLenMeta (γ : Semiproposition LAct 1) + 1 := by
    simp [formulaLenMeta_imply]
  have h3len : formulaLenMeta (((g 🡒 (α 🡒 γ) : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (g : Semiproposition LAct 1) + formulaLenMeta (α : Semiproposition LAct 1) +
      formulaLenMeta (γ : Semiproposition LAct 1) + 2 := by
    simp [formulaLenMeta_imply]; omega
  rw [h1len] at h2; rw [h2len] at h3; rw [h3len] at h0
  dsimp only [d, mid, f₁, f₂] at h0 ⊢
  omega

/-- `TActLen` universal case split from `∀¹ (α ⋎ β)`, `∀¹ (α 🡒 ψ)`, `∀¹ (β 🡒 ψ)`. -/
theorem tactLen_all_case_split {N_or N_L N_R : ℕ} {α β ψ : Semisentence LAct 1}
    (hOr : TActLen N_or (∀¹ (α ⋎ β)))
    (hL : TActLen N_L (∀¹ (α 🡒 ψ)))
    (hR : TActLen N_R (∀¹ (β 🡒 ψ))) :
    TActLen (N_or + N_L + N_R +
      46 * formulaLenMeta (α : Semiproposition LAct 1) +
      46 * formulaLenMeta (β : Semiproposition LAct 1) +
      49 * formulaLenMeta (ψ : Semiproposition LAct 1) + 101)
      (∀¹ ψ) := by
  obtain ⟨dOr, hdOr⟩ := derivation_of_tactLen hOr
  obtain ⟨dL, hdL⟩ := derivation_of_tactLen hL
  obtain ⟨dR, hdR⟩ := derivation_of_tactLen hR
  let fOr := (instFreeDeriv dOr).cast (by simp : ({Rewriting.free (((α ⋎ β : Semisentence LAct 1) : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (α : Semiproposition LAct 1) ⋎ Rewriting.free (β : Semiproposition LAct 1)})
  let fL := (instFreeDeriv dL).cast (by simp : ({Rewriting.free (((α 🡒 ψ : Semisentence LAct 1) : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (α : Semiproposition LAct 1) 🡒 Rewriting.free (ψ : Semiproposition LAct 1)})
  let fR := (instFreeDeriv dR).cast (by simp : ({Rewriting.free (((β 🡒 ψ : Semisentence LAct 1) : Semiproposition LAct 1))} : Finset (Proposition LAct)) =
    {Rewriting.free (β : Semiproposition LAct 1) 🡒 Rewriting.free (ψ : Semiproposition LAct 1)})
  let d := allIntroDeriv (χ := ψ) (caseSplitDeriv fOr fL fR)
  refine tactLen_of_derivation d ?_
  have h0 := proofLenMeta_allIntroDeriv (χ := ψ) (caseSplitDeriv fOr fL fR)
  have h1 := proofLenMeta_caseSplitDeriv fOr fL fR
  have h2 := proofLenMeta_instFreeDeriv dOr
  have h3 := proofLenMeta_instFreeDeriv dL
  have h4 := proofLenMeta_instFreeDeriv dR
  dsimp only [fOr, fL, fR] at h1
  rw [proofLenMeta_cast, proofLenMeta_cast, proofLenMeta_cast] at h1
  have hfa := formulaLenMeta_free_le α
  have hfb := formulaLenMeta_free_le β
  have hfp := formulaLenMeta_free_le ψ
  have hor : formulaLenMeta (((α ⋎ β : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (α : Semiproposition LAct 1) + formulaLenMeta (β : Semiproposition LAct 1) + 1 := by
    simp [formulaLenMeta_or]
  have hlp : formulaLenMeta (((α 🡒 ψ : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (α : Semiproposition LAct 1) + formulaLenMeta (ψ : Semiproposition LAct 1) + 1 := by
    simp [formulaLenMeta_imply]
  have hrp : formulaLenMeta (((β 🡒 ψ : Semisentence LAct 1) : Semiproposition LAct 1)) =
      formulaLenMeta (β : Semiproposition LAct 1) + formulaLenMeta (ψ : Semiproposition LAct 1) + 1 := by
    simp [formulaLenMeta_imply]
  rw [hor] at h2; rw [hlp] at h3; rw [hrp] at h4
  dsimp only [d, fOr, fL, fR] at h0 ⊢
  omega

/-- Pure computable `Nat` bound for `∀¹ (chi1 p fG)`. -/
def N1_chi1_bound (len_p len_boxF : ℕ) : ℕ :=
  tautK_bound len_p len_boxF

/-- Explicit syntactic proof of `∀¹ (chi1 p fG)` with computable length bound. -/
theorem tactLen_chi1 (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2) :
    TActLen
      (N1_chi1_bound
        (formulaLenMeta (p : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1)))
      (∀¹ (chi1 p fG)) :=
  tactLen_of_derivation (tautKDeriv p (BoxAt fG p)) (proofLenMeta_tautKDeriv p (BoxAt fG p))

/-! ### 4. Four-rule Payor arithmetic bridge sentences (pure `PA ⊆ TAct`, zero `TAct_complete_of_readings`) -/

/-- Pure `ℒₒᵣ` arithmetic version of `BoxAt F χ` (before embedding into `LAct`). -/
noncomputable def boxAtArith (F : 𝚺₁.Semisentence 2) (χ : Semisentence LAct 1) : Semisentence ℒₒᵣ 1 :=
  boxCoreAt F ⇜ ![(⌜χ⌝ : ArithmeticSemiterm Empty 1), #0]

lemma lMap_emb_boxAtArith (F : 𝚺₁.Semisentence 2) (χ : Semisentence LAct 1) :
    Semiformula.lMap emb (boxAtArith F χ) = BoxAt F χ := by
  unfold boxAtArith BoxAt boxCoreAtA
  rw [Semiformula.lMap_subst]
  congr 1
  funext i; fin_cases i <;> rfl

lemma eval_boxAtArith_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (F : 𝚺₁.Semisentence 2) (χ : Semisentence LAct 1) (k : V) :
    Semiformula.Eval (s := standardModel V) ![k] Empty.elim (boxAtArith F χ) ↔
      ∃ a : V, F.val.Evalb (M := V) ![a, k] ∧ LenBoxUnbounded TAct a (instB (⌜χ⌝ : V) k) := by
  unfold boxAtArith
  rw [Semiformula.eval_substs]
  have hv : (Semiterm.val (s := standardModel V) ![k] Empty.elim ∘
      ![(⌜χ⌝ : ArithmeticSemiterm Empty 1), #0] : Fin 2 → V) = ![(⌜χ⌝ : V), k] := by
    funext i; fin_cases i <;> simp
  rw [hv]
  simp [boxCoreAt, bewB]

/-- Step 1 pure-arithmetic four-rule Payor bridge sentence:
`Tot(gG) → C1(fG, gG, b₁, K₁) → ∀ k, (K₁ < k → □_{f(k)} p(k) → □_{g(k)} ψ(k))`. -/
noncomputable def payorStep1Arith (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ) : ArithmeticSentence :=
  totalSent gG 🡒
    (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁ 🡒
      ∀¹ (ltF (↑K₁) #0 🡒 (boxAtArith fG p 🡒 boxAtArith gG (psiM p fG))))

/-- Step 1 embedded in `LAct`. -/
noncomputable def payorStep1Sent (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ) : Sentence LAct :=
  Semiformula.lMap emb (totalSent gG) 🡒
    (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) 🡒
      ∀¹ (ltF (↑K₁) #0 🡒 (BoxAt fG p 🡒 BoxAt gG (psiM p fG))))

lemma lMap_emb_payorStep1Arith (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ) :
    Semiformula.lMap emb (payorStep1Arith p fG gG N₁ K₁) = payorStep1Sent p fG gG N₁ K₁ := by
  unfold payorStep1Arith payorStep1Sent
  simp [lMap_emb_ltF, lMap_emb_numeral, lMap_emb_boxAtArith]

/-- Step 2 pure-arithmetic four-rule Payor guard bridge sentence:
`Tot(gG) → C2(gG, N₅, b₂(ψ), K₂) → ∀ k, (K₂ < k → □_{g(k)} ψ(k))`. -/
noncomputable def payorStep2Arith (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₅ K₂ : ℕ) : ArithmeticSentence :=
  totalSent gG 🡒
    (certC2 gG N₅ (b₂ (psiM p fG)) K₂ 🡒
      ∀¹ (ltF (↑K₂) #0 🡒 boxAtArith gG (psiM p fG)))

/-- Step 2 embedded in `LAct`. -/
noncomputable def payorStep2Sent (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₅ K₂ : ℕ) : Sentence LAct :=
  Semiformula.lMap emb (totalSent gG) 🡒
    (Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂) 🡒
      ∀¹ (ltF (↑K₂) #0 🡒 BoxAt gG (psiM p fG)))

lemma lMap_emb_payorStep2Arith (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₅ K₂ : ℕ) :
    Semiformula.lMap emb (payorStep2Arith p fG gG N₅ K₂) = payorStep2Sent p fG gG N₅ K₂ := by
  unfold payorStep2Arith payorStep2Sent
  simp [lMap_emb_ltF, lMap_emb_numeral, lMap_emb_boxAtArith]

/-- Dichotomy sentence `∀ k, k ≤ K₁ ∨ K₁ < k`. -/
def dichotArith (K₁ : ℕ) : ArithmeticSentence :=
  ∀¹ (leF #0 (↑K₁) ⋎ ltF (↑K₁) #0)

def dichotSent (K₁ : ℕ) : Sentence LAct :=
  ∀¹ (leF #0 (↑K₁) ⋎ ltF (↑K₁) #0)

lemma lMap_emb_dichotArith (K₁ : ℕ) :
    Semiformula.lMap emb (dichotArith K₁) = dichotSent K₁ := by
  unfold dichotArith dichotSent
  simp [lMap_emb_leF, lMap_emb_ltF, lMap_emb_numeral]

/-- Helper: external bounded necessitation at `V` (Σ₁ upward transfer of `TActLen N σ`).
Clean-room; avoids importing `Prep.lean`. -/
lemma external_bounded_nec_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (N : ℕ) (σ : Sentence LAct) (h : TActLen N σ) :
    LenBoxUnbounded TAct (N : V) (⌜σ⌝ : V) := by
  have h1 : (lenBoxUnboundedDef TAct).val.Evalb (M := ℕ) ![N, (⌜σ⌝ : ℕ)] :=
    ((LenBoxUnbounded.defined (V := ℕ) TAct).df _).mpr h
  have h2 := sigmaOne_upward_absolute V (lenBoxUnboundedDef TAct) ![N, (⌜σ⌝ : ℕ)] h1
  have e : (Nat.cast ∘ ![N, (⌜σ⌝ : ℕ)] : Fin 2 → V) = ![(N : V), (⌜σ⌝ : V)] := by
    funext i; fin_cases i
    · rfl
    · exact Sentence.coe_quote_eq_quote σ
  rw [e] at h2
  exact ((LenBoxUnbounded.defined (V := V) TAct).df _).mp h2

/-- Clean-room helper: `instB (⌜φ 🡒 ψ⌝) k = imp (instB ⌜φ⌝ k) (instB ⌜ψ⌝ k)`. -/
lemma instB_quote_imp_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (φ ψ : Semisentence LAct 1) (k : V) :
    instB (⌜(φ 🡒 ψ : Semisentence LAct 1)⌝ : V) k =
      Bootstrapping.imp LAct (instB (⌜φ⌝ : V) k) (instB (⌜ψ⌝ : V) k) := by
  have hq : (⌜(φ 🡒 ψ : Semisentence LAct 1)⌝ : V) = Bootstrapping.imp LAct (⌜φ⌝ : V) (⌜ψ⌝ : V) := by
    rw [Sentence.quote_def, Sentence.quote_def, Sentence.quote_def,
      Semiformula.quote_def, Semiformula.quote_def, Semiformula.quote_def]
    simp
  rw [hq]
  have hφ : IsSemiformula LAct 1 (⌜φ⌝ : V) := by rw [Sentence.quote_def]; simp
  have hψ : IsSemiformula LAct 1 (⌜ψ⌝ : V) := by rw [Sentence.quote_def]; simp
  unfold Bootstrapping.imp
  have h1 : instB (neg LAct (⌜φ⌝ : V) ^⋎ (⌜ψ⌝ : V)) k =
      instB (neg LAct (⌜φ⌝ : V)) k ^⋎ instB (⌜ψ⌝ : V) k :=
    substs_or hφ.isUFormula.neg hψ.isUFormula
  rw [h1, instB_eq_substs1, instB_eq_substs1, substs1_neg_code hφ (binNumeral_term_LAct k),
    ← instB_eq_substs1]

/-- Clean-room helper: `IsFormula LAct (instB (⌜φ⌝ : V) k)`. -/
lemma isFormula_instB_quote_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (φ : Semisentence LAct 1) (k : V) :
    IsFormula LAct (instB (⌜φ⌝ : V) k) :=
  isSemiformula_instB (by rw [Sentence.quote_def]; simp) k

/-- Clean-room helper: `formulaLen LAct (⌜φ⌝ : V) = (formulaLenMeta φ : V)`. -/
lemma formulaLen_quote_semisentence_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (φ : Semisentence LAct 1) :
    formulaLen LAct (⌜φ⌝ : V) = (formulaLenMeta (φ : Semiproposition LAct 1) : V) := by
  rw [Sentence.quote_def]
  exact formulaLen_quote (V := V) (φ : Semiproposition LAct 1)

/-- **Four-rule Payor Step 1 provable in `TAct`** (using ONLY external bounded necessitation,
quantifier distribution, implication distribution, and provable monotonicity). -/
theorem tact_proves_payorStep1 (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ) (hN₁ : TActLen N₁ (∀¹ (chi1 p fG))) :
    TAct ⊢ payorStep1Sent p fG gG N₁ K₁ := by
  rw [← lMap_emb_payorStep1Arith]
  apply tact_proves_lMap_emb
  refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  let ψ : Semisentence LAct 1 := psiM p fG
  let χ₁ : Semisentence LAct 1 := chi1 p fG
  simp [payorStep1Arith, models_iff, eval_boxAtArith_iff, totalSent, certC1, ltF, numeral_eq_natCast]
  intro hTotG hC1 k hK₁ u hu hBoxU
  -- Rule 1: External bounded necessitation on ∀¹ χ₁
  have hN₁V : LenBoxUnbounded TAct (N₁ : V) (^∀ (⌜χ₁⌝ : V)) := by
    rw [← quote_all_sentence (V := V) χ₁]
    exact external_bounded_nec_V N₁ (∀¹ χ₁) hN₁
  -- Rule 2: Quantifier distribution at k
  have hχ₁_sf : IsSemiformula LAct 1 (⌜χ₁⌝ : V) := by rw [Sentence.quote_def]; simp
  have hQD := lenBoxUnbounded_instB_V' hχ₁_sf hN₁V (k := k)
  rw [formulaLen_quote_semisentence_V χ₁] at hQD
  have hQD' : LenBoxUnbounded TAct
      ((N₁ : V) + (8 * (formulaLenMeta (χ₁ : Semiproposition LAct 1) : V) + 8) *
        (termLen LAct (binNumeral k) + 1))
      (Bootstrapping.imp LAct (instB (⌜p⌝ : V) k) (instB (⌜ψ⌝ : V) k)) := by
    rw [← instB_quote_imp_V p ψ k]
    exact lenBoxUnbounded_mono_V
      (qd_overhead_le (N₁ : V) (formulaLenMeta (χ₁ : Semiproposition LAct 1) : V)
        (termLen LAct (binNumeral k)))
      hQD
  -- Rule 3: Implication distribution (cut) with hBoxU
  have hCut := lenBoxUnbounded_cut_V_TAct _ _ _ _
    (isFormula_instB_quote_V p k) (isFormula_instB_quote_V ψ k) hQD' hBoxU
  -- Linear length domination using b₁
  have hlen_p : formulaLen LAct (instB (⌜p⌝ : V) k) ≤
      (formulaLenMeta (p : Semiproposition LAct 1) : V) * termLen LAct (binNumeral k) := by
    have h1 := formulaLen_instB_le (by rw [Sentence.quote_def]; simp : IsSemiformula LAct 1 (⌜p⌝ : V)) k
    rwa [formulaLen_quote_semisentence_V p] at h1
  have hlen_ψ : formulaLen LAct (instB (⌜ψ⌝ : V) k) ≤
      (formulaLenMeta (ψ : Semiproposition LAct 1) : V) * termLen LAct (binNumeral k) := by
    have h1 := formulaLen_instB_le (by rw [Sentence.quote_def]; simp : IsSemiformula LAct 1 (⌜ψ⌝ : V)) k
    rwa [formulaLen_quote_semisentence_V ψ] at h1
  have hCut_le :
      ((N₁ : V) + (8 * (formulaLenMeta (χ₁ : Semiproposition LAct 1) : V) + 8) *
        (termLen LAct (binNumeral k) + 1)) + u +
      10 * (formulaLen LAct (instB (⌜p⌝ : V) k) + formulaLen LAct (instB (⌜ψ⌝ : V) k)) + 9 ≤
      u + ((b₁ N₁ p ψ : ℕ) : V) * (termLen LAct (binNumeral k) + 1) := by
    set cχ : V := (formulaLenMeta (χ₁ : Semiproposition LAct 1) : V)
    set cp : V := (formulaLenMeta (p : Semiproposition LAct 1) : V)
    set cψ : V := (formulaLenMeta (ψ : Semiproposition LAct 1) : V)
    set L : V := termLen LAct (binNumeral k)
    have h1 : 10 * (formulaLen LAct (instB (⌜p⌝ : V) k) + formulaLen LAct (instB (⌜ψ⌝ : V) k)) ≤
        10 * (cp * L + cψ * L) :=
      mul_le_mul_of_nonneg_left (add_le_add hlen_p hlen_ψ) zero_le
    have h2 :
        ((N₁ : V) + (8 * cχ + 8) * (L + 1)) + u + 10 * (cp * L + cψ * L) + 9 ≤
        u + ((b₁ N₁ p ψ : ℕ) : V) * (L + 1) := by
      have hb1 : ((b₁ N₁ p ψ : ℕ) : V) = (N₁ : V) + 8 * cχ + 10 * (cp + cψ) + 17 := by
        unfold b₁ b₁_nat; push_cast; rfl
      rw [hb1]
      have hid :
          u + ((N₁ : V) + 8 * cχ + 10 * (cp + cψ) + 17) * (L + 1) =
          (((N₁ : V) + (8 * cχ + 8) * (L + 1)) + u + 10 * (cp * L + cψ * L) + 9) +
          ((N₁ : V) * L + 10 * (cp + cψ) + 9 * L) := by
        ring
      rw [hid]
      exact le_self_add
    exact le_trans (add_le_add_left (add_le_add_right h1 _) 9) h2
  -- Rule 4: Provable monotonicity + Totality of gG + Certificate (C1)
  obtain ⟨v, hv⟩ := hTotG k
  have hbound : u + ((b₁ N₁ p ψ : ℕ) : V) * (termLen LAct (binNumeral k) + 1) ≤ v :=
    hC1 k hK₁ u hu v hv
  exact ⟨v, hv, lenBoxUnbounded_mono_V (le_trans hCut_le hbound) hCut⟩

/-- **Four-rule Payor Step 2 provable in `TAct`** (using ONLY external bounded necessitation,
quantifier distribution, and provable monotonicity). -/
theorem tact_proves_payorStep2 (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₅ K₂ : ℕ) (hN₅ : TActLen N₅ (∀¹ (psiM p fG))) :
    TAct ⊢ payorStep2Sent p fG gG N₅ K₂ := by
  rw [← lMap_emb_payorStep2Arith]
  apply tact_proves_lMap_emb
  refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  let ψ : Semisentence LAct 1 := psiM p fG
  simp [payorStep2Arith, models_iff, eval_boxAtArith_iff, totalSent, certC2, ltF, numeral_eq_natCast]
  intro hTotG hC2 k hK₂
  -- Rule 1: External bounded necessitation on ∀¹ ψ
  have hN₅V : LenBoxUnbounded TAct (N₅ : V) (^∀ (⌜ψ⌝ : V)) := by
    rw [← quote_all_sentence (V := V) ψ]
    exact external_bounded_nec_V N₅ (∀¹ ψ) hN₅
  -- Rule 2: Quantifier distribution at k
  have hψ_sf : IsSemiformula LAct 1 (⌜ψ⌝ : V) := by rw [Sentence.quote_def]; simp
  have hQD := lenBoxUnbounded_instB_V' hψ_sf hN₅V (k := k)
  rw [formulaLen_quote_semisentence_V ψ] at hQD
  have hQD' : LenBoxUnbounded TAct
      ((N₅ : V) + ((b₂ ψ : ℕ) : V) * (termLen LAct (binNumeral k) + 1))
      (instB (⌜ψ⌝ : V) k) := by
    have hb₂ : ((b₂ ψ : ℕ) : V) = 8 * (formulaLenMeta (ψ : Semiproposition LAct 1) : V) + 8 := by
      unfold b₂ b₂_nat; push_cast; rfl
    rw [hb₂]
    exact lenBoxUnbounded_mono_V
      (qd_overhead_le (N₅ : V) (formulaLenMeta (ψ : Semiproposition LAct 1) : V)
        (termLen LAct (binNumeral k)))
      hQD
  -- Rule 4: Provable monotonicity + Totality of gG + Certificate (C2)
  obtain ⟨v, hv⟩ := hTotG k
  have hbound : (N₅ : V) + ((b₂ ψ : ℕ) : V) * (termLen LAct (binNumeral k) + 1) ≤ v :=
    hC2 k hK₂ v hv
  exact ⟨v, hv, lenBoxUnbounded_mono_V hbound hQD'⟩

/-- Dichotomy `∀ k, k ≤ K₁ ∨ K₁ < k` is provable in `TAct`. -/
theorem tact_proves_dichot (K₁ : ℕ) : TAct ⊢ dichotSent K₁ := by
  rw [← lMap_emb_dichotArith]
  apply tact_proves_lMap_emb
  refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
  simp [dichotArith, models_iff, leF, ltF, numeral_eq_natCast]
  intro k
  rcases le_or_gt k (K₁ : V) with h | h
  · left
    rcases eq_or_lt_of_le h with heq | hlt
    · left; exact heq
    · right; exact hlt
  · right; exact h

/-- Clean-room conversion of a `TAct ⊢ σ` theorem to `∃ N, TActLen N σ` via `Derivation2`
(does NOT call `Prep.lenBoxUnbounded_of_proof`). -/
theorem exists_tactLen_of_provable {σ : Sentence LAct} (h : TAct ⊢ σ) :
    ∃ N : ℕ, TActLen N σ := by
  obtain ⟨b⟩ := h
  exact ⟨proofLenMeta (Theory.Proof.toProof2 b),
    tactLen_of_derivation (Theory.Proof.toProof2 b) le_rfl⟩
/-- Every internal `TAct`-derivation has `proofLen ≥ 1` (clean-room proof via `ProofLenGraph.case_iff`,
without importing `ArithS.Necessitation`). -/
lemma one_le_proofLen_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {d : V} (hd : Derivation TAct d) : (1 : V) ≤ proofLen TAct d := by
  have hg : ProofLenGraph LAct d (proofLen TAct d) := proofLen_graph hd
  generalize hn : proofLen TAct d = n at hg ⊢
  rcases ProofLenGraph.case_iff.mp hg with
    ⟨_, _, _, rfl⟩ |
    ⟨_, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ <;>
    exact le_add_of_nonneg_left zero_le

/-- No formula has a `TAct`-proof of length `≤ 0` inside any model of `IΣ₁`. -/
lemma not_lenBoxUnbounded_zero_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (φ : V) : ¬ LenBoxUnbounded TAct (0 : V) φ := by
  rintro ⟨d, hd, hle⟩
  have h1 : (1 : V) ≤ proofLen TAct d := one_le_proofLen_V hd.2
  exact not_lt_of_ge (le_trans h1 hle) Arithmetic.zero_lt_one


/-- Clean-room proof that `TAct` contains all equality axioms of `LAct` (`𝗘𝗤 LAct ⪯ TAct`).
All `LAct` relations and non-nullary functions come from `ℒₒᵣ` (whose equality axioms are in `PA ⊆ TAct`);
the two extra constants `c_C, c_D` are 0-ary, so their function-congruence axiom is just reflexivity. -/
private lemma tact_proves_eqAxiom : ∀ {σ}, σ ∈ 𝗘𝗤 LAct → TAct ⊢ σ := by
  intro σ hσ
  have hPA_eq : ∀ {τ : Sentence ℒₒᵣ}, τ ∈ 𝗘𝗤 ℒₒᵣ → TAct ⊢ Semiformula.lMap emb τ := fun hτ ↦
    tact_proves_lMap_emb (Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ by
      have : V↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := inferInstance
      exact Semantics.modelsSet_iff.mp this hτ)
  have hmap_eq : ∀ {n} (t₁ t₂ : Semiterm ℒₒᵣ Empty n),
      Semiformula.lMap emb (“!!t₁ = !!t₂” : Semiformula ℒₒᵣ Empty n) =
      (“!!(Semiterm.lMap emb t₁) = !!(Semiterm.lMap emb t₂)” : Semiformula LAct Empty n) := by
    intro n t₁ t₂
    rw [Semiformula.Operator.operator, Semiformula.Operator.operator, Semiformula.lMap_subst]
    simp [Semiformula.Operator.Eq.sentence_eq, Semiformula.lMap_rel, emb]
    funext i; rfl
  cases hσ with
  | refl =>
    have h := hPA_eq Theory.eqAxiom.refl
    refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
    have H := Semantics.consequence_iff.mp (Theory.Proof.sound h) hs
    simpa [Theory.Eq.refl, hmap_eq, emb] using H
  | symm =>
    have h := hPA_eq Theory.eqAxiom.symm
    refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
    have H := Semantics.consequence_iff.mp (Theory.Proof.sound h) hs
    simpa [Theory.Eq.symm, hmap_eq, emb] using H
  | trans =>
    have h := hPA_eq Theory.eqAxiom.trans
    refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
    have H := Semantics.consequence_iff.mp (Theory.Proof.sound h) hs
    simpa [Theory.Eq.trans, hmap_eq, emb] using H
  | funcExt f =>
    cases f with
    | inl f =>
      have h := hPA_eq (Theory.eqAxiom.funcExt f)
      refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
      have H := Semantics.consequence_iff.mp (Theory.Proof.sound h) hs
      have hf_eq : emb.func f = (Sum.inl f : LAct.Func _) := rfl
      simpa [Theory.Eq.funcExt, hmap_eq, Semiterm.lMap_func, hf_eq, Function.comp_def] using H
    | inr f =>
      have h0 : ∀ (f0 : LAct.Func 0), TAct ⊢ Theory.Eq.funcExt f0 := fun f0 ↦ by
        have h := hPA_eq Theory.eqAxiom.refl
        refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
        have H := Semantics.consequence_iff.mp (Theory.Proof.sound h) hs
        rw [Theory.Eq.refl, Semiformula.lMap_all, hmap_eq] at H
        change Semiformula.Eval (s := s.struc) ![] Empty.elim (“∀¹ #0 = #0”) at H
        change Semiformula.Eval (s := s.struc) ![] Empty.elim (Theory.Eq.funcExt f0)
        simp only [Theory.Eq.funcExt]
        simp only [Semiformula.eval_all, Semiformula.eval_operator] at H
        have H' : ∀ x : s.Dom, Semiformula.Operator.val (s := s.struc) ![x, x] op(=) := by
          simpa using H
        have hgoal := H' (s.struc.func f0 ![])
        simp [Function.comp_def, Matrix.empty_eq]
        convert hgoal using 1
        funext i; fin_cases i <;> simp [Semiterm.val_func, Matrix.empty_eq]
      cases f with
      | const a => exact h0 (Sum.inr (Language.Constant.Func.const a))
  | relExt r =>
    cases r with
    | inl r =>
      have h := hPA_eq (Theory.eqAxiom.relExt r)
      refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
      have H := Semantics.consequence_iff.mp (Theory.Proof.sound h) hs
      have hr_eq : emb.rel r = (Sum.inl r : LAct.Rel _) := rfl
      simpa [Theory.Eq.relExt, hmap_eq, hr_eq, Function.comp_def] using H
    | inr e => exact PEmpty.elim e

private noncomputable instance tact_eq_weaker : 𝗘𝗤 LAct ⪯ TAct :=
  Entailment.WeakerThan.ofAxm! fun hφ ↦ tact_proves_eqAxiom hφ

/-- **Unconditional finite-case reflection (`F2`):**
For EVERY predicate `p`, EVERY `TAct`-representable budget `fG` (`Rep fG`), and EVERY `m : ℕ`,
`TAct ⊢ psiM p fG /[↑m]`. Proved via `ProperBound.lenBoxUnbounded_iff_lenBox` and Δ₁-ness of
`LenBox TAct` (`BewV.LenBox.defined`): either `p(m)` has a `TAct`-proof of length `≤ f(m)`
(so `TAct ⊢ p(m)`), or it does not (a true Δ₁ = Σ₁ fact, hence provable in `PA ⊆ TAct`, giving
`TAct ⊢ ¬ BoxAt fG p (m)`). -/
theorem tact_proves_psi_at_nat (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2)
    (hf : Rep fG) (m : ℕ) :
    TAct ⊢ ((psiM p fG : Semisentence LAct 1)/[↑m] : Sentence LAct) := by
  have hTotNat : ℕ↓[ℒₒᵣ] ⊧ totalSent fG := by
    have h1 : ℕ↓[LAct] ⊧ Semiformula.lMap emb (totalSent fG) :=
      Semantics.consequence_iff.mp (Theory.Proof.sound hf.1) models_TAct
    exact (models_lMap_emb (totalSent fG)).mp h1
  have hTotNat' : ∀ k : ℕ, ∃ y : ℕ, fG.val.Evalb (M := ℕ) ![y, k] := by
    have hT := hTotNat
    simp [totalSent, models_iff] at hT
    intro k
    exact hT k
  obtain ⟨y, hy⟩ := hTotNat' m
  by_cases hBox : LenBoxUnbounded TAct (y : ℕ) (instB (⌜p⌝ : ℕ) m)
  · -- Case 1: TAct ⊢_{≤ y} p(binNumeralMeta m), hence TAct ⊢ p(↑m), hence TAct ⊢ ψ(↑m)
    have hq : instB (⌜p⌝ : ℕ) m = ⌜(p/[Semiterm.lMap emb (binNumeralMeta m)] : Sentence LAct)⌝ := by
      simpa using quote_instB (V := ℕ) p m
    rw [hq] at hBox
    have hpm_bin : TAct ⊢ (p/[Semiterm.lMap emb (binNumeralMeta m)] : Sentence LAct) :=
      TActLen.provable (N := y) hBox
    have hpm : TAct ⊢ (p/[↑m] : Sentence LAct) := by
      have hpa_eq : TAct ⊢ Semiformula.lMap emb
          (Semiformula.rel Language.Eq.eq ![binNumeralMeta m, (↑m : ClosedSemiterm ℒₒᵣ 0)] : Sentence ℒₒᵣ) := by
        apply tact_proves_lMap_emb
        refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
        simp [models_iff, val_binNumeralMeta_M, numeral_eq_natCast]
      refine Theory.Proof.complete_on_eq_models _ fun (M : Type) _ _ _ hM ↦ ?_
      have hbin_sat : M↓[LAct] ⊧ (p/[Semiterm.lMap emb (binNumeralMeta m)] : Sentence LAct) :=
        Semantics.consequence_iff.mp (Theory.Proof.sound hpm_bin) hM
      have heq_sat : M↓[LAct] ⊧ Semiformula.lMap emb
          (Semiformula.rel Language.Eq.eq ![binNumeralMeta m, (↑m : ClosedSemiterm ℒₒᵣ 0)] : Sentence ℒₒᵣ) :=
        Semantics.consequence_iff.mp (Theory.Proof.sound hpa_eq) hM
      have heq_val : Semiterm.val (L := LAct) (M := M) ![] Empty.elim (Semiterm.lMap emb (binNumeralMeta m)) =
          Semiterm.val (L := LAct) (M := M) ![] Empty.elim (↑m : ClosedSemiterm LAct 0) := by
        rw [Semiformula.lMap_rel] at heq_sat
        have hvec : (Semiterm.lMap emb ∘ ![binNumeralMeta m, (↑m : ClosedSemiterm ℒₒᵣ 0)] : Fin 2 → ClosedSemiterm LAct 0) =
            ![Semiterm.lMap emb (binNumeralMeta m), (↑m : ClosedSemiterm LAct 0)] := by
          funext i; fin_cases i
          · rfl
          · exact lMap_emb_numeral m
        rw [hvec] at heq_sat
        simpa [models_iff, emb] using heq_sat
      have hfn : (Semiterm.val (L := LAct) (M := M) ![] Empty.elim ∘ ![Semiterm.lMap emb (binNumeralMeta m)] : Fin 1 → M) =
          (Semiterm.val (L := LAct) (M := M) ![] Empty.elim ∘ ![(↑m : ClosedSemiterm LAct 0)]) := by
        funext i; fin_cases i; exact heq_val
      simpa [models_iff, Semiformula.eval_substs, hfn] using hbin_sat
    refine Theory.Proof.complete_on_eq_models _ fun (M : Type) _ _ _ hM ↦ ?_
    have hsat := Semantics.consequence_iff.mp (Theory.Proof.sound hpm) hM
    simp [psiM, models_iff] at hsat ⊢
    intro _
    exact hsat
  · -- Case 2: ¬ LenBoxUnbounded TAct y (instB ⌜p⌝ m) at ℕ; by ProperBound + Δ₁-ness, PA proves ¬ BoxAt fG p (↑m)
    have hNoLenBox : ¬ LenBox TAct (y : ℕ) (instB (⌜p⌝ : ℕ) m) := by
      rwa [← lenBoxUnbounded_iff_lenBox]
    let negBoxSig : 𝚺₁.Semisentence 2 := .mkSigma “k φ. ¬ !((lenBox TAct).pi) k φ”
    have hNegSatNat : negBoxSig.val.Evalb (M := ℕ) ![y, instB (⌜p⌝ : ℕ) m] := by
      simpa [negBoxSig] using hNoLenBox
    have hPA_noBox : TAct ⊢ Semiformula.lMap emb (funcSent fG 🡒 ∼((boxAtArith fG p)/[↑m])) := by
      apply tact_proves_lMap_emb
      refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
      have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      have hyV : fG.val.Evalb (M := V) ![(y : V), (m : V)] := by
        have h := sigmaOne_upward_absolute V fG ![y, m] hy
        have heq : (Nat.cast ∘ ![y, m] : Fin 2 → V) = ![(y : V), (m : V)] := by
          funext i; fin_cases i <;> rfl
        rwa [heq] at h
      have hNegV : negBoxSig.val.Evalb (M := V) ![(y : V), ((instB (⌜p⌝ : ℕ) m : ℕ) : V)] := by
        have h := sigmaOne_upward_absolute V negBoxSig ![y, instB (⌜p⌝ : ℕ) m] hNegSatNat
        have heq : (Nat.cast ∘ ![y, instB (⌜p⌝ : ℕ) m] : Fin 2 → V) =
            ![(y : V), ((instB (⌜p⌝ : ℕ) m : ℕ) : V)] := by
          funext i; fin_cases i <;> rfl
        rwa [heq] at h
      have hInstEq : ((instB (⌜p⌝ : ℕ) m : ℕ) : V) = instB (⌜p⌝ : V) (m : V) := by
        have hsat_nat : instBGraph.val.Evalb (M := ℕ) ![instB (⌜p⌝ : ℕ) m, (⌜p⌝ : ℕ), m] :=
          (instB.defined (V := ℕ)).iff.mpr rfl
        have hsat_V := sigmaOne_upward_absolute V instBGraph ![instB (⌜p⌝ : ℕ) m, (⌜p⌝ : ℕ), m] hsat_nat
        have heq : (Nat.cast ∘ ![instB (⌜p⌝ : ℕ) m, (⌜p⌝ : ℕ), m] : Fin 3 → V) =
            ![((instB (⌜p⌝ : ℕ) m : ℕ) : V), (⌜p⌝ : V), (m : V)] := by
          funext i; fin_cases i
          · rfl
          · exact Sentence.coe_quote_eq_quote _
          · rfl
        rw [heq] at hsat_V
        exact (instB.defined (V := V)).iff.mp hsat_V
      have hNoUnbV : ¬ LenBoxUnbounded TAct (y : V) (instB (⌜p⌝ : V) (m : V)) := by
        rw [lenBoxUnbounded_iff_lenBox, ← hInstEq]
        intro hlb
        simp [negBoxSig] at hNegV
        exact hNegV hlb
      simp [models_iff, funcSent, eval_boxAtArith_iff, numeral_eq_natCast]
      intro hFunc a ha hUnb
      have hay : a = (y : V) := hFunc (m : V) a (y : V) ha hyV
      rw [hay] at hUnb
      exact hNoUnbV hUnb
    have hEqBox : Semiformula.lMap emb ((boxAtArith fG p)/[↑m]) = ((BoxAt fG p)/[↑m] : Sentence LAct) := by
      rw [← lMap_emb_boxAtArith, Semiformula.lMap_subst]
      congr 1
      funext i; fin_cases i; exact lMap_emb_numeral m
    refine Theory.Proof.complete_on_eq_models _ fun (M : Type) _ _ _ hM ↦ ?_
    have h1 := Semantics.consequence_iff.mp (Theory.Proof.sound hPA_noBox) hM
    have h2 := Semantics.consequence_iff.mp (Theory.Proof.sound hf.2) hM
    rw [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_neg, hEqBox] at h1
    simp [psiM, models_iff] at h1 h2 ⊢
    intro hB
    exact False.elim (h1 h2 hB)

/-- **Unconditional finite-case block (`F2`):**
For EVERY predicate `p`, EVERY `TAct`-representable budget `fG` (`Rep fG`), and EVERY `K₁ : ℕ`,
`TAct ⊢ ∀¹ (leF #0 ↑K₁ 🡒 psiM p fG)`. Completely eliminates `hFin` / `hFinAll` as a hypothesis. -/
theorem tact_proves_fin_psi (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2)
    (hf : Rep fG) : ∀ K₁ : ℕ, TAct ⊢ ∀¹ (leF #0 (↑K₁) 🡒 psiM p fG) := by
  intro K₁
  induction K₁ with
  | zero =>
    have h0 := tact_proves_psi_at_nat p fG hf 0
    have hPA : TAct ⊢ Semiformula.lMap emb
        (∀¹ (leF #0 (↑(0 : ℕ)) 🡒 Semiformula.rel Language.Eq.eq ![#0, (↑(0 : ℕ))]) : Sentence ℒₒᵣ) := by
      apply tact_proves_lMap_emb
      refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
      simp [models_iff, leF]
    refine Theory.Proof.complete_on_eq_models _ fun (M : Type) _ _ _ hM ↦ ?_
    have hs0 := Semantics.consequence_iff.mp (Theory.Proof.sound h0) hM
    have hsPA := Semantics.consequence_iff.mp (Theory.Proof.sound hPA) hM
    simp [models_iff, lMap_emb_leF, lMap_emb_numeral] at hs0 hsPA ⊢
    intro k hk
    rw [hsPA k hk]
    exact hs0
  | succ K₁ ih =>
    have hS := tact_proves_psi_at_nat p fG hf (K₁ + 1)
    have hPA : TAct ⊢ Semiformula.lMap emb
        (∀¹ (leF #0 (↑(K₁ + 1)) 🡒 (leF #0 (↑K₁) ⋎ Semiformula.rel Language.Eq.eq ![#0, (↑(K₁ + 1))])) : Sentence ℒₒᵣ) := by
      apply tact_proves_lMap_emb
      refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
      simp [models_iff, leF, numeral_eq_natCast]
      intro k hk
      have hk' : k ≤ (K₁ : V) := lt_succ_iff_le.mp hk
      rcases eq_or_lt_of_le hk' with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
    refine Theory.Proof.complete_on_eq_models _ fun (M : Type) _ _ _ hM ↦ ?_
    have hsIH := Semantics.consequence_iff.mp (Theory.Proof.sound ih) hM
    have hsS := Semantics.consequence_iff.mp (Theory.Proof.sound hS) hM
    have hsPA := Semantics.consequence_iff.mp (Theory.Proof.sound hPA) hM
    simp [models_iff, lMap_emb_leF, lMap_emb_numeral] at hsIH hsS hsPA ⊢
    intro k hk
    rcases hsPA k hk with hle | heq
    · exact hsIH k hle
    · rw [heq]; exact hsS

/-! ### 5. Computable `Nat`-valued `N5_bound`, `kHat`, `kHat_univ`, and `N_final_bound`
(ZERO `Classical.choice`, ZERO `noncomputable`) -/

/-- Exact computable `Nat` bound on the proof length of `∀¹ (ltF ↑K₁ #0 🡒 ψ)`
(the guarded Payor reflection sentence). -/
def N5_guarded_bound
    (L_step1 N_totG L₁ N_H : ℕ)
    (len_totG len_C1 len_ltK1 len_boxF len_boxG len_p : ℕ) : ℕ :=
  let len_guard_box := len_ltK1 + (len_boxF + len_boxG + 1) + 1 + 1
  let len_C1_imp := len_C1 + len_guard_box + 1
  let N_mp1 := L_step1 + N_totG + 5 * len_totG + 10 * len_C1_imp + 9
  let N_mp2 := N_mp1 + L₁ + 5 * len_C1 + 10 * len_guard_box + 9
  N_mp2 + N_H + 61 * len_ltK1 + 81 * len_boxF + 56 * len_boxG + 71 * len_p + 146

/-- Exact computable `Nat` bound `N5_bound` on the proof length of UNGUARDED `∀¹ ψ`. -/
def N5_bound
    (L_step1 N_totG L₁ N_H L_dichot M_fin : ℕ)
    (len_totG len_C1 len_leK1 len_ltK1 len_boxF len_boxG len_p : ℕ) : ℕ :=
  let N_guard := N5_guarded_bound L_step1 N_totG L₁ N_H
    len_totG len_C1 len_ltK1 len_boxF len_boxG len_p
  let len_ψ := len_boxF + len_p + 1
  L_dichot + M_fin + N_guard + 46 * len_leK1 + 46 * len_ltK1 + 49 * len_ψ + 101

/-- Exact computable `Nat` reflection cutoff `kHat` for Theorem 1 (Sharp Finite-Constant). -/
def kHat (K₂ : ℕ) : ℕ := K₂

/-- Exact computable `Nat` reflection cutoff `kHat_univ` for Theorem 2 (MAIS-O20 Universal-Constant),
as a total computable function of the witness modulus `K_univ : ℕ → ℕ` and the explicit `N5` and `b₂`. -/
def kHat_univ (K_univ : ℕ → ℕ) (N₅ b₂_val : ℕ) : ℕ :=
  K_univ (N₅ + b₂_val)

/-- Exact computable `Nat` bound on the final proof length of `∀¹ (ltF ↑(kHat K₂) #0 🡒 p)`. -/
def N_final_bound
    (L_step2 N_totG L₂ N_H : ℕ)
    (len_totG len_C2 len_ltK2 len_boxG len_p : ℕ) : ℕ :=
  let len_guard_box := len_ltK2 + len_boxG + 1 + 1
  let len_C2_imp := len_C2 + len_guard_box + 1
  let N_mp1 := L_step2 + N_totG + 5 * len_totG + 10 * len_C2_imp + 9
  let N_mp2 := N_mp1 + L₂ + 5 * len_C2 + 10 * len_guard_box + 9
  N_mp2 + N_H + 41 * len_ltK2 + 41 * len_boxG + 41 * len_p + 80

/-! ### 6. Theorem 1 — Sharp Finite-Constant Parametric Bounded Payor (Purely Syntactic) -/

/-- **Step 1 (Guarded Reflection, purely syntactic):**
Produces a length-tracked derivation of `∀¹ (ltF ↑K₁ #0 🡒 ψ)` of length `≤ N5_guarded_bound`. -/
theorem m3_1_guarded_reflection
    (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ)
    (L_step1 : ℕ) (hStep1 : TActLen L_step1 (payorStep1Sent p fG gG N₁ K₁))
    (N_totG : ℕ) (hTotG : TActLen N_totG (Semiformula.lMap emb (totalSent gG)))
    (L₁ : ℕ) (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁)))
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG)) :
    TActLen
      (N5_guarded_bound L_step1 N_totG L₁ N_H
        (formulaLenMeta ((Semiformula.lMap emb (totalSent gG) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1))
        (formulaLenMeta (p : Semiproposition LAct 1)))
      (∀¹ (ltF (↑K₁) #0 🡒 psiM p fG)) := by
  have h1 := tactLen_mp hStep1 hTotG
  have h2 := tactLen_mp h1 hC1
  have h3 := tactLen_all_guard_imp_trans h2 hH
  refine h3.mono ?_
  unfold N5_guarded_bound
  dsimp only
  have hl1 : formulaLenMeta (((∀¹ (ltF (↑K₁) #0 🡒 (BoxAt fG p 🡒 BoxAt gG (psiM p fG))) : Sentence LAct) : Proposition LAct)) =
      formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1) +
      (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1) +
       formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1) + 1) + 1 + 1 := by
    simp [formulaLenMeta_all, formulaLenMeta_imply]
  have hl2 : formulaLenMeta (((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) 🡒
        ∀¹ (ltF (↑K₁) #0 🡒 (BoxAt fG p 🡒 BoxAt gG (psiM p fG))) : Sentence LAct) : Proposition LAct)) =
      formulaLenMeta ((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) : Sentence LAct) : Proposition LAct) +
      (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1) +
      (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1) +
       formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1) + 1) + 1 + 1) + 1 := by
    simp [formulaLenMeta_imply]
  rw [hl1, hl2]

/-- **Step 2 (Unguarded Reflection with explicit `N5_bound`, purely syntactic):**
Combines `m3_1_guarded_reflection` with the finite-case block `hFin` via `tactLen_all_case_split`. -/
theorem m3_1_unguarded_reflection
    (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ)
    (L_step1 : ℕ) (hStep1 : TActLen L_step1 (payorStep1Sent p fG gG N₁ K₁))
    (N_totG : ℕ) (hTotG : TActLen N_totG (Semiformula.lMap emb (totalSent gG)))
    (L₁ : ℕ) (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁)))
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG))
    (L_dichot : ℕ) (hDichot : TActLen L_dichot (dichotSent K₁))
    (M_fin : ℕ) (hFin : TActLen M_fin (∀¹ (leF #0 (↑K₁) 🡒 psiM p fG))) :
    TActLen
      (N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
        (formulaLenMeta ((Semiformula.lMap emb (totalSent gG) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1))
        (formulaLenMeta (p : Semiproposition LAct 1)))
      (∀¹ (psiM p fG)) := by
  have hGuard := m3_1_guarded_reflection p fG gG N₁ K₁ L_step1 hStep1 N_totG hTotG L₁ hC1 N_H hH
  have hAll := tactLen_all_case_split hDichot hFin hGuard
  refine hAll.mono ?_
  unfold N5_bound
  dsimp only
  have hψ : formulaLenMeta (psiM p fG : Semiproposition LAct 1) =
      formulaLenMeta (BoxAt fG p : Semiproposition LAct 1) +
      formulaLenMeta (p : Semiproposition LAct 1) + 1 := by
    simp [psiM, formulaLenMeta_imply]
  rw [hψ]

/-- **Step 3 (Guard Step, purely syntactic):**
From `TActLen N₅ (∀¹ ψ)`, `payorStep2Sent`, `Tot(gG)`, `(C2)` at `(N₅, b₂(ψ), K₂)`, and `(H)`,
derives `TActLen (N_final_bound ...) (∀¹ (ltF ↑(kHat K₂) #0 🡒 p))`. -/
theorem m3_1_guard
    (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₅ K₂ : ℕ)
    (L_step2 : ℕ) (hStep2 : TActLen L_step2 (payorStep2Sent p fG gG N₅ K₂))
    (N_totG : ℕ) (hTotG : TActLen N_totG (Semiformula.lMap emb (totalSent gG)))
    (L₂ : ℕ) (hC2 : TActLen L₂ (Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂)))
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG)) :
    TActLen
      (N_final_bound L_step2 N_totG L₂ N_H
        (formulaLenMeta ((Semiformula.lMap emb (totalSent gG) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((ltF (↑K₂) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1))
        (formulaLenMeta (p : Semiproposition LAct 1)))
      (∀¹ (ltF (↑(kHat K₂)) #0 🡒 p)) := by
  have h1 := tactLen_mp hStep2 hTotG
  have h2 := tactLen_mp h1 hC2
  have h3 := tactLen_all_imp_trans h2 hH
  refine h3.mono ?_
  unfold N_final_bound
  dsimp only
  have hl1 : formulaLenMeta (((∀¹ (ltF (↑K₂) #0 🡒 BoxAt gG (psiM p fG)) : Sentence LAct) : Proposition LAct)) =
      formulaLenMeta ((ltF (↑K₂) #0 : Semisentence LAct 1) : Semiproposition LAct 1) +
      formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1) + 1 + 1 := by
    simp [formulaLenMeta_all, formulaLenMeta_imply]
  have hl2 : formulaLenMeta (((Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂) 🡒
        ∀¹ (ltF (↑K₂) #0 🡒 BoxAt gG (psiM p fG)) : Sentence LAct) : Proposition LAct)) =
      formulaLenMeta ((Semiformula.lMap emb (certC2 gG N₅ (b₂ (psiM p fG)) K₂) : Sentence LAct) : Proposition LAct) +
      (formulaLenMeta ((ltF (↑K₂) #0 : Semisentence LAct 1) : Semiproposition LAct 1) +
      formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1) + 1 + 1) + 1 := by
    simp [formulaLenMeta_imply]
  rw [hl1, hl2]

/-- **THEOREM 1 (M3.1 Sharp Finite-Constant Parametric Bounded Payor).**
Given internal `TAct`-provable comparison certificates `(C1)` and `(C2)` at the computable
intermediate bound `N₅ := N5_bound ...`, proves:
  1. `TActLen N₅ (∀¹ (psiM p fG))` (syntactic length-tracked reflection), and
  2. `TAct ⊢ ∀¹ (ltF ↑(kHat K₂) #0 🡒 p)` (with explicit computable cutoff `kHat K₂`). -/
theorem m3_1_sharp_finite_constant
    (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ)
    (L_step1 : ℕ) (hStep1 : TActLen L_step1 (payorStep1Sent p fG gG N₁ K₁))
    (N_totG : ℕ) (hTotG : TActLen N_totG (Semiformula.lMap emb (totalSent gG)))
    (L₁ : ℕ) (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁)))
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG))
    (L_dichot : ℕ) (hDichot : TActLen L_dichot (dichotSent K₁))
    (M_fin : ℕ) (hFin : TActLen M_fin (∀¹ (leF #0 (↑K₁) 🡒 psiM p fG)))
    (K₂ : ℕ)
    (hC2 : TAct ⊢ Semiformula.lMap emb (certC2 gG
      (N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
        (formulaLenMeta ((Semiformula.lMap emb (totalSent gG) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1))
        (formulaLenMeta (p : Semiproposition LAct 1)))
      (b₂ (psiM p fG)) K₂)) :
    TActLen
      (N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
        (formulaLenMeta ((Semiformula.lMap emb (totalSent gG) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1))
        (formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1))
        (formulaLenMeta (p : Semiproposition LAct 1)))
      (∀¹ (psiM p fG)) ∧
    (TAct ⊢ ∀¹ (ltF (↑(kHat K₂)) #0 🡒 p)) := by
  have hN₅ := m3_1_unguarded_reflection p fG gG N₁ K₁ L_step1 hStep1 N_totG hTotG
    L₁ hC1 N_H hH L_dichot hDichot M_fin hFin
  refine ⟨hN₅, ?_⟩
  obtain ⟨L_step2, hStep2⟩ := exists_tactLen_of_provable (tact_proves_payorStep2 p fG gG _ K₂ hN₅)
  obtain ⟨L₂, hC2Len⟩ := exists_tactLen_of_provable hC2
  exact (m3_1_guard p fG gG _ K₂ L_step2 hStep2 N_totG hTotG L₂ hC2Len N_H hH).provable

/-! ### 7. Theorem 2 — MAIS-O20 Universal-Constant Corollary -/

/-- Helper: internal `TAct` implication from `certUnivLambda gG (N + b) K` to `certC2 gG N b K`,
because `1 ≤ lt + 1` implies `N + b * (lt + 1) ≤ (N + b) * (lt + 1)`. -/
theorem tact_certC2_of_certUnivLambda (gG : 𝚺₁.Semisentence 2) (N b K : ℕ)
    (hU : TAct ⊢ Semiformula.lMap emb (certUnivLambda gG (N + b) K)) :
    TAct ⊢ Semiformula.lMap emb (certC2 gG N b K) := by
  have hImp : TAct ⊢ Semiformula.lMap emb (certUnivLambda gG (N + b) K) 🡒
      Semiformula.lMap emb (certC2 gG N b K) := by
    have h0 : TAct ⊢ Semiformula.lMap emb (certUnivLambda gG (N + b) K 🡒 certC2 gG N b K) := by
      apply tact_proves_lMap_emb
      refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
      simp [models_iff, certUnivLambda, certC2, numeral_eq_natCast]
      intro h k hK v hv
      have hv' := h k hK v hv
      have hle : (N : V) + (b : V) * (termLen LAct (binNumeral k) + 1) ≤
          ((N : V) + (b : V)) * (termLen LAct (binNumeral k) + 1) := by
        have hid : ((N : V) + (b : V)) * (termLen LAct (binNumeral k) + 1) =
            ((N : V) + (b : V) * (termLen LAct (binNumeral k) + 1)) +
              (N : V) * termLen LAct (binNumeral k) := by
          ring
        rw [hid]
        exact le_self_add
      exact le_trans hle hv'
    simpa using h0
  obtain ⟨L_imp, hImpLen⟩ := exists_tactLen_of_provable hImp
  obtain ⟨L_u, hULen⟩ := exists_tactLen_of_provable hU
  exact (tactLen_mp hImpLen hULen).provable

/-- **THEOREM 2a (MAIS-O20 Universal-Constant Corollary — explicit computable `kHat_univ`):**
Given explicit modulus function `K_univ : ℕ → ℕ` for `∀ b, b·λ ≤_S* g` and `K₁, L₁` for
`f + b₁·λ ≤_S* g`, proves `TAct ⊢ ∀ k > kHat_univ K_univ N₅ (b₂ ψ), p(k)`. -/
theorem m3_1_universal_constant_corollary
    (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (N₁ : ℕ)
    (N_totG : ℕ) (hTotG : TActLen N_totG (Semiformula.lMap emb (totalSent gG)))
    (N_H : ℕ) (hH : TActLen N_H (hSent p fG gG))
    (K₁ L₁ : ℕ) (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁)))
    (L_step1 : ℕ) (hStep1 : TActLen L_step1 (payorStep1Sent p fG gG N₁ K₁))
    (L_dichot : ℕ) (hDichot : TActLen L_dichot (dichotSent K₁))
    (M_fin : ℕ) (hFin : TActLen M_fin (∀¹ (leF #0 (↑K₁) 🡒 psiM p fG)))
    (K_univ : ℕ → ℕ)
    (hUniv : ∀ b : ℕ, TAct ⊢ Semiformula.lMap emb (certUnivLambda gG b (K_univ b))) :
    let N₅ := N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
      (formulaLenMeta ((Semiformula.lMap emb (totalSent gG) : Sentence LAct) : Proposition LAct))
      (formulaLenMeta ((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) : Sentence LAct) : Proposition LAct))
      (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
      (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
      (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1))
      (formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1))
      (formulaLenMeta (p : Semiproposition LAct 1))
    TAct ⊢ ∀¹ (ltF (↑(kHat_univ K_univ N₅ (b₂ (psiM p fG)))) #0 🡒 p) := by
  intro N₅
  have hC2 := tact_certC2_of_certUnivLambda gG N₅ (b₂ (psiM p fG))
    (K_univ (N₅ + b₂ (psiM p fG))) (hUniv (N₅ + b₂ (psiM p fG)))
  exact (m3_1_sharp_finite_constant p fG gG N₁ K₁ L_step1 hStep1 N_totG hTotG
    L₁ hC1 N_H hH L_dichot hDichot M_fin hFin (K_univ (N₅ + b₂ (psiM p fG))) hC2).2

/-- **THEOREM 2b (MAIS-O20 Universal-Constant Corollary — existential `≤_S*` form):**
Matches the verbatim quantifier shape of MAIS-O20 (`∀ b, b·λ ≤_S* g ∧ f + b·λ ≤_S* g`). -/
theorem m3_1_universal_constant_corollary_exists
    (p : Semisentence LAct 1) (fG gG : 𝚺₁.Semisentence 2)
    (hf : Rep fG)
    (hTotG : TAct ⊢ Semiformula.lMap emb (totalSent gG))
    (hH : TAct ⊢ hSent p fG gG)
    (hUniv : ∀ b : ℕ, MulLambdaLeStar gG b ∧ AddLambdaLeStar fG gG b) :
    ∃ k : ℕ, TAct ⊢ ∀¹ (ltF (↑k) #0 🡒 p) := by
  let N₁ := N1_chi1_bound
    (formulaLenMeta (p : Semiproposition LAct 1))
    (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1))
  have hN₁ : TActLen N₁ (∀¹ (chi1 p fG)) := tactLen_chi1 p fG
  obtain ⟨K₁, hC1_prov⟩ := (hUniv (b₁ N₁ p (psiM p fG))).2
  obtain ⟨L₁, hC1⟩ := exists_tactLen_of_provable hC1_prov
  obtain ⟨N_totG, hTotGLen⟩ := exists_tactLen_of_provable hTotG
  obtain ⟨N_H, hHLen⟩ := exists_tactLen_of_provable hH
  obtain ⟨L_step1, hStep1⟩ := exists_tactLen_of_provable (tact_proves_payorStep1 p fG gG N₁ K₁ hN₁)
  obtain ⟨L_dichot, hDichot⟩ := exists_tactLen_of_provable (tact_proves_dichot K₁)
  obtain ⟨M_fin, hFin⟩ := exists_tactLen_of_provable (tact_proves_fin_psi p fG hf K₁)
  let N₅ := N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
    (formulaLenMeta ((Semiformula.lMap emb (totalSent gG) : Sentence LAct) : Proposition LAct))
    (formulaLenMeta ((Semiformula.lMap emb (certC1 fG gG (b₁ N₁ p (psiM p fG)) K₁) : Sentence LAct) : Proposition LAct))
    (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
    (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
    (formulaLenMeta (BoxAt fG p : Semiproposition LAct 1))
    (formulaLenMeta (BoxAt gG (psiM p fG) : Semiproposition LAct 1))
    (formulaLenMeta (p : Semiproposition LAct 1))
  obtain ⟨K₂, hU⟩ := (hUniv (N₅ + b₂ (psiM p fG))).1
  have hC2 := tact_certC2_of_certUnivLambda gG N₅ (b₂ (psiM p fG)) K₂ hU
  exact ⟨kHat K₂,
    (m3_1_sharp_finite_constant p fG gG N₁ K₁ L_step1 hStep1 N_totG hTotGLen
      L₁ hC1 N_H hHLen L_dichot hDichot M_fin hFin K₂ hC2).2⟩

/-! ### 8. Theorem 3 — No-Gap Overshoot Obstruction (`f = g`) -/

/-- `TAct` is consistent (standard model `ℕ↓[LAct] ⊧* TAct`). -/
theorem tact_consistent : ¬ (TAct ⊢ (⊥ : Sentence LAct)) := by
  intro h
  have hbot : ℕ↓[LAct] ⊧ (⊥ : Sentence LAct) :=
    Semantics.consequence_iff.mp (Theory.Proof.sound h) models_TAct
  simp at hbot

/-- Arithmetic refutation in `PA ⊆ TAct`: for any `b ≥ 1` and `K : ℕ`,
`totalSent fG` and `certC1 fG fG b K` together imply `⊥`. -/
theorem tact_proves_no_gap_refutation (fG : 𝚺₁.Semisentence 2) (b K : ℕ) (hb : 1 ≤ b) :
    TAct ⊢ Semiformula.lMap emb (totalSent fG 🡒 (certC1 fG fG b K 🡒 ⊥)) := by
  apply tact_proves_lMap_emb
  refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  simp [models_iff, totalSent, certC1, numeral_eq_natCast]
  intro hTot
  set k : V := (K : V) + 1
  obtain ⟨u, hu⟩ := hTot k
  refine ⟨k, lt_add_one (K : V), u, hu, u, hu, ?_⟩
  have hpos : (1 : V) ≤ (b : V) * (termLen LAct (binNumeral k) + 1) := by
    have hbV : (1 : V) ≤ (b : V) := by exact_mod_cast hb
    have hlV : (1 : V) ≤ termLen LAct (binNumeral k) + 1 := by
      have h0 : (0 : V) ≤ termLen LAct (binNumeral k) := zero_le
      simp
    have hm : (1 : V) * 1 ≤ (b : V) * (termLen LAct (binNumeral k) + 1) :=
      mul_le_mul hbV hlV zero_le zero_le
    simpa using hm
  exact lt_of_lt_of_le (lt_add_one u) (add_le_add_right hpos u)

/-- **THEOREM 3a (No-Gap Overshoot Obstruction for any consistent extension `S ⊇ TAct`):**
When `f = g` and `fG` is total in `S`, the four-rule Payor side condition `f + b·λ ≤_S* g`
(`b ≥ 1`) is unsatisfiable in `S`. -/
theorem m3_1_no_gap_obstruction
    (S : Theory LAct) (hSub : TAct ⊆ S) (hCons : ¬ (S ⊢ (⊥ : Sentence LAct)))
    (fG : 𝚺₁.Semisentence 2) (hTot : S ⊢ Semiformula.lMap emb (totalSent fG))
    (b : ℕ) (hb : 1 ≤ b) :
    ¬ AddLambdaLeStarIn S fG fG b := by
  rintro ⟨K, hC1⟩
  have hBot : S ⊢ (⊥ : Sentence LAct) := by
    refine Theory.Proof.complete fun (s : Struc.{0} LAct) hs ↦ ?_
    have hT : s ⊧* TAct := Semantics.ModelsSet.of_subset hs hSub
    have hRef := Semantics.consequence_iff.mp
      (Theory.Proof.sound (tact_proves_no_gap_refutation fG b K hb)) hT
    have hTotS := Semantics.consequence_iff.mp (Theory.Proof.sound hTot) hs
    have hC1S := Semantics.consequence_iff.mp (Theory.Proof.sound hC1) hs
    simp at hRef hTotS hC1S ⊢
    exact hRef hTotS hC1S
  exact hCons hBot

/-- **THEOREM 3b (No-Gap Overshoot Obstruction specialized to `TAct` and `b = b₁ N₁ p (psiM p fG)`):**
In `TAct`, single-budget `f = g` can NEVER satisfy the four-rule Payor certificate `certC1` at `b₁`. -/
theorem m3_1_no_gap_obstruction_TAct
    (p : Semisentence LAct 1) (fG : 𝚺₁.Semisentence 2) (hf : Rep fG) (N₁ : ℕ) :
    ¬ AddLambdaLeStar fG fG (b₁ N₁ p (psiM p fG)) :=
  m3_1_no_gap_obstruction TAct (Set.Subset.refl _) tact_consistent fG hf.1
    (b₁ N₁ p (psiM p fG)) (b₁_pos N₁ p (psiM p fG))

/-! ### 9. Non-Trivial Concrete Non-Vacuity Witness (`p(k) := 0 < k`, `f(k) = 0`, `g(k) = k · λ(k)`) -/

/-- Concrete non-tautological predicate `p(k) := (0 < k)` (FALSE at `k = 0`). -/
def witP : Semisentence LAct 1 := ltF (↑(0 : ℕ)) #0

/-- Machine-checked non-triviality (`F3`): `TAct` does NOT prove `∀ k, witP(k)` (since `0 < 0` is false in `ℕ`). -/
theorem witP_not_provably_all : ¬ (TAct ⊢ (∀¹ witP : Sentence LAct)) := by
  intro h
  have hsat : ℕ↓[LAct] ⊧ (∀¹ witP : Sentence LAct) :=
    Semantics.consequence_iff.mp (Theory.Proof.sound h) models_TAct
  simp [witP, ltF, models_iff] at hsat
  exact Nat.lt_irrefl 0 (hsat 0)

/-- Exact `rfl`-computed formula length of `witP`: `formulaLenMeta witP = 3`. -/
theorem witP_len_eq : formulaLenMeta (witP : Semiproposition LAct 1) = 3 := rfl

/-- Concrete inner budget graph `f(k) = 0`. -/
noncomputable def witFG : 𝚺₁.Semisentence 2 := .mkSigma “y k. y = 0”

/-- Concrete outer budget graph `g(k) = k · (|binNumeral k| + 1)`. -/
noncomputable def witGG : 𝚺₁.Semisentence 2 := .mkSigma
  “y k. ∃ t, !binNumeralGraph t k ∧ ∃ lt, !(termLenGraph LAct) lt t ∧ y = k * (lt + 1)”

lemma eval_witGG_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y k : V) :
    witGG.val.Evalb (M := V) ![y, k] ↔ y = k * (termLen LAct (binNumeral k) + 1) := by
  simp [witGG, Semiformula.eval_substs]

theorem witFG_rep : Rep witFG := by
  constructor
  · apply tact_proves_lMap_emb
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    simp [totalSent, witFG, models_iff]
  · apply tact_proves_lMap_emb
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    simp [funcSent, witFG, models_iff]

theorem witGG_rep : Rep witGG := by
  constructor
  · apply tact_proves_lMap_emb
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    simp [totalSent, models_iff, eval_witGG_iff]
  · apply tact_proves_lMap_emb
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    simp [funcSent, models_iff, eval_witGG_iff]

/-- Concrete witness satisfies `certUnivLambda witGG b b` for EVERY `b : ℕ` (modulus `K_univ b = b`). -/
theorem witGG_certUnivLambda (b : ℕ) :
    TAct ⊢ Semiformula.lMap emb (certUnivLambda witGG b b) := by
  apply tact_proves_lMap_emb
  refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  simp [certUnivLambda, models_iff, numeral_eq_natCast, eval_witGG_iff]
  intro k hk
  exact le_of_lt hk

/-- Concrete witness satisfies `certC1 witFG witGG b b` for EVERY `b : ℕ` (modulus `K₁ = b`). -/
theorem wit_certC1 (b : ℕ) :
    TAct ⊢ Semiformula.lMap emb (certC1 witFG witGG b b) := by
  apply tact_proves_lMap_emb
  refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  simp [certC1, witFG, models_iff, numeral_eq_natCast, eval_witGG_iff]
  intro k hk
  exact le_of_lt hk

/-- Concrete witness satisfies the Payor premise `(H)` for non-tautological `witP := (0 < k)`:
at `k = 0`, `g(0) = 0` and no `TAct`-proof has length `≤ 0` (`not_lenBoxUnbounded_zero_V`);
at `k ≠ 0`, `0 < k` holds directly. -/
theorem wit_hSent : TAct ⊢ hSent witP witFG witGG := by
  have hArith : 𝗣𝗔 ⊢ (∀¹ (boxAtArith witGG (psiM witP witFG) 🡒 ltF (↑(0 : ℕ)) #0) : Sentence ℒₒᵣ) := by
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    simp [models_iff, eval_boxAtArith_iff, eval_witGG_iff, ltF]
    intro k hUnb
    by_cases hk : k = 0
    · subst hk
      rw [zero_mul] at hUnb
      exact False.elim (not_lenBoxUnbounded_zero_V _ hUnb)
    · exact pos_iff_ne_zero.mpr hk
  have hT := tact_proves_lMap_emb hArith
  simpa [hSent, witP, Semiformula.lMap_all, LogicalConnective.HomClass.map_imply,
    lMap_emb_boxAtArith, lMap_emb_ltF, lMap_emb_numeral] using hT

/-- **Non-vacuity instantiation of Theorem 1 (`m3_1_sharp_finite_constant`)** on the non-tautological
witness `(witP = (0 < k), witFG = 0, witGG = k · λ(k))`:
for ANY valid length bounds of the concrete witness sentences, Theorem 1 produces BOTH the
length-tracked `TActLen N₅ (∀¹ psiM witP witFG)` AND `TAct ⊢ ∀¹ (ltF ↑(kHat K₂) #0 🡒 witP)`. -/
theorem wit_nonvacuity_theorem1
    (N₁ K₁ L_step1 N_totG L₁ N_H L_dichot M_fin : ℕ)
    (hStep1 : TActLen L_step1 (payorStep1Sent witP witFG witGG N₁ K₁))
    (hTotG : TActLen N_totG (Semiformula.lMap emb (totalSent witGG)))
    (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 witFG witGG (b₁ N₁ witP (psiM witP witFG)) K₁)))
    (hH : TActLen N_H (hSent witP witFG witGG))
    (hDichot : TActLen L_dichot (dichotSent K₁))
    (hFin : TActLen M_fin (∀¹ (leF #0 (↑K₁) 🡒 psiM witP witFG))) :
    let N₅ := N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
      (formulaLenMeta ((Semiformula.lMap emb (totalSent witGG) : Sentence LAct) : Proposition LAct))
      (formulaLenMeta ((Semiformula.lMap emb (certC1 witFG witGG (b₁ N₁ witP (psiM witP witFG)) K₁) : Sentence LAct) : Proposition LAct))
      (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
      (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
      (formulaLenMeta (BoxAt witFG witP : Semiproposition LAct 1))
      (formulaLenMeta (BoxAt witGG (psiM witP witFG) : Semiproposition LAct 1))
      (formulaLenMeta (witP : Semiproposition LAct 1))
    let K₂ := N₅ + b₂ (psiM witP witFG)
    TActLen N₅ (∀¹ (psiM witP witFG)) ∧
      TAct ⊢ ∀¹ (ltF (↑(kHat K₂)) #0 🡒 witP) := by
  intro N₅ K₂
  have hC2 := tact_certC2_of_certUnivLambda witGG N₅ (b₂ (psiM witP witFG)) K₂
    (witGG_certUnivLambda K₂)
  exact m3_1_sharp_finite_constant witP witFG witGG N₁ K₁ L_step1 hStep1
    N_totG hTotG L₁ hC1 N_H hH L_dichot hDichot M_fin hFin K₂ hC2

/-- **Non-vacuity instantiation of Theorem 2a (`m3_1_universal_constant_corollary`)** on the
non-tautological witness `(witP = (0 < k), witFG = 0, witGG = k · λ(k))` with explicit
computable `kHat_univ (fun b ↦ b)`. -/
theorem wit_nonvacuity_theorem2a
    (N₁ K₁ L_step1 N_totG L₁ N_H L_dichot M_fin : ℕ)
    (hStep1 : TActLen L_step1 (payorStep1Sent witP witFG witGG N₁ K₁))
    (hTotG : TActLen N_totG (Semiformula.lMap emb (totalSent witGG)))
    (hC1 : TActLen L₁ (Semiformula.lMap emb (certC1 witFG witGG (b₁ N₁ witP (psiM witP witFG)) K₁)))
    (hH : TActLen N_H (hSent witP witFG witGG))
    (hDichot : TActLen L_dichot (dichotSent K₁))
    (hFin : TActLen M_fin (∀¹ (leF #0 (↑K₁) 🡒 psiM witP witFG))) :
    let N₅ := N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
      (formulaLenMeta ((Semiformula.lMap emb (totalSent witGG) : Sentence LAct) : Proposition LAct))
      (formulaLenMeta ((Semiformula.lMap emb (certC1 witFG witGG (b₁ N₁ witP (psiM witP witFG)) K₁) : Sentence LAct) : Proposition LAct))
      (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
      (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
      (formulaLenMeta (BoxAt witFG witP : Semiproposition LAct 1))
      (formulaLenMeta (BoxAt witGG (psiM witP witFG) : Semiproposition LAct 1))
      (formulaLenMeta (witP : Semiproposition LAct 1))
    TAct ⊢ ∀¹ (ltF (↑(kHat_univ (fun b ↦ b) N₅ (b₂ (psiM witP witFG)))) #0 🡒 witP) :=
  m3_1_universal_constant_corollary witP witFG witGG N₁ N_totG hTotG N_H hH
    K₁ L₁ hC1 L_step1 hStep1 L_dichot hDichot M_fin hFin
    (fun b ↦ b) witGG_certUnivLambda


/-- **Unconditional non-vacuity instantiation of Theorem 1 (`m3_1_sharp_finite_constant`)**
on the non-tautological witness `(witP = (0 < k), witFG = 0, witGG = k · λ(k))`:
ALL hypotheses (including `hFin` via `tact_proves_fin_psi`, `hH` via `wit_hSent`,
`hC1` via `wit_certC1`, `hC2` via `tact_certC2_of_certUnivLambda`) are machine-checked
with ZERO undischarged assumptions. -/
theorem wit_nonvacuity_theorem1_uncond :
    ∃ N₅ K₂ : ℕ,
      TActLen N₅ (∀¹ (psiM witP witFG)) ∧
      (TAct ⊢ ∀¹ (ltF (↑(kHat K₂)) #0 🡒 witP)) := by
  let N₁ := N1_chi1_bound
    (formulaLenMeta (witP : Semiproposition LAct 1))
    (formulaLenMeta (BoxAt witFG witP : Semiproposition LAct 1))
  have hN₁ : TActLen N₁ (∀¹ (chi1 witP witFG)) := tactLen_chi1 witP witFG
  let K₁ := b₁ N₁ witP (psiM witP witFG)
  obtain ⟨L₁, hC1⟩ := exists_tactLen_of_provable (wit_certC1 K₁)
  obtain ⟨N_totG, hTotG⟩ := exists_tactLen_of_provable witGG_rep.1
  obtain ⟨N_H, hH⟩ := exists_tactLen_of_provable wit_hSent
  obtain ⟨L_step1, hStep1⟩ := exists_tactLen_of_provable (tact_proves_payorStep1 witP witFG witGG N₁ K₁ hN₁)
  obtain ⟨L_dichot, hDichot⟩ := exists_tactLen_of_provable (tact_proves_dichot K₁)
  obtain ⟨M_fin, hFin⟩ := exists_tactLen_of_provable (tact_proves_fin_psi witP witFG witFG_rep K₁)
  let N₅ := N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
    (formulaLenMeta ((Semiformula.lMap emb (totalSent witGG) : Sentence LAct) : Proposition LAct))
    (formulaLenMeta ((Semiformula.lMap emb (certC1 witFG witGG K₁ K₁) : Sentence LAct) : Proposition LAct))
    (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
    (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
    (formulaLenMeta (BoxAt witFG witP : Semiproposition LAct 1))
    (formulaLenMeta (BoxAt witGG (psiM witP witFG) : Semiproposition LAct 1))
    (formulaLenMeta (witP : Semiproposition LAct 1))
  let K₂ := N₅ + b₂ (psiM witP witFG)
  have hC2 := tact_certC2_of_certUnivLambda witGG N₅ (b₂ (psiM witP witFG)) K₂ (witGG_certUnivLambda K₂)
  exact ⟨N₅, K₂, m3_1_sharp_finite_constant witP witFG witGG N₁ K₁ L_step1 hStep1
    N_totG hTotG L₁ hC1 N_H hH L_dichot hDichot M_fin hFin K₂ hC2⟩

/-- **Unconditional non-vacuity instantiation of Theorem 2b (`m3_1_universal_constant_corollary_exists`)**
on the non-tautological witness `(witP = (0 < k), witFG = 0, witGG = k · λ(k))`:
ZERO `hFin` hypothesis — uses unconditional `tact_proves_fin_psi` from `witFG_rep`! -/
theorem wit_nonvacuity_theorem2 :
    ∃ k : ℕ, TAct ⊢ ∀¹ (ltF (↑k) #0 🡒 witP) :=
  m3_1_universal_constant_corollary_exists witP witFG witGG
    witFG_rep witGG_rep.1 wit_hSent
    (fun b ↦ ⟨⟨b, witGG_certUnivLambda b⟩, ⟨b, wit_certC1 b⟩⟩)

/-- Concrete computable evaluation of `N5_bound`, `kHat`, `kHat_univ`, `N_final_bound`
using `witP`'s exact `rfl`-computed `formulaLenMeta witP = 3` (zero `Classical.choice`, checked by `rfl`). -/
def demo_N5 : ℕ := N5_bound 100 50 80 40 30 60 12 45 8 5 35 42 (formulaLenMeta (witP : Semiproposition LAct 1))
def demo_kHat : ℕ := kHat 25
def demo_kHat_univ : ℕ := kHat_univ (fun b ↦ b) demo_N5 (b₂_nat 39)
def demo_N_final : ℕ := N_final_bound 100 50 80 40 12 45 5 42 (formulaLenMeta (witP : Semiproposition LAct 1))

theorem demo_N5_eq : demo_N5 = 11284 := rfl
theorem demo_kHat_eq : demo_kHat = 25 := rfl
theorem demo_kHat_univ_eq : demo_kHat_univ = 11604 := rfl
theorem demo_N_final_eq : demo_N_final = 4143 := rfl

/-- Machine-checked reflection conclusion for `witP := (0 < k)` at the exact evaluated cutoff
`demo_kHat_univ = 11604`. -/
theorem wit_reflection_at_eval_cutoff :
    TAct ⊢ ∀¹ (ltF (↑demo_kHat_univ) #0 🡒 witP) := by
  have hArith : 𝗣𝗔 ⊢ (∀¹ (ltF (↑demo_kHat_univ) #0 🡒 ltF (↑(0 : ℕ)) #0) : Sentence ℒₒᵣ) := by
    refine Arithmetic.complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ ?_
    simp [ltF, models_iff, numeral_eq_natCast]
    intro k hk
    exact lt_of_le_of_lt zero_le hk
  have hT := tact_proves_lMap_emb hArith
  simpa [witP, Semiformula.lMap_all, LogicalConnective.HomClass.map_imply, lMap_emb_ltF, lMap_emb_numeral] using hT

end M3_1
end ArithS
