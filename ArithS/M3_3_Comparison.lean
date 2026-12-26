import ArithS.M3_2_PayorBot
import ArithS.Assembly.Family

/-!
# ArithS.M3_3_Comparison — Deliverable M3.3: head-to-head `kHatStarP` vs FairBot `kHat` in `TAct`

PayorBot side: `ArithS.M3_2_PayorBot` (hence `ArithS.M3_1_Payor`), reused verbatim.
FairBot side: Duclaux et al., `route-b`, `ArithS.Assembly.Family` (`family_found`,
`poly_size_le_eventually`, `chainBoundF_PLE`, `exists_psiF_instance_length`) and
`ArithS.Assembly.Prep` (`BoundedInnerNec`). The unconditional degree `d = 16` is the
constant of `boundedInnerNec_sixteen` (`ArithS/Necessitation/Package.lean:185`), cited
and used as the numeral `16`; that module is not imported here.

The FairBot cutoff extracted below is the explicit threshold CONSTRUCTED in the proof of
`family_found`, not a claim about the least threshold at which FairBot cooperates.
Comparison is symbolic in formula-length and proof-length parameters. Unary Gödel
numerals are not unfolded.
-/

namespace ArithS
namespace M3_3

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

/-! ### PayorBot cutoff family (M3.1 / M3.2, verbatim) -/

/-- PayorBot intermediate proof-length bound, identical to `M3_1.N5_bound`. -/
def payor_N5_bound := M3_2.N5_PB_bound

/-- PayorBot sharp cutoff `kHatStarP K₂ = K₂`. -/
def payor_kHatStarP (K₂ : ℕ) : ℕ := M3_2.kHatStarP K₂

/-- PayorBot universal-constant cutoff. -/
def payor_kHatStarP_univ (K_univ : ℕ → ℕ) (N₅ b₂_val : ℕ) : ℕ :=
  M3_2.kHatStarP_univ K_univ N₅ b₂_val

theorem payor_kHatStarP_eq (K₂ : ℕ) : payor_kHatStarP K₂ = K₂ := rfl

theorem payor_kHatStarP_univ_id (N₅ b₂_val : ℕ) :
    payor_kHatStarP_univ (fun b ↦ b) N₅ b₂_val = N₅ + b₂_val := rfl

/-! ### FairBot constructed cutoff (Duclaux et al., `route-b`)

From `Assembly/Family.lean`:
* `poly_size_le_eventually` witness: `2 ^ (C * (m+1) ^ (2*(m+1)) * 3^(m+1) + 1)`.
* `psiF_true_V` threshold: that witness `+ 1`.
* `exists_psiF_instance_length` reuses the `pblt_uniformF` threshold, hence the same `+ 1`,
  and sets
  `K₀ = N₃ + 13 fχ + 8 + C₀ + 20 a + 50 + 20 fψ + 9`,
  `K₁ = 30 fχ + 126 + 60 fψ`, `K₂ = C₁`.
* `family_found` threshold: `kHat₁ + kHat + 2^(K₀+K₁+K₂+1)`,
  with `kHat₁` the poly witness and `kHat = poly witness + 1`.
* chain degree `m = 3*d + 3`; at the cited `boundedInnerNec_sixteen`, `d = 16`, so `m = 51`.
-/

/-- Primitive-recursive power, used so the FairBot cutoff functions stay free of axioms. -/
def powRec (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => powRec a n * a

/-- Inner-necessitation degree of `boundedInnerNec_sixteen` (`Package.lean:185`). -/
def fairbot_innerDegree : ℕ := 16

/-- Polynomial degree `3*d + 3` of `chainBoundF_poly`. -/
def fairbot_chainDegree (d : ℕ) : ℕ := 3 * d + 3

/-- Coefficient `C` read off the `PLE` bookkeeping of `chainBoundF_PLE`.
`PLE.pow` of the budget contributes coefficient `1 ^ d = 1`, so the degree `d` does not
change this coefficient; it changes the exponent `3*d + 3`. Length arguments are symbolic. -/
def fairbot_chainCoeff
    (len_chi len_psi len_box len_p N₁ Cψ S₀ S₁ : ℕ) : ℕ :=
  let t₁ := N₁ + 5 * (len_chi * 7)
  let t₂ := t₁ + 3 * len_chi
  let t₃ := t₂ + 7
  let t₄ := t₃ + 7
  let t₅ := t₄ + 1
  let t₆ := t₅ + 5 * (len_psi * 7)
  let t₇ := t₆ + 10 * ((len_box * 7 + len_p * 7) + 1)
  let t₈ := t₇ + 9
  let t₉ := t₈ + Cψ * (1 + 1)
  let t₁₀ := t₉ + 5 * (len_box * 7)
  let t₁₁ := t₁₀ + 10 * (len_p * 7)
  let t₁₂ := t₁₁ + 9
  let t₁₃ := t₁₂ + S₀
  t₁₃ + S₁ * (len_p * 7)

/-- Exponent of the explicit witness of `poly_size_le_eventually`. -/
def fairbot_polyExponent (C m : ℕ) : ℕ :=
  C * powRec (m + 1) (2 * (m + 1)) * powRec 3 (m + 1) + 1

/-- Explicit witness of `poly_size_le_eventually`. -/
def fairbot_polyThreshold (C m : ℕ) : ℕ :=
  powRec 2 (fairbot_polyExponent C m)

/-- `K₀` of `exists_psiF_instance_length`. `a` is the meta length of the unary numeral of
the uniform threshold; it is kept as a parameter and never unfolded. -/
def fairbot_K0 (N₃ C₀ fχ a fψ : ℕ) : ℕ :=
  N₃ + 13 * fχ + 8 + C₀ + 20 * a + 50 + 20 * fψ + 9

/-- `K₁` of `exists_psiF_instance_length`. -/
def fairbot_K1 (fχ fψ : ℕ) : ℕ :=
  30 * fχ + 126 + 60 * fψ

/-- `K₂` of `exists_psiF_instance_length` is the quadratic coefficient `C₁`. -/
def fairbot_K2 (C₁ : ℕ) : ℕ := C₁

/-- Constructed threshold of `family_found`:
`poly + (poly + 1) + 2^(K₀+K₁+K₂+1)`. -/
def kHat_FB (C d K₀ K₁ K₂ : ℕ) : ℕ :=
  let poly := fairbot_polyThreshold C (fairbot_chainDegree d)
  poly + (poly + 1) + powRec 2 (K₀ + K₁ + K₂ + 1)

/-- The same constructed threshold at the cited degree `d = 16`. -/
def kHat_FB_sixteen (C K₀ K₁ K₂ : ℕ) : ℕ :=
  kHat_FB C fairbot_innerDegree K₀ K₁ K₂

/-! ### Alignment note 1: self-code numeral encodings -/

/-- PayorBot's clean-room fixed point substitutes Foundation's unary Gödel numeral. -/
theorem payor_kFix_unary (θ : Semisentence LAct 2) :
    M3_2.kFix θ =
      (M3_2.kDiag θ) ⇜ ![Semiterm.lMap emb (⌜M3_2.kDiag θ⌝ : ArithmeticSemiterm Empty 1), #0] :=
  rfl

/-- FairBot's `tactFixedpoint` substitutes the same unary Gödel numeral shape.
Duclaux et al., `route-b`, `Loeb/Diag.lean`. -/
theorem fairbot_tactFixedpoint_unary (θ : Semisentence LAct 2) :
    tactFixedpoint θ =
      (tactDiag θ) ⇜ ![Semiterm.lMap emb (⌜tactDiag θ⌝ : ArithmeticSemiterm Empty 1), #0] :=
  rfl

/-! ### Alignment note 3: `c(k)` versus the action constant `c_C` -/

/-- `actT 0` is the action constant `c_C`. -/
theorem fairbot_actT_zero_is_cC : actT 0 = cterm Act.C := by
  simp [actT]

/-- FairBot's cooperation template plugs `c_C` into the action slot. -/
theorem fairbot_guardTemplate_uses_cC :
    guardTemplate 0 =
      guardTemplate7 ⇜ ![#0, #1, #2, #3, #4, #5, actT6 0] :=
  rfl

/-- Dupoc's self-play formula is that guard, filled with Dupoc's descriptions. -/
theorem fairbot_qDupoc_is_guard_cC :
    qDupoc = guardTemplate 0 ⇜ ![TD, cl uD, cl wD, TD, cl uD, cl wD] :=
  rfl

/-- The action constant is one symbol. -/
theorem cterm_C_termLen :
    termLenMeta (cterm Act.C : SyntacticSemiterm LAct 0) = 1 := by
  simp [cterm]

/-- An equality `t = c_C` costs `|t| + 2` symbols: the term, the constant, and `=`.
This overhead is independent of the budget `k`. -/
theorem eq_cC_length (t : SyntacticSemiterm LAct 0) :
    formulaLenMeta (Semiformula.rel Language.Eq.eq ![t, (cterm Act.C : SyntacticSemiterm LAct 0)]) =
      termLenMeta t + 2 := by
  simp [formulaLenMeta, cterm]

/-- PayorBot cooperation is the Kleene predicate `c(k)`, propositionally equivalent in
`TAct` to its behavioral bounded-provability sentence. This is the predicate-side
presentation of the same self-play claim that FairBot writes by substituting `c_C`. -/
theorem payor_coop_iff_behavior (fG gG : 𝚺₁.Semisentence 2) :
    TAct ⊢ ∀¹ (M3_2.pbCoopP fG gG 🡘 M3_1.BoxAt gG (M3_1.psiM (M3_2.pbCoopP fG gG) fG)) :=
  M3_2.pb_behavior fG gG

/-- Constant translation overhead between the two presentations: adjoining `= c_C`
adds exactly two symbols, independent of `k` and of `|p|`. -/
theorem action_constant_overhead :
    termLenMeta (cterm Act.C : SyntacticSemiterm LAct 0) + 1 = 2 := by
  rw [cterm_C_termLen]

/-! ### Regime separation -/

/-- Single budget `f = g`: the four-rule Payor side condition fails for `PB_f`. -/
theorem m3_3_payor_single_budget_obstruction
    (fG : 𝚺₁.Semisentence 2) (hf : M3_1.Rep fG) (N₁ : ℕ) :
    ¬ M3_1.AddLambdaLeStar fG fG
      (M3_1.b₁ N₁ (M3_2.pbCoopP fG fG) (M3_1.psiM (M3_2.pbCoopP fG fG) fG)) :=
  M3_2.m3_2_3_no_gap_obstruction fG hf N₁

/-- Single budget `k`: FairBot's family is found within budget `k`, given bounded inner
necessitation and the family's Löb premise. Duclaux et al., `family_found`. -/
theorem m3_3_fairbot_single_budget_found
    (p : Semisentence LAct 1) {S₀ S₁ d : ℕ} (hE : BoundedInnerNec d)
    (hs : LoebSound p S₀ S₁) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∃ a : ℕ,
      a + S₀ + S₁ * formulaLen LAct (instB (⌜p⌝ : ℕ) k) ≤ k ∧
      LenBoxUnbounded TAct a (instB (⌜p⌝ : ℕ) k) :=
  family_found p hE hs

/-- Gapped budget: PayorBot cooperates above `kHatStarP`, through M3.2-1 and hence M3.1. -/
theorem m3_3_payor_gapped_cooperation
    (fG gG : 𝚺₁.Semisentence 2)
    (N₁ K₁ : ℕ)
    (L_step1 : ℕ) (hStep1 : M3_1.TActLen L_step1 (M3_1.payorStep1Sent (M3_2.pbCoopP fG gG) fG gG N₁ K₁))
    (N_totG : ℕ) (hTotG : M3_1.TActLen N_totG (Semiformula.lMap emb (M3_1.totalSent gG)))
    (L₁ : ℕ) (hC1 : M3_1.TActLen L₁ (Semiformula.lMap emb
      (M3_1.certC1 fG gG (M3_1.b₁ N₁ (M3_2.pbCoopP fG gG) (M3_1.psiM (M3_2.pbCoopP fG gG) fG)) K₁)))
    (N_H : ℕ) (hH : M3_1.TActLen N_H (M3_1.hSent (M3_2.pbCoopP fG gG) fG gG))
    (L_dichot : ℕ) (hDichot : M3_1.TActLen L_dichot (M3_1.dichotSent K₁))
    (M_fin : ℕ) (hFin : M3_1.TActLen M_fin (∀¹ (leF #0 (↑K₁) 🡒 M3_1.psiM (M3_2.pbCoopP fG gG) fG)))
    (K₂ : ℕ)
    (hC2 : TAct ⊢ Semiformula.lMap emb (M3_1.certC2 gG
      (M3_1.N5_bound L_step1 N_totG L₁ N_H L_dichot M_fin
        (formulaLenMeta ((Semiformula.lMap emb (M3_1.totalSent gG) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((Semiformula.lMap emb
          (M3_1.certC1 fG gG (M3_1.b₁ N₁ (M3_2.pbCoopP fG gG)
            (M3_1.psiM (M3_2.pbCoopP fG gG) fG)) K₁) : Sentence LAct) : Proposition LAct))
        (formulaLenMeta ((leF #0 (↑K₁) : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta ((ltF (↑K₁) #0 : Semisentence LAct 1) : Semiproposition LAct 1))
        (formulaLenMeta (M3_1.BoxAt fG (M3_2.pbCoopP fG gG) : Semiproposition LAct 1))
        (formulaLenMeta (M3_1.BoxAt gG (M3_1.psiM (M3_2.pbCoopP fG gG) fG) : Semiproposition LAct 1))
        (formulaLenMeta (M3_2.pbCoopP fG gG : Semiproposition LAct 1)))
      (M3_1.b₂ (M3_1.psiM (M3_2.pbCoopP fG gG) fG)) K₂)) :
    (TAct ⊢ ∀¹ (ltF (↑(payor_kHatStarP K₂)) #0 🡒 M3_2.pbCoopP fG gG)) ∧
    (∀ k : ℕ, payor_kHatStarP K₂ < k →
      Semiformula.Eval (s := stdReadingNat) ![k] Empty.elim (M3_2.pbCoopP fG gG)) :=
  M3_2.m3_2_1_parametric_sharp_cooperation fG gG N₁ K₁ L_step1 hStep1 N_totG hTotG
    L₁ hC1 N_H hH L_dichot hDichot M_fin hFin K₂ hC2

/-! ### Matched-parameter comparison of the explicit cutoff functions -/

theorem fairbot_polyThreshold_le_kHat_FB (C d K₀ K₁ K₂ : ℕ) :
    fairbot_polyThreshold C (fairbot_chainDegree d) ≤ kHat_FB C d K₀ K₁ K₂ := by
  unfold kHat_FB
  exact Nat.le_add_right_of_le (Nat.le_add_right _ _)

theorem two_pow_le_polyThreshold (C m : ℕ) :
    powRec 2 (fairbot_polyExponent C m) = fairbot_polyThreshold C m := rfl

theorem powRec_eq_pow (a n : ℕ) : powRec a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powRec, ih, pow_succ]

theorem exponent_lt_two_pow (C m : ℕ) :
    fairbot_polyExponent C m < fairbot_polyThreshold C m := by
  unfold fairbot_polyThreshold
  rw [powRec_eq_pow]
  exact Nat.lt_pow_self (by decide : 1 < 2)

/-- If the PayorBot modulus is at most the FairBot poly exponent, PayorBot's cutoff is
strictly below the constructed FairBot threshold. -/
theorem payor_lt_fairbot_of_le_exponent
    (K₂ C d K₀ K₁ K₂fb : ℕ)
    (h : K₂ ≤ fairbot_polyExponent C (fairbot_chainDegree d)) :
    payor_kHatStarP K₂ < kHat_FB C d K₀ K₁ K₂fb := by
  have h1 : K₂ < fairbot_polyThreshold C (fairbot_chainDegree d) :=
    lt_of_le_of_lt h (exponent_lt_two_pow C (fairbot_chainDegree d))
  have h2 := fairbot_polyThreshold_le_kHat_FB C d K₀ K₁ K₂fb
  rw [payor_kHatStarP_eq]
  exact lt_of_lt_of_le h1 h2

/-- Same comparison for the universal-constant cutoff, once that cutoff is at most the
FairBot poly exponent. -/
theorem payor_univ_lt_fairbot_of_le_exponent
    (K_univ : ℕ → ℕ) (N₅ b₂_val C d K₀ K₁ K₂fb : ℕ)
    (h : payor_kHatStarP_univ K_univ N₅ b₂_val ≤
      fairbot_polyExponent C (fairbot_chainDegree d)) :
    payor_kHatStarP_univ K_univ N₅ b₂_val < kHat_FB C d K₀ K₁ K₂fb := by
  have h1 : payor_kHatStarP_univ K_univ N₅ b₂_val <
      fairbot_polyThreshold C (fairbot_chainDegree d) :=
    lt_of_le_of_lt h (exponent_lt_two_pow C (fairbot_chainDegree d))
  exact lt_of_lt_of_le h1 (fairbot_polyThreshold_le_kHat_FB C d K₀ K₁ K₂fb)

/-- Converse direction: if the gap-certificate modulus exceeds the constructed FairBot
threshold, PayorBot's cutoff is strictly larger. The modulus is an input, so this regime
is possible even though the FairBot constructed threshold is enormous at `d = 16`. -/
theorem fairbot_lt_payor_of_threshold_lt
    (K₂ C d K₀ K₁ K₂fb : ℕ)
    (h : kHat_FB C d K₀ K₁ K₂fb < K₂) :
    kHat_FB C d K₀ K₁ K₂fb < payor_kHatStarP K₂ := by
  rwa [payor_kHatStarP_eq]

/-- Tie: the sharp PayorBot cutoff equals its modulus, so it ties a comparison value
exactly when that modulus equals the comparison value. -/
theorem payor_ties_iff (K₂ T : ℕ) : payor_kHatStarP K₂ = T ↔ K₂ = T := by
  rw [payor_kHatStarP_eq]

theorem fairbot_chainDegree_sixteen : fairbot_chainDegree fairbot_innerDegree = 51 := rfl

theorem fairbot_chainCoeff_pos
    (len_chi len_psi len_box len_p N₁ Cψ S₀ S₁ : ℕ) :
    1 ≤ fairbot_chainCoeff len_chi len_psi len_box len_p N₁ Cψ S₀ S₁ := by
  simp [fairbot_chainCoeff]
  omega

/-! ### Concrete matched grid (illustrative length inputs; not unfolded witness lengths) -/

/-- M3.2 illustrative `N5_PB_bound` inputs. -/
def demo_payor_N5 : ℕ := M3_2.demo_N5_PB

def demo_payor_kHatStarP : ℕ := M3_2.demo_kHatStarP

def demo_payor_kHatStarP_univ : ℕ := M3_2.demo_kHatStarP_univ

/-- Illustrative symbolic lengths for the FairBot chain coefficient. These are matched
parameter inputs, not unfolded lengths of `psiF` or of a unary Gödel numeral. -/
def demo_fairbot_C : ℕ := fairbot_chainCoeff 12 45 8 5 35 42 7 8

def demo_fairbot_exponent : ℕ :=
  fairbot_polyExponent demo_fairbot_C (fairbot_chainDegree fairbot_innerDegree)

def demo_fairbot_K0 : ℕ := fairbot_K0 100 50 12 3 45

def demo_fairbot_K1 : ℕ := fairbot_K1 12 45

def demo_fairbot_K2 : ℕ := fairbot_K2 4

theorem demo_payor_N5_eq : demo_payor_N5 = 11284 := rfl
theorem demo_payor_kHatStarP_eq : demo_payor_kHatStarP = 25 := rfl
theorem demo_payor_kHatStarP_univ_eq : demo_payor_kHatStarP_univ = 11604 := rfl

theorem demo_payor_univ_le_exponent :
    demo_payor_kHatStarP_univ ≤ demo_fairbot_exponent := by
  decide

theorem demo_payor_univ_lt_fairbot :
    demo_payor_kHatStarP_univ <
      kHat_FB_sixteen demo_fairbot_C demo_fairbot_K0 demo_fairbot_K1 demo_fairbot_K2 :=
  payor_univ_lt_fairbot_of_le_exponent (fun b ↦ b) 11284 (M3_1.b₂_nat 39)
    demo_fairbot_C fairbot_innerDegree demo_fairbot_K0 demo_fairbot_K1 demo_fairbot_K2
    (by
      -- demo_payor_kHatStarP_univ unfolds to the same universal cutoff
      change demo_payor_kHatStarP_univ ≤ demo_fairbot_exponent
      exact demo_payor_univ_le_exponent)

/-- There is a gap-certificate modulus past which the sharp PayorBot cutoff exceeds the
constructed FairBot threshold. This is the loss regime: a late gap certificate. -/
theorem exists_payor_modulus_above_fairbot (C d K₀ K₁ K₂fb : ℕ) :
    ∃ K₂ : ℕ, kHat_FB C d K₀ K₁ K₂fb < payor_kHatStarP K₂ :=
  ⟨kHat_FB C d K₀ K₁ K₂fb + 1, by rw [payor_kHatStarP_eq]; exact Nat.lt_succ_self _⟩

end M3_3
end ArithS
