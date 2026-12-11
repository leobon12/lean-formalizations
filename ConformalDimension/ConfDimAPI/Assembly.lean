import ConformalDimension.ConfDimAPI.Invariance
import ConformalDimension.LowerBound
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Corollary 1.10: `Cdim = d` almost surely from the "more precisely" clause (blueprint D)

**Corollary 1.10.** If (i) for each `p > d`, almost surely some metric `δ` makes the identity quasisymmetric with
`H^p_δ = 0`, and (ii) almost surely `d ≤ Cdim`, then almost surely `Cdim = d`.

*Proof.* Intersect the countably many events of (i) at `p = d + 1/(n+1)` with the event of (ii); on it, Lemma 1.9
gives `Cdim ≤ d + 1/(n+1)` for every `n`, so `Cdim ≤ d`.

Forms: `ae_confDim_eq_of_forall_lt` (any family of metric spaces, real `a ≥ 0`), `ae_confDim_eq_natCast_of_forall_lt`
(`d : ℕ`), and `ae_confDim_eq_of_upper` for a family of `HigherDimLQGMetric.ContMetric d` (the lower bound (ii) is
then Theorem B, `natCast_le_confDim`, packet PA-6), which turns the conjunct (b) of the frozen `theorem12` into its
conjunct (a) (`theorem12_conclusion_of_upper`). Also: `confDim_smul` (Lemma 1.8(b) for `ContMetric.smul`) and
`confDim_eq_of_le_mul` (Lemma 1.8(c) for bi-Lipschitz equivalent `ContMetric`s).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ConformalDimension

/-- If `x ≤ a + 1/(n+1)` for every `n` (in `ℝ≥0∞`, `a ≥ 0` real), then `x ≤ a`. -/
theorem le_ofReal_of_forall_le_add_inv {x : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ n : ℕ, x ≤ ENNReal.ofReal (a + 1 / ((n : ℝ) + 1))) : x ≤ ENNReal.ofReal a := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
  calc x ≤ ENNReal.ofReal (a + 1 / ((n : ℝ) + 1)) := h n
    _ = ENNReal.ofReal a + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_add ha (by positivity)
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal a + ε := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Corollary 1.10 (assembly).** For a random family of metric spaces `X ω` and `a ≥ 0`: if for each `p > a`,
almost surely some metric `δ` on `X ω` has `id : X ω → (X ω, δ)` quasisymmetric and `H^p_δ(X ω) = 0`, and almost
surely `a ≤ Cdim (X ω)`, then almost surely `Cdim (X ω) = a`. -/
theorem ae_confDim_eq_of_forall_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → Type*}
    [∀ ω, MetricSpace (X ω)] {a : ℝ} (ha : 0 ≤ a)
    (hup : ∀ p : ℝ, a < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (X ω), IsQuasisymmetric δ.pt ∧
      μH[p] (univ : Set δ.Space) = 0)
    (hlow : ∀ᵐ ω ∂P, ENNReal.ofReal a ≤ confDim (X ω)) :
    ∀ᵐ ω ∂P, confDim (X ω) = ENNReal.ofReal a := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ δ : MetricOn (X ω), IsQuasisymmetric δ.pt ∧
      μH[a + 1 / ((n : ℝ) + 1)] (univ : Set δ.Space) = 0 :=
    ae_all_iff.2 fun n => hup _ (lt_add_of_pos_right a (by positivity))
  filter_upwards [hall, hlow] with ω hω hlowω
  refine le_antisymm (le_ofReal_of_forall_le_add_inv ha fun n => ?_) hlowω
  obtain ⟨δ, hδ, h0⟩ := hω n
  exact confDim_le_of_hausdorffMeasure_eq_zero δ hδ (by positivity) h0

/-- **Corollary 1.10**, integer dimension `d`. -/
theorem ae_confDim_eq_natCast_of_forall_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {X : Ω → Type*}
    [∀ ω, MetricSpace (X ω)] {d : ℕ}
    (hup : ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (X ω), IsQuasisymmetric δ.pt ∧
      μH[p] (univ : Set δ.Space) = 0)
    (hlow : ∀ᵐ ω ∂P, (d : ℝ≥0∞) ≤ confDim (X ω)) :
    ∀ᵐ ω ∂P, confDim (X ω) = d := by
  have h := ae_confDim_eq_of_forall_lt P (X := X) (Nat.cast_nonneg d) hup
    (by simpa only [ENNReal.ofReal_natCast] using hlow)
  simpa only [ENNReal.ofReal_natCast] using h

open HigherDimLQGMetric (ContMetric)

/-- **Corollary 1.10 for continuous metrics on `ℝ^d`.** For a random `M ω : ContMetric d`, the clause "for each
`p > d`, almost surely some metric `δ_p` makes the identity quasisymmetric with `H^p_{δ_p}(ℝ^d) = 0`" implies
"almost surely `Cdim(ℝ^d, M ω) = d`" (the lower bound is Theorem B, `natCast_le_confDim`). -/
theorem ae_confDim_eq_of_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (M : Ω → ContMetric d)
    (hup : ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (M ω).Space, IsQuasisymmetric δ.pt ∧
      μH[p] (univ : Set δ.Space) = 0) :
    ∀ᵐ ω ∂P, confDim (M ω).Space = d :=
  ae_confDim_eq_natCast_of_forall_lt P (X := fun ω => (M ω).Space) hup
    (ae_of_all _ fun ω => natCast_le_confDim (M ω))

/-- The conclusion of the frozen `theorem12` from its conjunct (b) alone (Corollary 1.10 + Theorem B). -/
theorem theorem12_conclusion_of_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (M : Ω → ContMetric d)
    (hup : ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (M ω).Space, IsQuasisymmetric δ.pt ∧
      μH[p] (univ : Set δ.Space) = 0) :
    (∀ᵐ ω ∂P, confDim (M ω).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (M ω).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 :=
  ⟨ae_confDim_eq_of_upper P M hup, hup⟩

/-! ### Lemma 1.8(b), (c) for `ContMetric d` -/

variable {d : ℕ}

/-- **Lemma 1.7(b) for `ContMetric d`.** If `D' ≤ K D` and `D ≤ K D'`, the identity `(ℝ^d, D) → (ℝ^d, D')` is
quasisymmetric. -/
theorem isQuasisymmetric_pt_unpt_of_le_mul (D D' : ContMetric d) {K : ℝ}
    (h₁ : ∀ x y, D'.1 (x, y) ≤ K * D.1 (x, y)) (h₂ : ∀ x y, D.1 (x, y) ≤ K * D'.1 (x, y)) :
    IsQuasisymmetric (fun x : D.Space => D'.pt (D.unpt x)) :=
  isQuasisymmetric_of_lipschitzWith_antilipschitzWith (K₁ := K.toNNReal) (K₂ := K.toNNReal)
    (LipschitzWith.of_dist_le_mul fun x y => (h₁ x y).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (D.nonneg _ _)))
    (AntilipschitzWith.of_le_mul_dist fun x y => (h₂ x y).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (D'.nonneg _ _)))
    (fun y => ⟨D.pt (D'.unpt y), rfl⟩)

/-- **Lemma 1.8(c) for `ContMetric d`.** If `D' ≤ K D` and `D ≤ K D'` then `Cdim(ℝ^d, D') = Cdim(ℝ^d, D)`. -/
theorem confDim_eq_of_le_mul (D D' : ContMetric d) {K : ℝ} (h₁ : ∀ x y, D'.1 (x, y) ≤ K * D.1 (x, y))
    (h₂ : ∀ x y, D.1 (x, y) ≤ K * D'.1 (x, y)) : confDim D.Space = confDim D'.Space :=
  confDim_eq_of_isQuasisymmetric (isQuasisymmetric_pt_unpt_of_le_mul D D' h₁ h₂)

/-- **Lemma 1.8(b) for `ContMetric d`.** `Cdim(ℝ^d, C·D) = Cdim(ℝ^d, D)` for `C > 0`. -/
theorem confDim_smul (C : ℝ) (hC : 0 < C) (D : ContMetric d) : confDim (D.smul C hC).Space = confDim D.Space :=
  (confDim_eq_of_dist_eq_mul (e := fun x : D.Space => (D.smul C hC).pt (D.unpt x)) hC
    (fun x y => ContMetric.smul_apply C hC D (x, y)) (fun y => ⟨D.pt ((D.smul C hC).unpt y), rfl⟩)).symm

end ConformalDimension
