import PositiveQMetric.Prelim.E21SupMoment
import HigherDimLFPP.Field.SupBounds

/-! A quantitative exponential moment estimate for sharp band fields,
obtained by combining the proved chaining estimate with sharp Gaussian
exponential concentration. No Q hypothesis is used. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open scoped NNReal ENNReal

namespace PositiveQMetric

/-- Exponential moment of a band-field absolute supremum on a box. The
inputs are white noise, its continuous band version, and a squared
kernel-increment bound, rather than any assumed supremum estimate. -/
theorem band_exp_sup_abs
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} {κ : Rd d → ℝ}
    (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {H : Rd d → Ω → ℝ} (hH : IsBandVersion P W κ a b H)
    {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ z w : Rd d,
      ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2)
    {V : ℝ} (hV : 0 < V) (hbV : Real.log (b / a) ≤ V)
    (x₀ : Rd d) {R : ℝ} (hR : 0 ≤ R) {ℓ : ℝ}
    (hℓ : d * Real.log (2 * R / a + 1) ≤ ℓ)
    {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun ω => Real.exp (u * (⨆ z : Osc.box x₀ R, |H z ω|))) P ∧
      ∫ ω, Real.exp (u * (⨆ z : Osc.box x₀ R, |H z ω|)) ∂P ≤
        2 * Real.exp (u * SupB.supMean d L V ℓ + u ^ 2 * V / 2) := by
  have := hW.isProbabilityMeasure
  let B := Osc.box x₀ R
  have : CompactSpace B := isCompact_iff_compactSpace.mp (Osc.isCompact_box x₀ R)
  have : Nonempty B := ⟨⟨x₀, fun i => by simpa using hR⟩⟩
  let X : B → Ω → ℝ := fun z ω => H z ω
  have hX : IsGaussianProcess X P :=
    (hH.isGaussianProcess hW).comp_right Subtype.val
  have hX0 : ∀ z, ∫ ω, X z ω ∂P = 0 := fun z => hH.integral_eq_zero hW z
  have hc : ∀ ω, Continuous fun z => X z ω := fun ω =>
    (hH.continuous ω).comp continuous_subtype_val
  have hv : ∀ z : B, Var[X z; P] ≤ (Real.sqrt V) ^ 2 := by
    intro z
    rw [Real.sq_sqrt hV.le]
    change Var[H z; P] ≤ V
    rw [(hH.hasLaw_log hW hκ ha hab z).variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (Real.log_nonneg ((one_le_div ha).mpr hab))]
    exact hbV
  obtain ⟨hplus, hminus, habs, _⟩ :=
    SupB.bandSup_bounds hκ hW ha hab hH hL0 hL hV hbV x₀ hR hℓ
  obtain ⟨hi₁, hm₁⟩ := gaussian_sup_exp_moment hX hX0 hc hplus.1
    (Real.sqrt_nonneg V) hv hu
  obtain ⟨hi₂, hm₂⟩ := gaussian_sup_exp_moment
    (LQGMetric.SupTail.isGaussianProcess_neg hX)
    (fun z => by simp only [integral_neg, hX0, neg_zero])
    (fun ω => (hc ω).neg) hminus.1 (Real.sqrt_nonneg V)
    (fun z => by rw [variance_fun_neg]; exact hv z) hu
  have hdom : ∀ ω,
      Real.exp (u * (⨆ z : B, |X z ω|)) ≤
        Real.exp (u * (⨆ z : B, X z ω)) +
          Real.exp (u * (⨆ z : B, -X z ω)) := by
    intro ω
    rw [SupB.iSup_abs_eq_max (hc ω)]
    rcases le_total (⨆ z : B, X z ω) (⨆ z : B, -X z ω) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
  have hi : Integrable (fun ω => Real.exp (u * (⨆ z : B, |X z ω|))) P := by
    refine Integrable.mono' (hi₁.add hi₂)
      (habs.aestronglyMeasurable.aemeasurable.const_mul u).exp.aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hdom ω
  refine ⟨hi, ?_⟩
  have he₁ : ∫ ω, Real.exp (u * (⨆ z : B, X z ω)) ∂P ≤
      Real.exp (u * SupB.supMean d L V ℓ + u ^ 2 * V / 2) := by
    refine hm₁.trans (Real.exp_le_exp.mpr ?_)
    rw [Real.sq_sqrt hV.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hplus.2 hu) le_rfl
  have he₂ : ∫ ω, Real.exp (u * (⨆ z : B, -X z ω)) ∂P ≤
      Real.exp (u * SupB.supMean d L V ℓ + u ^ 2 * V / 2) := by
    refine hm₂.trans (Real.exp_le_exp.mpr ?_)
    rw [Real.sq_sqrt hV.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hminus.2 hu) le_rfl
  calc
    _ ≤ ∫ ω, (Real.exp (u * (⨆ z : B, X z ω)) +
        Real.exp (u * (⨆ z : B, -X z ω))) ∂P := integral_mono hi (hi₁.add hi₂) hdom
    _ = (∫ ω, Real.exp (u * (⨆ z : B, X z ω)) ∂P) +
        (∫ ω, Real.exp (u * (⨆ z : B, -X z ω)) ∂P) := integral_add hi₁ hi₂
    _ ≤ 2 * Real.exp (u * SupB.supMean d L V ℓ + u ^ 2 * V / 2) := by linarith

end PositiveQMetric

#print axioms PositiveQMetric.band_exp_sup_abs
