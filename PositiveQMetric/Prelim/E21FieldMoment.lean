import PositiveQMetric.Prelim.E21TailMoment
import HigherDimLQGMetric.KernelIndep.GenericSup

/-! Exponential moments for an abstract regularized Gaussian field under
explicit point-variance and kernel-increment bounds. This applies to
terminal convolution fields once their kernel bounds are supplied by F-0. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open HigherDimLFPP

namespace PositiveQMetric

/-- A quantitative Gaussian supremum moment estimate for a general
continuous isonormal field. It assumes no moment or supremum bounds. -/
theorem isonormal_field_exp_sup_abs
    {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (v : Rd d → WN d) {a L V : ℝ} (ha : 0 < a) (hL : 0 < L) (hV : 0 < V)
    (hvV : ∀ z, ‖v z‖ ^ 2 ≤ V)
    (hvL : ∀ z w, ‖v z - v w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2)
    {X : Rd d → Ω → ℝ} (hXc : ∀ ω, Continuous fun z => X z ω)
    (hXm : ∀ z, Measurable (X z)) (hX : ∀ z, X z =ᵐ[P] W (v z))
    (x₀ : Rd d) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 < u) :
    Integrable (fun ω => Real.exp (u * (⨆ z : Osc.box x₀ R, |X z ω|))) P ∧
      ∫ ω, Real.exp (u * (⨆ z : Osc.box x₀ R, |X z ω|)) ∂P ≤
        (1 + 2 * u) * Real.exp
          (u * SupB.supMean d L V (d * Real.log (2 * R / a + 1)) + V * (u + 1) ^ 2 / 2) := by
  have := hW.isProbabilityMeasure
  let B := Osc.box x₀ R
  have : CompactSpace B := isCompact_iff_compactSpace.mp (Osc.isCompact_box x₀ R)
  have : Nonempty B := ⟨⟨x₀, fun _ => by simpa using hR⟩⟩
  let S : Ω → ℝ := fun ω => ⨆ z : B, |X z ω|
  have hc : ∀ ω, Continuous fun z : B => |X z ω| := fun ω =>
    ((hXc ω).comp continuous_subtype_val).abs
  obtain ⟨q, hq⟩ := exists_dense_seq B
  have hSeq : S = fun ω => ⨆ n : ℕ, |X (q n) ω| := by
    funext ω
    exact LQGMetric.SupTail.iSup_eq_iSup_seq hc hq ω
  have hSm : Measurable S := by
    rw [hSeq]
    exact Measurable.iSup fun n => continuous_abs.measurable.comp (hXm (q n))
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hM : 0 ≤ SupB.supMean d L V (d * Real.log (2 * R / a + 1)) := by
    have hlog : 0 ≤ Real.log (2 * R / a + 1) := Real.log_nonneg (by
      have : 0 ≤ 2 * R / a := by positivity
      linarith)
    have hblock := Osc.blockConst_nonneg d (L := L) (Real.sqrt_nonneg (d : ℝ))
    unfold SupB.supMean
    positivity
  exact exp_moment_of_gaussian_upper_tail hS0 hSm.aemeasurable hM hV hu
    (fun t ht => ENNReal.toReal_le_of_le_ofReal (by positivity)
      (HigherDimLQGMetric.vecSup_tail hW v ha hL hV hvV hvL hXc hXm hX x₀ hR ht))

end PositiveQMetric

#print axioms PositiveQMetric.isonormal_field_exp_sup_abs
