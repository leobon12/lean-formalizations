import NonposCharge.Defs.S11Con
import HigherDimLFPP.Field.BandVec
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Weighted means along the noise kernel (for Lemma 11.11, `lem:profile`)

`meanWt K α x (u,y) = 1_{(0,1)}(u) u^{-(d+1)/2} K((x-y)/u) α(u)` for a bump `α` in the scale. Its integral over `(u,y)` is positive and does not depend on `x`,
so `Tv`, for `v = α ⊗ φ` divided by this number, is a weighted mean of the values of `φ` near `x`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (bandKernel scaleKernel)

namespace NonposCharge.Proofs.Prof

variable {d : ℕ}

/-- The weight. -/
def meanWt (K : NoiseKernel d) (α : ℝ → ℝ) (x : Space d) (p : ℝ × Space d) : ℝ := bandKernel K.1 0 1 x p * α p.1

theorem measurable_meanWt (K : NoiseKernel d) {α : ℝ → ℝ} (hα : Continuous α) (x : Space d) : Measurable (meanWt K α x) :=
  (HigherDimLFPP.measurable_bandKernel K.2 0 1 x).mul (hα.measurable.comp measurable_fst)

theorem bandKernel_nonneg (K : NoiseKernel d) (x : Space d) (p : ℝ × Space d) : 0 ≤ bandKernel K.1 0 1 x p := by
  refine indicator_nonneg (fun u hu => ?_) _
  exact mul_nonneg (Real.rpow_nonneg hu.1.le _) (K.2.nonneg _)

theorem meanWt_nonneg (K : NoiseKernel d) {α : ℝ → ℝ} (hα : ∀ u, 0 ≤ α u) (x : Space d) (p : ℝ × Space d) : 0 ≤ meanWt K α x p :=
  mul_nonneg (bandKernel_nonneg K x p) (hα _)

/-- The kernel is bounded for scales in `[a,∞)`. -/
theorem exists_bandKernel_le (K : NoiseKernel d) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space d) (p : ℝ × Space d), a ≤ p.1 → bandKernel K.1 0 1 x p ≤ C := by
  obtain ⟨B, hB⟩ := K.2.hasCompactSupport.exists_bound_of_continuous K.2.contDiff.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨a ^ (-((d : ℝ) + 1) / 2) * B, by positivity, fun x p hp => ?_⟩
  rw [bandKernel, indicator_apply]
  split_ifs with h
  · refine mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hp ?_) ((Real.le_norm_self _).trans (hB _)) (K.2.nonneg _) (by positivity)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  · positivity

/-- The weight at `x` lives near `x`. -/
theorem dist_le_of_meanWt_ne_zero (K : NoiseKernel d) {α : ℝ → ℝ} {R u₀ : ℝ} (hR : 0 ≤ R) (hK : ∀ z : Space d, R < ‖z‖ → K.1 z = 0)
    (hα : ∀ u, u₀ < u → α u = 0) {x : Space d} {p : ℝ × Space d} (hp : meanWt K α x p ≠ 0) : dist p.2 x ≤ u₀ * R := by
  by_contra hcon
  refine hp ?_
  unfold meanWt
  by_cases hu : u₀ < p.1
  · rw [hα _ hu, mul_zero]
  · rw [bandKernel, indicator_apply]
    split_ifs with h
    · have h0 : 0 < p.1 := h.1
      rw [scaleKernel, hK, mul_zero, zero_mul]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div, lt_div_iff₀ h0, ← dist_eq_norm, dist_comm]
      push Not at hcon hu
      nlinarith
    · exact zero_mul _

theorem exists_radius (K : NoiseKernel d) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : Space d, R < ‖z‖ → K.1 z = 0 := by
  obtain ⟨R, hR⟩ := K.2.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
  refine ⟨max R 0, le_max_right _ _, fun z hz => ?_⟩
  by_contra h
  have := hR (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at this
  exact absurd (hz.trans_le this) (not_lt.2 (le_max_left _ _))

/-- The weight is integrable, for a continuous `α` which vanishes off `[a,u₀]`, `0 < a`. -/
theorem integrable_meanWt (K : NoiseKernel d) {α : ℝ → ℝ} {a u₀ : ℝ} (ha : 0 < a) (hα : Continuous α)
    (h0 : ∀ u, α u ≠ 0 → u ∈ Icc a u₀) (x : Space d) : Integrable (meanWt K α x) := by
  obtain ⟨C, hC0, hC⟩ := exists_bandKernel_le K ha
  obtain ⟨R, hR0, hK⟩ := exists_radius K
  obtain ⟨B, hB⟩ := (HasCompactSupport.intro (isCompact_Icc (a := a) (b := u₀)) fun u hu => by_contra fun h => hu (h0 u h)).exists_bound_of_continuous hα
  have hsub : Function.support (meanWt K α x) ⊆ Icc a u₀ ×ˢ closedBall x (u₀ * R) := fun p hp =>
    ⟨h0 _ (right_ne_zero_of_mul hp), dist_le_of_meanWt_ne_zero K hR0 hK
      (fun u hu => by_contra fun h => absurd (h0 u h).2 (not_le.2 hu)) hp⟩
  refine (integrableOn_iff_integrable_of_support_subset hsub).1 ?_
  refine Measure.integrableOn_of_bounded (M := C * B) ((isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne)
    (measurable_meanWt K hα x).aestronglyMeasurable (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_closedBall) fun p hp => ?_)
  rw [meanWt, norm_mul, Real.norm_of_nonneg (bandKernel_nonneg K x p)]
  exact mul_le_mul (hC x p hp.1.1) (hB _) (norm_nonneg _) hC0

theorem integral_meanWt_eq (K : NoiseKernel d) (α : ℝ → ℝ) (x : Space d) : ∫ p, meanWt K α x p = ∫ p, meanWt K α 0 p := by
  have : (volume : Measure (ℝ × Space d)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Space d))).IsAddRightInvariant
  rw [← integral_add_right_eq_self (meanWt K α x) ((0, x) : ℝ × Space d)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [meanWt, bandKernel, Prod.fst_add, Prod.snd_add, add_zero, zero_sub, sub_add_cancel_right]

theorem integral_meanWt_pos (K : NoiseKernel d) {α : ℝ → ℝ} {a u₀ u₁ : ℝ} (ha : 0 < a) (hα : Continuous α) (hα0 : ∀ u, 0 ≤ α u)
    (h0 : ∀ u, α u ≠ 0 → u ∈ Icc a u₀) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (h1 : 0 < α u₁) : 0 < ∫ p, meanWt K α (0 : Space d) p := by
  rw [integral_pos_iff_support_of_nonneg (meanWt_nonneg K hα0 0) (integrable_meanWt K ha hα h0 0)]
  obtain ⟨z, hz⟩ : ∃ z, K.1 z ≠ 0 := by
    by_contra! h
    have := K.2.integral_sq
    simp [h] at this
  have hzp : 0 < K.1 z := lt_of_le_of_ne (K.2.nonneg z) (Ne.symm hz)
  let F : ℝ × Space d → ℝ := fun p => K.1 (p.1⁻¹ • (0 - p.2)) * α p.1
  have hF : ContinuousAt F (u₁, -(u₁ • z)) := by
    refine ContinuousAt.mul (K.2.contDiff.continuous.continuousAt.comp ?_) (hα.continuousAt.comp continuousAt_fst)
    exact (continuousAt_fst.inv₀ hu₁.1.ne').smul (continuousAt_const.sub continuousAt_snd)
  have hF0 : 0 < F (u₁, -(u₁ • z)) := by
    simp only [F, sub_neg_eq_add, zero_add, smul_smul, inv_mul_cancel₀ hu₁.1.ne', one_smul]
    exact mul_pos hzp h1
  have hev : ∀ᶠ p in 𝓝 ((u₁, -(u₁ • z)) : ℝ × Space d), p ∈ Function.support (meanWt K α (0 : Space d)) := by
    filter_upwards [hF.eventually (lt_mem_nhds hF0), continuousAt_fst.eventually (Ioo_mem_nhds hu₁.1 hu₁.2)] with p hp hp1
    have hp1' : p.1 ∈ Ioo (0 : ℝ) 1 := hp1
    have : meanWt K α (0 : Space d) p = p.1 ^ (-((d : ℝ) + 1) / 2) * F p := by
      simp only [meanWt, bandKernel, indicator_of_mem hp1', scaleKernel, F, mul_assoc]
    rw [Function.mem_support, this]
    exact (mul_pos (Real.rpow_pos_of_pos hp1'.1 _) hp).ne'
  have : (volume : Measure (ℝ × Space d)).IsOpenPosMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Space d))).IsOpenPosMeasure
  exact Measure.measure_pos_of_mem_nhds _ hev

/-- `x ↦ ∫ 1_{(0,1)}(u) K_u(x-y) v(u,y) dy du` is continuous, if `v` is continuous with compact support and vanishes for scales below `a > 0`. -/
theorem continuous_T (K : NoiseKernel d) (v : TestNoise d) {a : ℝ} (ha : 0 < a) (hv : ∀ p, v.toFun p ≠ 0 → a ≤ p.1) : Continuous (v.T K) := by
  obtain ⟨C, hC0, hC⟩ := exists_bandKernel_le K ha
  refine continuous_of_dominated (bound := fun p => C * ‖v.toFun p‖)
    (fun x => ((HigherDimLFPP.measurable_bandKernel K.2 0 1 x).mul v.smooth.continuous.measurable).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun p => ?_) ((v.smooth.continuous.integrable_of_hasCompactSupport v.compact).norm.const_mul C)
    (Eventually.of_forall fun p => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (bandKernel_nonneg K x p)]
    by_cases h : v.toFun p = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hC x p (hv p h)) (norm_nonneg _)
  · refine Continuous.mul ?_ continuous_const
    simp only [bandKernel, indicator_apply]
    split_ifs
    · exact continuous_const.mul (K.2.contDiff.continuous.comp (by fun_prop))
    · exact continuous_const

/-- A weighted mean of numbers in `[m,M]` is in `[m,M]`. -/
theorem mean_mem_Icc {β : Type*} [MeasurableSpace β] {μ : Measure β} {w g : β → ℝ} (hw : ∀ p, 0 ≤ w p) (hi : Integrable w μ)
    (hg : Integrable (fun p => w p * g p) μ) {N m M : ℝ} (hN : ∫ p, w p ∂μ = N) (hN0 : 0 < N) (hm : ∀ p, w p ≠ 0 → g p ∈ Icc m M) :
    (∫ p, w p * g p ∂μ) / N ∈ Icc m M := by
  have key : ∀ p, w p * m ≤ w p * g p ∧ w p * g p ≤ w p * M := fun p => by
    by_cases h : w p = 0
    · simp [h]
    · exact ⟨mul_le_mul_of_nonneg_left (hm p h).1 (hw p), mul_le_mul_of_nonneg_left (hm p h).2 (hw p)⟩
  constructor
  · rw [le_div_iff₀ hN0, mul_comm, ← hN, ← integral_mul_const]
    exact integral_mono (hi.mul_const _) hg fun p => (key p).1
  · rw [div_le_iff₀ hN0, mul_comm, ← hN, ← integral_mul_const]
    exact integral_mono hg (hi.mul_const _) fun p => (key p).2

end NonposCharge.Proofs.Prof
