import PositiveQMetric.Prelim.E24Smoothing
import PositiveQMetric.Prelim.E24Moments
import HigherDimLQGMetric.WNSplit.Generic

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter HigherDimLFPP
open scoped RealInnerProductSpace

namespace PositiveQMetric

/-- A continuous version of the actual coarse field increment, anchored at
z. This is a source object relation, not a package of quantitative estimates. -/
def E24IsCoarseIncrement {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : WN d → Ω → ℝ) (K : NoiseKernel d) (c : Scale)
    (μ : ProbabilityMeasure (Rd d)) (z : Rd d) (G : Rd d → Ω → ℝ) : Prop :=
  (∀ ω, Continuous (fun x => G x ω)) ∧ (∀ x, Measurable (G x)) ∧
    (∀ ω, G z ω = 0) ∧ ∀ x, G x =ᵐ[P] W (e24AveragedCoarse K c μ x z)

/-- The source coarse increments have continuous versions on every
probability space carrying its white noise. -/
theorem e24_coarse_version_exists {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    (K : NoiseKernel d) (c : Scale) (μ : ProbabilityMeasure (Rd d)) (z : Rd d) :
    ∃ G, E24IsCoarseIncrement P W K c μ z G := by
  obtain ⟨H, hH, hn⟩ := e24_averaged_norm_le K
  have hc0 := c.2
  have hinc (x y : Rd d) :
      ‖e24AveragedCoarse K c μ x z - e24AveragedCoarse K c μ y z‖^2 ≤
        (H/c.1)^2 * ‖x-y‖^2 := by
    rw [e24_averaged_sub]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hn c μ x y) 2
    simpa only [div_pow, mul_pow, div_mul_eq_mul_div] using h
  obtain ⟨Y, hYc, hYm, hYW⟩ := HigherDimLQGMetric.wns_exists_version hW
    (u := fun x => e24AveragedCoarse K c μ x z) (sq_nonneg _) hinc
  refine ⟨fun x ω => Y x ω - Y z ω, fun ω => (hYc ω).sub continuous_const,
    fun x => (hYm x).sub (hYm z), fun ω => sub_self _, fun x => ?_⟩
  filter_upwards [hYW x, hYW z, hW.sub_ae (e24AveragedCoarse K c μ x z)
    (e24AveragedCoarse K c μ z z)] with ω h1 h2 h3
  simpa only [e24_averaged_self, sub_zero] using (congrArg₂ (·-·) h1 h2).trans h3.symm

/-- Joint Gaussianity includes all labels, not merely one label at a time. -/
theorem e24_coarse_joint_gaussian {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    (K : NoiseKernel d) (c : ι → Scale) (μ : ι → ProbabilityMeasure (Rd d))
    (z : ι → Rd d) (G : ι → Rd d → Ω → ℝ)
    (hG : ∀ i, E24IsCoarseIncrement P W K (c i) (μ i) (z i) (G i)) :
    IsGaussianProcess (fun p : ι × Rd d => G p.1 p.2) P :=
  (hW.isGaussianProcess_comp (fun p : ι × Rd d =>
    e24AveragedCoarse K (c p.1) (μ p.1) p.2 (z p.1))).congr
      (fun p => (hG p.1).2.2.2 p.2 |>.symm)

/-- Physical split scale γr. -/
def e24SplitScale (γ r : Scale) : Scale := ⟨γ.1*r.1, mul_pos γ.2 r.2⟩

/-- A uniform mean constant for every scale, center and positive
mollification, proved from the actual kernel translation estimate. -/
theorem e24_coarse_uniform_mean {d : ℕ} (K : NoiseKernel d) (γ : Scale)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
      HigherDimLFPP.IsWhiteNoise P W → ∀ (r : Scale) (μ : ProbabilityMeasure (Rd d))
        (z : Rd d) (G : Rd d → Ω → ℝ),
        E24IsCoarseIncrement P W K (e24SplitScale γ r) μ z G →
      Integrable (fun ω => ⨆ u : Osc.box (0 : Rd d) R, |G (z+r.1 • (u : Rd d)) ω|) P ∧
        ∫ ω, (⨆ u : Osc.box (0 : Rd d) R, |G (z+r.1 • (u : Rd d)) ω|) ∂P ≤ C := by
  obtain ⟨H, hH, hn⟩ := e24_averaged_norm_le K
  let L := (H/γ.1)^2
  let C := 2 * Osc.blockConst d L (Real.sqrt d * R) + 1
  have hC : 0 < C := by
    have h := Osc.blockConst_nonneg d (L := L) (by positivity : 0 ≤ Real.sqrt d * R)
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW r μ z G hG
  let Y : Rd d → Ω → ℝ := fun u => G (z+r.1 • u)
  have hYg : IsGaussianProcess Y P :=
    ((hW.isGaussianProcess_comp (fun x => e24AveragedCoarse K (e24SplitScale γ r) μ x z)).congr
      (fun x => (hG.2.2.2 x).symm)).comp_right (fun u => z+r.1 • u)
  have hY0 (u : Rd d) : ∫ ω, Y u ω ∂P = 0 :=
    (integral_congr_ae (hG.2.2.2 _)).trans (hW.integral_eq_zero _)
  have hYc (ω : Ω) : Continuous (fun u => Y u ω) :=
    (hG.1 ω).comp (continuous_const.add (continuous_id.const_smul r.1))
  have hYz (ω : Ω) : Y 0 ω = 0 := by simpa [Y] using hG.2.2.1 ω
  have hYi (u v : Rd d) : ∫ ω, (Y u ω-Y v ω)^2 ∂P ≤ L * ‖u-v‖^2 := by
    rw [HigherDimLQGMetric.wns_integral_sub_sq hW hG.2.2.2, e24_averaged_sub]
    have h := hn (e24SplitScale γ r) μ (z+r.1 • u) (z+r.1 • v)
    have he : (z+r.1 • u)-(z+r.1 • v) = r.1 • (u-v) := by module
    rw [he, norm_smul, Real.norm_of_nonneg r.2.le] at h
    have hh : ‖e24AveragedCoarse K (e24SplitScale γ r) μ (z+r.1 • u) (z+r.1 • v)‖ ≤
        (H/γ.1)*‖u-v‖ := h.trans_eq (by
          dsimp [e24SplitScale]
          field_simp [r.2.ne', γ.2.ne'])
    simpa only [L, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  obtain ⟨hI, hm⟩ := e24_gaussian_buffer_mean P Y hYg hY0 hYc hYz (sq_nonneg _) hR hYi
  exact ⟨hI, hm.trans (by dsimp [C]; linarith)⟩

end PositiveQMetric
