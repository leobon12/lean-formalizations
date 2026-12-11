import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# The small-power moment implication in (10.6)

SV-10.6, paper text lines 2060–2068, PDF p. 38. The truncation
argument applies to every positive `p`, including the required `p<1`.
It uses Cauchy–Schwarz on the `p`-th power, rather than an Lp theorem
whose exponent is assumed at least one.
-/

noncomputable section
open MeasureTheory Set Filter Topology

namespace PositiveQMetric

/-- The exact truncation inequality used after (10.6). -/
theorem s10_power_truncation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (h2p : Integrable (fun ω => (Y ω) ^ (2 * p)) μ) :
    (∫ ω, (Y ω) ^ p ∂μ) ≤ r ^ p +
      Real.sqrt (∫ ω, (Y ω) ^ (2 * p) ∂μ) * Real.sqrt (μ.real {ω | r < Y ω}) := by
  let f : Ω → ℝ := fun ω => (Y ω) ^ p
  let S : Set Ω := {ω | r < Y ω}
  let g : Ω → ℝ := S.indicator (fun _ => 1)
  have hS : MeasurableSet S := measurableSet_lt measurable_const hY
  have hfm : Measurable f := hY.pow_const p
  have hfeq : (fun ω => (f ω) ^ (2 : ℝ)) = fun ω => (Y ω) ^ (2 * p) := by
    funext ω
    dsimp [f]
    rw [mul_comm (2 : ℝ) p, Real.rpow_mul (hY0 ω)]
  have hf2 : MemLp f (ENNReal.ofReal 2) μ := by
    norm_num
    apply (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr
    simpa only [← Real.rpow_two, hfeq] using h2p
  have hg2 : MemLp g (ENNReal.ofReal 2) μ := (memLp_const 1).indicator hS
  have hf2' : MemLp f 2 μ := by simpa using hf2
  have hg2' : MemLp g 2 μ := by simpa using hg2
  have hf : Integrable f μ := hf2.integrable (by norm_num)
  have hfg : Integrable (fun ω => f ω * g ω) μ := hf2'.integrable_mul hg2'
  have hpoint : ∀ ω, f ω ≤ r ^ p + f ω * g ω := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [g, Set.indicator_of_mem hω, mul_one]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hr.le p)
    · have hle : Y ω ≤ r := le_of_not_gt hω
      simp only [g, Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact Real.rpow_le_rpow (hY0 ω) hle hp.le
  have hi : (∫ ω, f ω ∂μ) ≤ r ^ p + ∫ ω, f ω * g ω ∂μ := by
    have h := integral_mono_ae hf ((integrable_const (r ^ p)).add hfg)
      (Eventually.of_forall hpoint)
    change (∫ ω, f ω ∂μ) ≤ ∫ ω, r ^ p + f ω * g ω ∂μ at h
    rw [integral_add (integrable_const _) hfg] at h
    simpa using h
  have hg0 : 0 ≤ᵐ[μ] g := Eventually.of_forall fun ω => by
    dsimp [g]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hf0 : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω => Real.rpow_nonneg (hY0 ω) p
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
      Real.HolderConjugate (2 : ℝ) 2) hf0 hg0 hf2 hg2
  have hgeq : (fun ω => (g ω) ^ (2 : ℝ)) = g := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [g, hω]
  have hgi : (∫ ω, g ω ∂μ) = μ.real S := by
    rw [show g = S.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator hS, setIntegral_one_eq_measureReal]
  rw [hfeq, hgeq, hgi, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  exact hi.trans (add_le_add le_rfl hCS)

/-- The moment-convergence implication in SV-10.6 / (10.6). A uniform
`2p` moment bound and convergence in probability imply convergence of
the `p`-th moments, for every `p>0`. -/
theorem s10_power_moments_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (hY0 : ∀ n ω, 0 ≤ Y n ω) {p K : ℝ} (hp : 0 < p)
    (h2p : ∀ n, Integrable (fun ω => (Y n ω) ^ (2 * p)) μ)
    (hK : ∀ n, (∫ ω, (Y n ω) ^ (2 * p) ∂μ) ≤ K)
    (hconv : TendstoInMeasure μ Y atTop (fun _ => 0)) :
    Tendsto (fun n => ∫ ω, (Y n ω) ^ p ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n =>
      ha.trans_le (integral_nonneg fun ω => Real.rpow_nonneg (hY0 n ω) p)
  · intro eps heps
    let r := (eps / 2) ^ (1 / p)
    have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
    have hrp : r ^ p = eps / 2 := by
      dsimp [r]
      rw [one_div, Real.rpow_inv_rpow (by positivity) hp.ne']
    have hprob : Tendsto (fun n => μ.real {ω | r < Y n ω}) atTop (𝓝 0) := by
      have ht := (tendstoInMeasure_iff_measureReal_dist.mp hconv) r hr
      have heq : (fun n => μ.real {ω | r ≤ dist (Y n ω) (0 : ℝ)}) =
          fun n => μ.real {ω | r ≤ Y n ω} := by
        funext n
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hY0 n ω)]
      rw [heq] at ht
      apply squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) ht
      apply measureReal_mono (fun ω hω => ?_) (measure_ne_top μ _)
      change r < Y n ω at hω
      exact hω.le
    have hlim : Tendsto
        (fun n => r ^ p + Real.sqrt K * Real.sqrt (μ.real {ω | r < Y n ω}))
        atTop (𝓝 (r ^ p)) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp hprob
      simpa using (tendsto_const_nhds (x := r ^ p)).add
        ((tendsto_const_nhds (x := Real.sqrt K)).mul hs)
    filter_upwards [hlim.eventually_lt_const (by rw [hrp]; linarith : r ^ p < eps)] with n hn
    apply lt_of_le_of_lt ?_ hn
    have htrunc := s10_power_truncation (hY n) (hY0 n) hp hr (h2p n)
    exact htrunc.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hK n)) (Real.sqrt_nonneg _)))

end PositiveQMetric

#print axioms PositiveQMetric.s10_power_truncation
#print axioms PositiveQMetric.s10_power_moments_tendsto_zero
