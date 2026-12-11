import LBMHigherDim.PCAF.Revuz2.Ext

/-!
# Localization tools for Lemma L2.12 (blueprint L2, Lemma L2.12 and Theorem L2.10(f))

* `lintegral_pcafClock_restrict_ne_top`: `E_x F^{ν|_{B(0,K)}}_t < ∞` (Revuz formula and `heatMeasure_rect_ne_top`);
* `aemeasurable_lintegral_clockMeasure`: `ω ↦ ∫ G(ω, t) dF_t(ω)` is a.e.-measurable for Borel `G ≥ 0`;
* `lintegral_indicator_mul_clockMeasure_locality`: the locality of Theorem L2.10(f) in integral form;
* `locSet K = {y : dist(y, B(0,K+1)ᶜ) > 1}`: Borel, `⊆ B(0,K+1)`, increasing, covering `ℝ^d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- `E_x F^{ν|_{B(0,K)}}_t < ∞`. -/
theorem lintegral_pcafClock_restrict_ne_top (hd : 2 ≤ d) (hν : IsKatoPB ν) {K : ℝ} (hK : 0 < K) (x : Euc d)
    (t : ℝ≥0) : ∫⁻ ω, pcafClock (ν.restrict (ball (0 : Euc d) K)) ω t ∂(bm x) ≠ ⊤ := by
  have := hν.1
  set νK := ν.restrict (ball (0 : Euc d) K) with hνK_def
  have hνK : IsKatoPB νK := IsKatoPB.restrict hν _
  have := hνK.1
  have hΛ := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hνK x
  have hRev := (kato_isStrictPCAF hd hνK).2.1 x ((Ioc 0 (t : ℝ)).indicator 1) 1
    (measurable_one.indicator measurableSet_Ioc) measurable_one
  have hL : ∫⁻ ω, pcafClock νK ω t ∂(bm x) = ∫⁻ ω, ∫⁻ s, (Ioc 0 (t : ℝ)).indicator 1 s *
      (1 : Euc d → ℝ≥0∞) (ω s.toNNReal) ∂clockMeasure (pcafClock νK ω) ∂(bm x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hΛ] with ω hω
    simp only [Pi.one_apply, mul_one]
    rw [lintegral_indicator_one measurableSet_Ioc, clockMeasure_Ioc_eq_sub hω t.coe_nonneg, Real.toNNReal_zero, pcafClock_zero,
      tsub_zero, Real.toNNReal_coe]
  rw [hL, hRev]
  set n : ℕ := ⌈(t : ℝ)⌉₊ with hn
  have htn : (t : ℝ) ≤ n := Nat.le_ceil _
  have hrect : MeasurableSet (Ioc (0 : ℝ) t ×ˢ ball (0 : Euc d) K) := measurableSet_Ioc.prod measurableSet_ball
  refine ne_top_of_le_ne_top (heatMeasure_rect_ne_top hd hν x n 0 t K hK) (le_of_eq ?_)
  rw [← lintegral_indicator_one hrect, lintegral_heatMeasure x n (measurable_one.indicator hrect)]
  set B : ℝ → ℝ≥0∞ := fun s => ∫⁻ y in ball (0 : Euc d) K, ENNReal.ofReal (heat s x y) ∂ν with hB
  have hl : ∀ s, (Ioc 0 (t : ℝ)).indicator 1 s * ∫⁻ y, (1 : Euc d → ℝ≥0∞) y * ENNReal.ofReal (heat s x y) ∂νK =
      (Ioc 0 (t : ℝ)).indicator 1 s * B s := fun s => by simp only [Pi.one_apply, one_mul, hB, hνK_def]
  have hr : ∀ s, ∫⁻ y, (Ioc 0 (t : ℝ) ×ˢ ball (0 : Euc d) K).indicator 1 (s, y) * ENNReal.ofReal (heat s x y) ∂ν =
      (Ioc 0 (t : ℝ)).indicator 1 s * B s := fun s => by
    simp_rw [Set.indicator_prod_one, mul_assoc]
    rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le_one _ _))]
    show _ = _ * ∫⁻ y in ball (0 : Euc d) K, ENNReal.ofReal (heat s x y) ∂ν
    rw [← lintegral_indicator measurableSet_ball]
    congr 1
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball (0 : Euc d) K <;> simp [hy]
  simp_rw [hl, hr]
  have hsupp : (fun s => (Ioc 0 (t : ℝ)).indicator (1 : ℝ → ℝ≥0∞) s * B s).support ⊆ Ioc 0 (t : ℝ) :=
    (Function.support_mul_subset_left _ _).trans Set.support_indicator_subset
  rw [setLIntegral_eq_of_support_subset (hsupp.trans Ioc_subset_Ioi_self),
    setLIntegral_eq_of_support_subset (hsupp.trans (Ioc_subset_Ioc_right htn))]

theorem ae_mem_Ioi_clockMeasure [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) :
    ∀ᵐ t ∂clockMeasure (pcafClock ν ω), t ∈ Ioi (0 : ℝ) := by
  rw [ae_iff]
  have e : {a : ℝ | ¬a ∈ Ioi (0 : ℝ)} = Iic 0 := by ext a; simp
  rw [e]; exact clockMeasure_Iic_zero hω

theorem restrict_Ioi_clockMeasure [IsLocallyFiniteMeasure ν] {ω : BrownianPath d} (hω : ClockExists ν ω) :
    (clockMeasure (pcafClock ν ω)).restrict (Ioi 0) = clockMeasure (pcafClock ν ω) :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioi_clockMeasure hω)

/-- `ω ↦ ∫ G(ω, t) dF_t(ω)` is a.e.-measurable. -/
theorem aemeasurable_lintegral_clockMeasure (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    {G : BrownianPath d × ℝ → ℝ≥0∞} (hG : Measurable G) :
    AEMeasurable (fun ω => ∫⁻ t, G (ω, t) ∂clockMeasure (pcafClock ν ω)) (bm x) := by
  have := hν.1
  have hΛ := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  refine (Measurable.iSup fun n : ℕ => measurable_lintegral_kernel_of_finite (κ := clockKernel ν n)
    (fun ω => isFiniteMeasure_clockKernelFun n ω) (f := fun ω t => G (ω, t)) hG).aemeasurable.congr ?_
  filter_upwards [hΛ] with ω hω
  simp only [lintegral_clockKernel _ hω]
  have hGm : Measurable fun t : ℝ => G (ω, t) := hG.comp (measurable_const.prodMk measurable_id)
  rw [iSup_setLIntegral_Ioc _ hGm, restrict_Ioi_clockMeasure hω]

/-- **Theorem L2.10(f), integral form.** -/
theorem lintegral_indicator_mul_clockMeasure_locality {ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure ν']
    {U : Set (Euc d)} (hU : IsOpen U) (h : ν.restrict U = ν'.restrict U) {ω : BrownianPath d}
    (hω : ClockExists ν ω) (hω' : ClockExists ν' ω) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, {y | 1 < infDist y Uᶜ}.indicator 1 (ω t.toNNReal) * f t ∂clockMeasure (pcafClock ν ω) =
      ∫⁻ t, {y | 1 < infDist y Uᶜ}.indicator 1 (ω t.toNNReal) * f t ∂clockMeasure (pcafClock ν' ω) := by
  have hU₁ : MeasurableSet {y : Euc d | 1 < infDist y Uᶜ} :=
    (isOpen_lt continuous_const (continuous_infDist_pt _)).measurableSet
  have hρ : Measurable fun t : ℝ => {y : Euc d | 1 < infDist y Uᶜ}.indicator (1 : Euc d → ℝ≥0∞) (ω t.toNNReal) :=
    (measurable_one.indicator hU₁).comp (ω.continuous.comp continuous_real_toNNReal).measurable
  have e := LBMHigherDim.pcafClock_locality hU h hω hω'
  have h1 := lintegral_withDensity_eq_lintegral_mul (clockMeasure (pcafClock ν ω)) hρ hf
  have h2 := lintegral_withDensity_eq_lintegral_mul (clockMeasure (pcafClock ν' ω)) hρ hf
  rw [e] at h1
  exact h1.symm.trans h2

/-- `{y : dist(y, B(0,K+1)ᶜ) > 1}`. -/
def locSet (d : ℕ) (K : ℕ) : Set (Euc d) := {y | 1 < infDist y (ball (0 : Euc d) ((K : ℝ) + 1))ᶜ}

theorem measurableSet_locSet (K : ℕ) : MeasurableSet (locSet d K) :=
  (isOpen_lt continuous_const (continuous_infDist_pt _)).measurableSet

theorem locSet_subset (K : ℕ) : locSet d K ⊆ ball (0 : Euc d) ((K : ℝ) + 1) := by
  intro y hy
  by_contra h
  have := infDist_zero_of_mem (show y ∈ (ball (0 : Euc d) ((K : ℝ) + 1))ᶜ from h)
  unfold locSet at hy
  simp only [Set.mem_ofPred_eq, this] at hy
  linarith

theorem monotone_locSet (hd : 1 ≤ d) : Monotone (locSet d) := by
  intro K K' hKK' y hy
  unfold locSet at *
  simp only [Set.mem_ofPred_eq] at *
  refine lt_of_lt_of_le hy (infDist_le_infDist_of_subset ?_ (nonempty_compl.mpr (ball_ne_univ hd _)))
  have hK : (K : ℝ) ≤ K' := Nat.cast_le.mpr hKK'
  exact compl_subset_compl.mpr (ball_subset_ball (by linarith))

theorem exists_mem_locSet (hd : 1 ≤ d) (y : Euc d) : ∃ K, y ∈ locSet d K := by
  obtain ⟨K, hK⟩ := exists_nat_ge (‖y‖ + 1)
  refine ⟨K, ?_⟩
  unfold locSet
  simp only [Set.mem_ofPred_eq]
  refine lt_of_lt_of_le (show (1 : ℝ) < 2 by norm_num) ?_
  rw [le_infDist (nonempty_compl.mpr (ball_ne_univ hd _))]
  intro z hz
  simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hz
  rw [dist_eq_norm]
  have := norm_sub_norm_le z y
  rw [norm_sub_rev] at this
  linarith

end LBMHigherDim.PCAF
