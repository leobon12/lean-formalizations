import LBMHigherDim.Spectral.Kernel

/-!
# Corollary L3.9: the spectral moments are the time integrals of every heat kernel (blueprint L3, Corollary L3.9, (2.12))

For `ν` satisfying Hypothesis L2A.1 and Lemma L3.8, and a Borel kernel `p` with `P_t(x, ·) = p_t(x, ·) ν` for all `t > 0`:
* (a) `ae_eq_psiKernel_of_density`: every density of `∫ ψ(t) P_t(x,·) dt` agrees with `k_ψ(x,·)` `ν`-a.e.;
* (b) `ae_forall_lintegral_heatKernel_eq`: for each `x`, off ONE `ν`-null set of `y`, `∫_0^∞ ψ(t) p_t(x,y) dt = k_ψ(x,y)` for
  every Borel `ψ ≥ 0` (two finite measures on `ℝ` that agree on the rational open intervals).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- `P_t f(x) = ∫ f(y) p_t(x,y) ν(dy)` for a heat kernel `p`. -/
theorem lbmSemigroup_eq_heatKernel {ν : Measure (Euc d)} {p : ℝ × Euc d × Euc d → ℝ≥0} (hp : Measurable p)
    {t : ℝ≥0} (ht : 0 < t) (x : Euc d)
    (hpk : (lbmLawFrom ν x).map (fun q => q.path t) = ν.withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞))
    {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    lbmSemigroup ν t f x = ∫⁻ y, (p ((t : ℝ), x, y) : ℝ≥0∞) * f y ∂ν := by
  unfold lbmSemigroup
  have hev : Measurable fun q : PathSpace d => q.path t := PathSpace.measurable_iff_eval.1 measurable_id t
  have h1 : ∫⁻ q, f (q.path t) ∂(lbmLawFrom ν x) = ∫⁻ y, f y ∂((lbmLawFrom ν x).map fun q => q.path t) :=
    (lintegral_map hf hev).symm
  rw [h1, hpk, lintegral_withDensity_eq_lintegral_mul _ _ hf]
  · rfl
  · exact (hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).coe_nnreal_ennreal

theorem measurable_heatKernel_moment {p : ℝ × Euc d × Euc d → ℝ≥0} (hp : Measurable p) {ψ : ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) (x : Euc d) :
    Measurable fun y => ∫⁻ t in Ioi (0 : ℝ), ψ t * (p (t, x, y) : ℝ≥0∞) := by
  have h1 : Measurable fun q : Euc d × ℝ => (p (q.2, x, q.1) : ℝ≥0∞) :=
    (hp.comp (f := fun q : Euc d × ℝ => (q.2, x, q.1))
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).coe_nnreal_ennreal
  have h : Measurable fun q : Euc d × ℝ => ψ q.2 * (p (q.2, x, q.1) : ℝ≥0∞) :=
    (hψ.comp measurable_snd).mul h1
  exact h.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioi 0))

/-- **Step 1 of Corollary L3.9(b)**: for each Borel `ψ`, `∫_0^∞ ψ(t) p_t(x,y) dt = k_ψ(x,y)` for `ν`-a.e. `y`. -/
theorem ae_lintegral_heatKernel_eq (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν)
    (hPR : PastRevuzStatement ν) {p : ℝ × Euc d × Euc d → ℝ≥0} (hp : Measurable p)
    (hpk : ∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom ν x).map (fun q => q.path t) =
      ν.withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞)) (x : Euc d) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∀ᵐ y ∂ν, ∫⁻ t in Ioi (0 : ℝ), ψ t * (p (t, x, y) : ℝ≥0∞) = psiKernel ν ψ x y := by
  have := hν.1.1
  have hk : Measurable fun y => psiKernel ν ψ x y :=
    (measurable_psiKernel ν hψ).comp (f := fun y : Euc d => (x, y)) (measurable_const.prodMk measurable_id)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_heatKernel_moment hp hψ x) hk
    fun S hS _ => ?_
  have hpm1 : Measurable fun q : ℝ × Euc d => (p (q.1, x, q.2) : ℝ≥0∞) :=
    (hp.comp (f := fun q : ℝ × Euc d => (q.1, x, q.2)) (measurable_fst.prodMk (measurable_const.prodMk
      measurable_snd))).coe_nnreal_ennreal
  have hpm : Measurable fun q : ℝ × Euc d => ψ q.1 * (p (q.1, x, q.2) : ℝ≥0∞) :=
    (hψ.comp measurable_fst).mul hpm1
  have h5 := lintegral_psiKernel hd hν hPR x hψ (measurable_one.indicator hS)
  calc ∫⁻ y in S, (∫⁻ t in Ioi (0 : ℝ), ψ t * (p (t, x, y) : ℝ≥0∞)) ∂ν
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in S, ψ t * (p (t, x, y) : ℝ≥0∞) ∂ν :=
        lintegral_lintegral_swap (f := fun y t => ψ t * (p (t, x, y) : ℝ≥0∞))
          (hpm.comp measurable_swap).aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), ψ t * lbmSemigroup ν t.toNNReal (S.indicator 1) x := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
        have hm : Measurable fun y : Euc d => (p (t, x, y) : ℝ≥0∞) :=
          (hp.comp (f := fun y : Euc d => (t, x, y))
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))).coe_nnreal_ennreal
        rw [lbmSemigroup_eq_heatKernel hp ht' x (hpk _ ht' x) (measurable_one.indicator hS),
          Real.coe_toNNReal _ (le_of_lt ht), lintegral_const_mul _ hm, ← lintegral_indicator hS]
        congr 1
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ S <;> simp [hy]
    _ = ∫⁻ y, S.indicator 1 y * psiKernel ν ψ x y ∂ν := h5
    _ = ∫⁻ y in S, psiKernel ν ψ x y ∂ν := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ S <;> simp [hy]

/-- `e(t) = e^{−t}`. -/
noncomputable def expNeg (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-t))

theorem measurable_expNeg : Measurable expNeg :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)

theorem lintegral_expNeg_Ioi : ∫⁻ t in Ioi (0 : ℝ), expNeg t = 1 := by
  unfold expNeg
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Eventually.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- The law of the clock value under the bridges, weighted by the heat kernel: `ν_{x,y}(E) = k_{1_E}(x,y)`. -/
noncomputable def clockValueMeasure (ν : Measure (Euc d)) (x y : Euc d) : Measure ℝ :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (heat t x y)).bind
    fun t => (bridge x y t.toNNReal).map fun ω => (pcafClock ν ω t.toNNReal).toReal

theorem lintegral_clockValueMeasure (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (x y : Euc d)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ v, g v ∂clockValueMeasure ν x y = psiKernel ν g x y := by
  have hFm : ∀ t : ℝ≥0, Measurable fun ω : BrownianPath d => (pcafClock ν ω t).toReal := fun t =>
    (PCAF.measurable_pcafClock t).ennreal_toReal
  have hκ : Measurable fun t : ℝ => (bridge x y t.toNNReal).map fun ω => (pcafClock ν ω t.toNNReal).toReal := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have e : ∀ t : ℝ, ((bridge x y t.toNNReal).map fun ω => (pcafClock ν ω t.toNNReal).toReal) S =
        ∫⁻ ω, S.indicator 1 (pcafClock ν ω t.toNNReal).toReal ∂(bridge x y t.toNNReal) := fun t => by
      rw [Measure.map_apply (hFm _) hS, ← lintegral_indicator_one ((hFm _) hS)]
      rfl
    simp_rw [e]
    exact (measurable_bridgeFunctional ν (measurable_one.indicator hS)).comp (f := fun t : ℝ => ((x, y), t))
      (measurable_const.prodMk measurable_id)
  have hheat : Measurable fun t : ℝ => ENNReal.ofReal (heat t x y) :=
    (measurable_heat_uncurry₃.comp (f := fun t : ℝ => (t, x, y)) (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hin : Measurable fun t : ℝ =>
      ∫⁻ v, g v ∂((bridge x y t.toNNReal).map fun ω => (pcafClock ν ω t.toNNReal).toReal) :=
    (Measure.measurable_lintegral hg).comp hκ
  unfold clockValueMeasure psiKernel
  rw [Measure.lintegral_bind hκ.aemeasurable hg.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hheat hin]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [lintegral_map hg (hFm _), mul_comm]

/-- **Corollary L3.9(b)** (blueprint L3, (2.12)): for each `x`, off ONE `ν`-null set of `y`,
`∫_0^∞ ψ(t) p_t(x,y) dt = k_ψ(x,y)` for every Borel `ψ ≥ 0`. -/
theorem ae_forall_lintegral_heatKernel_eq (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν)
    (hPR : PastRevuzStatement ν) {p : ℝ × Euc d × Euc d → ℝ≥0} (hp : Measurable p)
    (hpk : ∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom ν x).map (fun q => q.path t) =
      ν.withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞)) (x : Euc d) :
    ∀ᵐ y ∂ν, ∀ ψ : ℝ → ℝ≥0∞, Measurable ψ →
      ∫⁻ t in Ioi (0 : ℝ), ψ t * (p (t, x, y) : ℝ≥0∞) = psiKernel ν ψ x y := by
  have := hν.1.1
  have hP := isProbabilityMeasure_lbmLawFrom hd hν.1 hν.2
  set ψq : ℚ × ℚ → ℝ → ℝ≥0∞ := fun q => (Ioo (q.1 : ℝ) q.2).indicator expNeg with hψq
  have hψqm : ∀ q, Measurable (ψq q) := fun q => measurable_expNeg.indicator measurableSet_Ioo
  have hall : ∀ᵐ y ∂ν, ∀ q : ℚ × ℚ,
      ∫⁻ t in Ioi (0 : ℝ), ψq q t * (p (t, x, y) : ℝ≥0∞) = psiKernel ν (ψq q) x y := by
    rw [ae_all_iff]; exact fun q => ae_lintegral_heatKernel_eq hd hν hPR hp hpk x (hψqm q)
  have he := ae_lintegral_heatKernel_eq hd hν hPR hp hpk x measurable_expNeg
  have hfin : ∀ᵐ y ∂ν, psiKernel ν expNeg x y < ⊤ := by
    have hk : Measurable fun y => psiKernel ν expNeg x y :=
      (measurable_psiKernel ν measurable_expNeg).comp (f := fun y : Euc d => (x, y))
        (measurable_const.prodMk measurable_id)
    refine ae_lt_top hk ?_
    have h5 := lintegral_psiKernel hd hν hPR x measurable_expNeg (f := fun _ => 1) measurable_const
    simp only [one_mul] at h5
    rw [← h5]
    have h1 : ∀ t : ℝ, lbmSemigroup ν t.toNNReal (fun _ => 1) x = 1 := fun t => by
      unfold lbmSemigroup; simp
    simp_rw [h1, mul_one, lintegral_expNeg_Ioi]
    exact ENNReal.one_ne_top
  filter_upwards [hall, he, hfin] with y hy hye hyf ψ hψ
  have hpm : Measurable fun t : ℝ => (p (t, x, y) : ℝ≥0∞) :=
    (hp.comp (f := fun t : ℝ => (t, x, y)) (measurable_id.prodMk measurable_const)).coe_nnreal_ennreal
  set M₁ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun t => expNeg t * (p (t, x, y) : ℝ≥0∞)
  set M₂ : Measure ℝ := (clockValueMeasure ν x y).withDensity expNeg
  have hM₁univ : M₁ univ = psiKernel ν expNeg x y := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hye]
  have hM₂univ : M₂ univ = psiKernel ν expNeg x y := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_clockValueMeasure ν x y measurable_expNeg]
  have hfinM : IsFiniteMeasure M₁ := ⟨by rw [hM₁univ]; exact hyf⟩
  have hM : M₁ = M₂ := by
    refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Ioo_rat)
      Real.isPiSystem_Ioo_rat (fun S hS => ?_) (hM₁univ.trans hM₂univ.symm)
    simp only [mem_iUnion, mem_singleton_iff] at hS
    obtain ⟨a, b, -, rfl⟩ := hS
    have hind : ∀ t : ℝ, ψq (a, b) t * (p (t, x, y) : ℝ≥0∞) =
        (Ioo (a : ℝ) b).indicator (fun t => expNeg t * (p (t, x, y) : ℝ≥0∞)) t := fun t => by
      simp only [hψq]; rw [Set.indicator_mul_left]
    rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    simp_rw [← hind]
    rw [hy (a, b), ← lintegral_clockValueMeasure ν x y (hψqm (a, b))]
  have hen : ∀ t, expNeg t ≠ 0 := fun t => by
    unfold expNeg; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have het : ∀ t, expNeg t ≠ ⊤ := fun t => ENNReal.ofReal_ne_top
  set g : ℝ → ℝ≥0∞ := fun t => ψ t * (expNeg t)⁻¹ with hgdef
  have hcancel : ∀ t, expNeg t * (ψ t * (expNeg t)⁻¹) = ψ t := fun t => by
    rw [mul_comm (ψ t), ← mul_assoc, ENNReal.mul_inv_cancel (hen t) (het t), one_mul]
  have hgm : Measurable g := hψ.mul measurable_expNeg.inv
  calc ∫⁻ t in Ioi (0 : ℝ), ψ t * (p (t, x, y) : ℝ≥0∞) = ∫⁻ t, g t ∂M₁ := by
        rw [lintegral_withDensity_eq_lintegral_mul _
          (show Measurable fun t => expNeg t * (p (t, x, y) : ℝ≥0∞) from measurable_expNeg.mul hpm) hgm]
        refine lintegral_congr fun t => ?_
        simp only [Pi.mul_apply, hgdef]
        rw [mul_comm (expNeg t), mul_assoc, hcancel t, mul_comm]
    _ = ∫⁻ t, g t ∂M₂ := by rw [hM]
    _ = ∫⁻ v, ψ v ∂clockValueMeasure ν x y := by
        rw [lintegral_withDensity_eq_lintegral_mul _ measurable_expNeg hgm]
        refine lintegral_congr fun t => ?_
        simp only [Pi.mul_apply, hgdef]
        rw [hcancel t]
    _ = psiKernel ν ψ x y := lintegral_clockValueMeasure ν x y hψ

/-- **Corollary L3.9(a)** (blueprint L3): every Borel density `m̃(x,·)` of `A ↦ ∫_0^∞ ψ(t) P_t 1_A(x) dt` with respect
to `ν` (Definition 2.7(b), the time-integrated kernel) equals `k_ψ(x,·)` `ν`-a.e. -/
theorem ae_eq_psiKernel_of_density (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν)
    (hPR : PastRevuzStatement ν) (x : Euc d) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {m : Euc d → ℝ≥0∞}
    (hm : Measurable m) (hdens : ∀ f : Euc d → ℝ≥0∞, Measurable f →
      ∫⁻ t in Ioi (0 : ℝ), ψ t * lbmSemigroup ν t.toNNReal f x = ∫⁻ y, f y * m y ∂ν) :
    m =ᵐ[ν] psiKernel ν ψ x := by
  have := hν.1.1
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm
    ((measurable_psiKernel ν hψ).comp (f := fun y : Euc d => (x, y)) (measurable_const.prodMk measurable_id))
    fun S hS _ => ?_
  have h1 := hdens _ (measurable_one.indicator hS)
  rw [lintegral_psiKernel hd hν hPR x hψ (measurable_one.indicator hS)] at h1
  have e : ∀ g : Euc d → ℝ≥0∞, ∫⁻ y, S.indicator 1 y * g y ∂ν = ∫⁻ y in S, g y ∂ν := fun g => by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ S <;> simp [hy]
  rw [← e, ← e]
  exact h1.symm

end LBMHigherDim
