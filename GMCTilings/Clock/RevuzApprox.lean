import GMCTilings.Clock.Green

/-!
# The first and second moments of the mollified clock

`lintegral_clockApprox_eq`: the expected mollified clock, in terms of `heatInt`. `lintegral_sq_clockApprox_le`: Kato's second moment bound, `E A_t² ≤ 2 C²` when the potential is at most `C` from every start.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- The derivative of `-(A_t - A_s)²` gives `A_t² = 2 ∫_0^t G_s (A_t - A_s) ds`. -/
theorem sq_integral_eq {G : ℝ → ℝ} (hG : Continuous G) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, G u) ^ 2 = 2 * ∫ s in (0 : ℝ)..t, G s * ((∫ u in (0 : ℝ)..t, G u) - ∫ u in (0 : ℝ)..s, G u) := by
  set A : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, G u with hA
  have hd : ∀ s, HasDerivAt A (G s) s := fun s => (hG.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hc : Continuous A := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hF : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => -(A t - A s) ^ 2) (2 * (G s * (A t - A s))) s := by
    intro s _
    have h : HasDerivAt (fun s => -((A t - A s) * (A t - A s))) (-((0 - G s) * (A t - A s) + (A t - A s) * (0 - G s))) s :=
      ((((hasDerivAt_const s (A t)).sub (hd s))).fun_mul ((hasDerivAt_const s (A t)).sub (hd s))).fun_neg
    have e : (fun s => -(A t - A s) ^ 2) = fun s => -((A t - A s) * (A t - A s)) := by
      funext u
      ring
    rw [e]
    exact h.congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_const.mul (hG.mul (continuous_const.sub hc))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  have h0 : A 0 = 0 := by simp [hA]
  rw [h]
  simp only [sub_self, h0]
  ring

section
variable (μ : Measure (Euc d)) [IsLocallyFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
include hε

theorem continuous_mollDens_toNNReal (w : BrownianPath d) : Continuous fun s : ℝ => mollDens μ ε (w s.toNNReal) :=
  (continuous_mollDens μ hε).comp (w.continuous.comp continuous_real_toNNReal)

theorem ofReal_clockApprox (w : BrownianPath d) (t : ℝ≥0) :
    ENNReal.ofReal (clockApprox μ ε w t) = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (mollDens μ ε (w s.toNNReal)) := by
  have hc := continuous_mollDens_toNNReal μ hε w
  have e : clockApprox μ ε w t = ∫ s in Ioc (0 : ℝ) t, mollDens μ ε (w s.toNNReal) := by
    rw [clockApprox, intervalIntegral.integral_of_le t.coe_nonneg]
    rfl
  rw [e, ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun s => mollDens_nonneg hε _ _)]

theorem ofReal_mollDens (z : Euc d) : ENNReal.ofReal (mollDens μ ε z) = ∫⁻ u, ENNReal.ofReal (mollTest ε u z) ∂μ := by
  unfold mollDens
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_mollTest_measure μ ε z) (ae_of_all _ fun y => mollTest_nonneg hε z y)]
  exact lintegral_congr fun u => by rw [mollTest_comm hε]

theorem measurable_ofReal_mollDens_path (x : Euc d) :
    Measurable fun p : ℝ × BrownianPath d => ENNReal.ofReal (mollDens μ ε (x + p.2 p.1.toNNReal)) :=
  ((continuous_mollDens μ hε).measurable.comp (measurable_const.add measurable_eval_toNNReal)).ennreal_ofReal

theorem lintegral_ofReal_mollDens_eval (x : Euc d) (t : ℝ≥0) :
    ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) ∂euclideanWienerLaw d =
      ∫⁻ ω, ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t) ∂euclideanWienerLaw d := by
  have hm := measurable_ofReal_mollDens_path μ hε x
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun ω => (ofReal_clockApprox μ hε (pathFrom x ω) t).symm

/-- The expected mollified clock. -/
theorem lintegral_clockApprox_eq (x : Euc d) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t) ∂euclideanWienerLaw d =
      ∫⁻ u, (∫⁻ y, ENNReal.ofReal (mollTest ε u y) * heatInt t (x - y)) ∂μ := by
  have hD : Measurable fun y : Euc d => ENNReal.ofReal (mollDens μ ε y) := (continuous_mollDens μ hε).measurable.ennreal_ofReal
  have hK : Measurable fun p : ℝ × Euc d => ENNReal.ofReal (heatK p.1 (x - p.2)) :=
    (measurable_heatK_uncurry.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))).ennreal_ofReal
  have hH : Measurable fun y : Euc d => heatInt t (x - y) := (measurable_heatInt t).comp (measurable_const.sub measurable_id)
  rw [← lintegral_ofReal_mollDens_eval μ hε x t]
  calc ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) ∂euclideanWienerLaw d
      = ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y, ENNReal.ofReal (mollDens μ ε y) * ENNReal.ofReal (heatK s (x - y)) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hs' : s.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs.1).ne'
        have h := lintegral_eval_eq_heat x hs' hD
        rw [Real.coe_toNNReal _ hs.1.le] at h
        exact h
    _ = ∫⁻ y, ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (mollDens μ ε y) * ENNReal.ofReal (heatK s (x - y)) := by
        refine lintegral_lintegral_swap ?_
        exact ((hD.comp measurable_snd).mul hK).aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (mollDens μ ε y) * heatInt t (x - y) := by
        refine lintegral_congr fun y => ?_
        have hKy : Measurable fun s : ℝ => ENNReal.ofReal (heatK s (x - y)) := hK.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hKy]
        rfl
    _ = ∫⁻ y, ∫⁻ u, ENNReal.ofReal (mollTest ε u y) * heatInt t (x - y) ∂μ := by
        refine lintegral_congr fun y => ?_
        have hmu : Measurable fun u : Euc d => ENNReal.ofReal (mollTest ε u y) :=
          (measurable_ofReal_mollTest hε).comp (measurable_id.prodMk measurable_const)
        rw [ofReal_mollDens μ hε y, lintegral_mul_const _ hmu]
    _ = _ := by
        refine lintegral_lintegral_swap ?_
        exact ((measurable_ofReal_mollTest hε).comp measurable_swap |>.mul (hH.comp measurable_fst)).aemeasurable

theorem ofReal_sq_clockApprox (w : BrownianPath d) (t : ℝ≥0) :
    ENNReal.ofReal (clockApprox μ ε w t) ^ 2 = 2 * ∫⁻ s in Ioc (0 : ℝ) t,
      ENNReal.ofReal (mollDens μ ε (w s.toNNReal)) * ENNReal.ofReal (clockApprox μ ε w t - clockApprox μ ε w s.toNNReal) := by
  have hc := continuous_mollDens_toNNReal μ hε w
  have hA : ∀ s : ℝ, 0 ≤ s → clockApprox μ ε w s.toNNReal = ∫ u in (0 : ℝ)..s, mollDens μ ε (w u.toNNReal) := fun s hs => by
    rw [clockApprox, Real.coe_toNNReal _ hs]
    rfl
  have hAt : clockApprox μ ε w t = ∫ u in (0 : ℝ)..t, mollDens μ ε (w u.toNNReal) := by
    have := hA t t.coe_nonneg
    rwa [Real.toNNReal_coe] at this
  have hcA : Continuous fun s : ℝ => ∫ u in (0 : ℝ)..s, mollDens μ ε (w u.toNNReal) :=
    continuous_iff_continuousAt.2 fun s => (hc.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  have hI : Continuous fun s : ℝ => mollDens μ ε (w s.toNNReal) *
      ((∫ u in (0 : ℝ)..t, mollDens μ ε (w u.toNNReal)) - ∫ u in (0 : ℝ)..s, mollDens μ ε (w u.toNNReal)) :=
    hc.mul (continuous_const.sub hcA)
  have hmono : ∀ s ∈ Ioc (0 : ℝ) t, 0 ≤ clockApprox μ ε w t - clockApprox μ ε w s.toNNReal := fun s hs => by
    have hle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact sub_nonneg.2 (monotone_clockApprox μ hε w hle)
  have h1 := sq_integral_eq hc t
  rw [intervalIntegral.integral_of_le t.coe_nonneg (f := fun s : ℝ => mollDens μ ε (w s.toNNReal) * _)] at h1
  rw [← hAt] at h1
  have hnn : 0 ≤ clockApprox μ ε w t := clockApprox_nonneg μ hε w t
  rw [← ENNReal.ofReal_pow hnn, h1, ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    · norm_num
    · refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [ENNReal.ofReal_mul (mollDens_nonneg hε _ _), hA s hs.1.le, hAt]
  · rw [hAt]
    exact (hI.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    refine mul_nonneg (mollDens_nonneg hε _ _) ?_
    have := hmono s hs
    rwa [hA s hs.1.le] at this

theorem measurable_clockApprox_path_toNNReal (x : Euc d) :
    Measurable fun p : ℝ × BrownianPath d => clockApprox μ ε (pathFrom x p.2) p.1.toNNReal := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) (ω : BrownianPath d) => clockApprox μ ε (pathFrom x ω) s.toNNReal)
    (fun ω => ?_) (fun s => ?_)
  · exact (continuous_clockApprox μ hε _).comp continuous_real_toNNReal
  · exact (measurable_clockApprox_path μ hε s.toNNReal).comp (measurable_pathFrom x)

/-- **Kato's second moment bound.** -/
theorem lintegral_sq_clockApprox_le {C : ℝ≥0∞} {t : ℝ≥0}
    (hU : ∀ r ≤ t, ∀ z, ∫⁻ ω, ENNReal.ofReal (clockApprox μ ε (pathFrom z ω) r) ∂euclideanWienerLaw d ≤ C) (x : Euc d) :
    ∫⁻ ω, ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t) ^ 2 ∂euclideanWienerLaw d ≤ 2 * (C * C) := by
  have hm1 := measurable_ofReal_mollDens_path μ hε x
  have hm2 : Measurable fun p : ℝ × BrownianPath d => ENNReal.ofReal (clockApprox μ ε (pathFrom x p.2) t - clockApprox μ ε (pathFrom x p.2) p.1.toNNReal) :=
    (((measurable_clockApprox_path μ hε t).comp ((measurable_pathFrom x).comp measurable_snd)).sub
      (measurable_clockApprox_path_toNNReal μ hε x)).ennreal_ofReal
  have hm : Measurable fun p : ℝ × BrownianPath d => ENNReal.ofReal (mollDens μ ε (x + p.2 p.1.toNNReal)) *
      ENNReal.ofReal (clockApprox μ ε (pathFrom x p.2) t - clockApprox μ ε (pathFrom x p.2) p.1.toNNReal) := hm1.mul hm2
  have hstep : ∀ s ∈ Ioc (0 : ℝ) t, ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) *
      ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t - clockApprox μ ε (pathFrom x ω) s.toNNReal) ∂euclideanWienerLaw d ≤
      C * ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) ∂euclideanWienerLaw d := by
    intro s hs
    have hle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    set s' := s.toNNReal with hs'
    set r := t - s' with hr
    set F : BrownianPath d → ℝ≥0∞ := fun w => ENNReal.ofReal (mollDens μ ε (w 0)) * ENNReal.ofReal (clockApprox μ ε w r) with hF
    have hFm : Measurable F :=
      ((continuous_mollDens μ hε).measurable.comp (continuous_eval_const (0 : ℝ≥0)).measurable).ennreal_ofReal.mul
        (measurable_clockApprox_path μ hε r).ennreal_ofReal
    have hD : Measurable fun y : Euc d => ENNReal.ofReal (mollDens μ ε y) := (continuous_mollDens μ hε).measurable.ennreal_ofReal
    have heq : ∀ ω : BrownianPath d, ENNReal.ofReal (mollDens μ ε (x + ω s')) *
        ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t - clockApprox μ ε (pathFrom x ω) s') = F (shiftPath s' (pathFrom x ω)) := by
      intro ω
      have e0 : shiftPath s' (pathFrom x ω) 0 = x + ω s' := by simp [shiftPath_apply]
      have e1 : clockApprox μ ε (pathFrom x ω) t - clockApprox μ ε (pathFrom x ω) s' = clockApprox μ ε (shiftPath s' (pathFrom x ω)) r := by
        have := clockApprox_add μ hε (pathFrom x ω) s' r
        rw [hr, add_tsub_cancel_of_le hle] at this
        rw [this]
        ring
      rw [hF]
      simp only
      rw [e0, e1]
    have hinner : ∀ z : Euc d, ∫⁻ ω', F (pathFrom z ω') ∂euclideanWienerLaw d ≤ ENNReal.ofReal (mollDens μ ε z) * C := by
      intro z
      have hae : ∀ᵐ ω' ∂euclideanWienerLaw d, F (pathFrom z ω') = ENNReal.ofReal (mollDens μ ε z) * ENNReal.ofReal (clockApprox μ ε (pathFrom z ω') r) := by
        filter_upwards [ae_startAt_zero z] with ω' h0
        have e : pathFrom z ω' 0 = z := by
          rw [startAt_apply, mul_zero] at h0
          exact h0
        rw [hF]
        simp only
        rw [e]
      have hmz : Measurable fun ω' : BrownianPath d => ENNReal.ofReal (clockApprox μ ε (pathFrom z ω') r) :=
        ((measurable_clockApprox_path μ hε r).comp (measurable_pathFrom z)).ennreal_ofReal
      rw [lintegral_congr_ae hae, lintegral_const_mul _ hmz]
      gcongr
      exact hU r tsub_le_self z
    calc _ = ∫⁻ ω, F (shiftPath s' (pathFrom x ω)) ∂euclideanWienerLaw d := lintegral_congr heq
      _ = ∫⁻ z, ∫⁻ ω', F (pathFrom z ω') ∂euclideanWienerLaw d ∂((euclideanWienerLaw d).map fun ω => x + ω s') := lintegral_shift_pathFrom x s' hFm
      _ ≤ ∫⁻ z, ENNReal.ofReal (mollDens μ ε z) * C ∂((euclideanWienerLaw d).map fun ω => x + ω s') := lintegral_mono hinner
      _ = C * ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s')) ∂euclideanWienerLaw d := by
          have hmap : Measurable fun ω : BrownianPath d => x + ω s' := measurable_const.add (continuous_eval_const s').measurable
          have hmc : Measurable fun ω : BrownianPath d => ENNReal.ofReal (mollDens μ ε (x + ω s')) := hD.comp hmap
          rw [lintegral_map (hD.mul_const C) hmap, lintegral_mul_const _ hmc, mul_comm]
  have hG : Measurable fun s : ℝ => ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) ∂euclideanWienerLaw d :=
    hm1.lintegral_prod_right'
  calc ∫⁻ ω, ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t) ^ 2 ∂euclideanWienerLaw d
      = ∫⁻ ω, 2 * (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) *
          ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t - clockApprox μ ε (pathFrom x ω) s.toNNReal)) ∂euclideanWienerLaw d :=
        lintegral_congr fun ω => ofReal_sq_clockApprox μ hε (pathFrom x ω) t
    _ = 2 * ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) *
          ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t - clockApprox μ ε (pathFrom x ω) s.toNNReal)) ∂euclideanWienerLaw d :=
        lintegral_const_mul' _ _ (by norm_num)
    _ = 2 * ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) *
          ENNReal.ofReal (clockApprox μ ε (pathFrom x ω) t - clockApprox μ ε (pathFrom x ω) s.toNNReal) ∂euclideanWienerLaw d := by
        congr 1
        exact lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ ≤ 2 * ∫⁻ s in Ioc (0 : ℝ) t, C * ∫⁻ ω, ENNReal.ofReal (mollDens μ ε (x + ω s.toNNReal)) ∂euclideanWienerLaw d := by
        exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc hstep)
    _ ≤ 2 * (C * C) := by
        rw [lintegral_const_mul _ hG, lintegral_ofReal_mollDens_eval μ hε x t]
        gcongr
        exact hU t le_rfl x

end

end GMCTilings
