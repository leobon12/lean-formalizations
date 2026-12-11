import ParameterizedWalk.Brownian.PCAFUniqueness

/-!
# The Feynman–Kac integral equation for a continuous potential

Blueprint W5, Lemma 9.10 (Step 4), Remark 9.10.B, without Itô's formula. For a bounded continuous `V ≥ 0`, a bounded measurable
`g` and a bounded open set `W`, let `u(x) = E_x[g(B_τ) exp(-∫_0^τ V(B_s) ds)]`, `τ = τ_W`. Then

`u(x) = E_x[g(B_τ)] - ∫ V u dm`, with `m` the occupation measure of `W` (`fkValue_eq_sub`).

The proof: pathwise, `1 - e^{-a_τ} = ∫_0^τ V(B_t) e^{-(a_τ - a_t)} dt`; the Markov property at the fixed time `t`
(`integral_mul_shift_startAt`), and Fubini.

* `fkFunctional`, `fkValue`: the functional and its mean;
* `sub_fkFunctional_eq_setIntegral`: the pathwise identity;
* `fkValue_eq_sub`: the integral equation;
* `integral_occupationMeasure_eq`, `integral_occupationMeasure_ball`: integrals against the occupation measure.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Functional

variable {V g : Euc d → ℝ} {W : Set (Euc d)}

/-- `Φ(f) = g(f(τ)) exp(-∫_0^τ V(f(s)) ds)`, for `τ = τ_W(f)`. -/
noncomputable def fkFunctional (V g : Euc d → ℝ) (W : Set (Euc d)) (f : BrownianPath d) : ℝ :=
  g (f (pathExitTime W f).toNNReal) *
    Real.exp (-timeIntegral (fun u => V (f u)) (pathExitTime W f).toNNReal)

/-- `u(x) = E_x[Φ(B)]`. -/
noncomputable def fkValue (V g : Euc d → ℝ) (W : Set (Euc d)) (x : Euc d) : ℝ :=
  ∫ ω, fkFunctional V g W (startAt x ω) ∂euclideanWienerLaw d

lemma measurable_eval_time : Measurable fun p : ℝ≥0 × BrownianPath d => p.2 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (f : BrownianPath d) => f t)
    (fun f => f.continuous) (fun t => continuous_eval_const t |>.measurable)

theorem measurable_fkFunctional (hV : Continuous V) (hg : Measurable g) (hW : IsOpen W) :
    Measurable (fkFunctional V g W) := by
  have hτ : Measurable fun f : BrownianPath d => (pathExitTime W f).toNNReal :=
    (measurable_pathExitTime hW).ennreal_toNNReal
  have h1 : Measurable fun f : BrownianPath d => g (f (pathExitTime W f).toNNReal) :=
    hg.comp (measurable_eval_time.comp (hτ.prodMk measurable_id))
  have h2 : Measurable fun f : BrownianPath d => timeIntegral (fun u => V (f u)) (pathExitTime W f).toNNReal :=
    measurable_comp_toNNReal_aux (τ := pathExitTime W)
      (X := fun t f => timeIntegral (fun u => V (f u)) t)
      (fun f => continuous_timeIntegral (hV.comp f.continuous))
      (fun t => measurable_timeIntegral_path hV t) (measurable_pathExitTime hW)
  exact h1.mul (Real.measurable_exp.comp h2.neg)

lemma timeIntegral_nonneg_of_nonneg (hV0 : ∀ y, 0 ≤ V y) (f : BrownianPath d) (t : ℝ≥0) :
    0 ≤ timeIntegral (fun u => V (f u)) t :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => hV0 _

theorem abs_fkFunctional_le (hV0 : ∀ y, 0 ≤ V y) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (f : BrownianPath d) :
    |fkFunctional V g W f| ≤ M := by
  rw [fkFunctional, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h0 := timeIntegral_nonneg_of_nonneg hV0 f (pathExitTime W f).toNNReal
  have h1 : Real.exp (-timeIntegral (fun u => V (f u)) (pathExitTime W f).toNNReal) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hM _)

theorem measurable_fkValue (hV : Continuous V) (hg : Measurable g) (hW : IsOpen W) :
    Measurable (fkValue (d := d) V g W) := by
  have hm : Measurable (Function.uncurry fun (y : Euc d) (ω : BrownianPath d) =>
      fkFunctional V g W (startAt y ω)) :=
    (measurable_fkFunctional hV hg hW).comp measurable_startAt_uncurry
  exact (hm.stronglyMeasurable.integral_prod_right).measurable

theorem abs_fkValue_le (hV0 : ∀ y, 0 ≤ V y) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (x : Euc d) :
    |fkValue V g W x| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := euclideanWienerLaw d)
    (f := fun ω => fkFunctional V g W (startAt x ω)) (C := M)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_fkFunctional_le hV0 hM _)
  simpa [fkValue, probReal_univ] using this

/-- The functional along the shifted path, before the exit time. -/
lemma fkFunctional_shiftPath (hV : Continuous V) {f : BrownianPath d} {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < pathExitTime W f) (hfin : pathExitTime W f ≠ ⊤) :
    fkFunctional V g W (shiftPath r f) = g (f (pathExitTime W f).toNNReal) *
      Real.exp (-(timeIntegral (fun u => V (f u)) (pathExitTime W f).toNNReal -
        timeIntegral (fun u => V (f u)) r)) := by
  have hsum := add_pathExitTime_shiftPath (U := W) hr
  have hfin' : pathExitTime W (shiftPath r f) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum
    exact hfin hsum.symm
  have htn : r + (pathExitTime W (shiftPath r f)).toNNReal = (pathExitTime W f).toNNReal := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal hfin', ENNReal.coe_toNNReal hfin, hsum]
  have hval : shiftPath r f (pathExitTime W (shiftPath r f)).toNNReal = f (pathExitTime W f).toNNReal := by
    rw [← htn]
    rfl
  have hint := timeIntegral_path_add hV f r (pathExitTime W (shiftPath r f)).toNNReal
  rw [htn] at hint
  rw [fkFunctional, hval, hint]
  congr 2
  ring

/-- **The pathwise identity**: `g(f(τ)) - Φ(f) = ∫_0^τ V(f(t)) Φ(θ_t f) dt`. -/
theorem sub_fkFunctional_eq_setIntegral (hV : Continuous V) {f : BrownianPath d} (hfin : pathExitTime W f ≠ ⊤) :
    g (f (pathExitTime W f).toNNReal) - fkFunctional V g W f =
      ∫ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f}.indicator
        (fun t => V (f t.toNNReal) * fkFunctional V g W (shiftPath t.toNNReal f)) t := by
  set τ : ℝ≥0 := (pathExitTime W f).toNNReal with hτ
  have hτc : pathExitTime W f = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hcV : Continuous fun u : ℝ≥0 => V (f u) := hV.comp f.continuous
  have hS : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f} :=
    measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const
  have hset : {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) τ := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo, hτc, ENNReal.coe_lt_coe]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h2.le] at h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h1.le]
  rw [setIntegral_indicator hS, inter_comm, hset]
  -- the primitive
  set b : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, V (f u.toNNReal) with hb
  have hbd : ∀ s, HasDerivAt b (V (f s.toNNReal)) s := fun s => hasDerivAt_primitive hcV s
  have hbval : ∀ t : ℝ≥0, b t = timeIntegral (fun u => V (f u)) t := fun t => rfl
  set F : ℝ → ℝ := fun s => Real.exp (-(b τ - b s)) with hF
  have hFd : ∀ s, HasDerivAt F (V (f s.toNNReal) * Real.exp (-(b τ - b s))) s := by
    intro s
    have h1 : HasDerivAt (fun s => -(b τ - b s)) (V (f s.toNNReal)) s :=
      (((hasDerivAt_const s (b τ)).fun_sub (hbd s)).fun_neg).congr_deriv (by ring)
    have h2 := h1.exp
    refine h2.congr_deriv ?_
    ring
  have hcont : Continuous fun s : ℝ => V (f s.toNNReal) * Real.exp (-(b τ - b s)) := by
    have hbc : Continuous b := continuous_iff_continuousAt.2 fun s => (hbd s).continuousAt
    exact (hcV.comp continuous_real_toNNReal).mul
      (Real.continuous_exp.comp ((continuous_const.sub hbc).neg))
  have hfund : ∫ s in (0 : ℝ)..τ, V (f s.toNNReal) * Real.exp (-(b τ - b s)) = F τ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hFd s) (hcont.intervalIntegrable _ _)
  have hb0 : b 0 = 0 := by simp [hb]
  have hFτ : F τ = 1 := by simp [hF]
  have hF0 : F 0 = Real.exp (-timeIntegral (fun u => V (f u)) τ) := by
    simp only [hF, hb0, sub_zero]
    rw [hbval]
  have hint : ∫ t in Ioo (0 : ℝ) τ, V (f t.toNNReal) * fkFunctional V g W (shiftPath t.toNNReal f) =
      g (f τ) * (F τ - F 0) := by
    rw [← hfund, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le τ.coe_nonneg,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have htτ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime W f := by
      rw [hτc, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.1.le]
      exact ht.2
    rw [fkFunctional_shiftPath hV htτ hfin, ← hτ]
    have e1 : b t = timeIntegral (fun u => V (f u)) t.toNNReal := by
      rw [← hbval, Real.coe_toNNReal _ ht.1.le]
    have e2 : b τ = timeIntegral (fun u => V (f u)) τ := hbval τ
    rw [e1, e2]
    ring
  rw [hint, hFτ, hF0, fkFunctional, ← hτ]
  ring

end Functional

/-! ### Integrals against the occupation measure -/

section Occupation

variable {W : Set (Euc d)} {x : Euc d}

/-- The killed product measure of the occupation measure has finite mass. -/
lemma prod_killed_ne_top (hd : 1 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (x : Euc d) :
    ((euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ))))
      {p : BrownianPath d × ℝ | (p.2.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x p.1)} ≠ ⊤ := by
  have h := occupationMeasure_univ hW x
  rw [occupationMeasure, Measure.map_apply (measurable_startAt_time x) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [h]
  exact lintegral_pathExitTime_ne_top hd hb x

/-- A bounded measurable function of the killed `(ω, t)`, as an integrable function. -/
lemma integrable_indicator_killed (hd : 1 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (x : Euc d)
    {H : BrownianPath d × ℝ → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ p, |H p| ≤ C) :
    Integrable ({p : BrownianPath d × ℝ | (p.2.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x p.1)}.indicator H)
      ((euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hS := measurableSet_lt_exit hW x
  rw [integrable_indicator_iff hS]
  refine Measure.integrableOn_of_bounded (M := C) (prod_killed_ne_top hd hW hb x)
    hH.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hC p

/-- `∫ ψ dm = E_x ∫_0^τ ψ(B_t) dt`, on the killed product space. -/
lemma integral_occupationMeasure_eq_prod (hW : IsOpen W) (x : Euc d) {ψ : Euc d → ℝ} (hψ : Measurable ψ) :
    ∫ y, ψ y ∂occupationMeasure W x =
      ∫ p, {p : BrownianPath d × ℝ | (p.2.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x p.1)}.indicator
        (fun p => ψ (startAt x p.1 p.2.toNNReal)) p ∂(euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ))) := by
  have hS := measurableSet_lt_exit hW x
  rw [occupationMeasure, integral_map (measurable_startAt_time x).aemeasurable hψ.aestronglyMeasurable,
    integral_indicator hS]

/-- `∫_0^∞ 1_{t < τ} ψ(f(t)) dt = ∫_0^τ ψ(f(t)) dt`, for continuous `ψ`. -/
lemma setIntegral_indicator_eq_timeIntegral {ψ : Euc d → ℝ} {f : BrownianPath d}
    (hfin : pathExitTime W f ≠ ⊤) :
    ∫ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f}.indicator
      (fun t => ψ (f t.toNNReal)) t = timeIntegral (fun u => ψ (f u)) (pathExitTime W f).toNNReal := by
  set τ : ℝ≥0 := (pathExitTime W f).toNNReal with hτ
  have hτc : pathExitTime W f = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hS : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f} :=
    measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const
  have hset : {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W f} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) τ := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo, hτc, ENNReal.coe_lt_coe]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h2.le] at h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h1.le]
  rw [setIntegral_indicator hS, inter_comm, hset, timeIntegral, intervalIntegral.integral_of_le τ.coe_nonneg,
    integral_Ioc_eq_integral_Ioo]

/-- The section at `ω` of the indicator of the killed set. -/
lemma indicator_killed_section (H : BrownianPath d × ℝ → ℝ) (ω : BrownianPath d) (t : ℝ) :
    {p : BrownianPath d × ℝ | (p.2.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x p.1)}.indicator H (ω, t) =
      {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x ω)}.indicator (fun t => H (ω, t)) t := by
  by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x ω)
  · rw [indicator_of_mem (show (ω, t) ∈ _ from ht), indicator_of_mem (show t ∈ _ from ht)]
  · rw [indicator_of_notMem (show (ω, t) ∉ _ from ht), indicator_of_notMem (show t ∉ _ from ht)]

/-- `∫ ψ dm = E_x ∫_0^τ ψ(B_t) dt`, for `ψ` continuous and bounded (signed). -/
theorem integral_occupationMeasure_continuous (hd : 1 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    {ψ : Euc d → ℝ} (hψ : Continuous ψ) {C : ℝ} (hC : ∀ y, |ψ y| ≤ C) (x : Euc d) :
    ∫ y, ψ y ∂occupationMeasure W x =
      ∫ ω, timeIntegral (fun u => ψ (startAt x ω u)) (pathExitTime W (startAt x ω)).toNNReal
        ∂euclideanWienerLaw d := by
  have hH : Measurable fun p : BrownianPath d × ℝ => ψ (startAt x p.1 p.2.toNNReal) :=
    hψ.measurable.comp (measurable_startAt_time x)
  rw [integral_occupationMeasure_eq_prod hW x hψ.measurable,
    integral_prod _ (integrable_indicator_killed hd hW hb x hH fun p => hC _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_pathExitTime_ne_top hd hb x] with ω hω
  rw [← setIntegral_indicator_eq_timeIntegral hω]
  exact integral_congr_ae (Eventually.of_forall fun t => indicator_killed_section _ ω t)

end Occupation

/-! ### The integral equation -/

section Equation

variable {V g : Euc d → ℝ} {W : Set (Euc d)}

lemma measurable_shiftPath_uncurry : Measurable fun p : ℝ≥0 × BrownianPath d => shiftPath p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  change Measurable fun p : ℝ≥0 × BrownianPath d => p.2 (p.1 + u)
  exact measurable_eval_time.comp ((measurable_fst.add_const u).prodMk measurable_snd)

/-- **The Feynman–Kac integral equation**: `u(x) = E_x[g(B_τ)] - ∫ V u dm`, for a bounded continuous `V ≥ 0` (Paper Lemma 9.10,
(9.26–27), for continuous potentials). -/
theorem fkValue_eq_sub (hd : 1 ≤ d) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) {C : ℝ} (hVC : ∀ y, V y ≤ C)
    (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) (hW : IsOpen W) (hb : Bornology.IsBounded W) (x : Euc d) :
    fkValue V g W x = (∫ ω, g (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) ∂euclideanWienerLaw d) -
      ∫ y, V y * fkValue V g W y ∂occupationMeasure W x := by
  classical
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hS := measurableSet_lt_exit hW x
  set S : Set (BrownianPath d × ℝ) := {p | (p.2.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x p.1)} with hSdef
  set Φ := fkFunctional V g W with hΦ
  have hΦm : Measurable Φ := measurable_fkFunctional hV hg hW
  have hΦb : ∀ f, |Φ f| ≤ M := abs_fkFunctional_le hV0 hM
  set u := fkValue (d := d) V g W with hu
  have hum : Measurable u := measurable_fkValue hV hg hW
  have hub : ∀ y, |u y| ≤ M := abs_fkValue_le hV0 hM
  have hVabs : ∀ y, |V y| ≤ C := fun y => by rw [abs_of_nonneg (hV0 y)]; exact hVC y
  have hH₁m : Measurable fun p : BrownianPath d × ℝ =>
      V (startAt x p.1 p.2.toNNReal) * Φ (shiftPath p.2.toNNReal (startAt x p.1)) := by
    refine (hV.measurable.comp (measurable_startAt_time x)).mul (hΦm.comp ?_)
    exact measurable_shiftPath_uncurry.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
      ((measurable_startAt x).comp measurable_fst))
  have hH₂m : Measurable fun p : BrownianPath d × ℝ => V (startAt x p.1 p.2.toNNReal) * u (startAt x p.1 p.2.toNNReal) :=
    (hV.measurable.mul hum).comp (measurable_startAt_time x)
  have hi₁ := integrable_indicator_killed hd hW hb x hH₁m (C := C * M) fun p => by
    rw [abs_mul]
    exact mul_le_mul (hVabs _) (hΦb _) (abs_nonneg _) hC0
  have hi₂ := integrable_indicator_killed hd hW hb x hH₂m (C := C * M) fun p => by
    rw [abs_mul]
    exact mul_le_mul (hVabs _) (hub _) (abs_nonneg _) hC0
  -- Step A: the pathwise identity
  have hA : ∫ p, S.indicator (fun p => V (startAt x p.1 p.2.toNNReal) * Φ (shiftPath p.2.toNNReal (startAt x p.1))) p
      ∂(euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ))) =
      ∫ ω, (g (startAt x ω (pathExitTime W (startAt x ω)).toNNReal) - Φ (startAt x ω)) ∂euclideanWienerLaw d := by
    rw [integral_prod _ hi₁]
    refine integral_congr_ae ?_
    filter_upwards [ae_pathExitTime_ne_top hd hb x] with ω hω
    exact (sub_fkFunctional_eq_setIntegral hV hω).symm
  -- Step B: the Markov property at the fixed time `t`
  have hB : ∫ p, S.indicator (fun p => V (startAt x p.1 p.2.toNNReal) * Φ (shiftPath p.2.toNNReal (startAt x p.1))) p
      ∂(euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ))) =
      ∫ p, S.indicator (fun p => V (startAt x p.1 p.2.toNNReal) * u (startAt x p.1 p.2.toNNReal)) p
      ∂(euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [integral_prod_symm _ hi₁, integral_prod_symm _ hi₂]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    set r : ℝ≥0 := t.toNNReal with hr
    have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ => ((r : ℝ≥0) : ℝ≥0∞)) :=
      isStoppingTime_const (speedTwoFiltration d) r
    have hms : hτ.measurableSpace = speedTwoFiltration d r :=
      IsStoppingTime.measurableSpace_const (speedTwoFiltration d) r
    have hT := isStoppingTime_pathExitTime hW x
    have hGset : MeasurableSet[speedTwoFiltration d r] {ω | (r : ℝ≥0∞) < pathExitTime W (startAt x ω)} := by
      have := (hT.measurableSet_le r).compl
      convert this using 1
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff]
      exact not_le.symm
    set γ : BrownianPath d → ℝ := {ω | (r : ℝ≥0∞) < pathExitTime W (startAt x ω)}.indicator
      fun ω => V (startAt x ω r) with hγ
    have hγm : Measurable[hτ.measurableSpace] γ := by
      rw [hms]
      exact Measurable.indicator (hV.measurable.comp (measurable_startAt_apply x le_rfl)) hGset
    have hγb : ∀ ω, |γ ω| ≤ C := fun ω => by
      by_cases hω : (r : ℝ≥0∞) < pathExitTime W (startAt x ω)
      · rw [hγ, indicator_of_mem (show ω ∈ _ from hω)]
        exact hVabs _
      · rw [hγ, indicator_of_notMem (show ω ∉ _ from hω)]
        simpa using hC0
    have hmain := integral_mul_shift_startAt hτ (Eventually.of_forall fun _ => ENNReal.coe_ne_top) x hγm hγb hΦm hΦb
    simp only [ENNReal.toNNReal_coe] at hmain
    have e₁ : ∀ ω, S.indicator (fun p => V (startAt x p.1 p.2.toNNReal) * Φ (shiftPath p.2.toNNReal (startAt x p.1)))
        (ω, t) = γ ω * Φ (shiftPath r (startAt x ω)) := fun ω => by
      by_cases hω : (r : ℝ≥0∞) < pathExitTime W (startAt x ω)
      · rw [indicator_of_mem (show (ω, t) ∈ S from hω), hγ, indicator_of_mem (show ω ∈ _ from hω)]
      · rw [indicator_of_notMem (show (ω, t) ∉ S from hω), hγ, indicator_of_notMem (show ω ∉ _ from hω), zero_mul]
    have e₂ : ∀ ω, S.indicator (fun p => V (startAt x p.1 p.2.toNNReal) * u (startAt x p.1 p.2.toNNReal))
        (ω, t) = γ ω * ∫ ω', Φ (startAt (startAt x ω r) ω') ∂euclideanWienerLaw d := fun ω => by
      by_cases hω : (r : ℝ≥0∞) < pathExitTime W (startAt x ω)
      · rw [indicator_of_mem (show (ω, t) ∈ S from hω), hγ, indicator_of_mem (show ω ∈ _ from hω)]
        rfl
      · rw [indicator_of_notMem (show (ω, t) ∉ S from hω), hγ, indicator_of_notMem (show ω ∉ _ from hω), zero_mul]
    exact (integral_congr_ae (Eventually.of_forall e₁)).trans
      (hmain.trans (integral_congr_ae (Eventually.of_forall fun ω => (e₂ ω).symm)))
  -- Step C: back to the occupation measure
  have hC : ∫ y, V y * u y ∂occupationMeasure W x =
      ∫ p, S.indicator (fun p => V (startAt x p.1 p.2.toNNReal) * u (startAt x p.1 p.2.toNNReal)) p
      ∂(euclideanWienerLaw d).prod (volume.restrict (Ioi (0 : ℝ))) :=
    integral_occupationMeasure_eq_prod hW x (hV.measurable.mul hum)
  have hgi : Integrable (fun ω => g (startAt x ω (pathExitTime W (startAt x ω)).toNNReal)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := M) (hg.comp (measurable_exit_position hW x)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hM _
  have hΦi : Integrable (fun ω => Φ (startAt x ω)) (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := M) (hΦm.comp (measurable_startAt x)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hΦb _
  rw [hC, ← hB, hA, integral_sub hgi hΦi]
  change u x = _ - (_ - u x)
  ring

end Equation

end ParameterizedWalk
