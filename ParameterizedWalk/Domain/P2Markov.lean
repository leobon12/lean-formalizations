import ParameterizedWalk.Brownian.FeynmanKacMollified
import ParameterizedWalk.Domain.P2Stieltjes

/-!
# The Feynman–Kac functional with a source, for continuous potentials (packet PW2-P2)

Paper Lemma 9.10, (9.24), first term, for mollified data: for bounded continuous `V, W ≥ 0` and a bounded open set
`U`, with `T = τ_U`,

`Ψ(f) = ∫_0^T e^{-∫_0^t V(f)} W(f_t) dt` (`sourceFunctional`), `v(x) = E_x[Ψ(B)]` (`sourceValue`).

* `sub_sourceFunctional_eq_setIntegral`: pathwise, `∫_0^T W(f_t) dt - Ψ(f) = ∫_0^T V(f_t) Ψ(θ_t f) dt`
  (integration by parts; `Ψ(θ_t f) = e^{a_t} ∫_t^T e^{-a} W(f)`);
* `lintegral_killed_mul_shift`: the Markov property at fixed times integrated in time,
  `E_x ∫_0^T φ(B_t) Φ(θ_t B) dt = ∫ φ(y) E_y[Φ] dm_x(y)` (`m_x` the occupation measure);
* `sourceValue_eq_sub`: `v = ∫ W dm_· - ∫ V v dm_·`, i.e. `v = G_U[W] - G_U[V v]` (Paper (9.26), mollified);
* `lintegral_sq_timeIntegral_exit_eq`: the second moment `E_x[(∫_0^T W)²] = 2 ∫ W(y) E_y[∫_0^T W] dm_x(y)`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Functional

variable {V W : Euc d → ℝ} {U : Set (Euc d)}

/-- `Ψ(f) = ∫_0^τ e^{-∫_0^t V(f(s)) ds} W(f(t)) dt`, `τ = τ_U(f)`. -/
noncomputable def sourceFunctional (V W : Euc d → ℝ) (U : Set (Euc d)) (f : BrownianPath d) : ℝ :=
  timeIntegral (fun u => Real.exp (-timeIntegral (fun s => V (f s)) u) * W (f u)) (pathExitTime U f).toNNReal

/-- `v(x) = E_x[Ψ(B)]`. -/
noncomputable def sourceValue (V W : Euc d → ℝ) (U : Set (Euc d)) (x : Euc d) : ℝ :=
  ∫ ω, sourceFunctional V W U (startAt x ω) ∂euclideanWienerLaw d

lemma continuous_sourceIntegrand (hV : Continuous V) (hW : Continuous W) (f : BrownianPath d) :
    Continuous fun u : ℝ≥0 => Real.exp (-timeIntegral (fun s => V (f s)) u) * W (f u) :=
  (Real.continuous_exp.comp (continuous_timeIntegral (hV.comp f.continuous)).neg).mul (hW.comp f.continuous)

theorem measurable_sourceFunctional (hV : Continuous V) (hW : Continuous W) (hU : IsOpen U) :
    Measurable (sourceFunctional V W U) := by
  have ha : StronglyAdapted (brownianNaturalFiltration d)
      fun (u : ℝ≥0) (f : BrownianPath d) => Real.exp (-timeIntegral (fun s => V (f s)) u) * W (f u) := by
    intro u
    have h1 := stronglyMeasurable_timeIntegral_path hV u
    have h2 : StronglyMeasurable[brownianNaturalFiltration d u] fun f : BrownianPath d => W (f u) :=
      (hW.measurable.comp (measurable_eval_natural le_rfl)).stronglyMeasurable
    exact (Real.continuous_exp.comp_stronglyMeasurable h1.neg).mul h2
  have hX : ∀ t, Measurable fun f : BrownianPath d =>
      timeIntegral (fun u => Real.exp (-timeIntegral (fun s => V (f s)) u) * W (f u)) t := fun t =>
    ((stronglyAdapted_timeIntegral ha (fun f => continuous_sourceIntegrand hV hW f) t).mono
      ((brownianNaturalFiltration d).le t)).measurable
  exact measurable_comp_toNNReal_aux (τ := pathExitTime U)
    (X := fun t f => timeIntegral (fun u => Real.exp (-timeIntegral (fun s => V (f s)) u) * W (f u)) t)
    (fun f => continuous_timeIntegral (continuous_sourceIntegrand hV hW f)) hX (measurable_pathExitTime hU)

theorem sourceFunctional_nonneg (hW0 : ∀ y, 0 ≤ W y) (f : BrownianPath d) : 0 ≤ sourceFunctional V W U f :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (hW0 _)

/-- `Ψ(f) ≤ ∫_0^τ W(f)`. -/
theorem sourceFunctional_le (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) (hW : Continuous W)
    (hW0 : ∀ y, 0 ≤ W y) (f : BrownianPath d) :
    sourceFunctional V W U f ≤ timeIntegral (fun u => W (f u)) (pathExitTime U f).toNNReal := by
  refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
    (((continuous_sourceIntegrand hV hW f).comp continuous_real_toNNReal).intervalIntegrable _ _)
    (((hW.comp f.continuous).comp continuous_real_toNNReal).intervalIntegrable _ _) fun u _ => ?_
  have h0 := timeIntegral_nonneg_of_nonneg hV0 f u.toNNReal
  have h1 : Real.exp (-timeIntegral (fun s => V (f s)) u.toNNReal) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact mul_le_of_le_one_left (hW0 _) h1

/-- The functional along the shifted path, before the exit time:
`Ψ(θ_r f) = e^{a_r} ∫_r^τ e^{-a_s} W(f_s) ds`, `a = ∫_0^· V(f)`. -/
lemma sourceFunctional_shiftPath (hV : Continuous V) (hW : Continuous W) {f : BrownianPath d} {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < pathExitTime U f) (hfin : pathExitTime U f ≠ ⊤) :
    sourceFunctional V W U (shiftPath r f) = Real.exp (timeIntegral (fun s => V (f s)) r) *
      ∫ s in (r : ℝ)..((pathExitTime U f).toNNReal : ℝ),
        Real.exp (-timeIntegral (fun u => V (f u)) s.toNNReal) * W (f s.toNNReal) := by
  have hsum := add_pathExitTime_shiftPath (U := U) hr
  have hfin' : pathExitTime U (shiftPath r f) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum
    exact hfin hsum.symm
  set τ' := (pathExitTime U (shiftPath r f)).toNNReal with hτ'
  have htn : r + τ' = (pathExitTime U f).toNNReal := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal hfin', ENNReal.coe_toNNReal hfin, hsum]
  set a : ℝ≥0 → ℝ := fun s => timeIntegral (fun u => V (f u)) s with ha
  set F : ℝ≥0 → ℝ := fun s => Real.exp (-(a s - a r)) * W (f s) with hF
  have hFc : Continuous F :=
    (Real.continuous_exp.comp ((continuous_timeIntegral (hV.comp f.continuous)).sub continuous_const).neg).mul
      (hW.comp f.continuous)
  have hshift : sourceFunctional V W U (shiftPath r f) = timeIntegral (fun u => F (r + u)) τ' := by
    rw [sourceFunctional, ← hτ']
    refine timeIntegral_congr fun u _ => ?_
    have hadd := timeIntegral_path_add hV f r u
    simp only [hF, ha]
    rw [show timeIntegral (fun s => V (shiftPath r f s)) u =
        timeIntegral (fun s => V (f s)) (r + u) - timeIntegral (fun s => V (f s)) r by linarith]
    rfl
  have hsub := timeIntegral_sub hFc r (r + τ')
  have hadd := timeIntegral_add hFc r τ'
  rw [hshift, show timeIntegral (fun u => F (r + u)) τ' = timeIntegral F (r + τ') - timeIntegral F r by
    linarith, hsub, htn, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hF, ha]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **The pathwise identity**: `∫_0^τ W(f) - Ψ(f) = ∫_0^τ V(f_t) Ψ(θ_t f) dt`. -/
theorem sub_sourceFunctional_eq_setIntegral (hV : Continuous V) (hW : Continuous W) {f : BrownianPath d}
    (hfin : pathExitTime U f ≠ ⊤) :
    timeIntegral (fun u => W (f u)) (pathExitTime U f).toNNReal - sourceFunctional V W U f =
      ∫ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f}.indicator
        (fun t => V (f t.toNNReal) * sourceFunctional V W U (shiftPath t.toNNReal f)) t := by
  set τ : ℝ≥0 := (pathExitTime U f).toNNReal with hτ
  have hτc : pathExitTime U f = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hcV : Continuous fun u : ℝ≥0 => V (f u) := hV.comp f.continuous
  have hcW : Continuous fun u : ℝ≥0 => W (f u) := hW.comp f.continuous
  have hS : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} :=
    measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const
  have hset : {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) τ := by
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
  -- primitives on the real line
  set A : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, V (f u.toNNReal) with hA
  have hAd : ∀ s, HasDerivAt A (V (f s.toNNReal)) s := fun s => hasDerivAt_primitive hcV s
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hAd s).continuousAt
  have hAval : ∀ s : ℝ, 0 ≤ s → timeIntegral (fun u => V (f u)) s.toNNReal = A s := fun s hs =>
    timeIntegral_toNNReal hs
  set h : ℝ → ℝ := fun s => Real.exp (-A s) * W (f s.toNNReal) with hh
  have hhc : Continuous h := (Real.continuous_exp.comp hAc.neg).mul (hcW.comp continuous_real_toNNReal)
  set G : ℝ → ℝ := fun t => ∫ s in t..(τ : ℝ), h s with hG
  have hGd : ∀ t, HasDerivAt G (-h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_left (hhc.intervalIntegrable _ _)
      (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt
  set E : ℝ → ℝ := fun t => Real.exp (A t) with hE
  have hEd : ∀ t, HasDerivAt E (V (f t.toNNReal) * Real.exp (A t)) t := fun t =>
    ((hAd t).exp).congr_deriv (by ring)
  have hEc : Continuous fun t => V (f t.toNNReal) * Real.exp (A t) :=
    (hcV.comp continuous_real_toNNReal).mul (Real.continuous_exp.comp hAc)
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := (τ : ℝ))
    (fun t _ => hEd t) (fun t _ => hGd t) (hEc.intervalIntegrable _ _) (hhc.neg.intervalIntegrable _ _)
  -- the boundary terms
  have hGτ : G τ = 0 := by simp [hG]
  have hA0 : A 0 = 0 := by simp [hA]
  have hG0 : G 0 = sourceFunctional V W U f := by
    rw [hG, sourceFunctional, ← hτ, timeIntegral]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le τ.coe_nonneg] at hs
    simp only [hh, hAval s hs.1]
  have hEh : ∀ t, E t * -h t = -W (f t.toNNReal) := fun t => by
    simp only [hE, hh]
    rw [mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hsplit : ∫ t in (0 : ℝ)..τ, (V (f t.toNNReal) * Real.exp (A t) * G t + E t * -h t) =
      (∫ t in (0 : ℝ)..τ, V (f t.toNNReal) * Real.exp (A t) * G t) - timeIntegral (fun u => W (f u)) τ := by
    have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hGd t).continuousAt
    have h1 : IntervalIntegrable (fun t => V (f t.toNNReal) * Real.exp (A t) * G t) volume 0 τ :=
      (hEc.mul hGc).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t => E t * -h t) volume 0 τ :=
      ((Real.continuous_exp.comp hAc).mul hhc.neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2]
    simp_rw [hEh]
    rw [intervalIntegral.integral_neg, timeIntegral]
    ring
  have hE0 : E 0 = 1 := by simp only [hE, hA0, Real.exp_zero]
  rw [hsplit, hGτ, hG0, hE0] at hparts
  -- the shift identity on `(0, τ)`
  have hint : ∫ t in Ioo (0 : ℝ) τ, V (f t.toNNReal) * sourceFunctional V W U (shiftPath t.toNNReal f) =
      ∫ t in (0 : ℝ)..τ, V (f t.toNNReal) * Real.exp (A t) * G t := by
    rw [intervalIntegral.integral_of_le τ.coe_nonneg, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have htτ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime U f := by
      rw [hτc, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.1.le]
      exact ht.2
    rw [sourceFunctional_shiftPath hV hW htτ hfin, ← hτ, hAval t ht.1.le, Real.coe_toNNReal _ ht.1.le]
    simp only [hG, hh]
    rw [mul_assoc]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : 0 ≤ s := by
      rw [uIcc_of_le (show t ≤ (τ : ℝ) from ht.2.le)] at hs
      exact ht.1.le.trans hs.1
    simp only [hAval s hs0]
  rw [hint]
  simp only [mul_zero, one_mul, zero_sub] at hparts
  linarith

end Functional

/-! ### The Markov property at fixed times, integrated in time -/

section Markov

variable {U : Set (Euc d)}

/-- `y ↦ E_y[Φ]` is measurable for a measurable nonnegative functional `Φ`. -/
theorem measurable_brownianLIntegral {Φ : BrownianPath d → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun y : Euc d => brownianLIntegral y Φ := by
  have hm : Measurable (Function.uncurry fun (y : Euc d) (ω : BrownianPath d) => Φ (startAt y ω)) :=
    hΦ.comp measurable_startAt_uncurry
  exact hm.lintegral_prod_right'

/-- **The Markov property at fixed times, integrated in time**: for nonnegative measurable `φ` and `Φ`,
`E_x ∫_0^T φ(B_t) Φ(θ_t B) dt = ∫ φ(y) E_y[Φ] dm_x(y)`. -/
theorem lintegral_killed_mul_shift (hU : IsOpen U) (x : Euc d) {φ : Euc d → ℝ≥0∞} (hφ : Measurable φ)
    {Φ : BrownianPath d → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator
      (fun t => φ (startAt x ω t.toNNReal) * Φ (shiftPath t.toNNReal (startAt x ω))) t) ∂euclideanWienerLaw d =
      ∫⁻ y, φ y * brownianLIntegral y Φ ∂occupationMeasure U x := by
  classical
  have hS := measurableSet_lt_exit hU x
  set S : Set (BrownianPath d × ℝ) := {p | (p.2.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x p.1)} with hSdef
  have hψ : Measurable fun y => φ y * brownianLIntegral y Φ := hφ.mul (measurable_brownianLIntegral hΦ)
  set H₁ : BrownianPath d × ℝ → ℝ≥0∞ := fun p =>
    φ (startAt x p.1 p.2.toNNReal) * Φ (shiftPath p.2.toNNReal (startAt x p.1)) with hH₁def
  set H₂ : BrownianPath d × ℝ → ℝ≥0∞ := fun p =>
    φ (startAt x p.1 p.2.toNNReal) * brownianLIntegral (startAt x p.1 p.2.toNNReal) Φ with hH₂def
  have hH₁ : Measurable H₁ := by
    refine (hφ.comp (measurable_startAt_time x)).mul (hΦ.comp ?_)
    exact measurable_shiftPath_uncurry.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
      ((measurable_startAt x).comp measurable_fst))
  have hH₂ : Measurable H₂ := hψ.comp (measurable_startAt_time x)
  have hsec : ∀ (H : BrownianPath d × ℝ → ℝ≥0∞) (ω : BrownianPath d) (t : ℝ),
      S.indicator H (ω, t) =
        {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator (fun t => H (ω, t)) t := by
    intro H ω t
    by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)
    · rw [indicator_of_mem (show (ω, t) ∈ S from ht), indicator_of_mem (show t ∈ _ from ht)]
    · rw [indicator_of_notMem (show (ω, t) ∉ S from ht), indicator_of_notMem (show t ∉ _ from ht)]
  -- Step 1: swap the order of integration
  have hL : ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator
      (fun t => φ (startAt x ω t.toNNReal) * Φ (shiftPath t.toNNReal (startAt x ω))) t) ∂euclideanWienerLaw d =
      ∫⁻ t in Ioi (0 : ℝ), (∫⁻ ω, S.indicator H₁ (ω, t) ∂euclideanWienerLaw d) := by
    have e : ∀ ω, (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator
        (fun t => φ (startAt x ω t.toNNReal) * Φ (shiftPath t.toNNReal (startAt x ω))) t) =
        ∫⁻ t in Ioi (0 : ℝ), S.indicator H₁ (ω, t) := fun ω =>
      lintegral_congr fun t => (hsec H₁ ω t).symm
    rw [lintegral_congr e]
    exact lintegral_lintegral_swap (f := fun ω t => S.indicator H₁ (ω, t)) ((hH₁.indicator hS).aemeasurable)
  -- Step 2: the Markov property at the fixed time `t`
  have hM : ∀ t : ℝ, ∫⁻ ω, S.indicator H₁ (ω, t) ∂euclideanWienerLaw d =
      ∫⁻ ω, S.indicator H₂ (ω, t) ∂euclideanWienerLaw d := by
    intro t
    set r : ℝ≥0 := t.toNNReal with hr
    have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ => ((r : ℝ≥0) : ℝ≥0∞)) :=
      isStoppingTime_const (speedTwoFiltration d) r
    have hms : hτ.measurableSpace = speedTwoFiltration d r :=
      IsStoppingTime.measurableSpace_const (speedTwoFiltration d) r
    have hT := isStoppingTime_pathExitTime hU x
    have hGset : MeasurableSet[speedTwoFiltration d r] {ω | (r : ℝ≥0∞) < pathExitTime U (startAt x ω)} := by
      have := (hT.measurableSet_le r).compl
      convert this using 1
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff]
      exact not_le.symm
    set γ : BrownianPath d → ℝ≥0∞ := {ω | (r : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator
      fun ω => φ (startAt x ω r) with hγ
    have hγm : Measurable[hτ.measurableSpace] γ := by
      rw [hms]
      exact Measurable.indicator (hφ.comp (measurable_startAt_apply x le_rfl)) hGset
    have hmain := lintegral_mul_shift_startAt hτ (Eventually.of_forall fun _ => ENNReal.coe_ne_top) x hγm hΦ
    simp only [ENNReal.toNNReal_coe] at hmain
    have e₁ : ∀ ω, S.indicator H₁ (ω, t) = γ ω * Φ (shiftPath r (startAt x ω)) := fun ω => by
      by_cases hω : (r : ℝ≥0∞) < pathExitTime U (startAt x ω)
      · rw [indicator_of_mem (show (ω, t) ∈ S from hω), hγ, indicator_of_mem (show ω ∈ _ from hω)]
      · rw [indicator_of_notMem (show (ω, t) ∉ S from hω), hγ, indicator_of_notMem (show ω ∉ _ from hω),
          zero_mul]
    have e₂ : ∀ ω, S.indicator H₂ (ω, t) = γ ω * brownianLIntegral (startAt x ω r) Φ := fun ω => by
      by_cases hω : (r : ℝ≥0∞) < pathExitTime U (startAt x ω)
      · rw [indicator_of_mem (show (ω, t) ∈ S from hω), hγ, indicator_of_mem (show ω ∈ _ from hω)]
      · rw [indicator_of_notMem (show (ω, t) ∉ S from hω), hγ, indicator_of_notMem (show ω ∉ _ from hω),
          zero_mul]
    rw [lintegral_congr e₁, lintegral_congr e₂]
    exact hmain
  -- Step 3: swap back and identify the occupation measure
  rw [hL, setLIntegral_congr_fun measurableSet_Ioi (fun t _ => hM t),
    ← lintegral_lintegral_swap (f := fun ω t => S.indicator H₂ (ω, t)) ((hH₂.indicator hS).aemeasurable),
    lintegral_occupationMeasure hU x hψ, brownianLIntegral]
  refine lintegral_congr fun ω => ?_
  rw [occupationIntegral]
  exact lintegral_congr fun t => hsec H₂ ω t

end Markov

/-! ### The integral equation and the second moment -/

section Equation

variable {V W : Euc d → ℝ} {U : Set (Euc d)}

lemma timeIntegral_le_mul (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ} (hWC : ∀ y, W y ≤ C')
    (f : BrownianPath d) (t : ℝ≥0) : timeIntegral (fun u => W (f u)) t ≤ C' * t := by
  have := abs_timeIntegral_le (a := fun u => W (f u)) (C := C') (t := t) fun u _ => by
    rw [abs_of_nonneg (hW0 _)]; exact hWC _
  exact (le_abs_self _).trans this

/-- The exit functional `f ↦ ∫_0^{τ_U(f)} W(f)` is measurable. -/
theorem measurable_timeIntegral_exit (hW : Continuous W) (hU : IsOpen U) :
    Measurable fun f : BrownianPath d => timeIntegral (fun u => W (f u)) (pathExitTime U f).toNNReal :=
  measurable_comp_toNNReal_aux (τ := pathExitTime U) (X := fun t f => timeIntegral (fun u => W (f u)) t)
    (fun f => continuous_timeIntegral (hW.comp f.continuous)) (fun t => measurable_timeIntegral_path hW t)
    (measurable_pathExitTime hU)

/-- `E_y[Ψ] ≤ C' E_y[T]`, with integrability. -/
theorem integrable_sourceFunctional (hd : 1 ≤ d) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y)
    (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ} (hWC : ∀ y, W y ≤ C') (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (y : Euc d) :
    Integrable (fun ω => sourceFunctional V W U (startAt y ω)) (euclideanWienerLaw d) := by
  have hτ := isStoppingTime_pathExitTime hU y
  have hτi := integrable_toReal_stopping hτ (lintegral_pathExitTime_ne_top hd hb y)
  refine (hτi.const_mul C').mono' ((measurable_sourceFunctional hV hW hU).comp
    (measurable_startAt y)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sourceFunctional_nonneg hW0 _)]
  refine (sourceFunctional_le hV hV0 hW hW0 _).trans ((timeIntegral_le_mul hW0 hWC _ _).trans ?_)
  rfl

theorem integrable_timeIntegral_exit (hd : 1 ≤ d) (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ}
    (hWC : ∀ y, W y ≤ C') (hU : IsOpen U) (hb : Bornology.IsBounded U) (y : Euc d) :
    Integrable (fun ω => timeIntegral (fun u => W (startAt y ω u)) (pathExitTime U (startAt y ω)).toNNReal)
      (euclideanWienerLaw d) := by
  have hτ := isStoppingTime_pathExitTime hU y
  have hτi := integrable_toReal_stopping hτ (lintegral_pathExitTime_ne_top hd hb y)
  refine (hτi.const_mul C').mono' ((measurable_timeIntegral_exit hW hU).comp
    (measurable_startAt y)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (timeIntegral_nonneg_of_nonneg hW0 _ _)]
  exact timeIntegral_le_mul hW0 hWC _ _

theorem measurable_sourceValue (hV : Continuous V) (hW : Continuous W) (hU : IsOpen U) :
    Measurable (sourceValue (d := d) V W U) := by
  have hm : Measurable (Function.uncurry fun (y : Euc d) (ω : BrownianPath d) =>
      sourceFunctional V W U (startAt y ω)) :=
    (measurable_sourceFunctional hV hW hU).comp measurable_startAt_uncurry
  exact (hm.stronglyMeasurable.integral_prod_right).measurable

theorem sourceValue_nonneg (hW0 : ∀ y, 0 ≤ W y) (y : Euc d) : 0 ≤ sourceValue V W U y :=
  integral_nonneg fun _ => sourceFunctional_nonneg hW0 _

/-- `0 ≤ v(y) ≤ C' r²/(2d)` for `U ⊆ B_r(x₀)`. -/
theorem sourceValue_le (hd : 1 ≤ d) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) (hW : Continuous W)
    (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ} (hWC : ∀ y, W y ≤ C') (hU : IsOpen U) {x₀ : Euc d} {r : ℝ}
    (hUr : U ⊆ ball x₀ r) (y : Euc d) : sourceValue V W U y ≤ C' * (r ^ 2 / (2 * d)) := by
  have hb : Bornology.IsBounded U := isBounded_ball.subset hUr
  have hC0 : 0 ≤ C' := (hW0 0).trans (hWC 0)
  have hτ := isStoppingTime_pathExitTime hU y
  have h1 := lintegral_pathExitTime_ne_top hd hb y
  have hτi := integrable_toReal_stopping hτ h1
  have hmean : ∫ ω, (pathExitTime U (startAt y ω)).toReal ∂euclideanWienerLaw d ≤ r ^ 2 / (2 * d) := by
    rw [integral_toReal hτ.measurable'.aemeasurable (ae_lt_top' hτ.measurable'.aemeasurable h1)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_pathExitTime_le_of_subset_ball hd hUr y)
  calc sourceValue V W U y ≤ ∫ ω, C' * (pathExitTime U (startAt y ω)).toReal ∂euclideanWienerLaw d := by
        refine integral_mono (integrable_sourceFunctional hd hV hV0 hW hW0 hWC hU hb y)
          (hτi.const_mul C') fun ω => ?_
        exact (sourceFunctional_le hV hV0 hW hW0 _).trans (timeIntegral_le_mul hW0 hWC _ _)
    _ = C' * ∫ ω, (pathExitTime U (startAt y ω)).toReal ∂euclideanWienerLaw d := integral_const_mul _ _
    _ ≤ C' * (r ^ 2 / (2 * d)) := mul_le_mul_of_nonneg_left hmean hC0

/-- The integrand of the pathwise identity is integrable in time. -/
lemma integrableOn_killed_source (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) {C : ℝ} (hVC : ∀ y, V y ≤ C)
    (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ} (hWC : ∀ y, W y ≤ C') (hU : IsOpen U)
    {f : BrownianPath d} (hfin : pathExitTime U f ≠ ⊤) :
    IntegrableOn ({t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f}.indicator
      (fun t => V (f t.toNNReal) * sourceFunctional V W U (shiftPath t.toNNReal f))) (Ioi (0 : ℝ)) := by
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have hC'0 : 0 ≤ C' := (hW0 0).trans (hWC 0)
  set τ : ℝ≥0 := (pathExitTime U f).toNNReal with hτ
  have hτc : pathExitTime U f = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hS : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} :=
    measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const
  have hm : Measurable fun t : ℝ => V (f t.toNNReal) * sourceFunctional V W U (shiftPath t.toNNReal f) :=
    ((hV.comp f.continuous).comp continuous_real_toNNReal).measurable.mul
      ((measurable_sourceFunctional hV hW hU).comp (measurable_shiftPath_uncurry.comp
        (measurable_real_toNNReal.prodMk measurable_const)))
  have hon : IntegrableOn (fun t : ℝ => V (f t.toNNReal) * sourceFunctional V W U (shiftPath t.toNNReal f))
      ({t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} ∩ Ioi 0) := by
    refine Measure.integrableOn_of_bounded (M := C * (C' * τ)) ?_ hm.aestronglyMeasurable ?_
    swap
    · rw [ae_restrict_iff' (hS.inter measurableSet_Ioi)]
      refine Eventually.of_forall fun t ht => ?_
      have htτ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime U f := ht.1
      have hsum := add_pathExitTime_shiftPath (U := U) htτ
      have hle : (pathExitTime U (shiftPath t.toNNReal f)).toNNReal ≤ τ := by
        rw [hτ, ← hsum]
        exact ENNReal.toNNReal_mono (by rw [← hsum] at hfin; exact hfin) le_add_self
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 _), abs_of_nonneg (sourceFunctional_nonneg hW0 _)]
      refine mul_le_mul (hVC _) ?_ (sourceFunctional_nonneg hW0 _) hC0
      refine (sourceFunctional_le hV hV0 hW hW0 _).trans ((timeIntegral_le_mul hW0 hWC _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hle) hC'0
    · refine ne_top_of_le_ne_top (measure_Ioo_lt_top (a := (0 : ℝ)) (b := τ)).ne (measure_mono fun t ht => ?_)
      refine ⟨ht.2, ?_⟩
      have := ht.1
      simp only [mem_ofPred_eq, hτc, ENNReal.coe_lt_coe] at this
      rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (le_of_lt ht.2)] at this
  show Integrable _ (volume.restrict (Ioi 0))
  rw [integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS]
  exact hon

/-- **The Feynman–Kac integral equation with a source** (Paper (9.26), mollified):
`v(x) = ∫ W dm_x - ∫ V v dm_x`, i.e. `v = G_U[W] - G_U[V v]`. -/
theorem sourceValue_eq_sub (hd : 1 ≤ d) (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) {C : ℝ}
    (hVC : ∀ y, V y ≤ C) (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ} (hWC : ∀ y, W y ≤ C')
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (x : Euc d) :
    sourceValue V W U x = (∫ y, W y ∂occupationMeasure U x) -
      ∫ y, V y * sourceValue V W U y ∂occupationMeasure U x := by
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have hC'0 : 0 ≤ C' := (hW0 0).trans (hWC 0)
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Euc d)
  have hmfin := isFiniteMeasure_occupationMeasure hd hU hb x
  set Ψ := sourceFunctional V W U with hΨdef
  set v := sourceValue (d := d) V W U with hvdef
  set c : BrownianPath d → ℝ := fun f => timeIntegral (fun u => W (f u)) (pathExitTime U f).toNNReal with hc
  have hci := integrable_timeIntegral_exit hd hW hW0 hWC hU hb x
  have hΨi := integrable_sourceFunctional hd hV hV0 hW hW0 hWC hU hb x
  have h1 : ∫ y, W y ∂occupationMeasure U x = ∫ ω, c (startAt x ω) ∂euclideanWienerLaw d :=
    integral_occupationMeasure hd hU hb hW hW0 hWC x
  have hvm : Measurable v := measurable_sourceValue hV hW hU
  have hvb : ∀ y, |v y| ≤ C' * (R ^ 2 / (2 * d)) := fun y => by
    rw [abs_of_nonneg (sourceValue_nonneg hW0 y)]
    exact sourceValue_le hd hV hV0 hW hW0 hWC hU hR y
  have hVvi : Integrable (fun y => V y * v y) (occupationMeasure U x) := by
    refine Integrable.of_bound (C := C * (C' * (R ^ 2 / (2 * d)))) (hV.measurable.mul hvm).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 y)]
    exact mul_le_mul (hVC y) (hvb y) (abs_nonneg _) hC0
  have hpath : ∀ᵐ ω ∂euclideanWienerLaw d, ENNReal.ofReal (c (startAt x ω) - Ψ (startAt x ω)) =
      ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)}.indicator
        (fun t => ENNReal.ofReal (V (startAt x ω t.toNNReal)) *
          ENNReal.ofReal (Ψ (shiftPath t.toNNReal (startAt x ω)))) t := by
    filter_upwards [ae_pathExitTime_ne_top hd hb x] with ω hω
    rw [hc, hΨdef, sub_sourceFunctional_eq_setIntegral hV hW hω,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_killed_source hV hV0 hVC hW hW0 hWC hU hω)
        (Eventually.of_forall fun t => ?_)]
    · refine lintegral_congr fun t => ?_
      by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)
      · rw [indicator_of_mem (show t ∈ _ from ht), indicator_of_mem (show t ∈ _ from ht),
          ENNReal.ofReal_mul (hV0 _)]
      · rw [indicator_of_notMem (show t ∉ _ from ht), indicator_of_notMem (show t ∉ _ from ht),
          ENNReal.ofReal_zero]
    · by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime U (startAt x ω)
      · rw [Pi.zero_apply, indicator_of_mem (show t ∈ _ from ht)]
        exact mul_nonneg (hV0 _) (sourceFunctional_nonneg hW0 _)
      · rw [Pi.zero_apply, indicator_of_notMem (show t ∉ _ from ht)]
  have hmark := lintegral_killed_mul_shift hU x hV.measurable.ennreal_ofReal
    (measurable_sourceFunctional hV hW hU).ennreal_ofReal
  have hEy : ∀ y, brownianLIntegral y (fun f => ENNReal.ofReal (Ψ f)) = ENNReal.ofReal (v y) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_sourceFunctional hd hV hV0 hW hW0 hWC hU hb y)
      (Eventually.of_forall fun _ => sourceFunctional_nonneg hW0 _)).symm
  have hdiffnn : 0 ≤ᵐ[euclideanWienerLaw d] fun ω => c (startAt x ω) - Ψ (startAt x ω) :=
    Eventually.of_forall fun ω => sub_nonneg.2 (sourceFunctional_le hV hV0 hW hW0 _)
  have key : ENNReal.ofReal (∫ ω, (c (startAt x ω) - Ψ (startAt x ω)) ∂euclideanWienerLaw d) =
      ENNReal.ofReal (∫ y, V y * v y ∂occupationMeasure U x) := by
    have hdi : Integrable (fun ω => c (startAt x ω) - Ψ (startAt x ω)) (euclideanWienerLaw d) := hci.sub hΨi
    rw [ofReal_integral_eq_lintegral_ofReal hdi hdiffnn, lintegral_congr_ae hpath, hmark,
      ofReal_integral_eq_lintegral_ofReal hVvi (Eventually.of_forall fun y =>
        mul_nonneg (hV0 y) (sourceValue_nonneg hW0 y))]
    refine lintegral_congr fun y => ?_
    rw [hEy, ENNReal.ofReal_mul (hV0 y)]
  have hnn1 : 0 ≤ ∫ ω, (c (startAt x ω) - Ψ (startAt x ω)) ∂euclideanWienerLaw d := integral_nonneg_of_ae hdiffnn
  have hnn2 : 0 ≤ ∫ y, V y * v y ∂occupationMeasure U x :=
    integral_nonneg fun y => mul_nonneg (hV0 y) (sourceValue_nonneg hW0 y)
  have heq := (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).1 key
  rw [integral_sub hci hΨi] at heq
  rw [h1]
  change ∫ ω, Ψ (startAt x ω) ∂euclideanWienerLaw d = _
  linarith

/-! ### The second moment -/

/-- `∫_0^{τ(θ_r f)} W(θ_r f) = ∫_0^{τ(f)} W(f) - ∫_0^r W(f)` before the exit time. -/
lemma timeIntegral_exit_shiftPath (hW : Continuous W) {f : BrownianPath d} {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < pathExitTime U f) (hfin : pathExitTime U f ≠ ⊤) :
    timeIntegral (fun u => W (shiftPath r f u)) (pathExitTime U (shiftPath r f)).toNNReal =
      timeIntegral (fun u => W (f u)) (pathExitTime U f).toNNReal - timeIntegral (fun u => W (f u)) r := by
  have hsum := add_pathExitTime_shiftPath (U := U) hr
  have hfin' : pathExitTime U (shiftPath r f) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hsum
    exact hfin hsum.symm
  have htn : r + (pathExitTime U (shiftPath r f)).toNNReal = (pathExitTime U f).toNNReal := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_toNNReal hfin', ENNReal.coe_toNNReal hfin, hsum]
  have hadd := timeIntegral_path_add hW f r (pathExitTime U (shiftPath r f)).toNNReal
  rw [htn] at hadd
  linarith

/-- **The pathwise square identity**: `(∫_0^τ W(f))² = ∫_0^τ 2 W(f_t) (∫_0^{τ(θ_t f)} W(θ_t f)) dt`. -/
theorem sq_timeIntegral_exit_eq_setIntegral (hW : Continuous W) {f : BrownianPath d}
    (hfin : pathExitTime U f ≠ ⊤) :
    timeIntegral (fun u => W (f u)) (pathExitTime U f).toNNReal ^ 2 =
      ∫ t in Ioi (0 : ℝ), {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f}.indicator
        (fun t => 2 * W (f t.toNNReal) * timeIntegral (fun u => W (shiftPath t.toNNReal f u))
          (pathExitTime U (shiftPath t.toNNReal f)).toNNReal) t := by
  set τ : ℝ≥0 := (pathExitTime U f).toNNReal with hτ
  have hτc : pathExitTime U f = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hcW : Continuous fun u : ℝ≥0 => W (f u) := hW.comp f.continuous
  have hS : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} :=
    measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const
  have hset : {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) τ := by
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
  set C : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, W (f u.toNNReal) with hC
  have hCd : ∀ s, HasDerivAt C (W (f s.toNNReal)) s := fun s => hasDerivAt_primitive hcW s
  have hCc : Continuous C := continuous_iff_continuousAt.2 fun s => (hCd s).continuousAt
  set cτ : ℝ := timeIntegral (fun u => W (f u)) τ with hcτ
  have hCτ : C τ = cτ := rfl
  have hC0 : C 0 = 0 := by simp [hC]
  set K : ℝ → ℝ := fun t => -(cτ - C t) ^ 2 with hK
  have hKd : ∀ t, HasDerivAt K (2 * W (f t.toNNReal) * (cτ - C t)) t := fun t => by
    have h := (((hasDerivAt_const t cτ).sub (hCd t)).pow 2).neg
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.sub_apply]
    ring
  have hKc : Continuous fun t => 2 * W (f t.toNNReal) * (cτ - C t) :=
    (continuous_const.mul (hcW.comp continuous_real_toNNReal)).mul (continuous_const.sub hCc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (τ : ℝ)) (fun t _ => hKd t)
    (hKc.intervalIntegrable _ _)
  have hval : K τ - K 0 = cτ ^ 2 := by simp only [hK, hCτ, hC0]; ring
  rw [hval] at hftc
  rw [← hftc, intervalIntegral.integral_of_le τ.coe_nonneg, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have htτ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime U f := by
    rw [hτc, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht.1.le]
    exact ht.2
  rw [timeIntegral_exit_shiftPath hW htτ hfin, ← hτ, timeIntegral_toNNReal ht.1.le]

/-- **The second moment of the occupation functional**:
`E_x[(∫_0^T W(B))²] = 2 ∫ W(y) E_y[∫_0^T W(B)] dm_x(y)`. -/
theorem lintegral_sq_timeIntegral_exit_eq (hd : 1 ≤ d) (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ}
    (hWC : ∀ y, W y ≤ C') (hU : IsOpen U) (hb : Bornology.IsBounded U) (x : Euc d) :
    ∫⁻ ω, ENNReal.ofReal (timeIntegral (fun u => W (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal ^ 2)
      ∂euclideanWienerLaw d =
      2 * ∫⁻ y, ENNReal.ofReal (W y) * ENNReal.ofReal (∫ ω, timeIntegral (fun u => W (startAt y ω u))
        (pathExitTime U (startAt y ω)).toNNReal ∂euclideanWienerLaw d) ∂occupationMeasure U x := by
  have hC'0 : 0 ≤ C' := (hW0 0).trans (hWC 0)
  set c : BrownianPath d → ℝ := fun f => timeIntegral (fun u => W (f u)) (pathExitTime U f).toNNReal with hc
  have hcm : Measurable c := measurable_timeIntegral_exit hW hU
  have hc0 : ∀ f, 0 ≤ c f := fun f => timeIntegral_nonneg_of_nonneg hW0 _ _
  have hmark := lintegral_killed_mul_shift hU x hW.measurable.ennreal_ofReal hcm.ennreal_ofReal
  have hEy : ∀ y, brownianLIntegral y (fun f => ENNReal.ofReal (c f)) =
      ENNReal.ofReal (∫ ω, c (startAt y ω) ∂euclideanWienerLaw d) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_timeIntegral_exit hd hW hW0 hWC hU hb y)
      (Eventually.of_forall fun _ => hc0 _)).symm
  simp_rw [hEy] at hmark
  rw [← hmark, ← lintegral_const_mul' 2 _ (by norm_num)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pathExitTime_ne_top hd hb x] with ω hω
  set f := startAt x ω with hf
  set τ : ℝ≥0 := (pathExitTime U f).toNNReal with hτ
  have hτc : pathExitTime U f = (τ : ℝ≥0∞) := (ENNReal.coe_toNNReal hω).symm
  have hS : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} :=
    measurableSet_lt measurable_real_toNNReal.coe_nnreal_ennreal measurable_const
  have hGm : Measurable fun t : ℝ => 2 * W (f t.toNNReal) * c (shiftPath t.toNNReal f) :=
    (measurable_const.mul ((hW.comp f.continuous).comp continuous_real_toNNReal).measurable).mul
      (hcm.comp (measurable_shiftPath_uncurry.comp (measurable_real_toNNReal.prodMk measurable_const)))
  have hint : IntegrableOn ({t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f}.indicator
      fun t => 2 * W (f t.toNNReal) * c (shiftPath t.toNNReal f)) (Ioi (0 : ℝ)) := by
    have hon : IntegrableOn (fun t : ℝ => 2 * W (f t.toNNReal) * c (shiftPath t.toNNReal f))
        ({t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f} ∩ Ioi 0) := by
      refine Measure.integrableOn_of_bounded (M := 2 * C' * (C' * τ)) ?_ hGm.aestronglyMeasurable ?_
      · refine ne_top_of_le_ne_top (measure_Ioo_lt_top (a := (0 : ℝ)) (b := τ)).ne
          (measure_mono fun t ht => ?_)
        refine ⟨ht.2, ?_⟩
        have := ht.1
        simp only [mem_ofPred_eq, hτc, ENNReal.coe_lt_coe] at this
        rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (le_of_lt ht.2)] at this
      · rw [ae_restrict_iff' (hS.inter measurableSet_Ioi)]
        refine Eventually.of_forall fun t ht => ?_
        have htτ : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pathExitTime U f := ht.1
        have hsum := add_pathExitTime_shiftPath (U := U) htτ
        have hle : (pathExitTime U (shiftPath t.toNNReal f)).toNNReal ≤ τ := by
          rw [hτ, ← hsum]
          exact ENNReal.toNNReal_mono (by rw [← hsum] at hω; exact hω) le_add_self
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hW0 _), abs_of_nonneg (hc0 _), abs_two]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hWC _) zero_le_two) ?_ (hc0 _) (by positivity)
        exact (timeIntegral_le_mul hW0 hWC _ _).trans
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hle) hC'0)
    show Integrable _ (volume.restrict (Ioi 0))
    rw [integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS]
    exact hon
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime U f}.indicator
      fun t => 2 * W (f t.toNNReal) * c (shiftPath t.toNNReal f) :=
    Eventually.of_forall fun t => by
      show (0 : ℝ) ≤ _
      by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime U f
      · rw [indicator_of_mem (show t ∈ _ from ht)]
        exact mul_nonneg (mul_nonneg zero_le_two (hW0 _)) (hc0 _)
      · rw [indicator_of_notMem (show t ∉ _ from ht)]
  have hpath := sq_timeIntegral_exit_eq_setIntegral (U := U) hW hω
  rw [hpath, ofReal_integral_eq_lintegral_ofReal hint hnn, ← lintegral_const_mul' 2 _ (by norm_num)]
  refine lintegral_congr fun t => ?_
  by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime U f
  · rw [indicator_of_mem (show t ∈ _ from ht), indicator_of_mem (show t ∈ _ from ht),
      ENNReal.ofReal_mul (mul_nonneg zero_le_two (hW0 _)), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      mul_assoc]
  · rw [indicator_of_notMem (show t ∉ _ from ht), indicator_of_notMem (show t ∉ _ from ht),
      ENNReal.ofReal_zero, mul_zero]

/-- **The second-moment bound**: if `E_y[∫_0^T W] ≤ M` for all `y`, then `E_x[(∫_0^T W)²] ≤ 2 M E_x[∫_0^T W]`. -/
theorem lintegral_sq_timeIntegral_exit_le (hd : 1 ≤ d) (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y) {C' : ℝ}
    (hWC : ∀ y, W y ≤ C') (hU : IsOpen U) (hb : Bornology.IsBounded U) {M : ℝ}
    (hM : ∀ y, ∫ ω, timeIntegral (fun u => W (startAt y ω u)) (pathExitTime U (startAt y ω)).toNNReal
      ∂euclideanWienerLaw d ≤ M) (x : Euc d) :
    ∫⁻ ω, ENNReal.ofReal (timeIntegral (fun u => W (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal ^ 2)
      ∂euclideanWienerLaw d ≤
      2 * ENNReal.ofReal M * ENNReal.ofReal (∫ ω, timeIntegral (fun u => W (startAt x ω u))
        (pathExitTime U (startAt x ω)).toNNReal ∂euclideanWienerLaw d) := by
  rw [lintegral_sq_timeIntegral_exit_eq hd hW hW0 hWC hU hb x, mul_assoc]
  refine mul_le_mul_right ?_ 2
  calc ∫⁻ y, ENNReal.ofReal (W y) * ENNReal.ofReal (∫ ω, timeIntegral (fun u => W (startAt y ω u))
        (pathExitTime U (startAt y ω)).toNNReal ∂euclideanWienerLaw d) ∂occupationMeasure U x
      ≤ ∫⁻ y, ENNReal.ofReal M * ENNReal.ofReal (W y) ∂occupationMeasure U x :=
        lintegral_mono fun y => by rw [mul_comm]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM y)) _
    _ = ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal (W y) ∂occupationMeasure U x :=
        lintegral_const_mul _ hW.measurable.ennreal_ofReal
    _ = _ := by
        have hmfin := isFiniteMeasure_occupationMeasure hd hU hb x
        rw [← ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall hW0),
          integral_occupationMeasure hd hU hb hW hW0 hWC x]
        refine Integrable.of_bound (C := C') hW.measurable.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hW0 y)]
        exact hWC y

end Equation

end ParameterizedWalk
