import LBMHigherDim.Spectral.Estimates.Stieltjes
import LBMHigherDim.PCAF.Unconditional
import LBMHigherDim.PCAF.Revuz2.Main
import LBMHigherDim.PCAF.HeatTime

/-!
# Block SPEC, part 2: Kac's moment bound (blueprint L3, Appendix B, Lemma B.1, corrected constant)

For `ν ∈ 𝒦_pb` (`d ≥ 2`), the clock `F = F^ν` (`pcafClock`, the adapted limsup clock of Theorem L2.10) satisfies, for every
`n`, `t ≥ 0`, `r` and start `x`,
`E_x[F_t^n 1{[B]_t ⊂ B(0,r)}] ≤ n! ∫_{B(0,r)^n} ∏ G_t(x_{i−1},x_i) ν(dx_1)⋯ν(dx_n)` (`kac_moment_bound`),
with `G_t(x,y) = ∫_0^t p_s(x,y) ds` (`PCAF.heatTime 0 t`). The event `[B]_t ⊂ B(0,r)` is `t < τ_r` (`lt_exitBall_iff'`).

Proof (a variant of the blueprint's, with the same result): on the defining set `Λ` of the strict PCAF, the identity
`(n+1) ∫_{(0,t]} (F_t − F_u)^n dF_u = F_t^{n+1}` (`SpecEst.lintegral_clockMeasure_pow`) and additivity
`F_t − F_u = F_{t−u} ∘ θ_u` give `F_t^{n+1} 1{t < τ_r} ≤ (n+1) ∫ 1_{B(0,r)}(B_u) K_n(t−u) ∘ θ_u dF_u`, where
`K_n(s) = F_s^n 1{s < τ_r}`. Lemma L2.12 (`revuzPathFunctional`, landed) and induction on `n` give the bound; the multi-time
Revuz formula is not needed in closed form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- `K_n(u, ω) = F^ν_u(ω)^n 1{u < τ_r(ω)}`, i.e. `F_u^n 1{[B]_u ⊂ B(0,r)}` (blueprint L3, Lemma B.1). -/
noncomputable def kacFun (ν : Measure (Euc d)) (r : ℝ) (n : ℕ) (u : ℝ≥0) (ω : BrownianPath d) : ℝ≥0∞ :=
  if (u : ℝ≥0∞) < exitBall r ω then pcafClock ν ω u ^ n else 0

/-- The iterated Green integral of Lemma B.1: `I_0 = 1`, `I_{n+1}(x) = ∫_{B(0,r)} G_t(x,y) I_n(y) ν(dy)`, so that
`I_n(x_0) = ∫_{B(0,r)^n} ∏_{i=1}^n G_t(x_{i−1},x_i) ν(dx_1)⋯ν(dx_n)`. -/
noncomputable def kacIter (ν : Measure (Euc d)) (r t : ℝ) : ℕ → Euc d → ℝ≥0∞
  | 0 => fun _ => 1
  | n + 1 => fun x => ∫⁻ y in ball (0 : Euc d) r, PCAF.heatTime 0 t x y * kacIter ν r t n y ∂ν

namespace SpecEst

/-- `t < τ_r(ω)` iff the path stays in `B(0,r)` up to time `t`. -/
theorem lt_exitBall_iff' {R : ℝ} {ω : BrownianPath d} {t : ℝ≥0} :
    (t : ℝ≥0∞) < exitBall R ω ↔ ∀ u ≤ t, ω u ∈ ball (0 : Euc d) R := by
  constructor
  · intro h u hu
    exact PCAF.mem_ball_of_lt_exitBall (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hu) h)
  · intro h
    have hle : (t : ℝ≥0∞) ≤ exitBall R ω :=
      PCAF.le_exitBall_of_forall fun s hs => h s (ENNReal.coe_le_coe.mp hs.le)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hfin : exitBall R ω ≠ ⊤ := heq ▸ ENNReal.coe_ne_top
    have := PCAF.exitBall_not_mem hfin
    rw [← heq, ENNReal.toNNReal_coe] at this
    exact this (h t le_rfl)

variable {ν : Measure (Euc d)}

theorem measurable_kacFun_uncurry [IsLocallyFiniteMeasure ν] (r : ℝ) (n : ℕ) :
    Measurable fun p : ℝ≥0 × BrownianPath d => kacFun ν r n p.1 p.2 := by
  unfold kacFun
  refine Measurable.ite ?_ (PCAF.measurable_pcafClock_uncurry.pow_const n) measurable_const
  exact measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
    ((PCAF.measurable_exitBall r).comp measurable_snd)

theorem measurable_heatTime_uncurry (a b : ℝ) :
    Measurable fun p : Euc d × Euc d => PCAF.heatTime a b p.1 p.2 := by
  unfold PCAF.heatTime
  have : Measurable fun q : (Euc d × Euc d) × ℝ => ENNReal.ofReal (heat q.2 q.1.1 q.1.2) := by
    unfold heat Copy.heatK
    fun_prop
  exact this.lintegral_prod_right'

theorem measurable_kacIter [SFinite ν] (r t : ℝ) (n : ℕ) : Measurable (kacIter ν r t n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have : Measurable fun p : Euc d × Euc d => PCAF.heatTime 0 t p.1 p.2 * kacIter ν r t n p.2 :=
      (measurable_heatTime_uncurry 0 t).mul (ih.comp measurable_snd)
    exact this.lintegral_prod_right'

theorem heatTime_mono_right {t t' : ℝ} (h : t' ≤ t) (x y : Euc d) :
    PCAF.heatTime 0 t' x y ≤ PCAF.heatTime 0 t x y :=
  lintegral_mono_set (Ioc_subset_Ioc_right h)

theorem kacIter_mono_time {r t t' : ℝ} (h : t' ≤ t) (n : ℕ) (x : Euc d) :
    kacIter ν r t' n x ≤ kacIter ν r t n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    exact lintegral_mono fun y => mul_le_mul' (heatTime_mono_right h x y) (ih y)

/-- The path functional of the induction step: `Φ(u, ω') = 1_{(0,t]}(u) K_n(t − u, ω')`. -/
noncomputable def kacStep (ν : Measure (Euc d)) (r : ℝ) (n : ℕ) (t : ℝ≥0) (p : ℝ × BrownianPath d) : ℝ≥0∞ :=
  if p.1 ∈ Ioc (0 : ℝ) t then kacFun ν r n (t - p.1.toNNReal) p.2 else 0

theorem measurable_kacStep [IsLocallyFiniteMeasure ν] (r : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (kacStep ν r n t) := by
  unfold kacStep
  refine Measurable.ite (measurable_fst measurableSet_Ioc) ?_ measurable_const
  exact (measurable_kacFun_uncurry r n).comp
    ((measurable_const.sub (measurable_real_toNNReal.comp measurable_fst)).prodMk measurable_snd)

/-- **The pathwise step**: on the defining set of the strict PCAF,
`F_t^{n+1} 1{t < τ_r} ≤ (n+1) ∫ 1_{B(0,r)}(B_u) Φ(u, θ_u ω) dF_u`. -/
theorem kacFun_succ_le {ω : BrownianPath d} (h0 : pcafClock ν ω 0 = 0) (hm : Monotone (pcafClock ν ω))
    (hc : Continuous (pcafClock ν ω)) (hfin : ∀ s, pcafClock ν ω s ≠ ⊤)
    (hadd : ∀ s t, pcafClock ν ω (s + t) = pcafClock ν ω s + pcafClock ν (shiftPath s ω) t)
    (r : ℝ) (n : ℕ) (t : ℝ≥0) :
    kacFun ν r (n + 1) t ω ≤ ((n : ℝ≥0∞) + 1) * ∫⁻ u, (ball (0 : Euc d) r).indicator 1 (ω u.toNNReal) *
      kacStep ν r n t (u, shiftPath u.toNNReal ω) ∂clockMeasure (pcafClock ν ω) := by
  unfold kacFun
  split_ifs with ht
  · rw [← SpecEst.lintegral_clockMeasure_pow hm hc hfin h0 t n]
    refine mul_le_mul_right ?_ _
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (Ioc (0 : ℝ) t) _)
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu' : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hball : ω u.toNNReal ∈ ball (0 : Euc d) r := (lt_exitBall_iff'.mp ht) _ hu'
    have hstay : ((t - u.toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall r (shiftPath u.toNNReal ω) := by
      refine lt_exitBall_iff'.mpr fun s hs => ?_
      rw [shiftPath_apply]
      exact (lt_exitBall_iff'.mp ht) _ (by
        calc u.toNNReal + s ≤ u.toNNReal + (t - u.toNNReal) := add_le_add le_rfl hs
          _ = t := add_tsub_cancel_of_le hu')
    have hsplit : pcafClock ν (shiftPath u.toNNReal ω) (t - u.toNNReal) =
        pcafClock ν ω t - pcafClock ν ω u.toNNReal := by
      have := hadd u.toNNReal (t - u.toNNReal)
      rw [add_tsub_cancel_of_le hu'] at this
      rw [this, ENNReal.add_sub_cancel_left (hfin _)]
    simp only [kacStep, hu, ite_true, kacFun, hstay, ite_true, hsplit, indicator_of_mem hball, Pi.one_apply, one_mul]
  · exact bot_le

end SpecEst

open SpecEst in
/-- **Lemma B.1 (Kac's moment bound, corrected constant `n!`)** (blueprint L3, Appendix B): for `d ≥ 2`, `ν ∈ 𝒦_pb`,
every `r`, `n`, `t ≥ 0` and start `x`, `E_x[(F^ν_t)^n 1{[B]_t ⊂ B(0,r)}] ≤ n! ∫_{B(0,r)^n} ∏ G_t(x_{i−1},x_i) ν(dx)`. -/
theorem kac_moment_bound (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (r : ℝ) (n : ℕ) (t : ℝ≥0)
    (x : Euc d) : ∫⁻ ω, kacFun ν r n t ω ∂(bm x) ≤ (n.factorial : ℝ≥0∞) * kacIter ν r t n x := by
  have := hν.1
  obtain ⟨Λ, hΛm, hΛ, -, hΛp⟩ := (kato_isStrictPCAF hd hν).1.defining
  induction n generalizing t x with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, kacIter]
    calc ∫⁻ ω, kacFun ν r 0 t ω ∂(bm x) ≤ ∫⁻ _, 1 ∂(bm x) := lintegral_mono fun ω => by
          unfold kacFun; split_ifs <;> simp
      _ = 1 := by simp
  | succ n ih =>
    set g : Euc d → ℝ≥0∞ := (ball (0 : Euc d) r).indicator 1 with hg
    have hgm : Measurable g := measurable_one.indicator measurableSet_ball
    have hpath : ∀ᵐ ω ∂(bm x), kacFun ν r (n + 1) t ω ≤ ((n : ℝ≥0∞) + 1) * ∫⁻ u, g (ω u.toNNReal) *
        kacStep ν r n t (u, shiftPath u.toNNReal ω) ∂clockMeasure (pcafClock ν ω) := by
      have hae : ∀ᵐ ω ∂(bm x), ω ∈ Λ := by
        rw [ae_iff]; simpa only [Classical.not_not, ← compl_ofPred, ofPred_mem_eq] using hΛ x
      filter_upwards [hae] with ω hω
      obtain ⟨h0, hm, hc, hfin, hadd⟩ := hΛp ω hω
      exact kacFun_succ_le h0 hm hc hfin hadd r n t
    -- the Revuz formula along the path (Lemma L2.12)
    have hrev := revuzPathFunctional hd ν hν x g (kacStep ν r n t) hgm (measurable_kacStep r n t)
    -- the inner expectation, by the induction hypothesis
    have hinner : ∀ (u : ℝ) (y : Euc d), ∫⁻ ω', kacStep ν r n t (u, ω') ∂(bm y) ≤
        (Ioc (0 : ℝ) t).indicator (fun _ => (n.factorial : ℝ≥0∞) * kacIter ν r t n y) u := by
      intro u y
      by_cases hu : u ∈ Ioc (0 : ℝ) t
      · simp only [kacStep, hu, ite_true, indicator_of_mem hu]
        refine (ih (t - u.toNNReal) y).trans (mul_le_mul_right (kacIter_mono_time ?_ n y) _)
        exact_mod_cast (tsub_le_self : t - u.toNNReal ≤ t)
      · simp [kacStep, hu]
    have hmeasI := measurable_kacIter (ν := ν) r t n
    calc ∫⁻ ω, kacFun ν r (n + 1) t ω ∂(bm x)
        ≤ ∫⁻ ω, ((n : ℝ≥0∞) + 1) * ∫⁻ u, g (ω u.toNNReal) *
            kacStep ν r n t (u, shiftPath u.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) :=
          lintegral_mono_ae hpath
      _ = ((n : ℝ≥0∞) + 1) * ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal (heat u x y) * g y *
            ∫⁻ ω', kacStep ν r n t (u, ω') ∂(bm y) ∂ν := by
          rw [lintegral_const_mul' _ _ (by simp), hrev]
      _ ≤ ((n : ℝ≥0∞) + 1) * ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal (heat u x y) * g y *
            (Ioc (0 : ℝ) t).indicator (fun _ => (n.factorial : ℝ≥0∞) * kacIter ν r t n y) u ∂ν := by
          gcongr with u y
          exact hinner u y
      _ = ((n : ℝ≥0∞) + 1) * ∫⁻ y, (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (heat u x y) * g y *
            (Ioc (0 : ℝ) t).indicator (fun _ => (n.factorial : ℝ≥0∞) * kacIter ν r t n y) u) ∂ν := by
          congr 1
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          have hh : Measurable fun q : ℝ × Euc d => ENNReal.ofReal (heat q.1 x q.2) := by
            unfold heat Copy.heatK; fun_prop
          refine (hh.mul (hgm.comp measurable_snd)).mul ?_
          exact Measurable.ite (measurable_fst measurableSet_Ioc)
            (measurable_const.mul (hmeasI.comp measurable_snd)) measurable_const
      _ = ((n : ℝ≥0∞) + 1) * ∫⁻ y, g y * ((n.factorial : ℝ≥0∞) * kacIter ν r t n y) *
            PCAF.heatTime 0 t x y ∂ν := by
          congr 1
          refine lintegral_congr fun y => ?_
          have hrw : ∀ u : ℝ, ENNReal.ofReal (heat u x y) * g y *
              (Ioc (0 : ℝ) t).indicator (fun _ => (n.factorial : ℝ≥0∞) * kacIter ν r t n y) u =
              g y * ((n.factorial : ℝ≥0∞) * kacIter ν r t n y) *
                (Ioc (0 : ℝ) t).indicator (fun u => ENNReal.ofReal (heat u x y)) u := fun u => by
            by_cases hu : u ∈ Ioc (0 : ℝ) t
            · simp only [indicator_of_mem hu]; ring
            · simp only [indicator_of_notMem hu, mul_zero]
          simp_rw [hrw]
          have hhm : Measurable fun u : ℝ => ENNReal.ofReal (heat u x y) := by
            unfold heat Copy.heatK; fun_prop
          rw [lintegral_const_mul _ (hhm.indicator measurableSet_Ioc), lintegral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi, max_self]
          rfl
      _ = ((n + 1).factorial : ℝ≥0∞) * kacIter ν r t (n + 1) x := by
          have hrw : ∀ y, g y * ((n.factorial : ℝ≥0∞) * kacIter ν r t n y) * PCAF.heatTime 0 t x y =
              (ball (0 : Euc d) r).indicator (fun y => (n.factorial : ℝ≥0∞) *
                (PCAF.heatTime 0 t x y * kacIter ν r t n y)) y := fun y => by
            by_cases hy : y ∈ ball (0 : Euc d) r
            · simp only [hg, indicator_of_mem hy, Pi.one_apply, one_mul]; ring
            · simp only [hg, indicator_of_notMem hy, zero_mul]
          simp_rw [hrw]
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ (by simp)]
          simp only [kacIter, Nat.factorial_succ, Nat.cast_mul]
          push_cast
          ring
