import LBMHigherDim.Coupling.SmallTime
import LBMHigherDim.TimeChange.Inputs
import LBMHigherDim.TimeChange.StrongMarkov

/-!
# Theorem L2.18: the Liouville resolvent is strong Feller (blueprint L2; LBM-TC's named input `LBMStrongFellerInput`)

For `ν` satisfying Hypothesis L2A.1 (`IsTCMeasure ν`, LBM-TC) and `d ≥ 2`: for `λ > 0` and bounded Borel `f`,
`R_λ f(x) = E_x ∫_0^∞ e^{−λt} f(X_t) dt` is continuous (`lbmStrongFellerInput`).

Proof (blueprint L2.18, with the time change written on the LBM side): on `Λ*`, splitting the time integral at
`t = F_ε` and using `X_{F_ε + u} = X_u ∘ θ_ε` (LBM-TC's `coordShift_tcPath_eq`),
`|Φ(X) − e^{−λF_ε} Φ(X ∘ θ_ε)| ≤ ‖f‖ min(F_ε, 1/λ)`, `Φ(p) = ∫_0^∞ e^{−λt} f(p_t) dt`. So `R_λ f = R^ε f + O(sup E min(F_ε,1))`
uniformly on balls (Lemma L2.15, `Coupling/SmallTime.lean`), with `R^ε f(x) = E_x[e^{−λF_ε} Φ(X ∘ θ_ε)]`. For `R^ε f` use
the mirror coupling (Lemma 5.13, `Coupling/Time.lean`): `B̄ = mirrorPath m B` has law `P_y` under `P_x`, and on
`{τ ≤ δ}`, `δ ≤ ε`: `θ_ε B̄ = θ_ε B`, `F_ε(B) − F_ε(B̄) = F_δ(B) − F_δ(B̄)` (additivity on `Λ`). No Markov property is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-! ### The resolvent functional on paths -/

/-- `Φ(p) = ∫_0^∞ e^{−λt} f(p_t) dt`. -/
noncomputable def resolventPath (lam : ℝ) (f : Euc d → ℝ) (p : PathSpace d) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * f (p.path t.toNNReal)

theorem measurable_resolventPathIntegrand {lam : ℝ} {f : Euc d → ℝ} (hf : Measurable f) :
    Measurable fun q : PathSpace d × ℝ => Real.exp (-lam * q.2) * f (q.1.path q.2.toNNReal) := by
  have hev : Continuous fun q : PathSpace d × ℝ => q.1.path q.2.toNNReal :=
    continuous_eval.comp ((PathSpace.continuous_path.comp continuous_fst).prodMk
      (continuous_real_toNNReal.comp continuous_snd))
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.mul (hf.comp hev.measurable)

theorem measurable_resolventPath {lam : ℝ} {f : Euc d → ℝ} (hf : Measurable f) :
    Measurable (resolventPath lam f) := by
  have h := (measurable_resolventPathIntegrand (lam := lam) hf).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))
  exact h.measurable

theorem integrableOn_exp_neg {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t)) (Ioi a) :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) a

theorem integral_exp_neg_Ioi_zero' {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) = 1 / lam := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hlam), mul_zero, Real.exp_zero]
  field_simp

theorem integrableOn_resolventIntegrand {lam : ℝ} (hlam : 0 < lam) {f : Euc d → ℝ} (hf : Measurable f) {c : ℝ}
    (hc : ∀ y, |f y| ≤ c) (p : PathSpace d) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * f (p.path t.toNNReal)) (Ioi a) := by
  refine Integrable.mono' ((integrableOn_exp_neg hlam a).const_mul c) ?_ (Eventually.of_forall fun t => ?_)
  · exact ((measurable_resolventPathIntegrand hf).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hc _) (Real.exp_pos _).le

/-- `|Φ(p)| ≤ c/λ`. -/
theorem abs_resolventPath_le {lam : ℝ} (hlam : 0 < lam) {f : Euc d → ℝ} {c : ℝ}
    (hc : ∀ y, |f y| ≤ c) (p : PathSpace d) : |resolventPath lam f p| ≤ c / lam := by
  rw [← Real.norm_eq_abs, resolventPath]
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * f (p.path t.toNNReal)‖
      ≤ ∫ t in Ioi (0 : ℝ), c * Real.exp (-lam * t) := by
        refine norm_integral_le_of_norm_le ((integrableOn_exp_neg hlam 0).const_mul c)
          (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hc _) (Real.exp_pos _).le
    _ = c / lam := by rw [integral_const_mul, integral_exp_neg_Ioi_zero' hlam]; ring

/-- Translation of a set integral over a half-line. -/
theorem setIntegral_Ioi_eq_add (g : ℝ → ℝ) (a : ℝ) : ∫ t in Ioi a, g t = ∫ u in Ioi (0 : ℝ), g (u + a) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ a]
  congr 1; funext u
  by_cases hu : 0 < u
  · rw [indicator_of_mem (show u + a ∈ Ioi a by simp [hu]), indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu)]
  · rw [indicator_of_notMem (show u + a ∉ Ioi a by simpa using hu),
      indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]

/-- **Pathwise decomposition at `t = F_ε`** (on `Λ*`): `|Φ(X) − e^{−λF_ε} Φ(X ∘ θ_ε)| ≤ c · min(F_ε, 1/λ)`. -/
theorem abs_resolventPath_sub_le {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {lam : ℝ} (hlam : 0 < lam)
    {f : Euc d → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ y, |f y| ≤ c) {ω : BrownianPath d} (hω : ω ∈ tcGoodSet ν)
    (ε : ℝ≥0) :
    |resolventPath lam f (tcPath ν ω) -
        Real.exp (-lam * (pcafClock ν ω ε).toReal) * resolventPath lam f (tcPath ν (shiftPath ε ω))| ≤
      c * min (pcafClock ν ω ε).toReal (1 / lam) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  set s : ℝ≥0 := clock ν ω ε with hsdef
  have hs : (pcafClock ν ω ε).toReal = s := by
    rw [← PCAF.coe_clock_eq_pcafClock hω.1 ε]; rfl
  rw [hs]
  set X := tcPath ν ω with hXdef
  set g : ℝ → ℝ := fun t => Real.exp (-lam * t) * f (X.path t.toNNReal) with hgdef
  have hint : ∀ a, IntegrableOn g (Ioi a) := integrableOn_resolventIntegrand hlam hf hc X
  have hsplit : resolventPath lam f X = (∫ t in Ioc 0 (s : ℝ), g t) + ∫ t in Ioi (s : ℝ), g t := by
    rw [resolventPath, ← Ioc_union_Ioi_eq_Ioi s.2]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hint 0).mono_set Ioc_subset_Ioi_self) (hint s)
  have hinv : (invClock (pcafClock ν) ω s).toNNReal = ε := by
    rw [invClock_eq_of_mem hω, ENNReal.toNNReal_coe]
    exact (isFullClock_clock_of_mem hω).symm_apply ε
  have hshift : (∫ t in Ioi (s : ℝ), g t) =
      Real.exp (-lam * s) * resolventPath lam f (tcPath ν (shiftPath ε ω)) := by
    rw [setIntegral_Ioi_eq_add, resolventPath, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    have htn : (u + s).toNNReal = s + u.toNNReal := by
      rw [Real.toNNReal_add hu0 (NNReal.coe_nonneg s), Real.toNNReal_coe, add_comm]
    have hX : X.path (s + u.toNNReal) = (tcPath ν (shiftPath ε ω)).path u.toNNReal := by
      have h := congrArg (fun p : PathSpace d => p.path u.toNNReal) (coordShift_tcPath_eq hω s)
      rw [hinv] at h
      exact h
    simp only [hgdef]
    rw [htn, hX, show -lam * (u + s) = -lam * s + -lam * u by ring, Real.exp_add]
    ring
  have hfirst : |∫ t in Ioc 0 (s : ℝ), g t| ≤ c * min (s : ℝ) (1 / lam) := by
    rw [← Real.norm_eq_abs]
    have hI : IntegrableOn (fun t : ℝ => c * Real.exp (-lam * t)) (Ioc 0 (s : ℝ)) :=
      ((integrableOn_exp_neg hlam 0).mono_set Ioc_subset_Ioi_self).const_mul c
    have hb : ‖∫ t in Ioc 0 (s : ℝ), g t‖ ≤ ∫ t in Ioc 0 (s : ℝ), c * Real.exp (-lam * t) := by
      refine norm_integral_le_of_norm_le hI (Eventually.of_forall fun t => ?_)
      simp only [hgdef]
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hc _) (Real.exp_pos _).le
    have h1 : ∫ t in Ioc 0 (s : ℝ), c * Real.exp (-lam * t) ≤ c * s := by
      calc ∫ t in Ioc 0 (s : ℝ), c * Real.exp (-lam * t) ≤ ∫ _t in Ioc 0 (s : ℝ), c := by
            refine setIntegral_mono_on hI (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
            refine mul_le_of_le_one_right hc0 (Real.exp_le_one_iff.mpr ?_)
            nlinarith [ht.1]
        _ = c * s := by rw [setIntegral_const, Real.volume_real_Ioc_of_le (NNReal.coe_nonneg s), sub_zero, smul_eq_mul, mul_comm]
    have h2 : ∫ t in Ioc 0 (s : ℝ), c * Real.exp (-lam * t) ≤ c * (1 / lam) := by
      calc ∫ t in Ioc 0 (s : ℝ), c * Real.exp (-lam * t) ≤ ∫ t in Ioi (0 : ℝ), c * Real.exp (-lam * t) :=
            setIntegral_mono_set ((integrableOn_exp_neg hlam 0).const_mul c)
              (Eventually.of_forall fun t => mul_nonneg hc0 (Real.exp_pos _).le) Ioc_subset_Ioi_self.eventuallyLE
        _ = c * (1 / lam) := by rw [integral_const_mul, integral_exp_neg_Ioi_zero' hlam]
    rw [mul_min_of_nonneg _ _ hc0]
    exact hb.trans (le_min h1 h2)
  rw [hsplit, hshift, add_sub_cancel_right]
  exact hfirst

/-! ### The two error terms -/

theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) {C : ℝ} (h : ∀ ω, |g ω| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)

theorem measurable_shiftPath_const (ε : ℝ≥0) : Measurable (shiftPath (d := d) ε) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (continuous_eval_const (ε + t)).measurable

/-- `R_λ f` on the Brownian side: `x ↦ E_x Φ(X)`. -/
noncomputable def resolventBM (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (lam : ℝ) (f : Euc d → ℝ)
    (x : Euc d) : ℝ :=
  ∫ ω, resolventPath lam f (tcPath ν ω) ∂(bm x)

/-- `e^{−λF_ε} Φ(X ∘ θ_ε)`. -/
noncomputable def resolventShift (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (lam : ℝ) (f : Euc d → ℝ)
    (ε : ℝ≥0) (ω : BrownianPath d) : ℝ :=
  Real.exp (-lam * (pcafClock ν ω ε).toReal) * resolventPath lam f (tcPath ν (shiftPath ε ω))

/-- `E_x[min(F_ε, 1)]` as a real number. -/
noncomputable def smallClock (ν : Measure (Euc d)) (ε : ℝ≥0) (x : Euc d) : ℝ :=
  ∫ ω, (min (pcafClock ν ω ε) 1).toReal ∂(bm x)

section Estimates

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {lam : ℝ} {f : Euc d → ℝ} {c : ℝ}

theorem measurable_resolventShift (hf : Measurable f) (ε : ℝ≥0) : Measurable (resolventShift ν lam f ε) := by
  have h1 : Measurable fun ω : BrownianPath d => (pcafClock ν ω ε).toReal :=
    ENNReal.measurable_toReal.comp (PCAF.measurable_pcafClock ε)
  have h2 : Measurable fun ω : BrownianPath d => resolventPath lam f (tcPath ν (shiftPath ε ω)) :=
    (measurable_resolventPath hf).comp (measurable_tcPath.comp (measurable_shiftPath_const ε))
  exact (Real.continuous_exp.measurable.comp (h1.const_mul (-lam))).mul h2

theorem abs_resolventShift_le (hlam : 0 < lam) (hc : ∀ y, |f y| ≤ c) (ε : ℝ≥0) (ω : BrownianPath d) :
    |resolventShift ν lam f ε ω| ≤ c / lam := by
  rw [resolventShift, abs_mul, Real.abs_exp]
  have hc0 : 0 ≤ c / lam := (abs_nonneg _).trans (abs_resolventPath_le hlam hc (tcPath ν ω))
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_resolventPath_le hlam hc _)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ENNReal.toReal_nonneg

theorem measurable_minClock (ε : ℝ≥0) :
    Measurable fun ω : BrownianPath d => (min (pcafClock ν ω ε) 1).toReal :=
  ENNReal.measurable_toReal.comp ((PCAF.measurable_pcafClock ε).min measurable_const)

omit [IsLocallyFiniteMeasure ν] in
theorem minClock_le_one (ε : ℝ≥0) (ω : BrownianPath d) : |(min (pcafClock ν ω ε) 1).toReal| ≤ 1 := by
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact min_le_right _ _)

/-- `min(a, 1/λ) ≤ max(1, 1/λ) · min(a, 1)` for `a ≥ 0`. -/
theorem min_inv_le {a : ℝ} (ha : 0 ≤ a) : min a (1 / lam) ≤ max 1 (1 / lam) * min a 1 := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left ha (le_max_left _ _))
  · rw [min_eq_right h, mul_one]
    exact (min_le_right _ _).trans (le_max_right _ _)

/-- **The time-change error**: `|R_λ f(x) − E_x[e^{−λF_ε} Φ(X∘θ_ε)]| ≤ c · max(1, 1/λ) · E_x min(F_ε, 1)`. -/
theorem abs_resolventBM_sub_le (hd : 2 ≤ d) (hν : IsTCMeasure ν) (hlam : 0 < lam) (hf : Measurable f)
    (hc : ∀ y, |f y| ≤ c) (x : Euc d) (ε : ℝ≥0) :
    |resolventBM ν lam f x - ∫ ω, resolventShift ν lam f ε ω ∂(bm x)| ≤
      c * max 1 (1 / lam) * smallClock ν ε x := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hm1 : Measurable fun ω => resolventPath lam f (tcPath ν ω) :=
    (measurable_resolventPath hf).comp measurable_tcPath
  have hi1 : Integrable (fun ω => resolventPath lam f (tcPath ν ω)) (bm x) :=
    integrable_of_abs_le hm1 fun ω => abs_resolventPath_le hlam hc _
  have hi2 : Integrable (resolventShift ν lam f ε) (bm x) :=
    integrable_of_abs_le (measurable_resolventShift hf ε) (abs_resolventShift_le hlam hc ε)
  have hi3 : Integrable (fun ω => (min (pcafClock ν ω ε) 1).toReal) (bm x) :=
    integrable_of_abs_le (measurable_minClock ε) (minClock_le_one ε)
  rw [resolventBM, ← integral_sub hi1 hi2, smallClock, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (hi1.sub hi2).abs (hi3.const_mul _) ?_)
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x] with ω hω
  have hfin : pcafClock ν ω ε ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top hω.1 ε
  have hmin : (min (pcafClock ν ω ε) 1).toReal = min (pcafClock ν ω ε).toReal 1 := by
    rw [ENNReal.toReal_min hfin ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hmin, mul_assoc]
  refine (abs_resolventPath_sub_le hlam hf hc hω ε).trans (mul_le_mul_of_nonneg_left ?_ hc0)
  exact min_inv_le ENNReal.toReal_nonneg

end Estimates

/-- `|e^{−λa} − e^{−λb}| ≤ min(1, λa) + min(1, λb)` for `a, b, λ ≥ 0`. -/
theorem abs_exp_neg_sub_le {lam a b : ℝ} (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-lam * a) - Real.exp (-lam * b)| ≤ min 1 (lam * a) + min 1 (lam * b) := by
  have key : ∀ x : ℝ, 0 ≤ x → 1 - Real.exp (-x) ≤ min 1 x := fun x hx =>
    le_min (by linarith [Real.exp_pos (-x)]) (by linarith [Real.add_one_le_exp (-x)])
  have hu1 : Real.exp (-lam * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hv1 : Real.exp (-lam * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := key (lam * a) (mul_nonneg hlam ha)
  have h2 := key (lam * b) (mul_nonneg hlam hb)
  rw [neg_mul_eq_neg_mul] at h1 h2
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos (-lam * a), Real.exp_pos (-lam * b)]

/-- `min(1, λa) ≤ max(1, λ) · min(a, 1)` for `a, λ ≥ 0`. -/
theorem min_mul_le {lam a : ℝ} (ha : 0 ≤ a) : min 1 (lam * a) ≤ max 1 lam * min a 1 := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
  · rw [min_eq_right h, mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)

section Coupling

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {lam : ℝ} {f : Euc d → ℝ} {c : ℝ}

/-- **The coupling error** (blueprint L2.18 with `δ = ε`): with the mirror coupling of `P_x`, `P_y` and its time `τ`,
`|R^ε f(x) − R^ε f(y)| ≤ 2(c/λ) P_x(τ > ε) + (c/λ) max(1,λ) (E_x min(F_ε,1) + E_y min(F_ε,1))`. -/
theorem abs_integral_resolventShift_sub_le (hd : 2 ≤ d) (hν : IsTCMeasure ν) (hlam : 0 < lam) (hf : Measurable f)
    (hc : ∀ y, |f y| ≤ c) (x y : Euc d) (ε : ℝ≥0) :
    |∫ ω, resolventShift ν lam f ε ω ∂(bm x) - ∫ ω, resolventShift ν lam f ε ω ∂(bm y)| ≤
      2 * (c / lam) * (bm x {ω | (ε : ℝ≥0∞) < couplingTime ((1 / 2 : ℝ) • (x + y)) ω}).toReal +
        c / lam * max 1 lam * (smallClock ν ε x + smallClock ν ε y) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hcl : 0 ≤ c / lam := div_nonneg hc0 hlam.le
  set m : Euc d := (1 / 2 : ℝ) • (x + y) with hm
  obtain ⟨hMm, hlaw, -, hcoup, -⟩ := coupling_mirror x y
  rw [← hm] at hMm hlaw hcoup
  set M := mirrorPath m with hMdef
  set g := resolventShift ν lam f ε with hgdef
  set k : BrownianPath d → ℝ := fun ω => (min (pcafClock ν ω ε) 1).toReal with hkdef
  set E : Set (BrownianPath d) := {ω | (ε : ℝ≥0∞) < couplingTime m ω} with hEdef
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (measurable_couplingTime m)
  have hgm : Measurable g := measurable_resolventShift hf ε
  have hkm : Measurable k := measurable_minClock ε
  have hgi : ∀ μ : Measure (BrownianPath d), IsFiniteMeasure μ → Integrable g μ := fun μ _ =>
    integrable_of_abs_le hgm (abs_resolventShift_le hlam hc ε)
  have hki : ∀ μ : Measure (BrownianPath d), IsFiniteMeasure μ → Integrable k μ := fun μ _ =>
    integrable_of_abs_le hkm (minClock_le_one ε)
  have hy : ∫ ω, g ω ∂(bm y) = ∫ ω, g (M ω) ∂(bm x) := by
    rw [← hlaw, integral_map hMm.aemeasurable hgm.aestronglyMeasurable]
  have hsy : smallClock ν ε y = ∫ ω, k (M ω) ∂(bm x) := by
    rw [smallClock, ← hlaw, integral_map hMm.aemeasurable hkm.aestronglyMeasurable]
  have hgMi : Integrable (fun ω => g (M ω)) (bm x) :=
    integrable_of_abs_le (hgm.comp hMm) fun ω => abs_resolventShift_le hlam hc ε _
  have hkMi : Integrable (fun ω => k (M ω)) (bm x) :=
    integrable_of_abs_le (hkm.comp hMm) fun ω => minClock_le_one ε _
  have hEi : Integrable (E.indicator (1 : BrownianPath d → ℝ)) (bm x) :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hE : (bm x E).toReal = ∫ ω, E.indicator (1 : BrownianPath d → ℝ) ω ∂(bm x) := by
    rw [integral_indicator_one hEm]; rfl
  -- the bound as one integral
  have hrhs : 2 * (c / lam) * (bm x E).toReal + c / lam * max 1 lam * (smallClock ν ε x + smallClock ν ε y) =
      ∫ ω, (2 * (c / lam) * E.indicator 1 ω + c / lam * max 1 lam * (k ω + k (M ω))) ∂(bm x) := by
    rw [integral_add (f := fun ω => 2 * (c / lam) * E.indicator (1 : BrownianPath d → ℝ) ω)
      (g := fun ω => c / lam * max 1 lam * (k ω + k (M ω))) (hEi.const_mul _)
      (((hki _ inferInstance).add hkMi).const_mul _), integral_const_mul, integral_const_mul,
      integral_add (f := k) (g := fun ω => k (M ω)) (hki _ inferInstance) hkMi, hE, hsy, smallClock]
  have hae : ∀ᵐ ω ∂(bm x), M ω ∈ tcGoodSet ν := by
    have h := ae_mem_tcGoodSet hd hν.1 hν.2 y
    rw [← hlaw] at h
    exact ae_of_ae_map hMm.aemeasurable h
  rw [hy, hrhs, ← integral_sub (hgi _ inferInstance) hgMi]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae ((hgi _ inferInstance).sub hgMi).abs
    ((hEi.const_mul _).add (((hki _ inferInstance).add hkMi).const_mul _)) ?_)
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x, hae] with ω hω hMω
  have hk0 : 0 ≤ k ω + k (M ω) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  by_cases hωE : ω ∈ E
  · rw [indicator_of_mem hωE, Pi.one_apply, mul_one]
    calc |g ω - g (M ω)| ≤ |g ω| + |g (M ω)| := abs_sub _ _
      _ ≤ c / lam + c / lam := add_le_add (abs_resolventShift_le hlam hc ε ω) (abs_resolventShift_le hlam hc ε _)
      _ ≤ 2 * (c / lam) + c / lam * max 1 lam * (k ω + k (M ω)) := by
          have : 0 ≤ c / lam * max 1 lam * (k ω + k (M ω)) :=
            mul_nonneg (mul_nonneg hcl (le_max_of_le_left zero_le_one)) hk0
          linarith
  · rw [indicator_of_notMem hωE, mul_zero, zero_add]
    have hτ : couplingTime m ω ≤ ε := not_lt.mp hωE
    have hshift : shiftPath ε (M ω) = shiftPath ε ω := by
      ext t : 1
      change M ω (ε + t) = ω (ε + t)
      exact hcoup ω (ε + t) (hτ.trans (by exact_mod_cast le_self_add))
    have hfin1 : pcafClock ν ω ε ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top hω.1 ε
    have hfin2 : pcafClock ν (M ω) ε ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top hMω.1 ε
    have hk1 : k ω = min (pcafClock ν ω ε).toReal 1 := by
      simp only [hkdef]; rw [ENNReal.toReal_min hfin1 ENNReal.one_ne_top, ENNReal.toReal_one]
    have hk2 : k (M ω) = min (pcafClock ν (M ω) ε).toReal 1 := by
      simp only [hkdef]; rw [ENNReal.toReal_min hfin2 ENNReal.one_ne_top, ENNReal.toReal_one]
    simp only [hgdef, resolventShift, hshift]
    rw [← sub_mul, abs_mul, hk1, hk2]
    set a := (pcafClock ν ω ε).toReal
    set b := (pcafClock ν (M ω) ε).toReal
    have hab := abs_exp_neg_sub_le hlam.le (ENNReal.toReal_nonneg (a := pcafClock ν ω ε))
      (ENNReal.toReal_nonneg (a := pcafClock ν (M ω) ε))
    have hΦ := abs_resolventPath_le hlam hc (tcPath ν (shiftPath ε ω))
    have h1 := min_mul_le (lam := lam) (ENNReal.toReal_nonneg (a := pcafClock ν ω ε))
    have h2 := min_mul_le (lam := lam) (ENNReal.toReal_nonneg (a := pcafClock ν (M ω) ε))
    calc |Real.exp (-lam * a) - Real.exp (-lam * b)| * |resolventPath lam f (tcPath ν (shiftPath ε ω))|
        ≤ (min 1 (lam * a) + min 1 (lam * b)) * (c / lam) :=
          mul_le_mul hab hΦ (abs_nonneg _) (add_nonneg (le_min zero_le_one (mul_nonneg hlam.le
            ENNReal.toReal_nonneg)) (le_min zero_le_one (mul_nonneg hlam.le ENNReal.toReal_nonneg)))
      _ ≤ (max 1 lam * min a 1 + max 1 lam * min b 1) * (c / lam) :=
          mul_le_mul_of_nonneg_right (add_le_add h1 h2) hcl
      _ = c / lam * max 1 lam * (min a 1 + min b 1) := by ring

end Coupling

/-! ### Assembly -/

section Assembly

variable {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {lam : ℝ} {f : Euc d → ℝ} {c : ℝ}

theorem smallClock_le_of (ε : ℝ≥0) (x : Euc d) {e : ℝ} (he : 0 ≤ e)
    (h : ∫⁻ ω, min (pcafClock ν ω ε) 1 ∂(bm x) ≤ ENNReal.ofReal e) : smallClock ν ε x ≤ e := by
  have hm : Measurable fun ω : BrownianPath d => min (pcafClock ν ω ε) 1 :=
    (PCAF.measurable_pcafClock ε).min measurable_const
  rw [smallClock, integral_toReal hm.aemeasurable
    (Eventually.of_forall fun ω => (min_le_right _ _).trans_lt ENNReal.one_lt_top)]
  exact ENNReal.toReal_le_of_le_ofReal he h

/-- **Theorem L2.18 on the Brownian side**: `x ↦ E_x Φ(X)` is continuous. -/
theorem continuous_resolventBM (hd : 2 ≤ d) (hν : IsTCMeasure ν) (hlam : 0 < lam) (hf : Measurable f)
    (hc : ∀ y, |f y| ≤ c) : Continuous (resolventBM ν lam f) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  set A₁ : ℝ := c * max 1 (1 / lam) with hA₁
  set A₂ : ℝ := c / lam * max 1 lam with hA₂
  set A₃ : ℝ := 2 * (c / lam) with hA₃
  have hA₁0 : 0 ≤ A₁ := mul_nonneg hc0 (le_max_of_le_left zero_le_one)
  have hA₂0 : 0 ≤ A₂ := mul_nonneg (div_nonneg hc0 hlam.le) (le_max_of_le_left zero_le_one)
  have hA₃0 : 0 ≤ A₃ := mul_nonneg zero_le_two (div_nonneg hc0 hlam.le)
  refine Metric.continuous_iff.mpr fun x₀ e he => ?_
  set e' : ℝ := e / (8 * (A₁ + A₂ + 1)) with he'def
  have he' : 0 < e' := by positivity
  set p : ℝ := e / (8 * (A₃ + 1)) with hpdef
  have hp : 0 < p := by positivity
  set R₀ : ℝ := ‖x₀‖ + 1 with hR₀
  obtain ⟨η₀, hη₀, hsmall⟩ :=
    exists_lintegral_min_pcafClock_le hd hν.1 (R := R₀) (by positivity) (ENNReal.ofReal_pos.mpr he')
  have hsc : ∀ x ∈ closedBall (0 : Euc d) R₀, smallClock ν η₀ x ≤ e' := fun x hx =>
    smallClock_le_of η₀ x he'.le (hsmall η₀ le_rfl x hx)
  obtain ⟨ρ₀, hρ₀, hcoup⟩ := exists_couplingTime_le (d := d) hη₀ (ENNReal.ofReal_pos.mpr hp)
  refine ⟨min ρ₀ 1, lt_min hρ₀ one_pos, fun y hy => ?_⟩
  have hx₀K : x₀ ∈ closedBall (0 : Euc d) R₀ := by rw [mem_closedBall, dist_zero_right]; linarith
  have hyK : y ∈ closedBall (0 : Euc d) R₀ := by
    rw [mem_closedBall, dist_zero_right]
    have h1 : dist y x₀ < 1 := hy.trans_le (min_le_right _ _)
    have h2 := norm_le_norm_add_norm_sub' y x₀
    rw [dist_eq_norm] at h1
    linarith [norm_sub_rev y x₀]
  have hP : (bm x₀ {ω | (η₀ : ℝ≥0∞) < couplingTime ((1 / 2 : ℝ) • (x₀ + y)) ω}).toReal ≤ p :=
    ENNReal.toReal_le_of_le_ofReal hp.le
      (hcoup x₀ y (by rw [dist_comm]; exact hy.trans_le (min_le_left _ _)))
  have h1 := abs_resolventBM_sub_le hd hν hlam hf hc y η₀
  have h2 := abs_resolventBM_sub_le hd hν hlam hf hc x₀ η₀
  have h3 := abs_integral_resolventShift_sub_le hd hν hlam hf hc x₀ y η₀
  have hsy := hsc y hyK
  have hsx := hsc x₀ hx₀K
  have hD : 0 < A₁ + A₂ + 1 := by linarith
  have hA₁e : A₁ * e' ≤ e / 8 := by
    rw [he'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg he.le (add_nonneg hA₂0 zero_le_one)]
  have hA₂e : A₂ * e' ≤ e / 8 := by
    rw [he'def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg he.le (add_nonneg hA₁0 zero_le_one)]
  have hA₃p : A₃ * p ≤ e / 8 := by
    rw [hpdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg he.le zero_le_one]
  set S : Euc d → ℝ := fun z => ∫ ω, resolventShift ν lam f η₀ ω ∂(bm z) with hSdef
  rw [Real.dist_eq]
  have htri : |resolventBM ν lam f y - resolventBM ν lam f x₀| ≤
      |resolventBM ν lam f y - S y| + |S x₀ - S y| + |resolventBM ν lam f x₀ - S x₀| := by
    calc |resolventBM ν lam f y - resolventBM ν lam f x₀|
        = |(resolventBM ν lam f y - S y) + (S y - S x₀) + (S x₀ - resolventBM ν lam f x₀)| := by ring_nf
      _ ≤ |resolventBM ν lam f y - S y| + |S y - S x₀| + |S x₀ - resolventBM ν lam f x₀| := abs_add_three _ _ _
      _ = _ := by rw [abs_sub_comm (S y) (S x₀), abs_sub_comm (S x₀) (resolventBM ν lam f x₀)]
  have hb1 : |resolventBM ν lam f y - S y| ≤ A₁ * e' := h1.trans (mul_le_mul_of_nonneg_left hsy hA₁0)
  have hb2 : |resolventBM ν lam f x₀ - S x₀| ≤ A₁ * e' := h2.trans (mul_le_mul_of_nonneg_left hsx hA₁0)
  have hb3 : |S x₀ - S y| ≤ A₃ * p + A₂ * (e' + e') :=
    h3.trans (add_le_add (mul_le_mul_of_nonneg_left hP hA₃0) (mul_le_mul_of_nonneg_left (add_le_add hsx hsy) hA₂0))
  have : A₂ * (e' + e') = 2 * (A₂ * e') := by ring
  linarith

/-- **Theorem L2.18** (blueprint L2; LBM-TC's named input): for every `ν` with Hypothesis L2A.1 and `d ≥ 2`, the Liouville
resolvent is strong Feller: `x ↦ E_x ∫_0^∞ e^{−λt} f(X_t) dt` is continuous for `λ > 0` and bounded Borel `f`. -/
theorem lbmStrongFellerInput (hd : 2 ≤ d) : LBMStrongFellerInput d := by
  intro ν hν lam hlam f hf hbd
  obtain ⟨C, hC⟩ := hbd
  have := hν.1.1
  have heq : (fun x => ∫ p, ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * f (p.path t.toNNReal) ∂volume
      ∂(lbmLawFrom ν x)) = resolventBM ν lam f := by
    funext x
    rw [lbmLawFrom_eq_tcKernel hd hν.1 hν.2 x, tcKernel_apply]
    change ∫ p, resolventPath lam f p ∂(Measure.map (tcPath ν) (bm x)) = _
    rw [integral_map measurable_tcPath.aemeasurable (measurable_resolventPath hf).aestronglyMeasurable]
    rfl
  rw [heq]
  exact continuous_resolventBM hd hν hlam hf hC

end Assembly

end LBMHigherDim
