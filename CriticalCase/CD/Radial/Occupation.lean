import CriticalCase.CD.Radial.FreshStart
import CriticalCase.CD.Radial.Anchors
import CriticalCase.CD.Radial.Markov
import CriticalCase.Prob.ReversiblePlug
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# R7: occupation near zero, (4.10) at `a = 0` (packet P-CD-R7)

Packet R7 of `planning/PACKETS-CD.md` (blueprint `blueprint/CD-R.md` §R7; source CD Lemma 4.5, statement l. 657–668,
proof l. 671–687; node `cd.lem.4.5`, contract GCR-C3). Owned file `CriticalCase/CD/Radial/Occupation.lean`.

**Early start** (plan rule D-6, ruling CR16): the predecessors R2b, R2d, R4 have not all landed, so the headline is the
conditional theorem `lintegral_exp_occupation_le_crit_of`, whose only extra hypotheses are the plan headlines of R2b
(`fwdY_reversible`), R2d (`map_uShift_critLaw`) and R4 (`decay_product_crit`), verbatim, as `Prop`-valued binders.
Only `hR2d` is used. It closes no node.

## Route (CD-R R7.1–R7.2; replaces the paper's Dirichlet-form/Hardy proof of (4.9)–(4.10))

1. **Duhamel** (`Occupation.exp_integral_eq_one_add`): for measurable `0 ≤ g ≤ K`,
   `e^{∫_0^t g} = 1 + ∫_0^t g(s) e^{∫_s^t g} ds` (FTC for the absolutely continuous `s ↦ −e^{∫_s^t g}`).
2. **Khas'minskii at unit time** (`Occupation.lintegral_exp_occW_le`): with `α(r) = alphaOcc ξ r`
   `= e(1 + 2/(1 − e^{−ξ})) r (1 + log(1/r))` (R2b's `CriticalCase.Prob.lintegral_occupation_le`, R2.5) and
   `θ = vα(r) < 1`: `sup_{y > 0} E_y exp(v ∫_0^t 1{Y_u ≤ r} du) ≤ (1 − θ)⁻¹` for `t ∈ [0, 1]`. Proof: Duhamel, Tonelli,
   the occupation cocycle (`occW_sub_eq`, from R2c's `fwdY_add_eq`) and R2c's `u`-time Markov property
   `lintegral_fwdY_shift` give `M ≤ 1 + Mθ` for `M = sup_{y, t ≤ 1} E_y e^{v occ_t} ≤ e^v < ∞`.
3. **Fresh start under `P_*`** (`Occupation.lintegral_fresh_le`): Ψ_s-invariance of `critLaw` (`hR2d`) and the
   independence of the forward path and the past (`map_fwd_past_critLaw`) bound
   `E_*[X(past of Ψ_s ω) · e^{v occ}(Ψ_s ω on [0, ℓ])]` by `E_*[X(past of Ψ_s ω)] (1 − θ)⁻¹`.
4. **Chaining** (`Occupation.lintegral_exp_sumP_le`): induction on `N ≥ Σ ⌈c_i − b_i⌉`, peeling the last unit piece
   `[max(b, c − 1), c]` of the interval with the largest right end.

Reused: R2b `CriticalCase.Prob.lintegral_occupation_le` (ReversiblePlug); R2c `CriticalCase.Prob.{fwdY_add_eq,
fwdY_pos, ae_forall_hitsLevel, lintegral_fwdY_shift}` (Markov); R4 `FreshStart.{tR, yR, uShiftR, yR_of_mem,
uShiftR_of_mem, measurable_tR_uncurry, measurable_yR, measurable_uShiftR, uShift_mem_critGood,
pastExt_pastMap_mem_critGood, yProc_zero_pos_c, yProc_eq_fwdY_c, yProc_pastExt_c, yProc_uShift_c}`; R1/anchors
`map_fwd_past_critLaw`, `driftBMLaw_zero_eq_realWienerLaw`, `ae_critGood_critLaw`; ConformalDimension
`measurable_fwdY_uncurry`, `measurable_qProc_uncurry`, `measurable_pastExt`; Mathlib
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `IntervalIntegrable.ae_hasDerivAt_integral`,
`LipschitzOnWith.comp_absolutelyContinuousOnInterval`, `measurable_uncurry_of_continuous_of_measurable`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal Interval

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace Occupation

/-! ### Part 1: the pathwise Duhamel identity -/

/-- Interval integrability of a bounded measurable function. -/
theorem intervalIntegrable_of_bdd {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hgK : ∀ s, |g s| ≤ K) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := K)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs]
  exact (hgK s).trans (le_abs_self K)

/-- **Duhamel identity** (pathwise step of Khas'minskii's lemma, CD-R R7.1): for a measurable `g` with `0 ≤ g ≤ K`
and `t ≥ 0`, `e^{∫_0^t g} = 1 + ∫_0^t g(s) e^{∫_s^t g} ds`. Proved by the fundamental theorem of calculus for the
absolutely continuous function `s ↦ −e^{∫_s^t g}` (Mathlib `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`,
Lebesgue differentiation `IntervalIntegrable.ae_hasDerivAt_integral`). -/
theorem exp_integral_eq_one_add {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hg0 : ∀ s, 0 ≤ g s)
    (hgK : ∀ s, g s ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (∫ s in (0 : ℝ)..t, g s) = 1 + ∫ s in (0 : ℝ)..t, g s * Real.exp (∫ u in s..t, g u) := by
  have hK : 0 ≤ K := (hg0 0).trans (hgK 0)
  have habs : ∀ s, |g s| ≤ K := fun s => by rw [abs_of_nonneg (hg0 s)]; exact hgK s
  have hint := intervalIntegrable_of_bdd hg habs
  set G : ℝ → ℝ := fun x => ∫ u in x..t, g u with hG
  have hGeq : G = fun x => -∫ u in t..x, g u := by
    funext x; rw [hG]; exact intervalIntegral.integral_symm _ _
  -- `G` is absolutely continuous and takes values in `Iic (K * t)` on `[0, t]`
  have hGac : AbsolutelyContinuousOnInterval G 0 t := by
    rw [hGeq]
    exact ((hint 0 t).absolutelyContinuousOnInterval_intervalIntegral (c := t) right_mem_uIcc).neg
  have hmaps : MapsTo G (uIcc 0 t) (Iic (K * t)) := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    show (∫ u in x..t, g u) ≤ K * t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := t) (C := K) (f := g)
      (fun s _ => by rw [Real.norm_eq_abs]; exact habs s)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.2)] at h1
    have := le_abs_self (∫ u in x..t, g u)
    nlinarith [hx.1, hx.2]
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp (K * t))) Real.exp (Iic (K * t)) := by
    refine (convex_Iic (K * t)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => Real.differentiableAt_exp) fun x hx => ?_
    rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x),
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 hx
  have hφac : AbsolutelyContinuousOnInterval (fun x => -Real.exp (G x)) 0 t :=
    (hlip.comp_absolutelyContinuousOnInterval hmaps hGac).neg
  -- the a.e. derivative
  have hder : ∀ᵐ x, x ∈ Ι (0 : ℝ) t →
      deriv (fun x => -Real.exp (G x)) x = g x * Real.exp (G x) := by
    filter_upwards [(hint 0 t).ae_hasDerivAt_integral] with x hx hxI
    have hxu : x ∈ uIcc (0 : ℝ) t := uIoc_subset_uIcc hxI
    have h1 := hx hxu t right_mem_uIcc
    have h2 : HasDerivAt G (-g x) x := by rw [hGeq]; exact h1.neg
    have h3 : HasDerivAt (fun x => -Real.exp (G x)) (-(Real.exp (G x) * -g x)) x := h2.exp.neg
    rw [h3.deriv]
    ring
  have hFTC := hφac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder] at hFTC
  have hGt : G t = 0 := intervalIntegral.integral_same
  simp only [hGt, Real.exp_zero] at hFTC
  have hG0 : G 0 = ∫ s in (0 : ℝ)..t, g s := rfl
  rw [hG0] at hFTC
  linarith


/-! ### Part 2: Khas'minskii's lemma under the Wiener law (CD-R R7.1, unit time) -/

/-- The real indicator `1{· ≤ r}`. -/
abbrev indR (r : ℝ) : ℝ → ℝ := (Iic r).indicator (1 : ℝ → ℝ)

theorem measurable_indR (r : ℝ) : Measurable (indR r) := measurable_const.indicator measurableSet_Iic

theorem indR_nonneg (r z : ℝ) : 0 ≤ indR r z := by
  by_cases h : z ∈ Iic r
  · simp [indR, h]
  · simp [indR, h]

theorem indR_le_one (r z : ℝ) : indR r z ≤ 1 := by
  by_cases h : z ∈ Iic r
  · simp [indR, h]
  · simp [indR, h]

theorem abs_indR_le (r z : ℝ) : |indR r z| ≤ 1 := by
  rw [abs_of_nonneg (indR_nonneg r z)]; exact indR_le_one r z

theorem ofReal_indR (r z : ℝ) : ENNReal.ofReal (indR r z) = (Iic r).indicator (1 : ℝ → ℝ≥0∞) z := by
  by_cases h : z ∈ Iic r
  · simp [indR, h]
  · simp [indR, h]

/-- The `u`-time occupation of `(0, r]` by the fresh-start process: `∫_0^t 1{Y_u(y, V) ≤ r} du`. -/
def occW (ξ r y : ℝ) (V : C(ℝ≥0, ℝ)) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, indR r (fwdY ξ y V u)

theorem measurable_fwdY_time (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) : Measurable fun u : ℝ => fwdY ξ y V u :=
  (measurable_fwdY_uncurry ξ).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem intervalIntegrable_indR_comp {f : ℝ → ℝ} (hf : Measurable f) (r a b : ℝ) :
    IntervalIntegrable (fun u => indR r (f u)) volume a b :=
  intervalIntegrable_of_bdd ((measurable_indR r).comp hf) (fun u => abs_indR_le r (f u)) a b

theorem occW_nonneg (ξ r y : ℝ) (V : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ occW ξ r y V t :=
  intervalIntegral.integral_nonneg ht fun _ _ => indR_nonneg r _

theorem occW_le (ξ r y : ℝ) (V : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) : occW ξ r y V t ≤ t := by
  have h := intervalIntegral.integral_mono_on ht (intervalIntegrable_indR_comp (measurable_fwdY_time ξ y V) r 0 t)
    (intervalIntegrable_const (c := (1 : ℝ))) fun u _ => indR_le_one r (fwdY ξ y V u)
  simpa [occW] using h

theorem occW_sub_le (ξ r y : ℝ) (V : C(ℝ≥0, ℝ)) {s t : ℝ} (hst : s ≤ t) :
    occW ξ r y V t - occW ξ r y V s ≤ t - s := by
  have hI := intervalIntegrable_indR_comp (measurable_fwdY_time ξ y V) r
  rw [occW, occW, intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 s)]
  have h := intervalIntegral.integral_mono_on hst (hI s t) (intervalIntegrable_const (c := (1 : ℝ)))
    fun u _ => indR_le_one r (fwdY ξ y V u)
  simpa using h

/-- Joint measurability of the occupation in `(start, path)` at a fixed time. -/
theorem measurable_occW_pair (ξ r t : ℝ) : Measurable fun p : ℝ × C(ℝ≥0, ℝ) => occW ξ r p.1 p.2 t := by
  have hf : StronglyMeasurable fun q : (ℝ × C(ℝ≥0, ℝ)) × ℝ => indR r (fwdY ξ q.1.1 q.1.2 q.2) :=
    ((measurable_indR r).comp ((measurable_fwdY_uncurry ξ).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
  have h1 := (hf.integral_prod_right' (ν := volume.restrict (Ioc 0 t))).measurable
  have h2 := (hf.integral_prod_right' (ν := volume.restrict (Ioc t 0))).measurable
  exact h1.sub h2

/-- Joint measurability of the occupation in `(path, time)` for a fixed start (Carathéodory: continuous in time). -/
theorem measurable_occW_time (ξ r y : ℝ) : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => occW ξ r y q.2 q.1 := by
  have hc : ∀ V : C(ℝ≥0, ℝ), Continuous fun t : ℝ => occW ξ r y V t := fun V =>
    intervalIntegral.continuous_primitive (intervalIntegrable_indR_comp (measurable_fwdY_time ξ y V) r) 0
  have hm : ∀ t : ℝ, Measurable fun V : C(ℝ≥0, ℝ) => occW ξ r y V t := fun t =>
    (measurable_occW_pair ξ r t).comp (measurable_const.prodMk measurable_id)
  exact measurable_uncurry_of_continuous_of_measurable hc hm

/-- **Occupation cocycle** (from R2c's `fwdY_add_eq`): for `0 ≤ s ≤ t`, on paths that hit every level,
`∫_s^t 1{Y_u ≤ r} du = ∫_0^{t−s} 1{Y_u(Y_s, ϑ_{τ(s)} V) ≤ r} du`. -/
theorem occW_sub_eq {ξ r y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) {V : C(ℝ≥0, ℝ)} (hV : ∀ ℓ, HitsLevel ξ y V ℓ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    occW ξ r y V t - occW ξ r y V s =
      occW ξ r (fwdY ξ y V s) (LBMHigherDim.DMS.realShift (fwdTau ξ y V s).toNNReal V) (t - s) := by
  have hI := intervalIntegrable_indR_comp (measurable_fwdY_time ξ y V) r
  rw [occW, occW, intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 s), occW]
  have e := intervalIntegral.integral_comp_add_left (fun u => indR r (fwdY ξ y V u)) s (a := 0) (b := t - s)
  simp only [add_zero, add_sub_cancel] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith)] at hu
  rw [CriticalCase.Prob.fwdY_add_eq hξ hy hs hu.1 (hV _)]

/-- The occupation constant of R2.5: `α(r) = e (1 + 2/(1 − e^{−ξ})) r (1 + log(1/r))`. -/
def alphaOcc (ξ r : ℝ) : ℝ := Real.exp 1 * (1 + 2 / (1 - Real.exp (-ξ))) * r * (1 + Real.log (1 / r))

theorem alphaOcc_nonneg {ξ r : ℝ} (hξ : 0 < ξ) (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 ≤ alphaOcc ξ r := by
  have he : Real.exp (-ξ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hl : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)
  have : 0 ≤ 2 / (1 - Real.exp (-ξ)) := div_nonneg (by norm_num) (by linarith)
  unfold alphaOcc
  positivity

/-- `ENNReal` arithmetic closing Khas'minskii's argument: `M ≤ 1 + M θ`, `M < ∞`, `θ < 1` give `M ≤ (1 − θ)⁻¹`. -/
theorem le_inv_one_sub_of_le {M : ℝ≥0∞} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM : M ≠ ⊤)
    (h : M ≤ 1 + M * ENNReal.ofReal θ) : M ≤ ENNReal.ofReal ((1 - θ)⁻¹) := by
  rw [← ENNReal.ofReal_toReal hM] at h ⊢
  set a := M.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **Khas'minskii's lemma at unit time** (CD-R Lemma R7.1 with `f = v 1{· ≤ r}`, `h ≤ 1`): if `θ = v α(r) < 1`,
then `E_y exp(v ∫_0^t 1{Y_u ≤ r} du) ≤ (1 − θ)⁻¹` for every start `y > 0` and `t ∈ [0, 1]`. -/
theorem lintegral_exp_occW_le {ξ r v : ℝ} (hξ : 0 < ξ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hv : 0 < v)
    (hθ : v * alphaOcc ξ r < 1) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (v * occW ξ r y V t)) ∂BouRabeeGwynne.realWienerLaw ≤
      ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹) := by
  set W := BouRabeeGwynne.realWienerLaw
  set m : ℝ → ℝ → ℝ≥0∞ := fun t z => ∫⁻ V, ENNReal.ofReal (Real.exp (v * occW ξ r z V t)) ∂W with hm
  set M : ℝ≥0∞ := ⨆ (z : ℝ) (_ : 0 < z) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1), m t z with hMdef
  have hle_M : ∀ z, 0 < z → ∀ t ∈ Icc (0 : ℝ) 1, m t z ≤ M := fun z hz t ht =>
    le_iSup₂_of_le z hz (le_iSup₂_of_le (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) => m t z) t ht le_rfl)
  -- finiteness: `m ≤ e^v`
  have hMtop : M ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.exp v)) ?_
    refine iSup₂_le fun z _ => iSup₂_le fun t ht => ?_
    calc m t z ≤ ∫⁻ _V, ENNReal.ofReal (Real.exp v) ∂W := lintegral_mono fun V => by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.2
          have := occW_le ξ r z V ht.1
          nlinarith [ht.2]
      _ = ENNReal.ofReal (Real.exp v) := by rw [lintegral_const, measure_univ, mul_one]
  have hα0 := alphaOcc_nonneg hξ hr0 hr1
  -- the Duhamel step
  have key : ∀ z, 0 < z → ∀ t ∈ Icc (0 : ℝ) 1, m t z ≤ 1 + M * ENNReal.ofReal (v * alphaOcc ξ r) := by
    intro z hz t ht
    have hg : ∀ V : C(ℝ≥0, ℝ), Measurable fun s => v * indR r (fwdY ξ z V s) := fun V =>
      ((measurable_indR r).comp (measurable_fwdY_time ξ z V)).const_mul v
    -- the integrand of the Duhamel formula, as a function of `(V, s)`
    set H : C(ℝ≥0, ℝ) × ℝ → ℝ := fun q =>
      v * indR r (fwdY ξ z q.1 q.2) * Real.exp (v * (occW ξ r z q.1 t - occW ξ r z q.1 q.2)) with hH
    have hHm : Measurable H := by
      have h1 : Measurable fun q : C(ℝ≥0, ℝ) × ℝ => indR r (fwdY ξ z q.1 q.2) :=
        (measurable_indR r).comp ((measurable_fwdY_uncurry ξ).comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
      have h2 : Measurable fun q : C(ℝ≥0, ℝ) × ℝ => occW ξ r z q.1 t :=
        (measurable_occW_pair ξ r t).comp (measurable_const.prodMk measurable_fst)
      have h3 : Measurable fun q : C(ℝ≥0, ℝ) × ℝ => occW ξ r z q.1 q.2 :=
        (measurable_occW_time ξ r z).comp (measurable_snd.prodMk measurable_fst)
      exact (h1.const_mul v).mul (Real.measurable_exp.comp ((h2.sub h3).const_mul v))
    have hH0 : ∀ q, 0 ≤ H q := fun q => by
      have := indR_nonneg r (fwdY ξ z q.1 q.2)
      positivity
    have hHle : ∀ V s, 0 ≤ s → s ≤ t → H (V, s) ≤ v * Real.exp v := fun V s hs0 hs => by
      have h1 := indR_le_one r (fwdY ξ z V s)
      have h0 := indR_nonneg r (fwdY ξ z V s)
      have h2 : Real.exp (v * (occW ξ r z V t - occW ξ r z V s)) ≤ Real.exp v := by
        apply Real.exp_le_exp.2
        have := occW_sub_le ξ r z V hs
        nlinarith [ht.2]
      calc H (V, s) = v * indR r (fwdY ξ z V s) * Real.exp (v * (occW ξ r z V t - occW ξ r z V s)) := rfl
        _ ≤ v * 1 * Real.exp v := by gcongr
        _ = v * Real.exp v := by ring
    -- pathwise: `e^{v occ_t} = 1 + ∫⁻_{(0,t]} H`
    have hpath : ∀ V, ENNReal.ofReal (Real.exp (v * occW ξ r z V t)) =
        1 + ∫⁻ s in Ioc 0 t, ENNReal.ofReal (H (V, s)) := by
      intro V
      have hD := exp_integral_eq_one_add (hg V) (K := v) (fun s => by
          have := indR_nonneg r (fwdY ξ z V s); positivity)
        (fun s => by have := indR_le_one r (fwdY ξ z V s); nlinarith) ht.1
      have e1 : (∫ s in (0 : ℝ)..t, v * indR r (fwdY ξ z V s)) = v * occW ξ r z V t :=
        intervalIntegral.integral_const_mul _ _
      have e2 : ∀ s, (∫ u in s..t, v * indR r (fwdY ξ z V u)) = v * (occW ξ r z V t - occW ξ r z V s) := by
        intro s
        rw [intervalIntegral.integral_const_mul, occW, occW,
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_indR_comp (measurable_fwdY_time ξ z V) r 0 t)
            (intervalIntegrable_indR_comp (measurable_fwdY_time ξ z V) r 0 s)]
      simp only [e1, e2] at hD
      rw [hD, intervalIntegral.integral_of_le ht.1, ENNReal.ofReal_add zero_le_one
        (setIntegral_nonneg measurableSet_Ioc fun s _ => hH0 (V, s)), ENNReal.ofReal_one,
        ofReal_integral_eq_lintegral_ofReal]
      · refine Integrable.mono' (integrable_const (v * Real.exp v)) ?_
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_))
        · exact (hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (hH0 (V, s))]; exact hHle V s hs.1.le hs.2
      · exact Eventually.of_forall fun s => hH0 (V, s)
    have hHm' : Measurable fun q : C(ℝ≥0, ℝ) × ℝ => ENNReal.ofReal (H q) := ENNReal.measurable_ofReal.comp hHm
    have hint1 : m t z = 1 + ∫⁻ s in Ioc 0 t, ∫⁻ V, ENNReal.ofReal (H (V, s)) ∂W := by
      rw [hm]
      simp only
      rw [lintegral_congr hpath, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_lintegral_swap hHm'.aemeasurable]
    have hstep : ∀ s ∈ Ioc 0 t, ∫⁻ V, ENNReal.ofReal (H (V, s)) ∂W ≤
        M * ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) ∂W := by
      intro s hs
      set Γ : ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (v * indR r p.1) *
        ENNReal.ofReal (Real.exp (v * occW ξ r p.1 p.2 (t - s))) with hΓdef
      have hΓ : Measurable Γ :=
        (ENNReal.measurable_ofReal.comp (((measurable_indR r).comp measurable_fst).const_mul v)).mul
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            ((measurable_occW_pair ξ r (t - s)).const_mul v)))
      have hae : (fun V => ENNReal.ofReal (H (V, s))) =ᵐ[W]
          fun V => Γ (fwdY ξ z V s, LBMHigherDim.DMS.realShift (fwdTau ξ z V s).toNNReal V) := by
        filter_upwards [CriticalCase.Prob.ae_forall_hitsLevel hξ hz] with V hV
        have h0 := indR_nonneg r (fwdY ξ z V s)
        rw [hΓdef, hH]
        simp only
        rw [occW_sub_eq hξ hz hV hs.1.le hs.2, ENNReal.ofReal_mul (by positivity)]
      have hmV : ∀ y' : ℝ, Measurable fun V' : C(ℝ≥0, ℝ) =>
          ENNReal.ofReal (Real.exp (v * occW ξ r y' V' (t - s))) := fun y' =>
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (((measurable_occW_pair ξ r (t - s)).comp (measurable_const.prodMk measurable_id)).const_mul v))
      have hYm : Measurable fun V : C(ℝ≥0, ℝ) => ENNReal.ofReal (v * indR r (fwdY ξ z V s)) :=
        ENNReal.measurable_ofReal.comp (((measurable_indR r).comp (measurable_fwdY ξ z s)).const_mul v)
      rw [lintegral_congr_ae hae, CriticalCase.Prob.lintegral_fwdY_shift hξ hz s hΓ]
      calc ∫⁻ V, ∫⁻ V', Γ (fwdY ξ z V s, V') ∂W ∂W
          = ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) * m (t - s) (fwdY ξ z V s) ∂W := by
            refine lintegral_congr fun V => ?_
            rw [hΓdef, hm]
            dsimp only
            exact lintegral_const_mul _ (hmV _)
        _ ≤ ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) * M ∂W := lintegral_mono fun V => by
            gcongr
            exact hle_M _ (CriticalCase.Prob.fwdY_pos hz V s) _ ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        _ = M * ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) ∂W := by
            rw [lintegral_mul_const _ hYm, mul_comm]
    have hF2 : Measurable fun q : ℝ × C(ℝ≥0, ℝ) => (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ z q.2 q.1) :=
      (measurable_const.indicator measurableSet_Iic).comp ((measurable_fwdY_uncurry ξ).comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
    have hocc : ∫⁻ s in Ioc 0 t, ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) ∂W ≤
        ENNReal.ofReal (v * alphaOcc ξ r) := by
      calc ∫⁻ s in Ioc 0 t, ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) ∂W
          ≤ ∫⁻ s in Ioc 0 1, ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) ∂W :=
            lintegral_mono_set (Ioc_subset_Ioc_right ht.2)
        _ = ∫⁻ s in Ioc 0 1, ∫⁻ V, ENNReal.ofReal v * (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ z V s) ∂W := by
            refine lintegral_congr fun s => lintegral_congr fun V => ?_
            rw [ENNReal.ofReal_mul hv.le, ofReal_indR]
        _ = ENNReal.ofReal v * ∫⁻ V, (∫⁻ s in Ioc 0 1, (Iic r).indicator (1 : ℝ → ℝ≥0∞) (fwdY ξ z V s)) ∂W := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rw [lintegral_lintegral_swap hF2.aemeasurable]
        _ ≤ ENNReal.ofReal v * ENNReal.ofReal (alphaOcc ξ r) := by
            gcongr
            exact CriticalCase.Prob.lintegral_occupation_le hξ hz hr0 hr1
        _ = ENNReal.ofReal (v * alphaOcc ξ r) := (ENNReal.ofReal_mul hv.le).symm
    calc m t z = 1 + ∫⁻ s in Ioc 0 t, ∫⁻ V, ENNReal.ofReal (H (V, s)) ∂W := hint1
      _ ≤ 1 + ∫⁻ s in Ioc 0 t, M * ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) ∂W := by
          gcongr 1 + ?_
          exact setLIntegral_mono' measurableSet_Ioc hstep
      _ = 1 + M * ∫⁻ s in Ioc 0 t, ∫⁻ V, ENNReal.ofReal (v * indR r (fwdY ξ z V s)) ∂W := by
          rw [lintegral_const_mul' _ _ hMtop]
      _ ≤ 1 + M * ENNReal.ofReal (v * alphaOcc ξ r) := by gcongr
  have hMle : M ≤ ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹) :=
    le_inv_one_sub_of_le (by positivity) hθ hMtop (iSup₂_le fun z hz => iSup₂_le fun t ht => key z hz t ht)
  exact (hle_M y hy t ⟨ht0, ht1⟩).trans hMle

/-! ### Part 3: the fresh start under `P_* = critLaw` and the chaining over unit pieces (CD-R R7.2) -/

section Chain

variable {d : ℕ}

theorem measurable_yR_uncurry {ξ : ℝ} (hξ : 0 < ξ) :
    Measurable fun q : envSpace d × ℝ => FreshStart.yR ξ q.1 q.2 :=
  ((measurable_qProc_uncurry ξ).comp (((FreshStart.measurable_tR_uncurry hξ).comp
    (measurable_snd.prodMk measurable_fst)).prodMk measurable_fst)).div_const _

/-- Occupation of `(0, r]` by `Y` (regularized off `critGood`) during the `u`-time interval `[b, c]`. -/
def occP (ξ r : ℝ) (ω : envSpace d) (b c : ℝ) : ℝ := ∫ u in b..c, indR r (FreshStart.yR ξ ω u)

theorem measurable_occP {ξ : ℝ} (hξ : 0 < ξ) (r b c : ℝ) : Measurable fun ω : envSpace d => occP ξ r ω b c := by
  have hf : StronglyMeasurable fun q : envSpace d × ℝ => indR r (FreshStart.yR ξ q.1 q.2) :=
    ((measurable_indR r).comp (measurable_yR_uncurry hξ)).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := volume.restrict (Ioc b c))).measurable.sub
    (hf.integral_prod_right' (ν := volume.restrict (Ioc c b))).measurable

theorem occP_add {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) (ω : envSpace d) (a b c : ℝ) :
    occP ξ r ω a b + occP ξ r ω b c = occP ξ r ω a c := by
  have hI := intervalIntegrable_indR_comp
    ((measurable_yR_uncurry (d := d) hξ).comp (measurable_const.prodMk measurable_id) : Measurable
      fun u => FreshStart.yR ξ ω u) r
  exact intervalIntegral.integral_add_adjacent_intervals (hI a b) (hI b c)

theorem occP_same (ξ r : ℝ) (ω : envSpace d) (b : ℝ) : occP ξ r ω b b = 0 := intervalIntegral.integral_same

/-- The total occupation `Σ_{i ∈ S} ∫_{b_i}^{c_i} 1{Y_u ≤ r} du`. -/
def sumP (ξ r : ℝ) (S : Finset ℕ) (b c : ℕ → ℝ) (ω : envSpace d) : ℝ := ∑ i ∈ S, occP ξ r ω (b i) (c i)

theorem measurable_sumP {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) (S : Finset ℕ) (b c : ℕ → ℝ) :
    Measurable (sumP (d := d) ξ r S b c) :=
  Finset.measurable_sum S fun i _ => measurable_occP hξ r (b i) (c i)

/-- `Y₀` read off the past (`= yProc ξ 0 ω 0` on `critGood`). -/
def y0P (ξ : ℝ) (p : envSpace d) : ℝ := FreshStart.yR ξ (pastExt 0 p) 0

theorem measurable_y0P {ξ : ℝ} (hξ : 0 < ξ) : Measurable (y0P (d := d) ξ) :=
  (FreshStart.measurable_yR hξ 0).comp (measurable_pastExt 0)

/-- The fresh-start functional `1{y > 0} exp(v ∫_0^ℓ 1{Y_u(y, V) ≤ r} du)`. -/
def hW (ξ r v ℓ : ℝ) (q : ℝ × C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  if 0 < q.1 then ENNReal.ofReal (Real.exp (v * occW ξ r q.1 q.2 ℓ)) else 0

theorem measurable_hW (ξ r v ℓ : ℝ) : Measurable (hW ξ r v ℓ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_occW_pair ξ r ℓ).const_mul v)))
    measurable_const

theorem lintegral_hW_le {ξ r v : ℝ} (hξ : 0 < ξ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hv : 0 < v)
    (hθ : v * alphaOcc ξ r < 1) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (y : ℝ) :
    ∫⁻ V, hW ξ r v ℓ (y, V) ∂BouRabeeGwynne.realWienerLaw ≤ ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹) := by
  by_cases hy : 0 < y
  · simp only [hW, hy, ↓reduceIte]
    exact lintegral_exp_occW_le hξ hr0 hr1 hv hθ hy hℓ0 hℓ1
  · simp [hW, hy]

/-- Intervals in `(−∞, s]` are read off the past of `Ψ_s ω`. -/
theorem occP_pastExt_uShift {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    {s b c : ℝ} (hbc : b ≤ c) (hc : c ≤ s) :
    occP ξ r (pastExt 0 (pastMap (uShift ξ 0 s ω))) (b - s) (c - s) = occP ξ r ω b c := by
  have hΨ := FreshStart.uShift_mem_critGood (ξ := ξ) hω s
  have hη := FreshStart.pastExt_pastMap_mem_critGood hΨ
  rw [occP, occP]
  have e := intervalIntegral.integral_comp_add_left (fun u => indR r (FreshStart.yR ξ ω u)) s
    (a := b - s) (b := c - s)
  simp only [add_sub_cancel] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le (by linarith)] at hu
  have hu0 : u ≤ 0 := by linarith [hu.2]
  show indR r (FreshStart.yR ξ _ u) = indR r (FreshStart.yR ξ ω (s + u))
  rw [FreshStart.yR_of_mem hη, FreshStart.yR_of_mem hω, FreshStart.yProc_pastExt_c hξ hΨ hu0,
    FreshStart.yProc_uShift_c hξ hω]

/-- The interval `[s, s + ℓ]` is read off `(Y₀, w⁺)` of `Ψ_s ω` (fresh start, R4's `yProc_eq_fwdY_c`). -/
theorem hW_uShift {ξ : ℝ} (hξ : 0 < ξ) (r v : ℝ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (s : ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    hW ξ r v ℓ (y0P ξ (pastMap (uShift ξ 0 s ω)), fwdPath (uShift ξ 0 s ω).1) =
      ENNReal.ofReal (Real.exp (v * occP ξ r ω s (s + ℓ))) := by
  have hΨ := FreshStart.uShift_mem_critGood (ξ := ξ) hω s
  have hη := FreshStart.pastExt_pastMap_mem_critGood hΨ
  have hy : y0P ξ (pastMap (uShift ξ 0 s ω)) = yProc ξ 0 (uShift ξ 0 s ω) 0 := by
    rw [y0P, FreshStart.yR_of_mem hη, FreshStart.yProc_pastExt_c hξ hΨ le_rfl]
  have hpos : 0 < yProc ξ 0 (uShift ξ 0 s ω) 0 := FreshStart.yProc_zero_pos_c hξ hΨ
  simp only [hW]
  rw [hy]
  simp only [hpos, ↓reduceIte]
  rw [occW, occP]
  have e := intervalIntegral.integral_comp_add_left (fun u => indR r (FreshStart.yR ξ ω u)) s
    (a := 0) (b := ℓ)
  simp only [add_zero] at e
  rw [← e]
  congr 3
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hℓ] at hu
  show indR r (fwdY ξ _ _ u) = indR r (FreshStart.yR ξ ω (s + u))
  rw [FreshStart.yR_of_mem hω, ← FreshStart.yProc_uShift_c hξ hω, FreshStart.yProc_eq_fwdY_c hξ hΨ hu.1]

/-- **Fresh start at a deterministic `u`-time under `P_*`** (CD-R R2.12(b) applied to the occupation functional;
conditional on the R2d headline `hR2d`): for a past functional `X` and `ℓ ∈ [0, 1]`,
`E_*[X(past of Ψ_s ω) · 1{Y₀ > 0} e^{v ∫_0^ℓ 1{Y ≤ r}}(Ψ_s ω)] ≤ E_*[X(past of Ψ_s ω)] (1 − vα(r))⁻¹`. -/
theorem lintegral_fresh_le
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)} (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (hG : IsDilationInvariant μG) {r v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hv : 0 < v)
    (hθ : v * alphaOcc ξ r < 1) (s : ℝ) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {X : envSpace d → ℝ≥0∞} (hX : Measurable X) :
    ∫⁻ ω, X (pastMap (FreshStart.uShiftR ξ s ω)) *
        hW ξ r v ℓ (y0P ξ (pastMap (FreshStart.uShiftR ξ s ω)), fwdPath (FreshStart.uShiftR ξ s ω).1)
          ∂(critLaw d ξ μG) ≤
      (∫⁻ ω, X (pastMap (FreshStart.uShiftR ξ s ω)) ∂(critLaw d ξ μG)) *
        ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹) := by
  obtain ⟨hP, hgood⟩ := ae_critGood_critLaw (d := d) (μG := μG) hξ
  set P := critLaw d ξ μG
  have hinv : P.map (FreshStart.uShiftR ξ s) = P := by
    rw [Measure.map_congr (g := uShift ξ 0 s) (hgood.mono fun ω hω => FreshStart.uShiftR_of_mem hω s)]
    exact hR2d hξ hG s
  have hm := FreshStart.measurable_uShiftR (d := d) hξ s
  have hX' : Measurable fun ω : envSpace d => X (pastMap ω) := hX.comp measurable_pastMap
  set g : C(ℝ≥0, ℝ) × envSpace d → ℝ≥0∞ := fun q => X q.2 * hW ξ r v ℓ (y0P ξ q.2, q.1) with hgdef
  have hg : Measurable g :=
    (hX.comp measurable_snd).mul ((measurable_hW ξ r v ℓ).comp
      (((measurable_y0P hξ).comp measurable_snd).prodMk measurable_fst))
  have hΞ : Measurable fun ω : envSpace d => (fwdPath ω.1, pastMap ω) :=
    (measurable_fwdPath.comp measurable_fst).prodMk measurable_pastMap
  have hΦ : Measurable fun ω : envSpace d => g (fwdPath ω.1, pastMap ω) := hg.comp hΞ
  have e1 : ∫⁻ ω, X (pastMap (FreshStart.uShiftR ξ s ω)) *
      hW ξ r v ℓ (y0P ξ (pastMap (FreshStart.uShiftR ξ s ω)), fwdPath (FreshStart.uShiftR ξ s ω).1) ∂P =
      ∫⁻ q, g q ∂(P.map fun ω => (fwdPath ω.1, pastMap ω)) := by
    rw [lintegral_map hg hΞ, ← lintegral_map hΦ hm, hinv]
  have e2 : ∫⁻ ω, X (pastMap (FreshStart.uShiftR ξ s ω)) ∂P = ∫⁻ p, X p ∂(P.map pastMap) := by
    rw [lintegral_map hX measurable_pastMap, ← lintegral_map hX' hm, hinv]
  rw [e1, e2, map_fwd_past_critLaw hξ, driftBMLaw_zero_eq_realWienerLaw, lintegral_prod_symm _ hg.aemeasurable,
    ← lintegral_mul_const _ hX]
  refine lintegral_mono fun p => ?_
  rw [hgdef]
  dsimp only
  have hmeas : Measurable fun x : C(ℝ≥0, ℝ) => hW ξ r v ℓ (y0P ξ p, x) :=
    (measurable_hW ξ r v ℓ).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul (X p) hmeas]
  gcongr
  exact lintegral_hW_le hξ hr0 hr1 hv hθ hℓ0 hℓ1 _

theorem ceil_split {b c : ℝ} (h : b < c) : ⌈max b (c - 1) - b⌉₊ + 1 = ⌈c - b⌉₊ := by
  rcases le_or_gt (c - b) 1 with h1 | h1
  · rw [max_eq_left (by linarith), sub_self, Nat.ceil_zero, zero_add]
    exact le_antisymm (Nat.one_le_ceil_iff.2 (by linarith)) (Nat.ceil_le.2 (by simpa using h1))
  · rw [max_eq_right (by linarith), ← Nat.ceil_add_one (by linarith)]
    congr 1
    ring

/-- All intervals degenerate: the occupation vanishes. -/
theorem lintegral_exp_sumP_degenerate {ξ r v : ℝ} {P : Measure (envSpace d)} [IsProbabilityMeasure P]
    {S : Finset ℕ} {b c : ℕ → ℝ} (hdeg : ∀ i ∈ S, c i = b i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (v * sumP ξ r S b c ω)) ∂P = 1 := by
  have h0 : ∀ ω : envSpace d, sumP ξ r S b c ω = 0 := fun ω =>
    Finset.sum_eq_zero fun i hi => by rw [hdeg i hi, occP_same]
  simp [h0]

/-- **Chaining** (CD-R Proposition R7.2, conditional on the R2d headline): for disjoint intervals `[b_i, c_i]`
with `Σ ⌈c_i − b_i⌉ ≤ N`, `E_* exp(v Σ_i ∫_{b_i}^{c_i} 1{Y_u ≤ r} du) ≤ (1 − vα(r))^{−N}`. -/
theorem lintegral_exp_sumP_le
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)} (hξ : 0 < ξ) [IsProbabilityMeasure μG]
    (hG : IsDilationInvariant μG) {r v : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hv : 0 < v)
    (hθ : v * alphaOcc ξ r < 1) :
    ∀ N : ℕ, ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) → ∑ i ∈ S, ⌈c i - b i⌉₊ ≤ N →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (v * sumP ξ r S b c ω)) ∂(critLaw d ξ μG) ≤
        ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹ ^ N) := by
  obtain ⟨hP, hgood⟩ := ae_critGood_critLaw (d := d) (μG := μG) hξ
  have hα0 := alphaOcc_nonneg hξ hr0 hr1
  have hθ0 : 0 ≤ v * alphaOcc ξ r := by positivity
  have hK1 : 1 ≤ (1 - v * alphaOcc ξ r)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  have hdeg_case : ∀ (N : ℕ) (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, c i = b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (v * sumP ξ r S b c ω)) ∂(critLaw d ξ μG) ≤
        ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹ ^ N) := by
    intro N S b c hdeg
    rw [lintegral_exp_sumP_degenerate hdeg, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hK1)
  intro N
  induction N with
  | zero =>
    intro S b c hb _ hN
    refine hdeg_case 0 S b c fun i hi => ?_
    have h0 : ⌈c i - b i⌉₊ = 0 := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hN) i hi
    rw [Nat.ceil_eq_zero] at h0
    linarith [hb i hi]
  | succ N ih =>
    intro S b c hb hdisj hN
    rcases (S.filter fun j => b j < c j).eq_empty_or_nonempty with hT | hT
    · refine hdeg_case _ S b c fun i hi => ?_
      by_contra hne
      have hmem : i ∈ S.filter fun j => b j < c j :=
        Finset.mem_filter.2 ⟨hi, lt_of_le_of_ne (hb i hi) (Ne.symm hne)⟩
      rw [hT] at hmem
      exact Finset.notMem_empty i hmem
    obtain ⟨i₀, hi₀T, hmax⟩ := (S.filter fun j => b j < c j).exists_max_image c hT
    obtain ⟨hi₀, hlt⟩ := Finset.mem_filter.1 hi₀T
    set s := max (b i₀) (c i₀ - 1) with hsdef
    set c' := Function.update c i₀ s with hc'def
    have hbs : b i₀ ≤ s := le_max_left _ _
    have hsc : s ≤ c i₀ := max_le hlt.le (by linarith)
    have hℓ1 : c i₀ - s ≤ 1 := by have := le_max_right (b i₀) (c i₀ - 1); linarith
    have hc'i₀ : c' i₀ = s := Function.update_self i₀ s c
    have hc'j : ∀ j, j ≠ i₀ → c' j = c j := fun j hj => Function.update_of_ne hj s c
    have hb' : ∀ i ∈ S, b i ≤ c' i := fun i hi => by
      by_cases h : i = i₀
      · rw [h, hc'i₀]; exact hbs
      · rw [hc'j i h]; exact hb i hi
    have hle_s : ∀ j ∈ S, b j < c' j → c' j ≤ s := fun j hj hj' => by
      by_cases h : j = i₀
      · rw [h, hc'i₀]
      · rw [hc'j j h] at hj' ⊢
        have hcj : c j ≤ c i₀ := hmax j (Finset.mem_filter.2 ⟨hj, hj'⟩)
        rcases hdisj j hj i₀ hi₀ h with h1 | h1
        · linarith
        · linarith
    have hdisj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c' i ≤ b j ∨ c' j ≤ b i := by
      intro i hi j hj hij
      by_cases hi' : i = i₀
      · subst hi'
        rw [hc'i₀, hc'j j (Ne.symm hij)]
        rcases hdisj i hi j hj hij with h1 | h1
        · left; linarith
        · right; exact h1
      · by_cases hj' : j = i₀
        · subst hj'
          rw [hc'i₀, hc'j i hi']
          rcases hdisj i hi j hj hij with h1 | h1
          · left; exact h1
          · right; linarith
        · rw [hc'j i hi', hc'j j hj']
          exact hdisj i hi j hj hij
    have hN' : ∑ i ∈ S, ⌈c' i - b i⌉₊ ≤ N := by
      have e1 := Finset.add_sum_erase S (fun i => ⌈c i - b i⌉₊) hi₀
      have e2 := Finset.add_sum_erase S (fun i => ⌈c' i - b i⌉₊) hi₀
      have e3 : ∑ i ∈ S.erase i₀, ⌈c' i - b i⌉₊ = ∑ i ∈ S.erase i₀, ⌈c i - b i⌉₊ :=
        Finset.sum_congr rfl fun i hi => by rw [hc'j i (Finset.ne_of_mem_erase hi)]
      have e4 : ⌈s - b i₀⌉₊ + 1 = ⌈c i₀ - b i₀⌉₊ := ceil_split hlt
      rw [hc'i₀] at e2
      omega
    have hsplit : ∀ ω : envSpace d, sumP ξ r S b c ω = sumP ξ r S b c' ω + occP ξ r ω s (c i₀) := fun ω => by
      have e1 := Finset.add_sum_erase S (fun i => occP ξ r ω (b i) (c i)) hi₀
      have e2 := Finset.add_sum_erase S (fun i => occP ξ r ω (b i) (c' i)) hi₀
      have e3 : ∑ i ∈ S.erase i₀, occP ξ r ω (b i) (c' i) = ∑ i ∈ S.erase i₀, occP ξ r ω (b i) (c i) :=
        Finset.sum_congr rfl fun i hi => by rw [hc'j i (Finset.ne_of_mem_erase hi)]
      have e4 := occP_add hξ r ω (b i₀) s (c i₀)
      rw [hc'i₀] at e2
      unfold sumP
      linarith
    set X : envSpace d → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.exp (v * ∑ j ∈ S, occP ξ r (pastExt 0 p) (b j - s) (c' j - s))) with hXdef
    have hX : Measurable X :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum S fun j _ =>
        (measurable_occP hξ r _ _).comp (measurable_pastExt 0)).const_mul v))
    have hXeq : ∀ ω ∈ critGood d ξ, X (pastMap (FreshStart.uShiftR ξ s ω)) =
        ENNReal.ofReal (Real.exp (v * sumP ξ r S b c' ω)) := fun ω hω => by
      rw [FreshStart.uShiftR_of_mem hω, hXdef, sumP]
      dsimp only
      congr 3
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases (hb' j hj).lt_or_eq with hlt' | heq
      · exact occP_pastExt_uShift hξ r hω (hb' j hj) (hle_s j hj hlt')
      · rw [heq, occP_same, occP_same]
    have hWeq : ∀ ω ∈ critGood d ξ, hW ξ r v (c i₀ - s) (y0P ξ (pastMap (FreshStart.uShiftR ξ s ω)),
        fwdPath (FreshStart.uShiftR ξ s ω).1) = ENNReal.ofReal (Real.exp (v * occP ξ r ω s (c i₀))) :=
      fun ω hω => by
        rw [FreshStart.uShiftR_of_mem hω, hW_uShift hξ r v hω s (sub_nonneg.2 hsc), add_sub_cancel]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (v * sumP ξ r S b c ω)) ∂(critLaw d ξ μG)
        = ∫⁻ ω, X (pastMap (FreshStart.uShiftR ξ s ω)) * hW ξ r v (c i₀ - s)
            (y0P ξ (pastMap (FreshStart.uShiftR ξ s ω)), fwdPath (FreshStart.uShiftR ξ s ω).1)
            ∂(critLaw d ξ μG) := by
          refine lintegral_congr_ae (hgood.mono fun ω hω => ?_)
          dsimp only
          rw [hXeq ω hω, hWeq ω hω, hsplit, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ (∫⁻ ω, X (pastMap (FreshStart.uShiftR ξ s ω)) ∂(critLaw d ξ μG)) *
            ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹) :=
          lintegral_fresh_le hR2d hξ hG hr0 hr1 hv hθ s (sub_nonneg.2 hsc) hℓ1 hX
      _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (v * sumP ξ r S b c' ω)) ∂(critLaw d ξ μG)) *
            ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹) := by
          rw [lintegral_congr_ae (hgood.mono fun ω hω => hXeq ω hω)]
      _ ≤ ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹ ^ N) * ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹) := by
          gcongr
          exact ih S b c' hb' hdisj' hN'
      _ = ENNReal.ofReal ((1 - v * alphaOcc ξ r)⁻¹ ^ (N + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), pow_succ]

end Chain

end Occupation

/-! ### Part 4: the R7 headline, conditional form -/

open Occupation

set_option linter.unusedVariables false in
/-- **R7 headline, conditional form** (CD Lemma 4.5, (4.10), statement l. 657–668, proof l. 671–687, in the form
(4.10′) of CD-R Proposition R7.2 — contract GCR-C3: (4.9) is not proved and the bound is `(1 − θ)^{−Σ ⌈|I_i|⌉}`;
plan rule D-6, ruling CR16). Node `cd.lem.4.5` (contract `cd.lem.4.5@crit-1`, modified by GCR-C3).
There is `α(r) ≤ C r (1 + log(1/r))` such that for `0 < r ≤ 1`, `v > 0` with `θ = v α(r) < 1` and deterministic
intervals `[b_i, c_i]` (`i ∈ S`) with disjoint interiors,
`E_* exp(v Σ_i ∫_{b_i}^{c_i} 1{Y_u ≤ r} du) ≤ (1 − θ)^{−Σ_i ⌈c_i − b_i⌉}`.
The extra hypotheses are exactly the plan headlines of the start predecessors: `hR2b` = R2b `fwdY_reversible`,
`hR2d` = R2d `map_uShift_critLaw`, `hR4` = R4 `decay_product_crit` (universally closed). Only `hR2d` is used (the
fresh start at deterministic `u`-times); the occupation constant comes from R2b's unconditional
`CriticalCase.Prob.lintegral_occupation_le` (R2.5) and the `u`-time Markov property from R2c's
`CriticalCase.Prob.lintegral_fwdY_shift` (R2.7). -/
theorem lintegral_exp_occupation_le_crit_of
    (hR2b : ∀ {ξ ℓ : ℝ}, 0 < ξ → 0 ≤ ℓ → ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ∫⁻ y in A, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ B} ∂(expMeasure 2) =
        ∫⁻ y in B, BouRabeeGwynne.realWienerLaw {V | ConformalDimension.Radial.fwdY ξ y V ℓ ∈ A} ∂(expMeasure 2))
    (hR2d : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ u : ℝ, (critLaw d ξ μG).map (uShift ξ 0 u) = critLaw d ξ μG)
    (hR4 : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      IsDilationInvariant μG → ∀ {p p' : ℝ}, 0 < p' → p' < p →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i + 1 ≤ c i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (tClock ξ 0 ω (c i) - tClock ξ 0 ω (b i))))
            ∂(critLaw d ξ μG) ≤
          ∏ i ∈ S, ENNReal.ofReal (C * Real.exp (-(Real.sqrt (2 * p') * (c i - b i)))))
    {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}
    (hξ : 0 < ξ) [IsProbabilityMeasure μG] (hG : IsDilationInvariant μG) :
    ∃ α : ℝ → ℝ, (∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, α r ≤ C * r * (1 + Real.log (1 / r))) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v → v * α r < 1 →
        ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
              ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ μG) ≤
            ENNReal.ofReal ((1 - v * α r)⁻¹ ^ (∑ i ∈ S, ⌈c i - b i⌉₊)) := by
  refine ⟨alphaOcc ξ, ⟨Real.exp 1 * (1 + 2 / (1 - Real.exp (-ξ))), fun r _ => le_rfl⟩, ?_⟩
  intro r hr v hv hθ S b c hb hdisj
  obtain ⟨hP, hgood⟩ := ae_critGood_critLaw (d := d) (μG := μG) hξ
  have e : ∀ᵐ ω ∂(critLaw d ξ μG),
      ENNReal.ofReal (Real.exp (v * ∑ i ∈ S, ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) =
        ENNReal.ofReal (Real.exp (v * sumP ξ r S b c ω)) := hgood.mono fun ω hω => by
    rw [sumP]
    congr 3
    refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun u _ => ?_
    show (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u) = indR r (FreshStart.yR ξ ω u)
    rw [FreshStart.yR_of_mem hω]
  rw [lintegral_congr_ae e]
  exact lintegral_exp_sumP_le hR2d hξ hG hr.1 hr.2 hv hθ _ S b c hb hdisj le_rfl

end CriticalCase.CD.Radial
