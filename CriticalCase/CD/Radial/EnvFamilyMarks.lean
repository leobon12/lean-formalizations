import CriticalCase.CD.Radial.InterfacesMark
import CriticalCase.CD.Radial.RootCompletion
import ConformalDimension.Marks.Link

/-!
# FAM-B: the marks `critMark` are the cell marks of `envMetricCritJ` (packet P-CD-E-FAM-B)

Plan `planning/PLAN-CD-ENDGAME.md`, step FAM-B (ruling CR28); normative statement `-- STEP FAM-B` of
`planning/drafts/PLAN-CD-ENDGAME/Probe.lean`. Source: CD l. 819–821 and l. 701–703.

**Early start** (rule D-6). The predecessor RCB (`critRootCont : RootCompletion.CritRootContStatement d ξ D`) is not
landed; its probe statement is the hypothesis `hRCB` of `critMark_eq_cellMark_of`. Once RCB lands, the unconditional
`critMark_eq_cellMark` is `critMark_eq_cellMark_of hd hξ hD hL (critRootCont hd hξ hD)`.

Proof. For `n ∈ ℕ` let `T = t(−n)` and `Ψ = Ψ_{−n} = θ_T`. The **level-`n` Brownian part**
`β_n(ω) = (w − 2 min(u + n, 0), g, ϑ)` (`bpLv`) has three pathwise properties on `critGood`:
* `θ_T β_n(ω) = β(Ψ ω)` (`envFlow_bpLv`), so the forward identity `critMark = envMark ∘ β` (R12a,
  `ae_critMark_eq_envMark_brownianPart`) at the `P_*`-typical point `Ψ ω` (`map_uShift_critLaw`) reads, through the flow
  covariance of `critMark` and `envMark`, `critMark t ω = envMark t (β_n ω)` for every `t ≥ T`;
* `h(β_n ω) = h(β ω) + c_n(ω)` with an explicit continuous correction `c_n = P(v_n) − 2n` (`envField_bpLv`,
  `continuous_corrF`), where `v_n = 2 min(u, 0) − 2 min(u + n, 0) + 2n` vanishes on `(−∞, T]` and is bounded;
* on every cell region after `T` (`|x| ≥ 2 e^T`), `c_n = P(2u⁻) = radCorr` (`corrF_eq_radCorr`).
Hence PB7's pathwise link at `β_n ω` (`envMark_eq_cellMark_of_mem`) writes the mark as the cell mark of
`L(h(βω) + c_n + weightAt s)`, whose internal metrics on the cell's mark domains are, by the Weyl rule of the covariant
version at the LGF `h(βω)` (with the measurable random weight `c_n + weightAt s`, `measurable_corrC`), those of
`e^{ξ(−γ log|·| + radCorr)}·D(h(βω))`; these are the internal metrics of `J₀·envMetricCrit(ω, 0)` away from the root
(`internal_envMetricCritJ_eq`: the cut-offs are eventually the singular weight there, `PB12.internal_limMetric_eq`, with
the Cauchy property of the cut-offs from RCB). Every `t` is `≥ t(−n)` for some `n`, so all cells are covered.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
open HigherDimLFPP (Rd)

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ}

namespace EnvFamilyMarks

/-! ### The level-`n` Brownian part -/

/-- The level-`n` path `w − 2 min(u + n, 0)`: it equals `w` where `u ≥ −n`, i.e. on `[t(−n), ∞)`. -/
def bpPathLv (ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(ℝ, ℝ) :=
  ⟨fun t => ω.1 t - 2 * min (uClock ξ 0 ω t + n) 0,
    ω.1.continuous.sub (continuous_const.mul (((continuous_uClock_zero ξ ω).add continuous_const).min
      continuous_const))⟩

theorem bpPathLv_apply (ξ : ℝ) (n : ℕ) (ω : envSpace d) (t : ℝ) :
    bpPathLv ξ n ω t = ω.1 t - 2 * min (uClock ξ 0 ω t + n) 0 := rfl

/-- The level-`n` Brownian part `β_n(ω) = (w − 2 min(u + n, 0), g, ϑ)`. -/
def bpLv (ξ : ℝ) (n : ℕ) (ω : envSpace d) : envSpace d := (bpPathLv ξ n ω, ω.2)

variable {ξ : ℝ}

/-- **`θ_{t(−n)} β_n(ω) = β(Ψ_{−n} ω)`** on `critGood`. -/
theorem envFlow_bpLv (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (n : ℕ) :
    envFlow (tClock ξ 0 ω (-n)) (bpLv ξ n ω) = brownianPart ξ (uShift ξ 0 (-n) ω) := by
  have huT : uClock ξ 0 ω (tClock ξ 0 ω (-n)) = -n := Stationary.uClock_tClock hξ hω _
  rw [brownianPart_eq]
  refine Prod.ext ?_ rfl
  ext r
  rw [Radial.envFlow_fst_apply, bpPath_apply, uShift, Stationary.uClock_envFlow hω, Radial.envFlow_fst_apply]
  simp only [bpLv, bpPathLv_apply, huT]
  simp only [neg_add_cancel, min_self, mul_zero, sub_zero, sub_neg_eq_add]
  ring

/-- The level-`n` Brownian part starts at `0`. -/
theorem bpLv_fst_zero {ω : envSpace d} (hω : ω ∈ critGood d ξ) (n : ℕ) : (bpLv ξ n ω).1 0 = 0 := by
  simp only [bpLv, bpPathLv_apply, uClock_zero, zero_add, hω.1.1.1]
  rw [min_eq_right (Nat.cast_nonneg n)]
  ring

/-- `β_n(ω) ∈ Ω_good` when `β(Ψ_{−n} ω) ∈ Ω_good` (flow invariance of `Ω_good`). -/
theorem bpLv_mem_goodSet (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (n : ℕ)
    (hβ : brownianPart ξ (uShift ξ 0 (-n) ω) ∈ goodSet d 0) : bpLv ξ n ω ∈ goodSet d 0 := by
  have e : bpLv ξ n ω = envFlow (-tClock ξ 0 ω (-n)) (envFlow (tClock ξ 0 ω (-n)) (bpLv ξ n ω)) := by
    rw [← Radial.envFlow_add, neg_add_cancel, envFlow_zero (bpLv_fst_zero hω n)]
  rw [e, envFlow_bpLv hξ hω n]
  exact envFlow_mem_goodSet hβ _

/-! ### The correction `c_n = P(v_n) − 2n` -/

/-- `v_n = 2 min(u, 0) − 2 min(u + n, 0) + 2n`: `0` where `u ≤ −n`, `2(u + n)` on `[−n, 0]`, `2n` where `u ≥ 0`. -/
def corrV (ξ : ℝ) (n : ℕ) (ω : envSpace d) (t : ℝ) : ℝ :=
  2 * min (uClock ξ 0 ω t) 0 - 2 * min (uClock ξ 0 ω t + n) 0 + 2 * n

theorem corrV_nonneg (n : ℕ) (ω : envSpace d) (t : ℝ) : 0 ≤ corrV ξ n ω t := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold corrV
  rcases le_total (uClock ξ 0 ω t) 0 with h | h <;> rcases le_total (uClock ξ 0 ω t + n) 0 with h' | h' <;>
    simp only [min_eq_left, min_eq_right, h, h'] <;> linarith

theorem corrV_le (n : ℕ) (ω : envSpace d) (t : ℝ) : corrV ξ n ω t ≤ 2 * n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold corrV
  rcases le_total (uClock ξ 0 ω t) 0 with h | h <;> rcases le_total (uClock ξ 0 ω t + n) 0 with h' | h' <;>
    simp only [min_eq_left, min_eq_right, h, h'] <;> linarith

theorem corrV_eq_zero {n : ℕ} {ω : envSpace d} {t : ℝ} (h : uClock ξ 0 ω t ≤ -n) : corrV ξ n ω t = 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : uClock ξ 0 ω t ≤ 0 := by linarith
  have h2 : uClock ξ 0 ω t + n ≤ 0 := by linarith
  unfold corrV
  rw [min_eq_left h1, min_eq_left h2]
  ring

theorem continuous_corrV (ξ : ℝ) (n : ℕ) (ω : envSpace d) : Continuous (corrV ξ n ω) := by
  have hu := continuous_uClock_zero ξ ω
  unfold corrV
  exact ((continuous_const.mul (hu.min continuous_const)).sub
    (continuous_const.mul ((hu.add continuous_const).min continuous_const))).add continuous_const

/-- The correction `c_n = P(v_n) − 2n`. -/
def corrF (ξ : ℝ) (n : ℕ) (ω : envSpace d) (x : Rd d) : ℝ := Field.projP (corrV ξ n ω) x - 2 * n

/-- **`c_n` is continuous on `ℝ^d`** (also at the root: `v_n` vanishes on `(−∞, t(−n)]` and the kernel decays like
`e^{−2t}|x|²`; dominated convergence). -/
theorem continuous_corrF (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (n : ℕ) :
    Continuous (corrF ξ n ω) := by
  refine Continuous.sub ?_ continuous_const
  set T := tClock ξ 0 ω (-n) with hT
  have hv0 : ∀ t, t < T → corrV ξ n ω t = 0 := fun t ht => corrV_eq_zero (by
    rw [← Stationary.uClock_tClock hξ hω (-n)]
    exact (strictMono_uClock_crit hξ hω ht).le)
  have hvc := continuous_corrV ξ n ω
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set C : ℝ := 2 * n * Marks.kdotC d * (‖x₀‖ + 1) ^ 2 with hC
  have hC0 : 0 ≤ C := by have := Marks.kdotC_nonneg (d := d); positivity
  show ContinuousAt (fun x => ∫ t, corrV ξ n ω t * Field.kdot x t) x₀
  refine continuousAt_of_dominated (bound := (Ici T).indicator fun t => C * Real.exp (-2 * t)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hvc.mul (Field.continuous_kdot.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases ht : T ≤ t
    · rw [indicator_of_mem (show t ∈ Ici T from ht)]
      have hv : |corrV ξ n ω t| ≤ 2 * n := by
        rw [abs_of_nonneg (corrV_nonneg n ω t)]; exact corrV_le n ω t
      have hk := Marks.abs_kdot_le x t
      have hx1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have := mem_ball_iff_norm.1 hx
        have h2 := norm_le_norm_add_norm_sub' x x₀
        rw [← norm_neg (x - x₀), neg_sub] at this
        linarith [norm_sub_rev x x₀]
      have hexp : (Real.exp (-t) * ‖x‖) ^ 2 ≤ Real.exp (-2 * t) * (‖x₀‖ + 1) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * -t = -2 * t := by push_cast; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx1 2) (Real.exp_pos _).le
      calc |corrV ξ n ω t| * |Field.kdot x t|
          ≤ (2 * n) * (Marks.kdotC d * (Real.exp (-t) * ‖x‖) ^ 2) :=
            mul_le_mul hv hk (abs_nonneg _) (by positivity)
        _ ≤ (2 * n) * (Marks.kdotC d * (Real.exp (-2 * t) * (‖x₀‖ + 1) ^ 2)) := by
            have := Marks.kdotC_nonneg (d := d)
            gcongr
        _ = C * Real.exp (-2 * t) := by rw [hC]; ring
    · rw [indicator_of_notMem (show t ∉ Ici T from ht), hv0 t (not_le.1 ht), abs_zero, zero_mul]
  · refine (integrable_indicator_iff measurableSet_Ici).2 ?_
    have hI : IntegrableOn (fun t : ℝ => C * Real.exp (-2 * t)) (Ioi (T - 1)) :=
      (exp_neg_integrableOn_Ioi (T - 1) two_pos).const_mul C
    exact hI.mono_set (Ici_subset_Ioi.2 (by linarith))
  · exact Eventually.of_forall fun t =>
      (continuous_const.mul (Field.continuous_kdot.comp (continuous_id.prodMk continuous_const))).continuousAt

open Classical in
/-- The correction as a continuous function (`0` off `critGood`; measurable in the environment). -/
def corrC (ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(Rd d, ℝ) :=
  if h : 0 < ξ ∧ ω ∈ critGood d ξ then ⟨corrF ξ n ω, continuous_corrF h.1 h.2 n⟩ else 0

theorem corrC_apply (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (n : ℕ) (x : Rd d) :
    corrC ξ n ω x = corrF ξ n ω x := by
  simp only [corrC, hξ, hω, and_self, ↓reduceDIte, ContinuousMap.coe_mk]

theorem measurable_corrF_env (ξ : ℝ) (n : ℕ) (x : Rd d) : Measurable fun ω : envSpace d => corrF ξ n ω x := by
  have hU : Measurable fun p : envSpace d × ℝ => uClock ξ 0 p.1 p.2 :=
    (RootCompletion.measurable_uClock_uncurry_zero ξ).comp measurable_swap
  have hk : Measurable fun p : envSpace d × ℝ => Field.kdot x p.2 :=
    (Field.continuous_kdot.comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_snd
  have hv : Measurable fun p : envSpace d × ℝ => corrV ξ n p.1 p.2 :=
    ((measurable_const.mul (hU.min measurable_const)).sub
      (measurable_const.mul ((hU.add measurable_const).min measurable_const))).add measurable_const
  have hf : Measurable fun p : envSpace d × ℝ => corrV ξ n p.1 p.2 * Field.kdot x p.2 := hv.mul hk
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub measurable_const

theorem measurable_corrC (hξ : 0 < ξ) (n : ℕ) : Measurable (corrC (d := d) ξ n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  have e : (fun ω => corrC (d := d) ξ n ω x) = (critGood d ξ).indicator (fun ω => corrF ξ n ω x) := by
    funext ω
    by_cases hω : ω ∈ critGood d ξ
    · rw [indicator_of_mem hω, corrC_apply hξ hω]
    · simp only [corrC, hω, and_false, ↓reduceDIte, ContinuousMap.zero_apply, indicator_of_notMem hω]
  rw [e]
  exact (measurable_corrF_env ξ n x).indicator (measurableSet_critGood ξ)

/-! ### Projection identities -/

theorem linGrowth_fst_of_mem_goodSet {ω : envSpace d} (h : ω ∈ goodSet d 0) : Field.LinGrowth ω.1 := by
  obtain ⟨A, hA⟩ := Field.linGrowth_of_mem_goodSet h
  exact ⟨A, fun t => by simpa using hA t⟩

theorem linGrowth_corrV (n : ℕ) (ω : envSpace d) : Field.LinGrowth (corrV ξ n ω) := by
  refine ⟨2 * n, fun t => ?_⟩
  rw [abs_of_nonneg (corrV_nonneg n ω t)]
  have hn : (0 : ℝ) ≤ 2 * n := by positivity
  nlinarith [corrV_le (ξ := ξ) n ω t, abs_nonneg t]

/-- `P(w − 2 min(u + n, 0)) = P(w − 2 min(u, 0)) + c_n` off the root. -/
theorem projP_bpPathLv {ω : envSpace d} (hβ : brownianPart ξ ω ∈ goodSet d 0) (n : ℕ) {x : Rd d} (hx : x ≠ 0) :
    Field.projP (bpPathLv ξ n ω) x = Field.projP (bpPath ξ ω) x + corrF ξ n ω x := by
  have ha : Field.LinGrowth (bpPath ξ ω) := by
    have := linGrowth_fst_of_mem_goodSet hβ
    rwa [brownianPart_fst] at this
  have hia := Field.integrable_mul_kdot ha (bpPath ξ ω).continuous.aestronglyMeasurable x
  have hib := Field.integrable_mul_kdot (linGrowth_corrV n ω) (continuous_corrV ξ n ω).aestronglyMeasurable x
  have hic := (Field.integrable_kdot x).const_mul (2 * (n : ℝ))
  have e : (fun t => bpPathLv ξ n ω t * Field.kdot x t) =
      fun t => (bpPath ξ ω t * Field.kdot x t + corrV ξ n ω t * Field.kdot x t) - 2 * n * Field.kdot x t := by
    funext t
    simp only [bpPathLv_apply, bpPath_apply, corrV]
    ring
  have hab : Integrable fun t => bpPath ξ ω t * Field.kdot x t + corrV ξ n ω t * Field.kdot x t := hia.add hib
  rw [corrF, Field.projP, Field.projP, Field.projP, e, integral_sub hab hic, integral_add hia hib,
    integral_const_mul, Field.integral_kdot hx]
  ring

/-- **The field of the level-`n` Brownian part**: `h(β_n ω) = h(β ω) + c_n(ω)`. -/
theorem envField_bpLv [NeZero d] (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (n : ℕ)
    (hβ : brownianPart ξ ω ∈ goodSet d 0) (hβn : bpLv ξ n ω ∈ goodSet d 0) :
    Field.envField 0 (bpLv ξ n ω) = addFun (Field.envField 0 (brownianPart ξ ω)) (corrC ξ n ω) := by
  have hd : 1 ≤ d := Field.one_le_of_neZero
  have h0 : ∀ w : C(ℝ, ℝ), (⇑(driftAdd (-0) w) : ℝ → ℝ) = ⇑w := fun w => by ext t; simp
  have ha : Field.LinGrowth (bpPath ξ ω) := by
    have := linGrowth_fst_of_mem_goodSet hβ
    rwa [brownianPart_fst] at this
  ext φ
  rw [addFun_apply, Field.envField, Field.envField, Field.envRadial, Field.envRadial, indicator_of_mem hβn,
    indicator_of_mem hβ, add_apply, add_apply, Field.projPDist_apply hd (Field.linGrowth_of_mem_goodSet hβn)
      (driftAdd (-0) _).continuous.measurable, Field.projPDist_apply hd (Field.linGrowth_of_mem_goodSet hβ)
      (driftAdd (-0) _).continuous.measurable, h0, h0]
  have hsnd : (bpLv ξ n ω).2.1 = (brownianPart ξ ω).2.1 := by rw [brownianPart_eq]; rfl
  have hfst : (bpLv ξ n ω).1 = bpPathLv ξ n ω := rfl
  rw [hsnd, hfst, brownianPart_fst]
  have hI : ∫ x, φ x * Field.projP (bpPathLv ξ n ω) x =
      ∫ x, (φ x * Field.projP (bpPath ξ ω) x + φ x * corrC ξ n ω x) := by
    refine integral_congr_ae ?_
    filter_upwards [Field.ae_ne_zero hd] with x hx
    rw [projP_bpPathLv hβ n hx, corrC_apply hξ hω]
    ring
  rw [hI, integral_add (Field.integrable_mul_projP hd ha (bpPath ξ ω).continuous.measurable φ)
    (integrable_testOn_mul φ (corrC ξ n ω).continuous)]
  ring

/-- **On cell regions after `t(−n)` the correction is the radial correction**: `c_n(x) = P(2u⁻)(x)` for
`|x| ≥ 2 e^{t(−n)}` (there the kernel only reads times `≥ t(−n)`, where `min(u + n, 0) = 0`). -/
theorem corrF_eq_radCorr [NeZero d] (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (n : ℕ) {x : Rd d}
    (hx : 2 * Real.exp (tClock ξ 0 ω (-n)) ≤ ‖x‖) : corrF ξ n ω x = radCorr ξ ω x := by
  set T := tClock ξ 0 ω (-n) with hT
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    linarith [Real.exp_pos T]
  have hb : ∀ t, 2 * min (uClock ξ 0 ω t + n) 0 * Field.kdot x t = 0 := by
    intro t
    by_cases ht : T ≤ t
    · have : -(n : ℝ) ≤ uClock ξ 0 ω t := by
        rw [← Stationary.uClock_tClock hξ hω (-n)]
        exact (strictMono_uClock_crit hξ hω).monotone ht
      rw [min_eq_right (by linarith), mul_zero, zero_mul]
    · have hlt : t < T := not_le.1 ht
      have hk : 2 < Real.exp (-t) * ‖x‖ := by
        have h1 : Real.exp (-T) < Real.exp (-t) := Real.exp_lt_exp.2 (by linarith)
        have h2 : 2 ≤ Real.exp (-T) * ‖x‖ := by
          have e2 : (2 : ℝ) = Real.exp (-T) * (2 * Real.exp T) := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          rw [e2]
          exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
        have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
        nlinarith
      rw [((Field.exists_abs_kdot_le (d := d)).choose_spec.2 x t).2 hk, mul_zero]
  have e : (fun t => corrV ξ n ω t * Field.kdot x t) =
      fun t => 2 * min (uClock ξ 0 ω t) 0 * Field.kdot x t + 2 * n * Field.kdot x t := by
    funext t
    have := hb t
    unfold corrV
    linear_combination (-1 : ℝ) * this
  rw [corrF, Field.projP, e, integral_add (Field.integrable_mul_kdot (RootCompletion.linGrowth_radV hξ hω)
    (RootCompletion.measurable_radV hω).aestronglyMeasurable x) ((Field.integrable_kdot x).const_mul _),
    integral_const_mul, Field.integral_kdot hx0, radCorr, Field.projP]
  ring

/-! ### PB7's link, pathwise at a general environment -/

/-- **PB7's (M3) link at one environment** (the pathwise core of CDL `Marks.ae_envMark_eq_cellMark` at `a = 0`): if
`ω ∈ Ω_good` and the cell field `h(ω) + weightAt s` lies in the good set of `L` with a length metric, then
`M(t) = cellMark (L(h(ω) + weightAt s)) Θ k (−ξ w(t))`. -/
theorem envMark_eq_cellMark_of_mem [NeZero d] {Q : ℝ} {D L : DistRd d → ContMetric d}
    (hL : Covariant.IsCovariantVersion d ξ Q D L) {ω : envSpace d} (hg : ω ∈ goodSet d 0) (t : ℝ)
    (hgk : Marks.cellField 0 Q ⌈t - Marks.envPhase ω⌉ ω ∈ hL.goodSet)
    (hlen : (L (Marks.cellField 0 Q ⌈t - Marks.envPhase ω⌉ ω)).IsLength) :
    Marks.envMark L 0 Q ξ t ω = Marks.cellMark (L (Marks.cellField 0 Q ⌈t - Marks.envPhase ω⌉ ω))
      (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t) := by
  have hU := Marks.unitField_shift2_eq Q (Marks.cellAnchor t ω) hg
  have hcf : Marks.cellField 0 Q ⌈t - Marks.envPhase ω⌉ ω =
      addFun (Field.envField 0 ω) (Marks.weightAt Q 0 (Marks.cellAnchor t ω)) := rfl
  rw [← hcf, zero_add] at hU
  have hcov := hL.eq_dilate hgk (Real.exp_pos (Marks.cellAnchor t ω))
    (Q * Marks.cellAnchor t ω - ω.1 (Marks.cellAnchor t ω))
  rw [← hU] at hcov
  unfold Marks.envMark
  rw [hcov, Marks.cellMark, Marks.cellMetric, ← Marks.markOf_eq_markInt (Marks.isLength_normMetric hlen _ _)]
  congr 1
  apply Subtype.ext
  ext ⟨x, y⟩
  simp only [ContMetric.smul_apply, ContMetric.affine_apply, Marks.normMetric_apply, add_zero]
  rw [← mul_assoc, Marks.link_const]
  rfl

/-! ### Internal metrics of `envMetricCritJ` away from the root -/

/-- **Internal metrics of `J₀ · envMetricCrit(ω, 0)` away from the root**: at an environment of `critGood` where
property (III) holds at `h(βω)` and the cut-offs are `IsMonoCauchy`, on an open set `U ⊆ {|x| ≥ r}` (`r > 0`) the
internal metric is the Weyl infimum `(e^{ξ g}·D(h(βω)))_U` of any continuous `g` equal there to the singular weight
`−γ log|·| + P(2u⁻)` (without the normalization `−ξ⁻¹ log J₀`). -/
theorem internal_envMetricCritJ_eq [NeZero d] (hd : 2 ≤ d) (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (hW : ∀ (g : C(Rd d, ℝ)) (z w : Rd d), weylScale ξ g (D (Field.envField 0 (brownianPart ξ ω))) z w =
      ENNReal.ofReal ((D (addFun (Field.envField 0 (brownianPart ξ ω)) g)).1 (z, w)))
    (hM : IsMonoCauchy fun n =>
      D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW (Real.sqrt (2 * d)) ξ n ω + 0)))
    {U : Set (Rd d)} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) (hUr : ∀ x ∈ U, r ≤ ‖x‖) (g : C(Rd d, ℝ))
    (hg : ∀ x ∈ U, g x = -Real.sqrt (2 * d) * Real.log ‖x‖ + radCorr ξ ω x) (z w : Rd d) :
    (envMetricCritJ D ξ ω).internal U z w =
      weylScaleOn ξ g (D (Field.envField 0 (brownianPart ξ ω))) U z w := by
  have hγ : 0 < Real.sqrt (2 * (d : ℝ)) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.sqrt_pos.2 (by linarith)
  set γ := Real.sqrt (2 * (d : ℝ)) with hγdef
  set h₀ := Field.envField 0 (brownianPart ξ ω) with hh₀
  have hJ := jInt_pos_crit hω 0
  have hc : ∀ n, Continuous (RootCompletion.cutF γ ξ n ω) := RootCompletion.continuous_cutF hγ hξ hω
  have hcw : ∀ n x, critCutW γ ξ n ω x = RootCompletion.cutF γ ξ n ω x := fun n x =>
    RootCompletion.critCutW_apply (hc n) x
  obtain ⟨N, hN⟩ := RootCompletion.cutF_eq_sing_eventually hγ hξ hω hr
  have hWn : ∀ n z w, ENNReal.ofReal ((D (addFun h₀ (critCutW γ ξ n ω + 0))).1 (z, w)) =
      weylScale ξ (critCutW γ ξ n ω + 0) (D h₀) z w := fun n z w => (hW _ z w).symm
  have hint : (envMetricCrit D γ ξ ω 0).internal U = (D (addFun h₀ (critCutW γ ξ N ω + 0))).internal U := by
    show (limMetric fun n => D (addFun h₀ (critCutW γ ξ n ω + 0))).internal U = _
    refine PB12.internal_limMetric_eq hM fun n hn P hP hPU => ?_
    rw [ContMetric.len_def, ContMetric.len_def,
      curveLength_eq_weightedLength_of_weyl (hWn n) hP, curveLength_eq_weightedLength_of_weyl (hWn N) hP]
    refine weightedLength_congr_weight fun s hs => ?_
    simp only [Function.comp_apply, ContMetric.weylWeight_pt, ContinuousMap.add_apply]
    rw [hcw n, hcw N, hN n hn _ (hUr _ (hPU hs)), hN N le_rfl _ (hUr _ (hPU hs))]
  simp only [envMetricCritJ, hJ, ↓reduceDIte]
  rw [ContMetric.internal_smul, hint, ← weylScaleOn_eq_internal _ (hWn N) hU z w]
  have hexp : Real.exp (ξ * (ξ⁻¹ * Real.log (jInt ξ ω 0))) = jInt ξ ω 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul, Real.exp_log hJ]
  rw [← hexp, ← weylScaleOn_add_const]
  refine weylScaleOn_congr fun x hx => ?_
  congr 1
  have hrc : RootCompletion.Local.radCorr ξ ω x = radCorr ξ ω x := rfl
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, add_zero]
  rw [hcw N, hN N le_rfl x (hUr x hx), hg x hx, hrc]
  ring

/-! ### Almost sure inputs -/

theorem aemeasurable_uShift_zero [NeZero d] (hξ : 0 < ξ) (u₀ : ℝ) :
    AEMeasurable (uShift ξ 0 u₀) (critLaw d ξ (Field.residualLaw d)) :=
  ⟨Stationary.uShiftC ξ u₀, Stationary.measurable_uShiftC hξ u₀, by
    filter_upwards [(ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω hω
    exact (Stationary.uShiftC_of_mem hω).symm⟩

/-- `P_*`-almost sure properties hold at `Ψ_{u₀} ω`, `P_*`-almost surely (`P_*` is `Ψ`-invariant, R2d). -/
theorem ae_uShift_of_ae [NeZero d] (hξ : 0 < ξ) (u₀ : ℝ) {p : envSpace d → Prop}
    (h : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), p ω) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), p (uShift ξ 0 u₀ ω) := by
  have hmap := map_uShift_critLaw (d := d) hξ (μG := Field.residualLaw d) Field.isDilationInvariant_residualLaw u₀
  have h' : ∀ᵐ ω ∂((critLaw d ξ (Field.residualLaw d)).map (uShift ξ 0 u₀)), p ω := by
    rw [hmap]
    exact h
  exact ae_of_ae_map (aemeasurable_uShift_zero hξ u₀) h'

/-- `h(βω)` is an LGF plus a continuous function under `P_*` (R12a's map equation `β_* P_* = P₀`). -/
theorem isLGFPlusCont_envField_brownianPart [NeZero d] (hξ : 0 < ξ) :
    IsLGFPlusCont (fun ω => Field.envField 0 (brownianPart ξ ω)) (critLaw d ξ (Field.residualLaw d)) := by
  obtain ⟨hm, f, hf, hG⟩ := (Field.isWholeSpaceLGF_envField (d := d) 0).isLGFPlusCont
  refine ⟨hm.comp (measurable_brownianPart ξ), fun ω => f (brownianPart ξ ω),
    hf.comp (measurable_brownianPart ξ), ?_⟩
  rw [← map_brownianPart_critLaw (μG := Field.residualLaw d) hξ] at hG
  exact Field.IsWholeSpaceLGF.comp_of_map (measurable_brownianPart ξ) hG

/-- The random cell weight `c_n + weightAt (k + Θ)`. -/
def cellW [NeZero d] (ξ γ : ℝ) (n : ℕ) (k : ℤ) (ω : envSpace d) : C(Rd d, ℝ) :=
  corrC ξ n ω + Marks.weightAt γ 0 ((k : ℝ) + Marks.envPhase ω)

theorem measurable_cellW [NeZero d] (hξ : 0 < ξ) (γ : ℝ) (n : ℕ) (k : ℤ) :
    Measurable (cellW (d := d) ξ γ n k) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  simp only [cellW, ContinuousMap.add_apply]
  exact (ContinuousMap.measurable_iff_eval.1 (measurable_corrC hξ n) x).add
    (ContinuousMap.measurable_iff_eval.1
      (Marks.measurable_weightAt_comp γ 0 (measurable_const.add Marks.measurable_envPhase)) x)

end EnvFamilyMarks

open EnvFamilyMarks in
/-- **FAM-B, conditional form** (rule D-6; plan PLAN-CD-ENDGAME step FAM-B, probe `-- STEP FAM-B` verbatim as the
conclusion). The extra hypothesis `hRCB` is the probe statement of RCB (`critRootCont`). For `d ≥ 2`, `ξ > 0`, a strong
metric `D` at `(ξ, √(2d))` and a covariant version `L` of it: `P_*`-almost surely, for every physical time `t` (forward
and backward cells alike), the repaired mark `critMark t` is the cell mark of the cell-mark metric
`envMetricCritJ = J₀ · envMetricCrit(·, 0)` at phase `Θ`, index `⌈t − Θ⌉` and level `−ξ w(t)` (the (M3) link). -/
theorem critMark_eq_cellMark_of [NeZero d] {ξ : ℝ} {D L : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    (hRCB : RootCompletion.CritRootContStatement d ξ D) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
      critMark hL hD (Real.sqrt (2 * d)) t ω =
        Marks.cellMark (envMetricCritJ D ξ ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t) := by
  have := isProbabilityMeasure_critLaw hξ (Field.residualLaw d)
  have hβ := map_brownianPart_critLaw (d := d) (μG := Field.residualLaw d) hξ
  have hhβ := isLGFPlusCont_envField_brownianPart (d := d) hξ
  have hgood := (ae_critGood_critLaw (d := d) (μG := Field.residualLaw d) hξ).2
  have hβg : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), brownianPart ξ ω ∈ goodSet d 0 :=
    ae_brownianPart_of_ae hξ (Radial.ae_goodSet 0 _)
  -- the forward identity of R12a at `Ψ_{−n} ω`
  have hE1 : ∀ n : ℕ, ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ, 0 ≤ t →
      critMark hL hD (Real.sqrt (2 * d)) t (uShift ξ 0 (-n) ω) =
        Marks.envMark L 0 (Real.sqrt (2 * d)) ξ t (brownianPart ξ (uShift ξ 0 (-n) ω)) :=
    fun n => ae_uShift_of_ae hξ _ (ae_critMark_eq_envMark_brownianPart hξ hL hD _)
  have hE2 : ∀ n : ℕ, ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      brownianPart ξ (uShift ξ 0 (-n) ω) ∈ goodSet d 0 :=
    fun n => ae_uShift_of_ae hξ _ hβg
  -- the Weyl rule of `L` at `h(βω)` with the random cell weights, and `L = D` at `h(βω)`
  have hE3 : ∀ (n : ℕ) (k : ℤ), ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)),
      addFun (Field.envField 0 (brownianPart ξ ω)) (cellW ξ (Real.sqrt (2 * d)) n k ω) ∈ hL.goodSet ∧
      (L (addFun (Field.envField 0 (brownianPart ξ ω)) (cellW ξ (Real.sqrt (2 * d)) n k ω))).IsLength ∧
      ∀ z w : Rd d, weylScale ξ (cellW ξ (Real.sqrt (2 * d)) n k ω) (L (Field.envField 0 (brownianPart ξ ω))) z w =
        ENNReal.ofReal
          ((L (addFun (Field.envField 0 (brownianPart ξ ω)) (cellW ξ (Real.sqrt (2 * d)) n k ω))).1 (z, w)) := by
    intro n k
    have hm := measurable_cellW (d := d) hξ (Real.sqrt (2 * d)) n k
    filter_upwards [hL.ae_mem_goodSet _ (hhβ.addFun hm), hL.ae_isLength hD _ (hhβ.addFun hm),
      hL.ae_weylScale hD _ hhβ hm] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hLD := hL.ae_eq _ hhβ
  have hW := RootCompletion.ae_weyl_brownianPart hD hβ
  have hMC0 := RootCompletion.ae_isMonoCauchy_critCut_of_rootCont hd hξ hD
    (fun _ _ _ hξ' _ => map_brownianPart_critLaw hξ') hRCB 0
  filter_upwards [hgood, hβg, ae_all_iff.2 hE1, ae_all_iff.2 hE2, ae_all_iff.2 fun n => ae_all_iff.2 (hE3 n), hLD,
    hW, hMC0] with ω hω hβω hE1ω hE2ω hE3ω hLDω hWω hMω t
  -- the level `n`: `t ≥ t(−n)`
  obtain ⟨n, hn⟩ := exists_nat_ge (-uClock ξ 0 ω t)
  have huT : uClock ξ 0 ω (tClock ξ 0 ω (-n)) = -n := Stationary.uClock_tClock hξ hω _
  have hTt : tClock ξ 0 ω (-n) ≤ t := (strictMono_uClock_crit hξ hω).le_iff_le.1 (by rw [huT]; linarith)
  have hts : t ≤ (⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω := Marks.le_cellAnchor t ω
  have hgn : bpLv ξ n ω ∈ goodSet d 0 := bpLv_mem_goodSet hξ hω n (hE2ω n)
  obtain ⟨hXg, hXlen, hXW⟩ := hE3ω n ⌈t - Marks.envPhase ω⌉
  have hcell : Marks.cellField 0 (Real.sqrt (2 * d)) ⌈t - Marks.envPhase (bpLv ξ n ω)⌉ (bpLv ξ n ω) =
      addFun (Field.envField 0 (brownianPart ξ ω)) (cellW ξ (Real.sqrt (2 * d)) n ⌈t - Marks.envPhase ω⌉ ω) := by
    show addFun (Field.envField 0 (bpLv ξ n ω)) (Marks.weightAt (Real.sqrt (2 * d)) 0
      ((⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω)) = _
    rw [envField_bpLv hξ hω n hβω hgn, addFun_addFun]
    rfl
  -- the chain of mark identities
  have h1 : critMark hL hD (Real.sqrt (2 * d)) t ω =
      critMark hL hD (Real.sqrt (2 * d)) (t - tClock ξ 0 ω (-n)) (uShift ξ 0 (-n) ω) := by
    rw [critMark_uShift, add_sub_cancel]
  have h2 := hE1ω n (t - tClock ξ 0 ω (-n)) (by linarith)
  rw [← envFlow_bpLv hξ hω n] at h2
  have h3 : Marks.envMark L 0 (Real.sqrt (2 * d)) ξ (t - tClock ξ 0 ω (-n))
      (envFlow (tClock ξ 0 ω (-n)) (bpLv ξ n ω)) = Marks.envMark L 0 (Real.sqrt (2 * d)) ξ t (bpLv ξ n ω) := by
    rw [← Marks.envMark_envFlow L 0 _ ξ (t - tClock ξ 0 ω (-n)), ← Radial.envFlow_add, sub_add_cancel,
      Marks.envMark_envFlow]
  have hpath : (bpLv ξ n ω).1 t = ω.1 t := by
    show ω.1 t - 2 * min (uClock ξ 0 ω t + n) 0 = ω.1 t
    rw [min_eq_right (by linarith)]
    ring
  have h4 := envMark_eq_cellMark_of_mem hL hgn t (by rw [hcell]; exact hXg) (by rw [hcell]; exact hXlen)
  have hph : Marks.envPhase (bpLv ξ n ω) = Marks.envPhase ω := rfl
  rw [hcell, hpath, hph] at h4
  rw [h1, h2, h3, h4]
  -- the cell marks agree: internal metrics on the cell's mark domains
  refine Marks.cellMark_congr _ _ _ fun V hV => ?_
  funext z w
  obtain ⟨ho, hsub⟩ := hV.smul (Marks.cellScale_pos (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉)
  have hUr : ∀ x ∈ Marks.cellScale (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ • V,
      Real.exp ((⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω) * (2 * Marks.cutR) ≤ ‖x‖ :=
    fun x hx => hsub hx
  have hr : 0 < Real.exp ((⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω) * (2 * Marks.cutR) := by
    have := Marks.cutR_pos
    positivity
  have hGU : ∀ x ∈ Marks.cellScale (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ • V,
      cellW ξ (Real.sqrt (2 * d)) n ⌈t - Marks.envPhase ω⌉ ω x =
        -Real.sqrt (2 * d) * Real.log ‖x‖ + radCorr ξ ω x := by
    intro x hx
    have hx1 := hUr x hx
    have hes : Real.exp (tClock ξ 0 ω (-n)) ≤ Real.exp ((⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω) :=
      Real.exp_le_exp.2 (hTt.trans hts)
    have h2c := mul_le_mul_of_nonneg_left Marks.two_le_two_mul_cutR
      (Real.exp_pos ((⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω)).le
    have h2T : 2 * Real.exp (tClock ξ 0 ω (-n)) ≤ ‖x‖ := by linarith
    have hc := mul_pos (Real.exp_pos ((⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω)) Marks.cutR_pos
    have hmax : max ‖x‖ (Real.exp ((⌈t - Marks.envPhase ω⌉ : ℝ) + Marks.envPhase ω) * Marks.cutR) = ‖x‖ :=
      max_eq_left (by linarith)
    rw [cellW, ContinuousMap.add_apply, corrC_apply hξ hω, corrF_eq_radCorr hξ hω n h2T, Marks.weightAt_apply,
      hmax]
    ring
  rw [← weylScaleOn_eq_internal _ (fun x y => (hXW x y).symm) ho z w, hLDω,
    internal_envMetricCritJ_eq hd hξ hω hWω hMω ho hr hUr _ hGU z w]

end CriticalCase.CD.Radial
