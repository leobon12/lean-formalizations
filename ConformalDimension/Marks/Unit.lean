import ConformalDimension.Marks.Radial
import ConformalDimension.Marks.Domination
import ConformalDimension.Field.FieldShift
import ConformalDimension.Radial.Stationary

/-!
# The unit mark of an environment and the local marks `M(t)` (packet PB7, blueprint B §B6)

Environments `ω = (w, g, ϑ)` (`Radial.envSpace d`); `h(ω) = P(w − a·) + g` (`Field.envField a`, an LGF under `P₀`);
`L` is any covariant version of the strong metric (`IsCovariantVersion`, PD3). The canonical field is
`H = h − γ log|·| − a c_K` (`γ = Q − a`), whose metric is (ruling C10) the Weyl scaling of `L(h)` by
`−γ log|·| − a c_K`; on the mark region (`|x| > ρ/20`) this is the Weyl scaling by the continuous cut-off weight
`weightCut γ a = −γ log max(|x|, ρ/40) − a c_K`.

* **The unit mark** of the `(w, g)`-part `p` of an environment at the start of a cell (phase `0`):
  `unitMark L a γ p = markOf (L(h(p) + weightCut))` (`unitField`).
* **The residual-normalized unit mark**: `resMarkEnv L a γ p = markOf (L(h(p) + weightCut − χ P(w)))`
  (`resField`; `χ = chiCut` vanishes near `0` and is `1` on the mark region, so on the mark region the field is
  `g − Q log|·|`, the smooth radial component `P(w)` being removed).
* **The local mark** `envMark L a γ ξ t ω = markOf (e^{ξ(w(s) − w(t))} · L(h(θ_s ω) + weightCut))` with `s` the
  anchor of `t`: the first cell start `k + Θ ≥ t` (`cellAnchor`, `Θ = envPhase ω ∈ [0, 1)`, `s ∈ [t, t + 1)`): the unit
  mark of the shifted environment `θ_s ω`, renormalized from `e^{ξ w(s)}` to `Z(t) = e^{ξ w(t)}`. Anchoring at the
  next cell start keeps every bound forward-looking (`Ξ_s`, `s ≥ t`).
  It is jointly measurable in `(t, ω)` (`measurable_envMark`) and stationary: `envMark t ω = envMark 0 (θ_t ω)`
  for every `t, ω` (`envMark_envFlow`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace ConformalDimension.Marks

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Radial (envSpace envFlow goodSet distDilate)
open GMCTilings (pathShift)
open ConformalDimension.Field (projP envField LinGrowth)

variable {d : ℕ}

/-! ### Cut-off weights -/

/-- The cut-off radius `ρ/40` (below the inner radius `ρ/20` of the mark region). -/
def cutR : ℝ := shellRho / 40

theorem cutR_pos : 0 < cutR := by unfold cutR; linarith [shellRho_pos]

/-- `log max(|x|, ρ/40)`. -/
def logCut (d : ℕ) : C(Rd d, ℝ) :=
  ⟨fun x => Real.log (max ‖x‖ cutR), (continuous_norm.max continuous_const).log fun _ =>
    (lt_max_of_lt_right cutR_pos).ne'⟩

theorem logCut_apply (x : Rd d) : logCut d x = Real.log (max ‖x‖ cutR) := rfl

theorem logCut_of_le {x : Rd d} (hx : cutR ≤ ‖x‖) : logCut d x = Real.log ‖x‖ := by
  rw [logCut_apply, max_eq_left hx]

/-- The weight `−γ log max(|x|, ρ/40) − a c_K`. -/
def weightCut [NeZero d] (γ a : ℝ) : C(Rd d, ℝ) := (-γ) • logCut d - ContinuousMap.const (Rd d) (a * Field.cK d)

/-- `−Q log max(|x|, ρ/40)`. -/
def psiQ (d : ℕ) (Q : ℝ) : C(Rd d, ℝ) := (-Q) • logCut d

/-- The cut-off `χ = min(1, max(0, (|x| − ρ/40)/(ρ/40)))`: `0` on `|x| ≤ ρ/40`, `1` on `|x| ≥ ρ/20`. -/
def chiCut (d : ℕ) : C(Rd d, ℝ) :=
  ⟨fun x => min 1 (max 0 ((‖x‖ - cutR) / cutR)), by fun_prop⟩

theorem chiCut_of_le {x : Rd d} (hx : ‖x‖ ≤ cutR) : chiCut d x = 0 := by
  show min 1 (max 0 ((‖x‖ - cutR) / cutR)) = 0
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) cutR_pos.le), min_eq_right zero_le_one]

theorem chiCut_of_ge {x : Rd d} (hx : 2 * cutR ≤ ‖x‖) : chiCut d x = 1 := by
  show min 1 (max 0 ((‖x‖ - cutR) / cutR)) = 1
  have : 1 ≤ (‖x‖ - cutR) / cutR := by rw [le_div_iff₀ cutR_pos]; linarith
  rw [max_eq_right (zero_le_one.trans this), min_eq_left this]

open Classical in
/-- The smooth radial component, cut off near `0`: `χ P(w)` (`0` unless `w` has linear growth). -/
def radialCorr (w : C(ℝ, ℝ)) : C(Rd d, ℝ) :=
  if h : LinGrowth w then
    ⟨fun x => chiCut d x * projP w x, by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x = 0
      · have h0 : (fun y => chiCut d y * projP w y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds x cutR_pos] with y hy
          rw [hx, mem_ball, dist_zero_right] at hy
          rw [chiCut_of_le hy.le, zero_mul]
        exact (continuousAt_const.congr h0.symm)
      · exact (chiCut d).continuous.continuousAt.mul
          ((Field.continuousOn_projP h w.continuous.measurable).continuousAt (isOpen_ne.mem_nhds hx))⟩
  else 0

theorem radialCorr_apply {w : C(ℝ, ℝ)} (hw : LinGrowth w) (x : Rd d) :
    radialCorr (d := d) w x = chiCut d x * projP w x := by
  rw [radialCorr, dite_eq_left hw]; rfl

/-- `{w | w has linear growth}` is measurable. -/
theorem measurableSet_linGrowth : MeasurableSet {w : C(ℝ, ℝ) | LinGrowth w} := by
  have e : {w : C(ℝ, ℝ) | LinGrowth w} = ⋃ n : ℕ, ⋂ q : ℚ, {w : C(ℝ, ℝ) | |w q| ≤ n * (1 + |(q : ℝ)|)} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨A, hA⟩
      obtain ⟨n, hn⟩ := exists_nat_ge A
      exact ⟨n, fun q => (hA q).trans (mul_le_mul_of_nonneg_right hn (by positivity))⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, fun t => ?_⟩
      have hc : Continuous fun t : ℝ => (n : ℝ) * (1 + |t|) - |w t| := by fun_prop
      have hclosed : IsClosed {t : ℝ | 0 ≤ (n : ℝ) * (1 + |t|) - |w t|} := isClosed_le continuous_const hc
      have hdense : closure (Set.range ((↑) : ℚ → ℝ)) = univ := Rat.denseRange_cast.closure_eq
      have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | 0 ≤ (n : ℝ) * (1 + |t|) - |w t|} := by
        rintro _ ⟨q, rfl⟩; simp only [mem_ofPred_eq, sub_nonneg]; exact hn q
      have := hclosed.closure_subset_iff.2 hsub (by rw [hdense]; exact mem_univ t)
      simp only [mem_ofPred_eq, sub_nonneg] at this
      exact this
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  exact measurableSet_le (continuous_abs.measurable.comp (continuous_eval_const (q : ℝ)).measurable) measurable_const

theorem measurable_projP_path (x : Rd d) : Measurable fun w : C(ℝ, ℝ) => projP w x := by
  have hj : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 * Field.kdot x p.2 :=
    (continuous_eval.measurable).mul
      (((Field.continuous_kdot (d := d)).comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_snd)
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_radialCorr : Measurable (radialCorr (d := d)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  classical
  have e : (fun w : C(ℝ, ℝ) => radialCorr (d := d) w x) =
      fun w : C(ℝ, ℝ) => if LinGrowth w then chiCut d x * projP w x else 0 := by
    funext w
    by_cases hw : LinGrowth w
    · rw [radialCorr_apply hw, ite_eq_left hw]
    · rw [radialCorr, dite_eq_right hw, ite_eq_right hw]; rfl
  rw [e]
  exact Measurable.ite measurableSet_linGrowth (measurable_const.mul (measurable_projP_path x)) measurable_const

/-! ### Unit fields and unit marks -/

/-- The `(w, g)`-part of an environment. -/
abbrev Env2 (d : ℕ) : Type := C(ℝ, ℝ) × DistRd d

/-- The `(w, g)`-part of `ω`. -/
def env2 (ω : envSpace d) : Env2 d := (ω.1, ω.2.1)

/-- The environment `(w, g, 0)`. -/
def ofEnv2 (p : Env2 d) : envSpace d := (p.1, p.2, 0)

theorem measurable_env2 : Measurable (env2 (d := d)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem measurable_ofEnv2 : Measurable (ofEnv2 (d := d)) :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

/-- The shift `(w, g) ↦ (w(s + ·) − w(s), g(e^s ·))` (the `(w, g)`-part of `θ_s`). -/
def shift2 (s : ℝ) (p : Env2 d) : Env2 d := (pathShift s p.1, distDilate s p.2)

theorem env2_envFlow (s : ℝ) (ω : envSpace d) : env2 (envFlow s ω) = shift2 s (env2 ω) := rfl

theorem env2_ofEnv2 (p : Env2 d) : env2 (ofEnv2 p) = p := rfl

theorem shift2_add (s t : ℝ) (p : Env2 d) : shift2 (s + t) p = shift2 s (shift2 t p) := by
  have h := congrArg env2 (Radial.envFlow_add (d := d) s t (ofEnv2 p))
  rwa [env2_envFlow, env2_envFlow, env2_envFlow, env2_ofEnv2] at h

theorem measurable_shift2_uncurry : Measurable fun q : ℝ × Env2 d => shift2 q.1 q.2 := by
  have h : (fun q : ℝ × Env2 d => shift2 q.1 q.2) = fun q => env2 (envFlow q.1 (ofEnv2 q.2)) := rfl
  rw [h]
  exact measurable_env2.comp (Radial.measurable_envFlow.comp (measurable_fst.prodMk
    (measurable_ofEnv2.comp measurable_snd)))

variable [NeZero d]

/-- **The unit field** `h(p) + weightCut` (scale `1`, phase `0`). -/
def unitField (a γ : ℝ) (p : Env2 d) : DistRd d := addFun (envField a (ofEnv2 p)) (weightCut γ a)

/-- **The residual-normalized unit field** `h(p) + weightCut − χ P(w)`. -/
def resField (a γ : ℝ) (p : Env2 d) : DistRd d :=
  addFun (envField a (ofEnv2 p)) (weightCut γ a - radialCorr p.1)

/-- **The unit mark** `𝔐(p) = markOf (L(h(p) + weightCut))`. -/
def unitMark (L : DistRd d → ContMetric d) (a γ : ℝ) (p : Env2 d) : ℝ≥0∞ := markOf (L (unitField a γ p))

/-- **The residual-normalized unit mark** `𝔐^⊥(p) = markOf (L(h(p) + weightCut − χ P(w)))`. -/
def resMarkEnv (L : DistRd d → ContMetric d) (a γ : ℝ) (p : Env2 d) : ℝ≥0∞ := markOf (L (resField a γ p))

theorem measurable_unitField (a γ : ℝ) : Measurable (unitField (d := d) a γ) :=
  (Field.measurable_envField a).comp measurable_ofEnv2 |>.addFun measurable_const

theorem measurable_resField (a γ : ℝ) : Measurable (resField (d := d) a γ) :=
  ((Field.measurable_envField a).comp measurable_ofEnv2).addFun
    (measurable_const.sub (measurable_radialCorr.comp measurable_fst))

theorem measurable_unitMark {L : DistRd d → ContMetric d} (hL : Measurable L) (a γ : ℝ) :
    Measurable (unitMark L a γ) :=
  measurable_markOf.comp (hL.comp (measurable_unitField a γ))

theorem measurable_resMarkEnv {L : DistRd d → ContMetric d} (hL : Measurable L) (a γ : ℝ) :
    Measurable (resMarkEnv L a γ) :=
  measurable_markOf.comp (hL.comp (measurable_resField a γ))

/-! ### Phases, cells and the local marks -/

omit [NeZero d] in
/-- The phase `Θ ∈ [0, 1)` of an environment (the representative of `ϑ`). -/
def envPhase (ω : envSpace d) : ℝ := ((AddCircle.equivIco (1 : ℝ) 0 ω.2.2 : Ico (0 : ℝ) (0 + 1)) : ℝ)

omit [NeZero d] in
theorem envPhase_mem (ω : envSpace d) : envPhase ω ∈ Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 ω.2.2).2
  have h2 : envPhase ω < 0 + 1 := h.2
  exact ⟨h.1, by linarith⟩

omit [NeZero d] in
theorem measurable_envPhase : Measurable (envPhase (d := d)) :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable.comp
    (measurable_snd.comp measurable_snd))

omit [NeZero d] in
theorem coe_envPhase (ω : envSpace d) : ((envPhase ω : ℝ) : UnitAddCircle) = ω.2.2 :=
  AddCircle.coe_equivIco

omit [NeZero d] in
theorem envPhase_envFlow (t : ℝ) (ω : envSpace d) : envPhase (envFlow t ω) = Int.fract (envPhase ω - t) := by
  have h : (envFlow t ω).2.2 = ((envPhase ω - t : ℝ) : UnitAddCircle) := by
    rw [Radial.envFlow_snd_snd, ← coe_envPhase ω, AddCircle.coe_sub]
  rw [envPhase, h, show ((envPhase ω - t : ℝ) : UnitAddCircle) = QuotientAddGroup.mk (envPhase ω - t) from rfl,
    AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

omit [NeZero d] in
/-- The **anchor** of `t`: the first cell start `k + Θ ≥ t` (`k ∈ ℤ`), i.e. `⌈t − Θ⌉ + Θ ∈ [t, t + 1)`. -/
def cellAnchor (t : ℝ) (ω : envSpace d) : ℝ := ⌈t - envPhase ω⌉ + envPhase ω

omit [NeZero d] in
theorem le_cellAnchor (t : ℝ) (ω : envSpace d) : t ≤ cellAnchor t ω := by
  have := Int.le_ceil (t - envPhase ω); unfold cellAnchor; linarith

omit [NeZero d] in
theorem cellAnchor_lt_add_one (t : ℝ) (ω : envSpace d) : cellAnchor t ω < t + 1 := by
  have := Int.ceil_lt_add_one (t - envPhase ω); unfold cellAnchor; linarith

omit [NeZero d] in
theorem measurable_cellAnchor : Measurable fun q : ℝ × envSpace d => cellAnchor q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × envSpace d => q.1 - envPhase q.2 :=
    measurable_fst.sub (measurable_envPhase.comp measurable_snd)
  exact ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (Int.measurable_ceil.comp h1)).add
    (measurable_envPhase.comp measurable_snd)

omit [NeZero d] in
/-- Anchors are flow-covariant: `t + cellAnchor 0 (θ_t ω) = cellAnchor t ω`. -/
theorem cellAnchor_envFlow (t : ℝ) (ω : envSpace d) : t + cellAnchor 0 (envFlow t ω) = cellAnchor t ω := by
  rw [cellAnchor, cellAnchor, envPhase_envFlow, zero_sub, Int.fract]
  have : ⌈-(envPhase ω - t - ↑⌊envPhase ω - t⌋)⌉ = ⌈t - envPhase ω⌉ + ⌊envPhase ω - t⌋ := by
    rw [show -(envPhase ω - t - ↑⌊envPhase ω - t⌋) = (t - envPhase ω) + ↑⌊envPhase ω - t⌋ by ring,
      Int.ceil_add_intCast]
  rw [this]; push_cast; ring

/-! ### The local marks -/

/-- **The local mark** `M(t)(ω)`: the unit mark of `θ_s ω` (`s = cellAnchor t ω ∈ [t, t + 1)`), with the
metric renormalized by `e^{ξ(w(s) − w(t))}` (from `e^{ξ w(s)}` to `Z(t) = e^{ξ w(t)}`). -/
def envMark (L : DistRd d → ContMetric d) (a γ ξ : ℝ) (t : ℝ) (ω : envSpace d) : ℝ≥0∞ :=
  markOf ((L (unitField a γ (shift2 (cellAnchor t ω) (env2 ω)))).smul
    (Real.exp (ξ * (ω.1 (cellAnchor t ω) - ω.1 t))) (Real.exp_pos _))

omit [NeZero d] in
theorem measurable_smul_uncurry {α : Type*} [MeasurableSpace α] {F : α → ContMetric d} (hF : Measurable F)
    {c : α → ℝ} (hc : Measurable c) (hpos : ∀ a, 0 < c a) :
    Measurable fun a => (F a).smul (c a) (hpos a) := by
  refine Covariant.measurable_contMetric_iff.2 fun p => ?_
  simp only [ContMetric.smul_apply]
  exact hc.mul (Covariant.measurable_contMetric_iff.1 hF p)

/-- **Joint measurability** of `(t, ω) ↦ M(t)(ω)`. -/
theorem measurable_envMark {L : DistRd d → ContMetric d} (hL : Measurable L) (a γ ξ : ℝ) :
    Measurable fun q : ℝ × envSpace d => envMark L a γ ξ q.1 q.2 := by
  have hs : Measurable fun q : ℝ × envSpace d => shift2 (cellAnchor q.1 q.2) (env2 q.2) :=
    measurable_shift2_uncurry.comp (measurable_cellAnchor.prodMk (measurable_env2.comp measurable_snd))
  have hw : Measurable fun q : ℝ × envSpace d => q.2.1 (cellAnchor q.1 q.2) - q.2.1 q.1 := by
    have he : Measurable fun q : envSpace d × ℝ => q.1.1 q.2 := Field.measurable_path_uncurry
    exact (he.comp ((measurable_snd).prodMk measurable_cellAnchor)).sub (he.comp (measurable_snd.prodMk measurable_fst))
  exact measurable_markOf.comp (measurable_smul_uncurry (hL.comp ((measurable_unitField a γ).comp hs))
    (Real.measurable_exp.comp (measurable_const.mul hw)) _)

/-- **Stationarity**: `M(t)(ω) = M(0)(θ_t ω)` for every `t` and `ω`. -/
theorem envMark_envFlow (L : DistRd d → ContMetric d) (a γ ξ t : ℝ) (ω : envSpace d) :
    envMark L a γ ξ 0 (envFlow t ω) = envMark L a γ ξ t ω := by
  have hc := cellAnchor_envFlow t ω
  unfold envMark
  rw [env2_envFlow, ← shift2_add, add_comm, hc]
  congr 3
  rw [Radial.envFlow_fst_apply, Radial.envFlow_fst_apply, add_zero, hc]
  ring

omit [NeZero d] in
/-- Scaling of the mark: `markOf (c D) ≤ max(c, 1/c) markOf D` for a length metric `D`. -/
theorem markOf_smul_le {D : ContMetric d} (hL : D.IsLength) {c : ℝ} (hc : 0 < c) :
    markOf (D.smul c hc) ≤ ENNReal.ofReal (max c c⁻¹) * markOf D := by
  rw [markOf_eq_markInt hL, markOf_eq_markInt (ContMetric.isLength_smul hc hL), markInt, markInt]
  have hm1 : 1 ≤ max c c⁻¹ := by
    rcases le_total 1 c with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ hc |>.2 h).trans (le_max_right _ _)
  refine markRaw_le_mul (ENNReal.one_le_ofReal.2 hm1) ENNReal.ofReal_ne_top (fun V u v => ?_) (fun V u v => ?_)
  · rw [ContMetric.internal_smul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  · rw [ContMetric.internal_smul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left (zero_le) (ENNReal.one_le_ofReal.2 ?_)
    calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ max c c⁻¹ * c := mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le

theorem max_exp_exp_neg (x : ℝ) : max (Real.exp x) (Real.exp x)⁻¹ = Real.exp |x| := by
  rw [← Real.exp_neg]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, max_eq_left (Real.exp_le_exp.2 (by linarith))]
  · rw [abs_of_nonpos h, max_eq_right (Real.exp_le_exp.2 (by linarith))]

/-- **Within a cell** the local mark is the anchor's unit mark up to `e^{ξ|w(t) − w(s)|}`. -/
theorem envMark_le_unitMark {L : DistRd d → ContMetric d} (a γ ξ t : ℝ) (ω : envSpace d)
    (hlen : (L (unitField a γ (shift2 (cellAnchor t ω) (env2 ω)))).IsLength) :
    envMark L a γ ξ t ω ≤ ENNReal.ofReal (Real.exp (|ξ| * |ω.1 t - ω.1 (cellAnchor t ω)|)) *
      unitMark L a γ (shift2 (cellAnchor t ω) (env2 ω)) := by
  refine (markOf_smul_le hlen (Real.exp_pos _)).trans_eq ?_
  rw [max_exp_exp_neg, unitMark, abs_mul, abs_sub_comm]

end ConformalDimension.Marks
