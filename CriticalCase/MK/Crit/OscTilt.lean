import CriticalCase.MK.Crit.Defs
import MinkowskiContent.Coarse.Lemma31
import MinkowskiContent.Filtration.Brownian
import MinkowskiContent.Killed.Reflection
import Mathlib.Probability.BrownianMotion.Basic

/-!
# (6.2) applied to the band-field oscillation under the critical tilt (packet GS, nodes `eq6.3#apply-6.2`,
`eq6.3#oscillation-hypotheses`)

Source: MK l. 636–659 (proof of (6.3)); blueprint `blueprint/MK-B.md` §3.1–§3.2 (Y-units: the paper's height
`V_t = γ Y^{a/γ}_t`, `Y^b_t = b + γt − X_t(x)` = `MinkowskiContent.Filtration.height P W γ b t x`).

* `OscTilt.lintegral_alive_tilt_le`: the Gaussian (Cameron–Martin) tilt `e^{γX_t(x) − γ²t/2}` of the killed oscillation
  functional (MinkowskiContent's `Coarse.lintegral_mul_tilt_bandField`, applied to a functional of countably many
  coordinates: the killing condition on a countable dense subset of `[0, t]`, the supremum on a countable dense subset
  of `V₀`; continuity of the band field recovers the full condition). Under the tilt the height becomes `b − X_s(x)`
  (drift `γ(Q − γ) = 0` at `Q = γ`) and the oscillation field `G_z = X_t(x + e^{-t}z) − X_t(x)` gets the deterministic mean
  `γ(G_t(e^{-t}z) − t)`.
* The premises of (6.2) for `B = −X_·(x)` and `G` (`#oscillation-hypotheses`): `OscTilt.isBrownianReal_neg_bandField`,
  `OscTilt.isGaussianProcess_path_osc` (joint Gaussianity), `OscTilt.integral_osc_eq_zero`,
  `OscTilt.integral_osc_sub_sq_le` (increment variance `≤ L‖z − w‖²`), `OscTilt.integral_path_mul_osc_sub` with
  `OscTilt.exists_abs_bandG_sub_le` (path cross-covariance `≤ L‖z − w‖`, uniformly in `s ≤ t`: the kernel `k` is
  Lipschitz), base point `z₀ = 0` (where `G` vanishes), mean bound `Coarse.bandG_sub_self_mem`.
* `OscTilt.lintegral_indicator_le_survSet`: F1 (`−X_·(x)` has the Wiener law) turns OT's right side into the Wiener killed
  functional.
* `OscTilt.oscillation_hypotheses`: `#oscillation-hypotheses` bundled (one LEAN_REF).
* **`lintegral_oscTilt_closed_le_of`** (`#apply-6.2` with the paper's closed barrier `min V ≥ 0`) and
  **`lintegral_oscTilt_killed_le_of`** (MK-B's band-field form `lintegral_oscTilt_killed_le` of
  `planning/drafts/PLAN-MK/SigsB.lean`, statement unchanged, strict `alive`), both conditional on OT's headline `hOT`
  (plan rule D-6: the extra hypothesis is OT's headline statement verbatim).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent
open MinkowskiContent.Filtration (height alive)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

namespace OscTilt

/-! ## Elementary helpers -/

/-- A supremum of `ofReal ∘ g` (continuous `g`) over `T` is bounded by the supremum over `S` if `T ⊆ closure S`. -/
theorem biSup_ofReal_le_of_subset_closure {α : Type*} [TopologicalSpace α] {g : α → ℝ} (hg : Continuous g)
    {S T : Set α} (hT : T ⊆ closure S) :
    ⨆ v ∈ T, ENNReal.ofReal (g v) ≤ ⨆ v ∈ S, ENNReal.ofReal (g v) := by
  refine iSup₂_le fun v hv => ?_
  have hcl : IsClosed {u : α | ENNReal.ofReal (g u) ≤ ⨆ v ∈ S, ENNReal.ofReal (g v)} :=
    isClosed_le (ENNReal.continuous_ofReal.comp hg) continuous_const
  exact closure_minimal (fun u hu => le_iSup₂ (f := fun v _ => ENNReal.ofReal (g v)) u hu) hcl (hT hv)

/-- A closed condition `φ s ≤ b` (continuous `φ`) on a dense subset of `T` holds on `T`. -/
theorem forall_le_of_subset_closure {φ : ℝ → ℝ} (hφ : Continuous φ) {S T : Set ℝ} (hT : T ⊆ closure S) {b : ℝ}
    (h : ∀ s ∈ S, φ s ≤ b) : ∀ s ∈ T, φ s ≤ b := fun _s hs =>
  closure_minimal (s := S) (t := {u | φ u ≤ b}) h (isClosed_le hφ continuous_const) (hT hs)

theorem exists_countable_dense_subset' {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] (s : Set X) : ∃ t, t ⊆ s ∧ t.Countable ∧ s ⊆ closure t :=
  (TopologicalSpace.IsSeparable.of_separableSpace s).exists_countable_dense_subset

/-! ## The band kernel is Lipschitz at the scale `e^{-t}` -/

open ConformalDimension.Chaos (bandG bandT) in
/-- `|G_s(e^{-t} v) − G_s(e^{-t} w)| ≤ L ‖v − w‖` for `0 ≤ s ≤ t` (MK l. 645–648: bounded derivatives of `k`). -/
theorem exists_abs_bandG_sub_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ v w : Rd d,
    |bandG s (Real.exp (-t) • v) - bandG s (Real.exp (-t) • w)| ≤ L * ‖v - w‖ := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ConformalDimension.Field.hasCompactSupport_kk
    (ConformalDimension.Field.contDiff_kk (d := d)) (by simp)
  refine ⟨K, K.coe_nonneg, fun {s t} hs hst v w => ?_⟩
  have hc : ∀ y : Rd d, Continuous fun u : ℝ => ConformalDimension.Field.kk d (Real.exp u • y) := fun y =>
    ConformalDimension.Field.continuous_kk.comp (Real.continuous_exp.smul continuous_const)
  rw [ConformalDimension.Chaos.bandG_eq_integral_exp hs, ConformalDimension.Chaos.bandG_eq_integral_exp hs,
    ← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hs).trans ?_
  have hpt : ∀ u ∈ Icc (0 : ℝ) s, |ConformalDimension.Field.kk d (Real.exp u • Real.exp (-t) • v) -
      ConformalDimension.Field.kk d (Real.exp u • Real.exp (-t) • w)| ≤ K * ‖v - w‖ * Real.exp (u - t) := by
    intro u _
    have h1 := hK.dist_le_mul (Real.exp u • Real.exp (-t) • v) (Real.exp u • Real.exp (-t) • w)
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    calc _ ≤ (K : ℝ) * (Real.exp u * (Real.exp (-t) * ‖v - w‖)) := h1
      _ = K * ‖v - w‖ * Real.exp (u - t) := by
        rw [show u - t = u + -t by ring, Real.exp_add]; ring
  have hint := intervalIntegral.integral_mono_on hs
    (((hc _).sub (hc _)).abs.intervalIntegrable (μ := volume) 0 s)
    ((by fun_prop : Continuous fun u : ℝ => (K : ℝ) * ‖v - w‖ * Real.exp (u - t)).intervalIntegrable
      (μ := volume) 0 s) hpt
  refine hint.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun u => Real.exp u),
    integral_exp]
  have h1 : Real.exp (s - t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 0 ≤ Real.exp (0 - t) := (Real.exp_pos _).le
  have h3 : 0 ≤ (K : ℝ) * ‖v - w‖ := mul_nonneg K.coe_nonneg (norm_nonneg _)
  nlinarith

/-! ## The path `s ↦ −X_s(x)` and the oscillation field -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `s ↦ −X_s(x)` is a standard Brownian motion (`X_0 = 0`; MK l. 640–641, F1 of MinkowskiContent). -/
theorem isBrownianReal_neg_bandField (hW : IsWhiteNoise P W) (x : Rd d) :
    IsBrownianReal (fun (s : ℝ≥0) ω => -bandField P W s x ω) P := by
  have h := (Filtration.isPreBrownianReal_incrPath hW le_rfl x).neg
  have e : (-fun (u : ℝ≥0) ω => Filtration.incrPath P W 0 x ω u) = fun (s : ℝ≥0) ω => -bandField P W s x ω := by
    funext s ω
    simp [Filtration.incrPath_apply, ConformalDimension.Chaos.bandField_of_nonpos (le_refl (0 : ℝ))]
  rw [e] at h
  exact ⟨h, Filter.Eventually.of_forall fun ω =>
    ((Filtration.continuous_bandField_time P W x ω).comp NNReal.continuous_coe).neg⟩

open ConformalDimension.Chaos (bandT) in
/-- The path `−X_·(x)` and the oscillation field `z ↦ X_t(x + e^{-t} z) − X_t(x)` are jointly Gaussian. -/
theorem isGaussianProcess_path_osc (hW : IsWhiteNoise P W) (t : ℝ) (x : Rd d) :
    IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin 1 × Rd d)) ω => Sum.elim (fun s : ℝ≥0 => -bandField P W s x ω)
      (fun p : Fin 1 × Rd d => bandField P W t (x + Real.exp (-t) • p.2) ω - bandField P W t x ω) i) P := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  refine (hW.isGaussianProcess_comp (Sum.elim (fun s : ℝ≥0 => (-1 : ℝ) • bandT (s : ℝ) x)
    (fun p : Fin 1 × Rd d => bandT t (x + Real.exp (-t) • p.2) - bandT t x))).congr fun i => ?_
  rcases i with s | p
  · filter_upwards [hW.smul_ae (-1) (bandT (s : ℝ) x), hH.ae_eq (s : ℝ) x] with ω h1 h2
    simp only [Sum.elim_inl] at h1 ⊢
    rw [h1, h2]
    ring
  · filter_upwards [hW.sub_ae (bandT t (x + Real.exp (-t) • p.2)) (bandT t x),
      hH.ae_eq t (x + Real.exp (-t) • p.2), hH.ae_eq t x] with ω h1 h2 h3
    simp only [Sum.elim_inr] at h1 ⊢
    rw [h1, h2, h3]

theorem integral_osc_eq_zero (hW : IsWhiteNoise P W) (t : ℝ) (x z : Rd d) :
    ∫ ω, (bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) ∂P = 0 := by
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  rw [integral_sub (hH.integrable hW _ _) (hH.integrable hW _ _), hH.integral_eq_zero hW, hH.integral_eq_zero hW,
    sub_zero]

/-- Increment variance of the oscillation field: `E(G_z − G_w)² ≤ L_band ‖z − w‖²` (MK l. 645–647). -/
theorem integral_osc_sub_sq_le (hW : IsWhiteNoise P W) (t : ℝ) (x z w : Rd d) :
    ∫ ω, ((bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) -
      (bandField P W t (x + Real.exp (-t) • w) ω - bandField P W t x ω)) ^ 2 ∂P ≤
        ConformalDimension.Chaos.bandL d * dist z w ^ 2 := by
  have h := Coarse.integral_coarseIncr_sub_sq_le hW t x one_pos z w
  simp only [Coarse.coarseIncr, inv_one, one_mul] at h
  rw [dist_eq_norm]
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)) h
  simp only [sub_sub_sub_cancel_right]

open ConformalDimension.Chaos (bandG) in
/-- Cross-covariance of the path with oscillation increments:
`E[(−X_s(x))(G_z − G_w)] = −(G_s(−e^{-t} z) − G_s(−e^{-t} w))` for `0 ≤ s ≤ t`. -/
theorem integral_path_mul_osc_sub (hW : IsWhiteNoise P W) {s t : ℝ} (hst : s ≤ t) (x z w : Rd d) :
    ∫ ω, -bandField P W s x ω * ((bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) -
      (bandField P W t (x + Real.exp (-t) • w) ω - bandField P W t x ω)) ∂P =
        -(bandG s (Real.exp (-t) • -z) - bandG s (Real.exp (-t) • -w)) := by
  have hP := hW.isProbabilityMeasure
  have hH := ConformalDimension.Chaos.isBandField_bandField hW
  have hm := fun (u : ℝ) (y : Rd d) => Coarse.memLp_bandField hW u y
  have hcov : ∀ y : Rd d, ∫ ω, bandField P W s x ω * bandField P W t y ω ∂P = bandG s (x - y) := by
    intro y
    have h := covariance_eq_sub (hm s x) (hm t y)
    rw [hH.covariance_eq hW, hH.integral_eq_zero hW, hH.integral_eq_zero hW, mul_zero, sub_zero,
      min_eq_left hst] at h
    exact h.symm
  have hint : ∀ y : Rd d, Integrable (fun ω => bandField P W s x ω * bandField P W t y ω) P :=
    fun y => (hm s x).integrable_mul (hm t y)
  have e : ∀ ω, -bandField P W s x ω * ((bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) -
      (bandField P W t (x + Real.exp (-t) • w) ω - bandField P W t x ω)) =
      -(bandField P W s x ω * bandField P W t (x + Real.exp (-t) • z) ω -
        bandField P W s x ω * bandField P W t (x + Real.exp (-t) • w) ω) := fun ω => by ring
  simp_rw [e]
  rw [integral_neg, integral_sub (hint _) (hint _), hcov, hcov, sub_add_cancel_left, sub_add_cancel_left,
    smul_neg, smul_neg]

end Field

section Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The closed survival event `{min_{u ∈ [0,t]} Y^b_u(x) ≥ 0}` (MK's `1{min_{s ≤ t} V_s ≥ 0}`) is measurable. -/
theorem measurableSet_closedAlive (γ b t : ℝ) (x : Rd d) :
    MeasurableSet {ω | ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ height P W γ b u x ω} := by
  obtain ⟨S, hSs, hSc, hSd⟩ := exists_countable_dense_subset' (Icc (0 : ℝ) t)
  have e : {ω | ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ height P W γ b u x ω} = ⋂ u ∈ S, {ω | 0 ≤ height P W γ b u x ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h u hu => h u (hSs hu), fun h u hu => ?_⟩
    have h' := forall_le_of_subset_closure (φ := fun u => -height P W γ b u x ω)
      (Filtration.continuous_height_time P W γ b x ω).neg hSd (b := 0) fun v hv => neg_nonpos.2 (h v hv)
    exact neg_nonpos.1 (h' u hu)
  rw [e]
  exact MeasurableSet.biInter hSc fun u _ => measurableSet_le measurable_const (Filtration.measurable_height γ b u x)

open ConformalDimension.Chaos (bandG) in
/-- **The Gaussian tilt of the killed oscillation functional** (MK l. 636–649 in Y-units): under the tilt
`e^{γX_t(x) − γ²t/2}` the height `b + γs − X_s(x)` becomes `b − X_s(x)` and the oscillation field acquires the
deterministic mean `γ(G_t(e^{-t}z) − t)`. Upper bound for any measurable event `E` inside the closed survival event
`{min_{[0,t]} Y^b_·(x) ≥ 0}` (e.g. `alive`), with the closed killing condition and any `K ⊇ V₀`. -/
theorem lintegral_tilt_le (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (x : Rd d)
    {f : ℝ → ℝ} (hf : Measurable f) (l : ℝ) {V₀ K : Set (Rd d)} (hVK : V₀ ⊆ K) {E : Set Ω} (hE : MeasurableSet E)
    (hEsub : ∀ ω ∈ E, ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ height P W γ b u x ω) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2) *
        f (height P W γ b t x ω)) * oscExp P W l V₀ t x ω ∂P ≤
      ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ b}.indicator (fun ω =>
        ENNReal.ofReal (f (b - bandField P W t x ω)) *
          ⨆ z ∈ K, ENNReal.ofReal (Real.exp (l * |bandField P W t (x + Real.exp (-t) • z) ω -
            bandField P W t x ω + γ * (bandG t (Real.exp (-t) • z) - t)|))) ω ∂P := by
  obtain ⟨S₁, hS₁s, hS₁c, hS₁d⟩ := exists_countable_dense_subset' (Icc (0 : ℝ) t)
  obtain ⟨S₂, hS₂s, hS₂c, hS₂d⟩ := exists_countable_dense_subset' V₀
  set Φ : (ℝ × Rd d → ℝ) → ℝ≥0∞ := fun F => {F : ℝ × Rd d → ℝ | ∀ s ∈ S₁, F (s, x) ≤ b + γ * s}.indicator
    (fun F => ENNReal.ofReal (f (b + γ * t - F (t, x))) *
      ⨆ v ∈ S₂, ENNReal.ofReal (Real.exp (l * |F (t, x + Real.exp (-t) • v) - F (t, x)|))) F with hΦdef
  have hset : MeasurableSet {F : ℝ × Rd d → ℝ | ∀ s ∈ S₁, F (s, x) ≤ b + γ * s} := by
    have e : {F : ℝ × Rd d → ℝ | ∀ s ∈ S₁, F (s, x) ≤ b + γ * s} =
        ⋂ s ∈ S₁, {F : ℝ × Rd d → ℝ | F (s, x) ≤ b + γ * s} := by
      ext F; simp
    rw [e]
    exact MeasurableSet.biInter hS₁c fun s _ => measurableSet_le (measurable_pi_apply _) measurable_const
  have hΦ : Measurable Φ := by
    refine Measurable.indicator ?_ hset
    refine (ENNReal.measurable_ofReal.comp (hf.comp (measurable_const.sub (measurable_pi_apply _)))).mul ?_
    refine Measurable.biSup S₂ hS₂c fun v _ => ?_
    have hm : Measurable fun F : ℝ × Rd d → ℝ => F (t, x + Real.exp (-t) • v) - F (t, x) :=
      (measurable_pi_apply (t, x + Real.exp (-t) • v)).sub (measurable_pi_apply (t, x))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hm.abs))
  -- step 1: pointwise bound on `E`
  have h1 : ∫⁻ ω in E, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2) *
        f (height P W γ b t x ω)) * oscExp P W l V₀ t x ω ∂P ≤
      ∫⁻ ω, Φ (fun p => bandField P W p.1 p.2 ω) *
        ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) ∂P := by
    rw [← lintegral_indicator hE]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      have hmem : (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω) ∈
          {F : ℝ × Rd d → ℝ | ∀ s ∈ S₁, F (s, x) ≤ b + γ * s} := by
        intro s hs
        have := hEsub ω hω s (hS₁s hs)
        simp only [height] at this
        show bandField P W s x ω ≤ b + γ * s
        linarith
      simp only [hΦdef, indicator_of_mem hmem]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      calc ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) *
            ENNReal.ofReal (f (height P W γ b t x ω)) * oscExp P W l V₀ t x ω =
          ENNReal.ofReal (f (b + γ * t - bandField P W t x ω)) * oscExp P W l V₀ t x ω *
            ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) := by
            simp only [height]; ring
        _ ≤ _ := ?_
      refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
      refine biSup_ofReal_le_of_subset_closure (g := fun v => Real.exp (l * |bandField P W t
        (x + Real.exp (-t) • v) ω - bandField P W t x ω|)) ?_ hS₂d
      have hc : Continuous fun v : Rd d => bandField P W t (x + Real.exp (-t) • v) ω :=
        ((ConformalDimension.Chaos.isBandField_bandField hW).continuous_space t ω).comp (by fun_prop)
      exact Real.continuous_exp.comp (continuous_const.mul (hc.sub continuous_const).abs)
    · rw [indicator_of_notMem hω]
      positivity
  refine h1.trans ?_
  -- step 2: the Cameron–Martin tilt
  rw [Coarse.lintegral_mul_tilt_bandField hW ht x γ hΦ]
  -- step 3: evaluate the shifted functional
  refine lintegral_mono fun ω => ?_
  by_cases hω : (fun p : ℝ × Rd d => bandField P W p.1 p.2 ω + γ * bandG (min p.1 t) (p.2 - x)) ∈
      {F : ℝ × Rd d → ℝ | ∀ s ∈ S₁, F (s, x) ≤ b + γ * s}
  · have hall : ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ b := by
      refine forall_le_of_subset_closure (Filtration.continuous_bandField_time P W x ω) hS₁d fun s hs => ?_
      have h := hω s hs
      have hs' := hS₁s hs
      simp only [sub_self, min_eq_left hs'.2, ConformalDimension.Chaos.bandG_self hs'.1] at h
      linarith
    have hmem : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ b} := hall
    simp only [hΦdef, indicator_of_mem hω, indicator_of_mem hmem]
    simp only [sub_self, min_self, ConformalDimension.Chaos.bandG_self ht, add_sub_cancel_left]
    have e : b + γ * t - (bandField P W t x ω + γ * t) = b - bandField P W t x ω := by ring
    rw [e]
    refine mul_le_mul' le_rfl ?_
    refine (biSup_mono fun v hv => hVK (hS₂s hv)).trans' (le_of_eq ?_)
    refine iSup_congr fun v => iSup_congr fun _ => ?_
    congr 4
    ring
  · simp only [hΦdef, indicator_of_notMem hω]
    positivity

/-- The killed endpoint functional of the path `s ↦ −X_s(x)` with the closed barrier `−A` is at most the Wiener
killed functional from `b + (A + 1)` (F1: `−X_·(x)` has the Wiener law). -/
theorem lintegral_indicator_le_survSet (hW : IsWhiteNoise P W) (x : Rd d) (T : ℝ≥0) (b A : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫⁻ ω, {ω | ∀ s ≤ T, -A ≤ b + 1 * (-bandField P W s x ω) + 0 * s}.indicator
        (fun ω => ENNReal.ofReal (f (b + 1 * (-bandField P W T x ω) + 0 * T))) ω ∂P ≤
      ∫⁻ w in Killed.survSet (b + (A + 1)) 0 T, ENNReal.ofReal (f (b + w T)) ∂BouRabeeGwynne.realWienerLaw := by
  have hg : Measurable fun w : C(ℝ≥0, ℝ) => ENNReal.ofReal (f (b + w T)) :=
    ENNReal.measurable_ofReal.comp (hf.comp (measurable_const.add (continuous_eval_const T).measurable))
  rw [← Filtration.map_neg_incrPath hW le_rfl x, setLIntegral_map (Killed.measurableSet_survSet _ _ _) hg
    (Filtration.measurable_neg_incrPath 0 x), ← lintegral_indicator
    ((Filtration.measurable_neg_incrPath 0 x) (Killed.measurableSet_survSet _ _ _))]
  refine lintegral_mono fun ω => ?_
  have hpath : ∀ u : ℝ≥0, (-Filtration.incrPath P W 0 x ω) u = -bandField P W u x ω := fun u => by
    simp [Filtration.incrPath_apply, ConformalDimension.Chaos.bandField_of_nonpos (le_refl (0 : ℝ))]
  by_cases hω : ω ∈ {ω | ∀ s ≤ T, -A ≤ b + 1 * (-bandField P W s x ω) + 0 * s}
  · have hmem : ω ∈ (fun ω => -Filtration.incrPath P W 0 x ω) ⁻¹' Killed.survSet (b + (A + 1)) 0 T := by
      intro u hu
      have := hω u hu
      rw [hpath]
      linarith
    rw [indicator_of_mem hω, indicator_of_mem hmem]
    simp only [hpath, one_mul, zero_mul, add_zero, ← sub_eq_add_neg]
    exact le_rfl
  · rw [indicator_of_notMem hω]
    positivity

end Tilt

open ConformalDimension.Chaos (bandG) in
/-- **`eq6.3#oscillation-hypotheses`** (MK l. 641–649 in Y-units; `B = −X_·(x)`, `G_z = X_t(x + e^{-t}z) − X_t(x)`, the box
`K`): `B` is a standard Brownian motion, `(B, G)` is jointly Gaussian, `G` is centred and continuous, its increments have
variance `≤ Cc ‖z − w‖²`, its cross-covariance with the path is `≤ Cc ‖z − w‖` at every time `s ≤ t`, and the mean
`γ(G_t(e^{-t}z) − t)` that the tilt `e^{γX_t(x) − γ²t/2}` adds (`lintegral_tilt_le`) is bounded by `M₀` on `K`.
The constants depend only on `γ`, `K` (and `d`, the kernel): uniform in `t ≥ 0` and `x`. -/
theorem oscillation_hypotheses {γ : ℝ} (hγ : 0 ≤ γ) {K : Set (Rd d)} (hK : Bornology.IsBounded K) :
    ∃ Cc M₀ : ℝ, 0 ≤ Cc ∧ 0 ≤ M₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (t : ℝ) (x : Rd d), 0 ≤ t →
        IsBrownianReal (fun (s : ℝ≥0) ω => -bandField P W s x ω) P ∧
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin 1 × Rd d)) ω => Sum.elim (fun s : ℝ≥0 => -bandField P W s x ω)
          (fun p : Fin 1 × Rd d => bandField P W t (x + Real.exp (-t) • p.2) ω - bandField P W t x ω) i) P ∧
        (∀ z, ∫ ω, (bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) ∂P = 0) ∧
        (∀ ω, Continuous fun z => bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) ∧
        (∀ z w, ∫ ω, ((bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) -
          (bandField P W t (x + Real.exp (-t) • w) ω - bandField P W t x ω)) ^ 2 ∂P ≤ Cc * dist z w ^ 2) ∧
        (∀ z w (s : ℝ≥0), (s : ℝ) ≤ t → |∫ ω, -bandField P W s x ω *
          ((bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω) -
            (bandField P W t (x + Real.exp (-t) • w) ω - bandField P W t x ω)) ∂P| ≤ Cc * dist z w) ∧
        (∀ z ∈ K, |γ * (bandG t (Real.exp (-t) • z) - t)| ≤ M₀) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK
  obtain ⟨Ck, hCk0, hCk⟩ := MinkowskiContent.Field.exists_one_sub_kk_le (d := d)
  obtain ⟨L, hL0, hL⟩ := exists_abs_bandG_sub_le (d := d)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  refine ⟨max (ConformalDimension.Chaos.bandL d) L, γ * (Ck * max R 0), hL0.trans (le_max_right _ _),
    mul_nonneg hγ (mul_nonneg hCk0 hR0), ?_⟩
  intro Ω _ P W hW t x ht
  refine ⟨isBrownianReal_neg_bandField hW x, isGaussianProcess_path_osc hW t x, integral_osc_eq_zero hW t x,
    fun ω => (((ConformalDimension.Chaos.isBandField_bandField hW).continuous_space t ω).comp
      (by fun_prop)).sub continuous_const,
    fun z w => (integral_osc_sub_sq_le hW t x z w).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), fun z w s hs => ?_, fun z hz => ?_⟩
  · rw [integral_path_mul_osc_sub hW hs x z w, abs_neg]
    refine (hL s.2 hs (-z) (-w)).trans ?_
    rw [neg_sub_neg, norm_sub_rev, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · have hm := Coarse.bandG_sub_self_mem hCk0 hCk ht z
    have hz' : ‖z‖ ≤ max R 0 := (hR z hz).trans (le_max_left _ _)
    rw [abs_mul, abs_of_nonneg hγ]
    refine mul_le_mul_of_nonneg_left ?_ hγ
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg z]

end OscTilt

open OscTilt

set_option linter.unusedVariables false in
open ConformalDimension.Chaos (bandG) in
/-- **`eq6.3#apply-6.2`, closed barrier** (MK l. 636–659 in Y-units, the paper's `1{min_{s ≤ t} V_s ≥ 0}`;
conditional on OT's headline `hOT`, plan rule D-6): the tilted killed oscillation functional is bounded by the Wiener
killed functional from `b + A`, with `A`, `C` depending only on `γ`, `V₀`, `l`, `c` (and `d`). Route: the tilt
(`OscTilt.lintegral_tilt_le`), then OT with `k = 1`, the box `closure (insert 0 V₀)`, `σ = 1`, `μ = 0`, `B = −X_·(x)`,
base point `0`, `λ = l + 1`, log-Lipschitz constant `c + 1`, premises from `OscTilt.oscillation_hypotheses`; then F1
(`OscTilt.lintegral_indicator_le_survSet`). -/
theorem lintegral_oscTilt_closed_le_of
    (hOT : ∀ (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
      (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
        (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
        (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
        (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
        (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
        (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
        (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
        (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
        ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
              ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P)
    {γ : ℝ} (hγ : 0 < γ) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
    {l c : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (b t : ℝ) (x : Rd d) (f : ℝ → ℝ), 0 ≤ t → Measurable f → (∀ y, 0 < f y) →
        (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
        ∫⁻ ω in {ω | ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ height P W γ b u x ω}, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2) *
            f (height P W γ b t x ω)) * oscExp P W l V₀ t x ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ w in Killed.survSet (b + A) 0 t.toNNReal,
            ENNReal.ofReal (f (b + w t.toNNReal)) ∂BouRabeeGwynne.realWienerLaw := by
  set K : Set (Rd d) := closure (insert 0 V₀) with hKdef
  have hKb : Bornology.IsBounded K := (hV₀.insert 0).closure
  have hKc : IsCompact K := (hV₀.insert 0).isCompact_closure
  have hVK : V₀ ⊆ K := (subset_insert 0 V₀).trans subset_closure
  have h0K : (0 : Rd d) ∈ K := subset_closure (mem_insert 0 V₀)
  obtain ⟨Cc, M₀, hCc0, hM₀0, hoh⟩ := oscillation_hypotheses hγ.le hKb
  obtain ⟨A₀, C₀, hA₀, hC₀, hmain⟩ := hOT 1 (fun _ => K) (fun _ => hKc) 1 0 Cc M₀ one_pos
    (lam := l + 1) (c := c + 1) (by linarith) (by linarith)
  refine ⟨A₀ + 1, max C₀ 1, by linarith, le_trans zero_le_one (le_max_right _ _), ?_⟩
  intro Ω _ P W hW b t x f ht hf hfpos hflip
  have hP := hW.isProbabilityMeasure
  have hX0 : ∀ y ω, bandField P W 0 y ω = 0 := fun y ω =>
    ConformalDimension.Chaos.bandField_of_nonpos (le_refl (0 : ℝ)) y ω
  -- `b < 0`: the closed survival event is empty
  rcases lt_or_ge b 0 with hb | hb
  · have hempty : {ω | ∀ u ∈ Icc (0 : ℝ) t, 0 ≤ height P W γ b u x ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      refine ⟨0, ⟨le_rfl, ht⟩, ?_⟩
      simp only [height, mul_zero, add_zero, hX0, sub_zero]
      linarith
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
    positivity
  have hW1 : ∫⁻ w in Killed.survSet (b + (A₀ + 1)) 0 t.toNNReal, ENNReal.ofReal (f (b + w t.toNNReal))
      ∂BouRabeeGwynne.realWienerLaw ≤ ENNReal.ofReal (max C₀ 1) *
        ∫⁻ w in Killed.survSet (b + (A₀ + 1)) 0 t.toNNReal, ENNReal.ofReal (f (b + w t.toNNReal))
          ∂BouRabeeGwynne.realWienerLaw := by
    conv_lhs => rw [← one_mul (∫⁻ _ in _, _ ∂_)]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  rcases ht.eq_or_lt with ht0 | ht0
  · -- `t = 0`: the left side is at most `f(b)`
    subst ht0
    have hle : ∫⁻ ω in {ω | ∀ u ∈ Icc (0 : ℝ) 0, 0 ≤ height P W γ b u x ω},
        ENNReal.ofReal (Real.exp (γ * bandField P W 0 x ω - γ ^ 2 * 0 / 2) *
        f (height P W γ b 0 x ω)) * oscExp P W l V₀ 0 x ω ∂P ≤ ENNReal.ofReal (f b) := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (γ * bandField P W 0 x ω - γ ^ 2 * 0 / 2) *
            f (height P W γ b 0 x ω)) * oscExp P W l V₀ 0 x ω ∂P ≤ ∫⁻ _ω, ENNReal.ofReal (f b) ∂P := by
            refine lintegral_mono fun ω => ?_
            have hosc : oscExp P W l V₀ 0 x ω ≤ 1 := by
              refine iSup₂_le fun v _ => ?_
              simp [hX0]
            have e : ENNReal.ofReal (Real.exp (γ * bandField P W 0 x ω - γ ^ 2 * 0 / 2) *
                f (height P W γ b 0 x ω)) = ENNReal.ofReal (f b) := by
              simp [height, hX0]
            rw [e]
            calc ENNReal.ofReal (f b) * oscExp P W l V₀ 0 x ω ≤ ENNReal.ofReal (f b) * 1 :=
                  mul_le_mul' le_rfl hosc
              _ = ENNReal.ofReal (f b) := mul_one _
        _ = ENNReal.ofReal (f b) := by rw [lintegral_const, measure_univ, mul_one]
    refine hle.trans (le_trans ?_ hW1)
    refine le_trans ?_ (lintegral_indicator_le_survSet hW x (0 : ℝ).toNNReal b A₀ hf)
    have hall : ∀ ω, ω ∈ {ω | ∀ s ≤ (0 : ℝ).toNNReal, -A₀ ≤ b + 1 * (-bandField P W s x ω) + 0 * s} := by
      intro ω s hs
      rw [Real.toNNReal_zero, nonpos_iff_eq_zero] at hs
      subst hs
      simp only [NNReal.coe_zero, hX0, neg_zero, mul_zero, add_zero]
      linarith
    rw [lintegral_congr fun ω => indicator_of_mem (hall ω) _]
    simp only [Real.toNNReal_zero, NNReal.coe_zero, hX0, neg_zero, mul_zero, add_zero]
    rw [lintegral_const, measure_univ, mul_one]
  -- `t > 0`: tilt, then OT
  have hT : 0 < t.toNNReal := Real.toNNReal_pos.2 ht0
  have hTt : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal t ht
  refine (lintegral_tilt_le hW γ ht b x hf l hVK (measurableSet_closedAlive γ b t x) fun ω hω => hω).trans ?_
  obtain ⟨hBM, hGP, hmean, hcont, hincr, hcross, hmK⟩ := hoh P W hW t x ht
  have hOTapp := hmain P (fun s ω => -bandField P W s x ω)
    (fun _ z ω => bandField P W t (x + Real.exp (-t) • z) ω - bandField P W t x ω)
    (fun _ z => γ * (bandG t (Real.exp (-t) • z) - t)) (fun _ => 0) f b t.toNNReal hb hT hBM hGP
    (fun _ z => hmean z) (fun _ ω => (hcont ω).continuousOn) (fun _ => h0K) (fun _ z w _ _ => hincr z w)
    (fun _ z w s _ _ hs => hcross z w s (by rw [← hTt]; exact_mod_cast hs))
    (fun _ => by simp only [smul_zero, add_zero, sub_self]; simp [hCc0])
    (fun _ s _ => by simp only [smul_zero, add_zero, sub_self, mul_zero, integral_zero, abs_zero]; exact hCc0)
    (fun _ z hz => hmK z hz) hfpos (fun y y' => (hflip y y').trans (by nlinarith [abs_nonneg (y - y')]))
  refine le_trans ?_ ((hOTapp.trans (mul_le_mul' le_rfl
    (lintegral_indicator_le_survSet hW x t.toNNReal b A₀ hf))).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_max_left _ _)) le_rfl))
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ) t, bandField P W s x ω ≤ b}
  · have hmem : ω ∈ {ω | ∀ s ≤ t.toNNReal, 0 ≤ b + 1 * (-bandField P W s x ω) + 0 * s} := by
      intro s hs
      have hs' : (s : ℝ) ≤ t := by rw [← hTt]; exact_mod_cast hs
      have := hω s ⟨s.2, hs'⟩
      linarith
    rw [indicator_of_mem hω, indicator_of_mem hmem, Fin.prod_univ_one, mul_comm, hTt]
    simp only [one_mul, zero_mul, add_zero, ← sub_eq_add_neg]
    refine mul_le_mul' (iSup₂_mono fun z _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [indicator_of_notMem hω]
    positivity

set_option linter.unusedVariables false in
/-- **`eq6.3#apply-6.2`** in MK-B's band-field form `lintegral_oscTilt_killed_le` (`planning/drafts/PLAN-MK/SigsB.lean`,
statement unchanged, strict survival event `alive`), conditional on OT's headline `hOT` (plan rule D-6). -/
theorem lintegral_oscTilt_killed_le_of
    (hOT : ∀ (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
      (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
        (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
        (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
        (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
        (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
        (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
        (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
        (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
        ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
              ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P)
    {γ : ℝ} (hγ : 0 < γ) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
    {l c : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (b t : ℝ) (x : Rd d) (f : ℝ → ℝ), 0 ≤ t → Measurable f → (∀ y, 0 < f y) →
        (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
        ∫⁻ ω in alive P W γ b t x, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2) *
            f (height P W γ b t x ω)) * oscExp P W l V₀ t x ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ w in Killed.survSet (b + A) 0 t.toNNReal,
            ENNReal.ofReal (f (b + w t.toNNReal)) ∂BouRabeeGwynne.realWienerLaw := by
  obtain ⟨A, C, hA, hC, hcl⟩ := lintegral_oscTilt_closed_le_of hOT hγ hV₀ hl hc
  refine ⟨A, C, hA, hC, ?_⟩
  intro Ω _ P W hW b t x f ht hf hfpos hflip
  refine le_trans (lintegral_mono_set fun ω hω u hu => (hω u hu).le) (hcl P W hW b t x f ht hf hfpos hflip)

end CriticalCase.MK.Crit
