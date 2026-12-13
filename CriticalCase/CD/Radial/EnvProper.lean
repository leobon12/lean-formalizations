import ConformalDimension.Main.EnvProper
import ConformalDimension.Inputs.MetricTails
import ConformalDimension.Field.FieldShift
import ConformalDimension.Marks.EnvMoments
import ConformalDimension.Radial.FreshStartDoob
import CriticalCase.CD.Radial.CritLaw
import CriticalCase.Prob.LaplaceFwdY

/-!
# RCP: properness of the critical environment metric at `a = 0` (packet P-CD-RCP)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, §5.1 (l. 833–835: "At infinity, forward Brownian motion with
drift `a ≥ 0` and the lower envelope show properness"); blueprint `blueprint/CD-R.md` §R13; graph node
`cd.s5.1.root-completion#properness-at-infinity`; subcritical template ConformalDimension `Main/EnvProper.lean`
(`envMetric_proper`, `le_weylScale_of_sphere`).

At `a = 0` the subcritical route fails: it needs the drift `Q − γ > 0` of the sphere averages
(`proper_exists_large_step`), and at `γ = Q = √(2d)` the logarithmic weight `−γ log|·|` cancels the scaling exponent
`ξQ` exactly. We prove instead (**route**, SIMPLER than CD-R R13's strong-Markov argument, see the report):

* **Scaling identity** (`ae_dist_exp_smul`): under `P₀ = envLaw₀ d 0 μ_G` with `h = envField 0`, for every fixed `s`,
  a.s. `D_h(e^s u, e^s v) = e^{ξ(Qs + w(s))} D_{h∘θ_s}(u, v)` (coordinate change (IV), the field shift (3.8) at `a = 0`
  (`Field.envH_envFlow`), Weyl scaling by a constant), and `θ_s` preserves `P₀` (`measurePreserving_envFlow`).
* **Polynomial lower tail at unit scale** (`exists_measure_not_sphere_lt_le`): `P₀[∃ |u| = 1, D_h(0, u) ≤ c] ≤ K c`
  for `0 < c ≤ 1`, from the crossing lower tail of `MetricTails` (`across_lower`, every power, valid for every `Q ≥ 0`)
  and the exponential moments of the sphere average `h₁(0)` (`Marks.lintegral_exp_abs_sphereAvg_envField_lt_top`).
* **Recurrence on a grid** (`measure_bad_le`): on the grid `k/n`, `k ≤ n⁵`, a union bound over the `n⁵ + 1` shifted
  copies of the unit-scale event, the reflection bound `W(max_{[0,n⁴]} w < n + 1) ≤ 2(n+1)/√(2πn⁴)` (R1's
  `CriticalCase.Prob.measure_lt_killTime_le`) and the Doob bound for the increments on the grid cells
  (`driftBMLaw_exists_mul_ge_le`). The total `4/n + (n⁵ + 1)(e^{−n/2} + K M e^{−ξn})` tends to `0`, so a.s. for every
  `M` some sphere `∂B(0, e^s)` is at `D_h`-distance `> M e^{ξQs}` (`ae_sphere_growth_crit`). No strong Markov property
  and no independence are used.
* **Properness** (`ae_properSpace_addFun_crit`): as in the template, the exit bound `le_weylScale_of_sphere` makes
  `D_{h+g}` coercive for every continuous `g ≥ C − Q log max(|·|, 1)` (`properSpace_of_weylScale_growth_real`).
* **Transfer to `P_* = critLaw`** (`ae_properSpace_limMetric_of_map`): through any map `β` with `P_* ∘ β⁻¹ = P₀`
  (R12a's headline for the Brownian part map), and the cut-off weight at level `0` is `≥ C − Q log max(|·|, 1)` on
  `critGood` (`exists_le_critCut`; the radial correction `P(2u⁻)` vanishes for `|z| > 2`, `projP_twoMinU_eq_zero`).

**Early start** (plan rule D-6, ruling CR16). R12a (owner of `brownianPart`, `radCorr`, `critCutW`, `envMetricCrit`)
has not landed, so these names do not exist yet. `envMetricCrit_proper_of` states the headline with the four
definitions unfolded verbatim from `planning/drafts/PLAN-CD/ProbeR.lean` (the precedent of R9's `envelope_crit_of`),
and its only extra hypothesis `hR12a` is R12a's headline `map_brownianPart_critLaw`, verbatim, with `brownianPart`
unfolded. The predecessors R2d and R9 are not needed (report). It closes no node.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

namespace EnvProper

variable {d : ℕ}

/-! ### Generic measure facts -/

section Generic

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Preimages under a measure-preserving self-map: `μ(f⁻¹ S) ≤ μ S` for every set `S`. -/
theorem measure_preimage_le_of_map_eq {μ : Measure α} {f : α → α} (hf : Measurable f) (h : μ.map f = μ)
    (S : Set α) : μ (f ⁻¹' S) ≤ μ S :=
  (Measure.le_map_apply hf.aemeasurable S).trans_eq (by rw [h])

/-- Almost sure properties transfer along a measure-preserving self-map. -/
theorem ae_comp_of_map_eq {μ : Measure α} {f : α → α} (hf : Measurable f) (h : μ.map f = μ) {p : α → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, p (f x) :=
  ae_of_ae_map hf.aemeasurable (by rwa [h])

end Generic

/-! ### Deterministic part -/

/-- In a length metric, every point of the unit sphere is at distance at least the crossing distance of the annulus
`{1/2 ≤ |x| ≤ 1}` from the origin. -/
theorem acrossDist_le_dist_of_isLength (D : ContMetric d) (hL : D.IsLength) {u : Rd d} (hu : ‖u‖ = 1) :
    acrossDist D 0 (1 / 2) 1 ≤ ENNReal.ofReal (D.1 (0, u)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨γ, hγ⟩ := hL (D.pt 0) (D.pt u) ε hε'
  have hcont : ContinuousOn (fun t : ℝ => ‖D.unpt (γ.extend t)‖) (Icc 0 1) :=
    ((D.continuous_unpt.comp γ.continuous_extend).norm).continuousOn
  have h0 : ‖D.unpt (γ.extend 0)‖ = 0 := by
    rw [Path.extend_zero]; simp only [D.unpt_pt, norm_zero]
  have h1 : ‖D.unpt (γ.extend 1)‖ = 1 := by
    rw [Path.extend_one, D.unpt_pt, hu]
  obtain ⟨t, ht, htR⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont
    (show (1 / 2 : ℝ) ∈ Icc (‖D.unpt (γ.extend 0)‖) (‖D.unpt (γ.extend 1)‖) by
      rw [h0, h1]; constructor <;> norm_num)
  set v : Rd d := D.unpt (γ.extend t)
  have hv : v ∈ Metric.sphere (0 : Rd d) (1 / 2) := by
    rw [mem_sphere, dist_zero_right]; exact htR
  have hu' : u ∈ Metric.sphere (0 : Rd d) 1 := by
    rw [mem_sphere, dist_zero_right]; exact hu
  have hacross : acrossDist D 0 (1 / 2) 1 ≤ ENNReal.ofReal (D.1 (v, u)) :=
    (iInf₂_le v hv).trans (iInf₂_le u hu')
  have hdist : ENNReal.ofReal (D.1 (v, u)) ≤ pathLength γ := by
    rw [← D.edist_pt]
    calc edist (D.pt v) (D.pt u) = edist (γ.extend t) (γ.extend 1) := by
          rw [Path.extend_one]; rfl
      _ ≤ curveLength γ.extend t 1 := edist_le_curveLength γ.extend ht.2
      _ ≤ pathLength γ := curveLength_mono γ.extend ht.1 le_rfl
  calc acrossDist D 0 (1 / 2) 1 ≤ pathLength γ := hacross.trans hdist
    _ ≤ edist (D.pt 0) (D.pt u) + ENNReal.ofReal ε := hγ
    _ = ENNReal.ofReal (D.1 (0, u)) + ε := by rw [D.edist_pt, ENNReal.ofReal_coe_nnreal]

/-- **Properness of a Weyl scaling from sphere growth, real scales** (the template's
`properSpace_of_weylScale_growth` with real `s ≥ 0` instead of integer `n`). -/
theorem properSpace_of_weylScale_growth_real {D₀ D' : ContMetric d} (hL : D₀.IsLength) {ξ γ C : ℝ}
    {g : C(Rd d, ℝ)} (hW : ∀ z w : Rd d, weylScale ξ g D₀ z w = ENNReal.ofReal (D'.1 (z, w)))
    (hg : ∀ s : ℝ, 0 ≤ s → ∀ x : Rd d, ‖x‖ < Real.exp s → C - ξ * γ * s ≤ ξ * g x)
    (hgrow : ∀ M : ℝ, ∃ s : ℝ, 0 ≤ s ∧
      ∀ v : Rd d, ‖v‖ = Real.exp s → M * Real.exp (ξ * γ * s) < D₀.1 (0, v)) :
    ProperSpace D'.Space := by
  refine Hull.properSpace_of_coercive D' fun K => ?_
  obtain ⟨s, hs, hn⟩ := hgrow ((|K| + 1) * Real.exp (-C))
  refine ⟨Real.exp s, fun z hz => ?_⟩
  have hle := le_weylScale_of_sphere hL (Real.exp_pos _) hn (hg s hs) hz
  rw [hW, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hle
  have h1 : Real.exp (C - ξ * γ * s) * Real.exp (-C) * Real.exp (ξ * γ * s) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show C - ξ * γ * s + -C + ξ * γ * s = 0 by ring, Real.exp_zero]
  have hval : Real.exp (C - ξ * γ * s) * ((|K| + 1) * Real.exp (-C) * Real.exp (ξ * γ * s)) = |K| + 1 := by
    linear_combination (|K| + 1) * h1
  rw [hval] at hle
  have hD' := (ENNReal.ofReal_le_ofReal_iff (D'.nonneg 0 z)).1 hle
  linarith [le_abs_self K]

/-- A continuous function bounded below by `c − γ log|z|` outside a ball is bounded below by `C − γ log max(|·|, 1)`. -/
theorem exists_le_logWeight_of_far (g : C(Rd d, ℝ)) {γ R c : ℝ} (hγ : 0 ≤ γ) (hR : 1 ≤ R)
    (hfar : ∀ z : Rd d, R < ‖z‖ → c - γ * Real.log ‖z‖ ≤ g z) :
    ∃ C : ℝ, ∀ x : Rd d, C - γ * Real.log (max ‖x‖ 1) ≤ g x := by
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : Rd d) R).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith)⟩ g.continuous.continuousOn
  refine ⟨min (g x₀) c, fun x => ?_⟩
  have hlog : 0 ≤ Real.log (max ‖x‖ 1) := Real.log_nonneg (le_max_right _ _)
  by_cases hx : ‖x‖ ≤ R
  · have hgx : g x₀ ≤ g x := hx₀ (mem_closedBall_zero_iff.2 hx)
    nlinarith [min_le_left (g x₀) c]
  · push Not at hx
    have hmax : max ‖x‖ 1 = ‖x‖ := max_eq_left (by linarith)
    rw [hmax]
    linarith [hfar x hx, min_le_right (g x₀) c]

/-! ### The field at `a = 0` -/

variable [NeZero d]

theorem envField_zero_eq_envH {ω : envSpace d} (hω : ω ∈ goodSet d 0) :
    Field.envField 0 ω = Field.envH 0 0 ω := by
  rw [Field.envH_eq 0 hω]
  simp [addConst_zero]

/-- **(3.8) at `a = 0`**: `h(ω)(e^s ·) = h(θ_s ω) + w(s)` on `Ω_good`. -/
theorem distDilate_envField_zero {ω : envSpace d} (hω : ω ∈ goodSet d 0) (s : ℝ) :
    distDilate s (Field.envField 0 ω) = addConst (Field.envField 0 (envFlow s ω)) (ω.1 s) := by
  rw [envField_zero_eq_envH hω, envField_zero_eq_envH (envFlow_mem_goodSet hω s), Field.envH_envFlow 0 s hω,
    addConst_addConst]
  simp [addConst_zero]

/-- `P₀ = envLaw₀ d 0 μ_G` with the residual law. -/
abbrev P₀ (d : ℕ) [NeZero d] : Measure (envSpace d) := envLaw₀ d 0 (Field.residualLaw d)

theorem map_envFlow_P₀ (s : ℝ) : (P₀ d).map (envFlow s) = P₀ d :=
  map_envFlow_envLaw₀ Field.isDilationInvariant_residualLaw s

/-- **Scaling identity**: for fixed `s`, `P₀`-a.s. `D_h(e^s u, e^s v) = e^{ξ(Qs + w(s))} D_{h∘θ_s}(u, v)`. -/
theorem ae_dist_exp_smul {ξ Q : ℝ} {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) (s : ℝ) :
    ∀ᵐ ω ∂(P₀ d), ∀ u v : Rd d,
      (D (Field.envField 0 ω)).1 (Real.exp s • u, Real.exp s • v) =
        Real.exp (ξ * (Q * s + ω.1 s)) * (D (Field.envField 0 (envFlow s ω))).1 (u, v) := by
  have hh := Field.isWholeSpaceLGF_envField (d := d) 0
  have hcoord := hD.coord (P₀ d) _ hh.isLGFPlusCont (Real.exp s) (Real.exp_pos s) 0
  have hW := ae_comp_of_map_eq (measurable_envFlow_const s) (map_envFlow_P₀ s)
    (hD.weyl (P₀ d) _ hh.isLGFPlusCont)
  have hL := ae_comp_of_map_eq (measurable_envFlow_const s) (map_envFlow_P₀ s)
    (hD.length (P₀ d) _ hh.isLGFPlusCont)
  filter_upwards [hcoord, ae_goodSet 0 _, hW, hL] with ω hc hg hW' hL' u v
  have e1 := hc u v
  simp only [add_zero] at e1
  rw [e1, Real.log_exp]
  have e2 : affineComp (Real.exp s) 0 (Field.envField 0 ω) = distDilate s (Field.envField 0 ω) := rfl
  rw [e2, distDilate_envField_zero hg s, addConst_addConst, ← addFun_const]
  have h1 := hW' (ContinuousMap.const (Rd d) (ω.1 s + Q * s)) u v
  rw [weylScale_const_of_isLength hL'] at h1
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.exp_pos _).le ((D _).nonneg u v))
    ((D _).nonneg u v)).1 h1
  rw [← h2, show ω.1 s + Q * s = Q * s + ω.1 s by ring]

/-- **Polynomial lower tail of the distance to the unit sphere** (any `Q ≥ 0`): `P₀[∃ |u| = 1, D_h(0,u) ≤ c] ≤ K c`. -/
theorem exists_measure_not_sphere_lt_le (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      P₀ d {ω | ¬ ∀ u : Rd d, ‖u‖ = 1 → c < (D (Field.envField 0 ω)).1 (0, u)} ≤ ENNReal.ofReal (K * c) := by
  have hh := Field.isWholeSpaceLGF_envField (d := d) 0
  obtain ⟨C, hC⟩ := (strong_metricTails_of_nonneg hd hξ hQ hD).across_lower (1 / 2) 1 (by norm_num) (by norm_num)
    2 two_pos
  set X : envSpace d → ℝ := fun ω => sphereAvg (Field.envField 0 ω) 1 0 with hXdef
  set F : envSpace d → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp ((2 * ξ) * |X ω|)) with hFdef
  have hFm : Measurable F :=
    (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_sphereAvg_left 1 0).comp (Field.measurable_envField 0)).abs)).ennreal_ofReal
  have hE : ∫⁻ ω, F ω ∂(P₀ d) < ⊤ := Marks.lintegral_exp_abs_sphereAvg_envField_lt_top hd 0 (2 * ξ)
  set E : ℝ := (∫⁻ ω, F ω ∂(P₀ d)).toReal with hEdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  refine ⟨max C 0 + E, add_nonneg (le_max_right _ _) hE0, fun c hc hc1 => ?_⟩
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsc1 : Real.sqrt c ≤ 1 := Real.sqrt_le_one.mpr hc1
  set A : ℝ := (Real.sqrt c)⁻¹ with hAdef
  have hA1 : 1 ≤ A := one_le_inv₀ hsc |>.2 hsc1
  have hS1 := hC (P₀ d) _ hh 1 one_pos 0 A hA1
  set S1 : Set (envSpace d) := {ω | acrossDist (D (Field.envField 0 ω)) 0 (1 / 2 * 1) (1 * 1) <
    ENNReal.ofReal (A⁻¹ * sNorm ξ Q (Field.envField 0 ω) 1 0)} with hS1def
  set S2 : Set (envSpace d) := {ω | ENNReal.ofReal c⁻¹ ≤ F ω} with hS2def
  set S3 : Set (envSpace d) := {ω | ¬ (D (Field.envField 0 ω)).IsLength} with hS3def
  have hS3 : P₀ d S3 = 0 := ae_iff.1 (hD.length (P₀ d) _ hh.isLGFPlusCont)
  have hS2 : P₀ d S2 ≤ ENNReal.ofReal E * ENNReal.ofReal c := by
    have hne : ENNReal.ofReal c⁻¹ ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact inv_pos.2 hc
    refine (meas_ge_le_lintegral_div hFm.aemeasurable hne ENNReal.ofReal_ne_top).trans_eq ?_
    rw [hEdef, ENNReal.ofReal_toReal hE.ne, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hc), inv_inv]
  have hApow : A ^ (-(2 : ℝ)) = c := by
    rw [hAdef, Real.rpow_neg (inv_nonneg.2 hsc.le), Real.inv_rpow hsc.le, inv_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hc.le]
  have hsub : {ω | ¬ ∀ u : Rd d, ‖u‖ = 1 → c < (D (Field.envField 0 ω)).1 (0, u)} ⊆ S1 ∪ S2 ∪ S3 := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have hL : (D (Field.envField 0 ω)).IsLength := not_not.1 h3
    simp only [mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨u, hu, hDu⟩ := hω
    have hac : acrossDist (D (Field.envField 0 ω)) 0 (1 / 2 * 1) (1 * 1) ≤ ENNReal.ofReal c := by
      rw [mul_one, mul_one]
      exact (acrossDist_le_dist_of_isLength _ hL hu).trans (ENNReal.ofReal_le_ofReal hDu)
    have h1' : ENNReal.ofReal (A⁻¹ * sNorm ξ Q (Field.envField 0 ω) 1 0) ≤ ENNReal.ofReal c :=
      (not_lt.1 h1).trans hac
    have hsn : sNorm ξ Q (Field.envField 0 ω) 1 0 = Real.exp (ξ * X ω) := by
      simp only [sNorm, Real.one_rpow, one_mul, hXdef]
    rw [ENNReal.ofReal_le_ofReal_iff hc.le, hsn, hAdef, inv_inv] at h1'
    -- `√c e^{ξX} ≤ c` ⇒ `e^{ξX} ≤ √c`
    have hcs : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.le).symm
    have hexp : Real.exp (ξ * X ω) ≤ Real.sqrt c := by
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_left hlt hsc
      linarith
    have hlogle : ξ * X ω ≤ Real.log (Real.sqrt c) := by
      rw [← Real.exp_le_exp, Real.exp_log hsc]; exact hexp
    have hlogsq : Real.log (Real.sqrt c) = Real.log c / 2 := by
      rw [Real.log_sqrt hc.le]
    have hkey : Real.log c⁻¹ ≤ (2 * ξ) * |X ω| := by
      rw [Real.log_inv]
      have := neg_abs_le (X ω)
      nlinarith
    apply h2
    show ENNReal.ofReal c⁻¹ ≤ ENNReal.ofReal (Real.exp ((2 * ξ) * |X ω|))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log (inv_pos.2 hc)]
    exact Real.exp_le_exp.2 hkey
  calc P₀ d {ω | ¬ ∀ u : Rd d, ‖u‖ = 1 → c < (D (Field.envField 0 ω)).1 (0, u)}
      ≤ P₀ d (S1 ∪ S2 ∪ S3) := measure_mono hsub
    _ ≤ P₀ d S1 + P₀ d S2 + P₀ d S3 :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C * c) + ENNReal.ofReal E * ENNReal.ofReal c + 0 := by
        gcongr
        · rw [← hApow]; exact hS1
        · exact hS3.le
    _ ≤ ENNReal.ofReal (max C 0 * c) + ENNReal.ofReal (E * c) := by
        rw [add_zero, ENNReal.ofReal_mul hE0]
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal ((max C 0 + E) * c) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hc.le) (mul_nonneg hE0 hc.le), add_mul]

/-! ### Brownian bounds under `P₀` -/

/-- **Reflection** (R1): `P₀[w < y on [0, T]] ≤ 2y/√(2πT)`. -/
theorem measure_forall_lt_le {y : ℝ} (hy : 0 < y) {T : ℝ≥0} (hT : 0 < T) :
    P₀ d {ω | ∀ s ∈ Icc (0 : ℝ) T, ω.1 s < y} ≤ ENNReal.ofReal ((√(2 * Real.pi * T))⁻¹ * (2 * y)) := by
  set F : envSpace d → C(ℝ≥0, ℝ) := fun ω => LBMHigherDim.DMS.negPath (fwdPath ω.1) with hFdef
  have hF1 : Measurable fun ω : envSpace d => fwdPath ω.1 := measurable_fwdPath.comp measurable_fst
  have hFm : Measurable F := LBMHigherDim.DMS.measurable_negPath.comp hF1
  have hmap : (P₀ d).map F = BouRabeeGwynne.realWienerLaw := by
    rw [show F = LBMHigherDim.DMS.negPath ∘ (fun ω : envSpace d => fwdPath ω.1) from rfl,
      ← Measure.map_map LBMHigherDim.DMS.measurable_negPath hF1, map_fwdPath_envLaw₀,
      CriticalCase.Prob.driftBMLaw_zero_zero, LBMHigherDim.DMS.map_negPath_realWienerLaw]
  have hsub : {ω : envSpace d | ∀ s ∈ Icc (0 : ℝ) T, ω.1 s < y} ⊆
      F ⁻¹' {w | (T : ℝ≥0∞) < MinkowskiContent.Killed.killTime y w} := by
    intro ω hω
    simp only [mem_preimage, mem_ofPred_eq]
    rw [MinkowskiContent.Killed.lt_killTime_iff]
    intro u hu
    have h := hω u ⟨u.2, by exact_mod_cast hu⟩
    show -y < -(ω.1 u)
    linarith
  calc P₀ d {ω | ∀ s ∈ Icc (0 : ℝ) T, ω.1 s < y}
      ≤ P₀ d (F ⁻¹' {w | (T : ℝ≥0∞) < MinkowskiContent.Killed.killTime y w}) := measure_mono hsub
    _ ≤ ((P₀ d).map F) {w | (T : ℝ≥0∞) < MinkowskiContent.Killed.killTime y w} :=
        Measure.le_map_apply hFm.aemeasurable _
    _ = BouRabeeGwynne.realWienerLaw {w | (T : ℝ≥0∞) < MinkowskiContent.Killed.killTime y w} := by rw [hmap]
    _ ≤ _ := CriticalCase.Prob.measure_lt_killTime_le hy hT

/-- **Doob** (B3.2 at `a = 0`): `P₀[∃ r ∈ [0, δ], w(r) ≥ z] ≤ e^{λ²δ/2 − λz}` for `λ ≥ 0`. -/
theorem measure_exists_ge_le {δ : ℝ≥0} {lam z : ℝ} (hlam : 0 ≤ lam) :
    P₀ d {ω | ∃ r ∈ Icc (0 : ℝ) δ, z ≤ ω.1 r} ≤ ENNReal.ofReal (Real.exp (lam ^ 2 / 2 * δ - lam * z)) := by
  have hFm : Measurable fun ω : envSpace d => fwdPath ω.1 := measurable_fwdPath.comp measurable_fst
  have hsub : {ω : envSpace d | ∃ r ∈ Icc (0 : ℝ) δ, z ≤ ω.1 r} ⊆
      (fun ω : envSpace d => fwdPath ω.1) ⁻¹' {V | ∃ r ≤ δ, lam * z ≤ lam * V r} := by
    rintro ω ⟨r, ⟨hr0, hr⟩, hz⟩
    exact ⟨⟨r, hr0⟩, by exact_mod_cast hr, mul_le_mul_of_nonneg_left hz hlam⟩
  have hrate : max (expRate 0 lam) 0 = lam ^ 2 / 2 := by
    unfold expRate; rw [mul_zero, zero_add]; exact max_eq_left (by positivity)
  calc P₀ d {ω | ∃ r ∈ Icc (0 : ℝ) δ, z ≤ ω.1 r}
      ≤ P₀ d ((fun ω : envSpace d => fwdPath ω.1) ⁻¹' {V | ∃ r ≤ δ, lam * z ≤ lam * V r}) := measure_mono hsub
    _ ≤ ((P₀ d).map fun ω : envSpace d => fwdPath ω.1) {V | ∃ r ≤ δ, lam * z ≤ lam * V r} :=
        Measure.le_map_apply hFm.aemeasurable _
    _ = LBMHigherDim.driftBMLaw 0 0 {V | ∃ r ≤ δ, lam * z ≤ lam * V r} := by rw [map_fwdPath_envLaw₀]
    _ ≤ _ := by
        refine (driftBMLaw_exists_mul_ge_le 0 lam δ (lam * z)).trans_eq ?_
        rw [hrate]

/-! ### Sphere growth at `γ = Q` -/

/-- `(n⁵ + 1) e^{−an} → 0`. -/
theorem tendsto_pow_five_mul_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 5 + 1) * Real.exp (-(a * n))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h1 : Tendsto (fun n : ℕ => (a * n) ^ 5 * Real.exp (-(a * n))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp hlin
  have h2 : Tendsto (fun n : ℕ => Real.exp (-(a * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have h3 := (h1.const_mul (a ^ 5)⁻¹).add h2
  simp only [mul_zero, add_zero] at h3
  refine h3.congr fun n => ?_
  have ha5 : a ^ 5 ≠ 0 := pow_ne_zero 5 ha.ne'
  field_simp

/-- **The bad event at grid level `n`**: if no sphere `∂B(0, e^s)`, `s ≥ 0`, is at distance `> M e^{ξQs}`, then
either the scaling identity fails at a grid point `k/n`, or `w < n + 1` on `[0, n⁴]`, or some grid cell
`[k/n, (k+1)/n]`, `k ≤ n⁵`, has an increment `≥ 1`, or the unit-scale event fails at some `θ_{k/n} ω`. -/
theorem measure_bad_le {ξ Q : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ c : ℝ, 0 < c → c ≤ 1 →
      P₀ d {ω | ¬ ∀ u : Rd d, ‖u‖ = 1 → c < (D (Field.envField 0 ω)).1 (0, u)} ≤ ENNReal.ofReal (K * c))
    {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) (hc : M * Real.exp (-(ξ * n)) ≤ 1) :
    P₀ d {ω | ¬ ∃ s : ℝ, 0 ≤ s ∧ ∀ v : Rd d, ‖v‖ = Real.exp s →
        M * Real.exp (ξ * Q * s) < (D (Field.envField 0 ω)).1 (0, v)} ≤
      ENNReal.ofReal (4 / n + ((n : ℝ) ^ 5 + 1) * Real.exp (-((1 / 2 : ℝ) * n)) +
        K * M * (((n : ℝ) ^ 5 + 1) * Real.exp (-(ξ * n)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := M * Real.exp (-(ξ * n)) with hcdef
  have hc0 : 0 < c := mul_pos hM (Real.exp_pos _)
  set T : ℝ≥0 := (n : ℝ≥0) ^ 4 with hTdef
  have hT : 0 < T := pow_pos (by exact_mod_cast hn) 4
  have hTr : (T : ℝ) = (n : ℝ) ^ 4 := by rw [hTdef]; push_cast; ring
  set δ : ℝ≥0 := (n : ℝ≥0)⁻¹ with hδdef
  have hδr : (δ : ℝ) = 1 / n := by rw [hδdef, NNReal.coe_inv, NNReal.coe_natCast, one_div]
  set N : ℕ := n ^ 5 + 1 with hNdef
  set Null : Set (envSpace d) := {ω | ¬ ∀ k : ℕ, ∀ u v : Rd d,
      (D (Field.envField 0 ω)).1 (Real.exp ((k : ℝ) / n) • u, Real.exp ((k : ℝ) / n) • v) =
        Real.exp (ξ * (Q * ((k : ℝ) / n) + ω.1 ((k : ℝ) / n))) *
          (D (Field.envField 0 (envFlow ((k : ℝ) / n) ω))).1 (u, v)} with hNulldef
  have hNull : P₀ d Null = 0 := ae_iff.1 (ae_all_iff.2 fun k => ae_dist_exp_smul hD ((k : ℝ) / n))
  set A1 : Set (envSpace d) := {ω | ∀ s ∈ Icc (0 : ℝ) T, ω.1 s < n + 1} with hA1def
  set B2 : Set (envSpace d) := {ω | ∃ r ∈ Icc (0 : ℝ) δ, 1 ≤ ω.1 r} with hB2def
  set B3 : Set (envSpace d) := {ω | ¬ ∀ u : Rd d, ‖u‖ = 1 → c < (D (Field.envField 0 ω)).1 (0, u)} with hB3def
  set A2 : ℕ → Set (envSpace d) := fun k => envFlow ((k : ℝ) / n) ⁻¹' B2 with hA2def
  set A3 : ℕ → Set (envSpace d) := fun k => envFlow ((k : ℝ) / n) ⁻¹' B3 with hA3def
  -- the bounds
  have hA1 : P₀ d A1 ≤ ENNReal.ofReal (4 / n) := by
    refine (measure_forall_lt_le (by positivity) hT).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : (n : ℝ) ^ 2 ≤ √(2 * Real.pi * T) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hTr]
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [pow_pos hn0 4]
    have hinv : (√(2 * Real.pi * T))⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (√(2 * Real.pi * T))⁻¹ * (2 * ((n : ℝ) + 1)) ≤ ((n : ℝ) ^ 2)⁻¹ * (2 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ ≤ 4 / n := by
          rw [show ((n : ℝ) ^ 2)⁻¹ * (2 * ((n : ℝ) + 1)) = 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 by ring,
            div_le_div_iff₀ (by positivity) hn0]
          nlinarith
  have hA2 : ∀ k, P₀ d (A2 k) ≤ ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * n))) := by
    intro k
    refine (measure_preimage_le_of_map_eq (measurable_envFlow_const _) (map_envFlow_P₀ _) B2).trans ?_
    refine (measure_exists_ge_le (δ := δ) (lam := n) (z := 1) hn0.le).trans_eq ?_
    congr 2
    rw [hδr]
    field_simp
    ring
  have hA3 : ∀ k, P₀ d (A3 k) ≤ ENNReal.ofReal (K * c) := fun k =>
    (measure_preimage_le_of_map_eq (measurable_envFlow_const _) (map_envFlow_P₀ _) B3).trans (hK c hc0 hc)
  -- the inclusion
  have hsub : {ω | ¬ ∃ s : ℝ, 0 ≤ s ∧ ∀ v : Rd d, ‖v‖ = Real.exp s →
      M * Real.exp (ξ * Q * s) < (D (Field.envField 0 ω)).1 (0, v)} ⊆
      Null ∪ A1 ∪ ⋃ k ∈ Finset.range N, (A2 k ∪ A3 k) := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨hN, h1⟩, h23⟩ := hnot
    have hN' := not_not.1 hN
    simp only [hA1def, mem_ofPred_eq, not_forall, not_lt] at h1
    obtain ⟨s, ⟨hs0, hsT⟩, hsw⟩ := h1
    rw [hTr] at hsT
    set k : ℕ := ⌊s * n⌋₊ with hkdef
    have hk1 : (k : ℝ) ≤ s * n := Nat.floor_le (by positivity)
    have hk2 : s * n < k + 1 := Nat.lt_floor_add_one _
    have hkN : k ∈ Finset.range N := by
      rw [Finset.mem_range, hNdef, Nat.lt_succ_iff]
      have : (k : ℝ) ≤ (n : ℝ) ^ 5 := hk1.trans (by nlinarith)
      exact_mod_cast this
    obtain ⟨h2, h3⟩ := h23 k hkN
    set s₀ : ℝ := (k : ℝ) / n with hs₀def
    have hs₀s : s₀ ≤ s := by rw [hs₀def, div_le_iff₀ hn0]; exact hk1
    have hss₀ : s - s₀ ≤ 1 / n := by
      have : s - s₀ = (s * n - k) / n := by rw [hs₀def]; field_simp
      rw [this, div_le_div_iff_of_pos_right hn0]; linarith
    -- the grid increment
    have hinc : ω.1 s - ω.1 s₀ < 1 := by
      by_contra hge
      push Not at hge
      refine h2 ⟨s - s₀, ⟨by linarith, by rw [hδr]; exact hss₀⟩, ?_⟩
      rw [envFlow_fst_apply, show s₀ + (s - s₀) = s by ring]
      exact hge
    have hws₀ : (n : ℝ) < ω.1 s₀ := by linarith
    have h3' : ∀ u : Rd d, ‖u‖ = 1 → c < (D (Field.envField 0 (envFlow s₀ ω))).1 (0, u) := by
      have := h3
      simp only [hA3def, hB3def, mem_preimage, mem_ofPred_eq, not_not] at this
      exact this
    apply hω
    refine ⟨s₀, by positivity, fun v hv => ?_⟩
    set u : Rd d := Real.exp (-s₀) • v with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hv, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero]
    have hvu : v = Real.exp s₀ • u := by
      rw [hudef, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have hscale := hN' k 0 u
    rw [smul_zero] at hscale
    rw [hvu, hscale]
    have hw : ξ * n ≤ ξ * ω.1 s₀ := mul_le_mul_of_nonneg_left hws₀.le hξ.le
    calc M * Real.exp (ξ * Q * s₀) ≤ Real.exp (ξ * (Q * s₀ + ω.1 s₀)) * c := by
          rw [hcdef, show Real.exp (ξ * (Q * s₀ + ω.1 s₀)) * (M * Real.exp (-(ξ * n))) =
            M * Real.exp (ξ * (Q * s₀ + ω.1 s₀) + -(ξ * n)) by rw [Real.exp_add]; ring]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM.le
      _ < Real.exp (ξ * (Q * s₀ + ω.1 s₀)) * (D (Field.envField 0 (envFlow s₀ ω))).1 (0, u) :=
          mul_lt_mul_of_pos_left (h3' u hu) (Real.exp_pos _)
  -- the sum
  calc P₀ d {ω | ¬ ∃ s : ℝ, 0 ≤ s ∧ ∀ v : Rd d, ‖v‖ = Real.exp s →
        M * Real.exp (ξ * Q * s) < (D (Field.envField 0 ω)).1 (0, v)}
      ≤ P₀ d (Null ∪ A1 ∪ ⋃ k ∈ Finset.range N, (A2 k ∪ A3 k)) := measure_mono hsub
    _ ≤ P₀ d Null + P₀ d A1 + ∑ k ∈ Finset.range N, (P₀ d (A2 k) + P₀ d (A3 k)) := by
        refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal (4 / n) + ∑ k ∈ Finset.range N,
          (ENNReal.ofReal (Real.exp (-((1 / 2 : ℝ) * n))) + ENNReal.ofReal (K * c)) := by
        rw [hNull]
        gcongr with k
        · exact hA2 k
        · exact hA3 k
    _ = ENNReal.ofReal (4 / n + ((n : ℝ) ^ 5 + 1) * Real.exp (-((1 / 2 : ℝ) * n)) +
          K * M * (((n : ℝ) ^ 5 + 1) * Real.exp (-(ξ * n)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add, hNdef,
          ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hK0 hc0.le), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        push_cast
        rw [hcdef]
        ring

/-- **Sphere growth beating `e^{ξQs}` at `γ = Q`** (replaces the template's `ae_sphere_growth`, which needs
`γ < Q`): `P₀`-a.s., for every `M` some sphere `∂B(0, e^s)`, `s ≥ 0`, is at `D_h`-distance `> M e^{ξQs}` from `0`. -/
theorem ae_sphere_growth_crit (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) :
    ∀ᵐ ω ∂(P₀ d), ∀ M : ℝ, ∃ s : ℝ, 0 ≤ s ∧
      ∀ v : Rd d, ‖v‖ = Real.exp s → M * Real.exp (ξ * Q * s) < (D (Field.envField 0 ω)).1 (0, v) := by
  obtain ⟨K, hK0, hK⟩ := exists_measure_not_sphere_lt_le hd hξ hQ hD
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂(P₀ d), ∃ s : ℝ, 0 ≤ s ∧ ∀ v : Rd d, ‖v‖ = Real.exp s →
      ((j : ℝ) + 1) * Real.exp (ξ * Q * s) < (D (Field.envField 0 ω)).1 (0, v) := by
    intro j
    set M : ℝ := (j : ℝ) + 1 with hMdef
    have hM : 0 < M := by positivity
    rw [ae_iff]
    set g : ℕ → ℝ := fun n => 4 / n + ((n : ℝ) ^ 5 + 1) * Real.exp (-((1 / 2 : ℝ) * n)) +
      K * M * (((n : ℝ) ^ 5 + 1) * Real.exp (-(ξ * n))) with hgdef
    have hg : Tendsto g atTop (𝓝 0) := by
      have h := ((tendsto_const_div_atTop_nhds_zero_nat 4).add (tendsto_pow_five_mul_exp (a := 1 / 2)
        (by norm_num))).add ((tendsto_pow_five_mul_exp hξ).const_mul (K * M))
      simpa only [add_zero, mul_zero] using h
    have hlin : Tendsto (fun n : ℕ => ξ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hξ
    have hcM : Tendsto (fun n : ℕ => M * Real.exp (-(ξ * n))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul M
      rw [mul_zero] at h
      exact h
    have hev : ∀ᶠ n : ℕ in atTop, P₀ d {ω | ¬ ∃ s : ℝ, 0 ≤ s ∧ ∀ v : Rd d, ‖v‖ = Real.exp s →
        M * Real.exp (ξ * Q * s) < (D (Field.envField 0 ω)).1 (0, v)} ≤ ENNReal.ofReal (g n) := by
      filter_upwards [hcM.eventually (eventually_le_nhds zero_lt_one), eventually_ge_atTop 1] with n hc hn
      exact measure_bad_le hξ hD hK0 hK hM hn hc
    have hlim : Tendsto (fun n => ENNReal.ofReal (g n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hg
    exact le_antisymm (ge_of_tendsto hlim hev) bot_le
  filter_upwards [ae_all_iff.2 hj] with ω hω M
  obtain ⟨s, hs, hv⟩ := hω ⌈M⌉₊
  refine ⟨s, hs, fun v hv' => lt_of_le_of_lt ?_ (hv v hv')⟩
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil M]) (Real.exp_pos _).le

/-- **Properness for logarithmically decaying weights at `γ = Q`** (any `Q ≥ 0`): `P₀`-a.s., simultaneously for
every continuous `g ≥ C − Q log max(|·|, 1)`, the metric `D(h + g)` is proper. -/
theorem ae_properSpace_addFun_crit (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) :
    ∀ᵐ ω ∂(P₀ d), ∀ g : C(Rd d, ℝ), (∃ C : ℝ, ∀ x : Rd d, C - Q * Real.log (max ‖x‖ 1) ≤ g x) →
      ProperSpace (D (addFun (Field.envField 0 ω) g)).Space := by
  have hh := Field.isWholeSpaceLGF_envField (d := d) 0
  filter_upwards [ae_sphere_growth_crit hd hξ hQ hD, hD.length (P₀ d) _ hh.isLGFPlusCont,
    hD.weyl (P₀ d) _ hh.isLGFPlusCont] with ω hgrow hL hW g hg
  obtain ⟨C, hC⟩ := hg
  refine properSpace_of_weylScale_growth_real (C := ξ * C) (γ := Q) hL (hW g) (fun s hs x hx => ?_) hgrow
  have hmax : max ‖x‖ 1 ≤ Real.exp s := max_le hx.le (Real.one_le_exp hs)
  have hlog : Real.log (max ‖x‖ 1) ≤ s := by
    calc Real.log (max ‖x‖ 1) ≤ Real.log (Real.exp s) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) hmax
      _ = s := Real.log_exp _
  have h1 : C - Q * s ≤ g x := le_trans (by nlinarith) (hC x)
  nlinarith

/-! ### Transfer to `P_*` and the critical cut-off weight -/

/-- The Wiener law has no atom at time `1`. -/
theorem realWienerLaw_eval_one_eq (c : ℝ) :
    BouRabeeGwynne.realWienerLaw {w : C(ℝ≥0, ℝ) | w 1 = c} = 0 := by
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => w 1 := (continuous_eval_const 1).measurable
  have hS : MeasurableSet ({c} : Set ℝ) := measurableSet_singleton c
  have h1 : BouRabeeGwynne.realWienerLaw {w : C(ℝ≥0, ℝ) | w 1 ∈ ({c} : Set ℝ)} =
      ∫⁻ w, ({c} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (w 1) ∂BouRabeeGwynne.realWienerLaw :=
    (lintegral_indicator_one (hev hS)).symm
  rw [show {w : C(ℝ≥0, ℝ) | w 1 = c} = {w | w 1 ∈ ({c} : Set ℝ)} from rfl, h1,
    MinkowskiContent.Killed.lintegral_eval_realWienerLaw one_pos (measurable_one.indicator hS)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := c))] with x hx
  simp [Set.indicator_of_notMem hx]

/-- A map pushing a nonzero measure to `P₀` is a.e.-measurable (otherwise `Measure.map` is a Dirac mass, and `P₀` has
no atom: its forward path at time `1` is Gaussian). -/
theorem aemeasurable_of_map_eq_P₀ {μ : Measure (envSpace d)} (hμ : μ ≠ 0) {β : envSpace d → envSpace d}
    (h : μ.map β = P₀ d) : AEMeasurable β μ := by
  by_contra hβ
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hβ hμ] at h
  have hF : Measurable fun ω : envSpace d => fwdPath ω.1 := measurable_fwdPath.comp measurable_fst
  have h2 := congrArg (Measure.map fun ω : envSpace d => fwdPath ω.1) h
  rw [Measure.map_dirac' hF, map_fwdPath_envLaw₀, CriticalCase.Prob.driftBMLaw_zero_zero] at h2
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : C(ℝ≥0, ℝ), Measure.dirac w₀ = BouRabeeGwynne.realWienerLaw := ⟨_, h2⟩
  have h3 := Measure.dirac_apply_of_mem (a := w₀) (s := {w : C(ℝ≥0, ℝ) | w 1 = w₀ 1}) rfl
  rw [hw₀, realWienerLaw_eval_one_eq] at h3
  exact zero_ne_one h3

/-- **Transfer** (generic in the measure and the weights): if `μ ∘ β⁻¹ = P₀` and the level-`0` weight is
`μ`-a.s. `≥ C − Q log max(|·|, 1)`, then for every bounded continuous `f` the limit metric of
`D(h(β ω) + W_n(ω) + f)` is `μ`-a.s. proper. -/
theorem ae_properSpace_limMetric_of_map (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : 0 ≤ Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) {μ : Measure (envSpace d)} (hμ : μ ≠ 0)
    {β : envSpace d → envSpace d} (hmap : μ.map β = P₀ d) {W : ℕ → envSpace d → C(Rd d, ℝ)}
    (hW : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ x : Rd d, C - Q * Real.log (max ‖x‖ 1) ≤ W 0 ω x)
    {f : C(Rd d, ℝ)} {c : ℝ} (hf : ∀ z, |f z| ≤ c) :
    ∀ᵐ ω ∂μ, ProperSpace (limMetric fun n => D (addFun (Field.envField 0 (β ω)) (W n ω + f))).Space := by
  have h0 : ∀ᵐ e ∂(μ.map β), ∀ g : C(Rd d, ℝ), (∃ C : ℝ, ∀ x : Rd d, C - Q * Real.log (max ‖x‖ 1) ≤ g x) →
      ProperSpace (D (addFun (Field.envField 0 e) g)).Space := by
    rw [hmap]; exact ae_properSpace_addFun_crit hd hξ hQ hD
  filter_upwards [ae_of_ae_map (aemeasurable_of_map_eq_P₀ hμ hmap) h0, hW] with ω h1 hW0
  obtain ⟨C, hC⟩ := hW0
  have : ProperSpace (D (addFun (Field.envField 0 (β ω)) (W 0 ω + f))).Space := h1 _ ⟨C - c, fun x => by
    rw [ContinuousMap.add_apply]; linarith [hC x, (abs_le.1 (hf x)).1]⟩
  exact properSpace_limMetric (fun n => D (addFun (Field.envField 0 (β ω)) (W n ω + f)))

omit [NeZero d] in
/-- A proper metric is coercive at the origin. -/
theorem properSpace_and_coercive (X : ContMetric d) (h : ProperSpace X.Space) :
    ProperSpace X.Space ∧ ∀ M : ℝ, ∃ R : ℝ, ∀ z : Rd d, R ≤ ‖z‖ → M < X.1 (0, z) := by
  refine ⟨h, fun M => ?_⟩
  obtain ⟨R, hR⟩ := Hull.exists_lt_metric_of_norm_ge X 0 M
  exact ⟨R, fun z hz => hR z (by rwa [sub_zero])⟩

omit [NeZero d] in
/-- The radial correction `P(2u⁻)` (R12a's `radCorr`, unfolded) vanishes off `B(0, 2)` on `critGood`: for `t ≤ 0`
the kernel derivative `∂_t k(e^{−t} z)` vanishes (`|e^{−t} z| > 2`), and for `t > 0` one has `u(t) ≥ 0`. -/
theorem projP_twoMinU_eq_zero {ξ : ℝ} (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {z : Rd d}
    (hz : 2 < ‖z‖) : Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) z = 0 := by
  have hg : ω ∈ goodSet d 0 := hω.1.1
  have h : ∀ t : ℝ, 2 * min (uClock ξ 0 ω t) 0 * Field.kdot z t = 0 := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · have hnorm : 2 < ‖Real.exp (-t) • z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
        nlinarith
      rw [Field.kdot, Field.fderiv_kk_eq_zero hnorm]
      simp
    · have hu : 0 ≤ uClock ξ 0 ω t := by
        rw [uClock_of_mem hg]
        have hJ0 := jInt_pos_crit hω 0
        have hJt : jInt ξ ω 0 ≤ jInt ξ ω t := (strictMono_jInt_crit hω).monotone ht.le
        exact mul_nonneg (inv_nonneg.2 hξ.le) (Real.log_nonneg ((one_le_div hJ0).2 hJt))
      rw [min_eq_right hu]
      simp
  show ∫ t, 2 * min (uClock ξ 0 ω t) 0 * Field.kdot z t = 0
  simp only [h, integral_zero]

omit [NeZero d] in
open Classical in
/-- A weight of the form `if Continuous F then F else 0` with `F ≥ c − γ log|·|` off `B(0, 3)` is
`≥ C − γ log max(|·|, 1)`. -/
theorem exists_le_dite {F : Rd d → ℝ} {γ c : ℝ} (hγ : 0 ≤ γ)
    (hfar : ∀ z : Rd d, 3 < ‖z‖ → c - γ * Real.log ‖z‖ ≤ F z) :
    ∃ C : ℝ, ∀ x : Rd d, C - γ * Real.log (max ‖x‖ 1) ≤
      (if h : Continuous F then (⟨F, h⟩ : C(Rd d, ℝ)) else 0) x := by
  by_cases hF : Continuous F
  · simp only [hF, ↓reduceDIte]
    exact exists_le_logWeight_of_far ⟨F, hF⟩ hγ (by norm_num) hfar
  · simp only [hF, ↓reduceDIte]
    refine ⟨0, fun x => ?_⟩
    simp only [ContinuousMap.zero_apply, zero_sub, neg_nonpos]
    exact mul_nonneg hγ (Real.log_nonneg (le_max_right _ _))

omit [NeZero d] in
open Classical in
/-- **The critical cut-off weight is `≥ C − γ log max(|·|, 1)`** on `critGood`, at every level `n` (R12a's
`critCutW γ ξ n ω`, unfolded verbatim from `planning/drafts/PLAN-CD/ProbeR.lean`). -/
theorem exists_le_critCut {ξ γ : ℝ} (hξ : 0 < ξ) (hγ : 0 ≤ γ) (n : ℕ) {ω : envSpace d}
    (hω : ω ∈ critGood d ξ) :
    ∃ C : ℝ, ∀ x : Rd d, C - γ * Real.log (max ‖x‖ 1) ≤
      (let F : Rd d → ℝ := fun z =>
          (if z = 0 then γ * Real.log (n + 1) else
            min (-γ * Real.log ‖z‖ + Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) z)
              (γ * Real.log (n + 1))) - ξ⁻¹ * Real.log (jInt ξ ω 0)
        if h : Continuous F then (⟨F, h⟩ : C(Rd d, ℝ)) else 0) x := by
  refine exists_le_dite (d := d) (c := -(ξ⁻¹ * Real.log (jInt ξ ω 0))) hγ fun z hz => ?_
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hlog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by linarith)
  have hn : 0 ≤ γ * Real.log ((n : ℝ) + 1) :=
    mul_nonneg hγ (Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  simp only [hz0, ↓reduceIte]
  rw [projP_twoMinU_eq_zero hξ hω (by linarith), add_zero,
    min_eq_left ((by nlinarith : -γ * Real.log ‖z‖ ≤ 0).trans hn)]
  linarith

end EnvProper

open Classical in
/-- **Headline `envMetricCrit_proper`, conditional form** (plan rule D-6; node
`cd.s5.1.root-completion#properness-at-infinity`, CD §5.1 l. 833–835, blueprint CD-R §R13). For `d ≥ 2`, `ξ > 0` and
a strong metric `D` at `(ξ, √(2d))`, for every continuous `f` with `|f| ≤ 1`, `P_*`-a.s. the critical environment
metric is proper.

R12a's definitions `envMetricCrit D γ ξ e f = limMetric (n ↦ D(h(βe) + critCutW γ ξ n e + f))`, `critCutW`, `radCorr`
and `brownianPart` (`β`) are not on disk yet; they are unfolded here verbatim from
`planning/drafts/PLAN-CD/ProbeR.lean`. The only extra hypothesis `hR12a` is R12a's headline
`map_brownianPart_critLaw` (`(critLaw d ξ μG).map (brownianPart ξ) = envLaw₀ d 0 μG`), verbatim with `brownianPart`
unfolded. Closes no node. -/
theorem envMetricCrit_proper_of
    (hR12a : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      (critLaw d ξ μG).map (fun ω : envSpace d =>
        if h : Continuous (fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0) then ((⟨_, h⟩ : C(ℝ, ℝ)), ω.2) else ω) =
        envLaw₀ d 0 μG)
    {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (limMetric fun n : ℕ =>
        D (addFun (Field.envField 0
            (if h : Continuous (fun t => e.1 t - 2 * min (uClock ξ 0 e t) 0) then ((⟨_, h⟩ : C(ℝ, ℝ)), e.2)
              else e))
          ((let F : Rd d → ℝ := fun z =>
              (if z = 0 then Real.sqrt (2 * d) * Real.log (n + 1) else
                min (-Real.sqrt (2 * d) * Real.log ‖z‖ + Field.projP (fun t => 2 * min (uClock ξ 0 e t) 0) z)
                  (Real.sqrt (2 * d) * Real.log (n + 1))) - ξ⁻¹ * Real.log (jInt ξ e 0)
            if h : Continuous F then (⟨F, h⟩ : C(Rd d, ℝ)) else 0) + f))).Space := by
  intro f hf
  have hQ : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have := isProbabilityMeasure_critLaw hξ (Field.residualLaw d)
  refine EnvProper.ae_properSpace_limMetric_of_map hd hξ hQ hD (IsProbabilityMeasure.ne_zero _)
    (hR12a (μG := Field.residualLaw d) hξ) ?_ hf
  filter_upwards [(ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω hω
  exact EnvProper.exists_le_critCut hξ hQ 0 hω

open Classical in
/-- **Node `cd.s5.1.root-completion#properness-at-infinity`** (contract
`cd.s5.1.root-completion#properness-at-infinity@crit-1`; CD §5.1, statement and proof l. 833–835; blueprint CD-R
§R13), conditional form (plan rule D-6; closes nothing until R12a lands). `P_*`-a.s., for every continuous `f` with
`|f| ≤ 1`, the critical environment metric (R12a's `envMetricCrit D √(2d) ξ e f`, unfolded verbatim from ProbeR) has
`D(0, z) → ∞` as `|z| → ∞` (the contract's "`D(0, ∂B_{e^t}) → ∞`") and is proper (closed bounded balls are compact).
The contract's intermediate inequality `A(t(u)) ≥ J(t(u))/R(u)` belongs to the source route, which is replaced here by
the scaling/recurrence argument of `EnvProper.ae_sphere_growth_crit` (report: GCR-RCP-1). The only extra hypothesis is
R12a's headline `map_brownianPart_critLaw`, verbatim with `brownianPart` unfolded. -/
theorem properness_at_infinity_crit_of
    (hR12a : ∀ {d : ℕ} [NeZero d] {ξ : ℝ} {μG : Measure (DistRd d)}, 0 < ξ → ∀ [IsProbabilityMeasure μG],
      (critLaw d ξ μG).map (fun ω : envSpace d =>
        if h : Continuous (fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0) then ((⟨_, h⟩ : C(ℝ, ℝ)), ω.2) else ω) =
        envLaw₀ d 0 μG)
    {d : ℕ} [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d}
    (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)),
        ProperSpace (limMetric fun n : ℕ =>
          D (addFun (Field.envField 0
              (if h : Continuous (fun t => e.1 t - 2 * min (uClock ξ 0 e t) 0) then ((⟨_, h⟩ : C(ℝ, ℝ)), e.2)
                else e))
            ((let F : Rd d → ℝ := fun z =>
                (if z = 0 then Real.sqrt (2 * d) * Real.log (n + 1) else
                  min (-Real.sqrt (2 * d) * Real.log ‖z‖ + Field.projP (fun t => 2 * min (uClock ξ 0 e t) 0) z)
                    (Real.sqrt (2 * d) * Real.log (n + 1))) - ξ⁻¹ * Real.log (jInt ξ e 0)
              if h : Continuous F then (⟨F, h⟩ : C(Rd d, ℝ)) else 0) + f))).Space ∧
        ∀ M : ℝ, ∃ R : ℝ, ∀ z : Rd d, R ≤ ‖z‖ → M < (limMetric fun n : ℕ =>
          D (addFun (Field.envField 0
              (if h : Continuous (fun t => e.1 t - 2 * min (uClock ξ 0 e t) 0) then ((⟨_, h⟩ : C(ℝ, ℝ)), e.2)
                else e))
            ((let F : Rd d → ℝ := fun z =>
                (if z = 0 then Real.sqrt (2 * d) * Real.log (n + 1) else
                  min (-Real.sqrt (2 * d) * Real.log ‖z‖ + Field.projP (fun t => 2 * min (uClock ξ 0 e t) 0) z)
                    (Real.sqrt (2 * d) * Real.log (n + 1))) - ξ⁻¹ * Real.log (jInt ξ e 0)
              if h : Continuous F then (⟨F, h⟩ : C(Rd d, ℝ)) else 0) + f))).1 (0, z) := by
  intro f hf
  filter_upwards [envMetricCrit_proper_of hR12a hd hξ hD f hf] with e he
  exact EnvProper.properSpace_and_coercive _ he

end CriticalCase.CD.Radial
