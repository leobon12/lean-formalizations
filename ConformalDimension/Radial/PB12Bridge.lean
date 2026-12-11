import ConformalDimension.Radial.PB12Transport
import ConformalDimension.Radial.Interfaces
import ConformalDimension.Main.EnvProper

/-!
# The bridge: `envMetric` is a metric family tied to the marks (packet PB-12, part 3)

With `a = d/γ − γ/2`, `Q = d/γ + γ/2`, `L = covVersion ξ Q D` and `P₀ = envLaw₀ d a (residualLaw d)`:
`IsEnvMetricFamily d ξ a γ L (envD' D γ a ξ) (envMetric D γ a ξ)` (`isEnvMetricFamily_envMetric`), where
`envD' D γ a ξ ω = J₀(ω) · envMetric D γ a ξ ω 0` (`J₀` written `exp (log J₀)`, which is `J₀` on `Ω_good`).

Deterministic core, at an environment `e` where property (III) holds at `h(e)` for all weights (`EnvWeyl`) and the cut-off
sequence is `IsMonoCauchy`:
* the cut-off metrics are Weyl scalings of `D(h(e))`, hence length metrics; the limit is a length metric when proper
  (`isLength_envMetric`);
* Weyl comparison: `|f| ≤ c` gives `envMetric(e, f) ≤ e^{ξc} envMetric(e, 0)` and conversely (`envMetric_le_exp_mul`);
* away from the root the internal metric of `envMetric(e, f)` is the Weyl infimum of a single cut-off weight
  (`internal_envMetric_eq`); at `f = 0`, times `J₀`, this is the internal metric of `L(h + weightAt s)` on open sets in
  `{|x| ≥ e^s ρ/20}` (`internal_envD'_eq`), which with PB7's `ae_envMark_eq_cellMark` and `cellMark_congr` gives the
  (M3) link of `envD'` (`ae_mark_eq_envD'`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace ConformalDimension.Radial.PB12

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Field (envField residualLaw)

variable {d : ℕ} [NeZero d]

/-- The unnormalized cell-mark metric `J₀(ω) · envMetric D γ a ξ ω 0` (`J₀ = jInt ξ ω 0`, written `exp (log J₀)`). -/
def envD' (D : DistRd d → ContMetric d) (γ a ξ : ℝ) (ω : envSpace d) : ContMetric d :=
  (envMetric D γ a ξ ω 0).smul (Real.exp (Real.log (jInt ξ ω 0))) (Real.exp_pos _)

/-- Property (III) at the environment field `h(e)`, simultaneously for every continuous weight. -/
def EnvWeyl (D : DistRd d → ContMetric d) (ξ a : ℝ) (e : envSpace d) : Prop :=
  ∀ (g : C(Rd d, ℝ)) (z w : Rd d),
    weylScale ξ g (D (envField a e)) z w = ENNReal.ofReal ((D (addFun (envField a e) g)).1 (z, w))

section Det

variable {D : DistRd d → ContMetric d} {γ a ξ : ℝ} {e : envSpace d}

theorem ofReal_envCutMetric (hW : EnvWeyl D ξ a e) (n : ℕ) (f : C(Rd d, ℝ)) (z w : Rd d) :
    ENNReal.ofReal ((envCutMetric D γ a ξ n e f).1 (z, w)) =
      weylScale ξ (envCutW γ a ξ n e + f) (D (envField a e)) z w :=
  (hW _ z w).symm

theorem isLength_envCutMetric (hW : EnvWeyl D ξ a e) (n : ℕ) (f : C(Rd d, ℝ)) :
    (envCutMetric D γ a ξ n e f).IsLength :=
  isLength_of_eq_weylScale _ (ofReal_envCutMetric hW n f)

/-- The environment metric is a length metric (when the cut-off sequence is `IsMonoCauchy` and the limit is proper). -/
theorem isLength_envMetric (hW : EnvWeyl D ξ a e) {f : C(Rd d, ℝ)}
    (hMC : IsMonoCauchy (fun n => envCutMetric D γ a ξ n e f)) [ProperSpace (envMetric D γ a ξ e f).Space] :
    (envMetric D γ a ξ e f).IsLength :=
  haveI : ProperSpace (limMetric fun n => envCutMetric D γ a ξ n e f).Space :=
    ‹ProperSpace (envMetric D γ a ξ e f).Space›
  isLength_limMetric hMC (fun n => isLength_envCutMetric hW n f)

/-- Comparison of cut-off metrics: `ξ f ≤ ξ g + c` gives `D_{F_n + f} ≤ e^c D_{F_n + g}`. -/
theorem envCutMetric_le_exp_mul (hW : EnvWeyl D ξ a e) (n : ℕ) {f g : C(Rd d, ℝ)} {c : ℝ}
    (hfg : ∀ x, ξ * f x ≤ ξ * g x + c) (p : Rd d × Rd d) :
    (envCutMetric D γ a ξ n e f).1 p ≤ Real.exp c * (envCutMetric D γ a ξ n e g).1 p := by
  have h1 := weylScale_le_exp_mul (ξ := ξ) (D := D (envField a e)) (z := p.1) (w := p.2)
    (f := envCutW γ a ξ n e + f) (g := envCutW γ a ξ n e + g) (c := c) (fun x => by
      simp only [ContinuousMap.add_apply, mul_add]; linarith [hfg x])
  rw [← ofReal_envCutMetric hW, ← ofReal_envCutMetric hW, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (ContMetric.nonneg _ _ _))).1 h1

/-- **Weyl comparison of environment metrics**: `ξ f ≤ ξ g + c` gives `envMetric(e, f) ≤ e^c envMetric(e, g)`. -/
theorem envMetric_le_exp_mul (hW : EnvWeyl D ξ a e) {f g : C(Rd d, ℝ)}
    (hMf : IsMonoCauchy (fun n => envCutMetric D γ a ξ n e f))
    (hMg : IsMonoCauchy (fun n => envCutMetric D γ a ξ n e g)) {c : ℝ}
    (hfg : ∀ x, ξ * f x ≤ ξ * g x + c) (p : Rd d × Rd d) :
    (envMetric D γ a ξ e f).1 p ≤ Real.exp c * (envMetric D γ a ξ e g).1 p :=
  limMetric_le_mul hMf hMg (Real.exp_pos c).le (fun n q => envCutMetric_le_exp_mul hW n hfg q) p

/-- The cut-off weights agree far from the root: `envCutW n = envCutW N` on `{|x| ≥ 1/(N+1)}` for `n ≥ N`. -/
theorem envCutW_eq_of_le {N n : ℕ} (hn : N ≤ n) {x : Rd d} (hx : 1 / ((N : ℝ) + 1) ≤ ‖x‖) :
    envCutW γ a ξ n e x = envCutW γ a ξ N e x := by
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  rw [envCutW_apply, envCutW_apply, max_eq_left (h1.trans hx), max_eq_left hx]

/-- **Internal metrics of the environment metric away from the root**: on an open set `U ⊆ {|x| ≥ 1/(N+1)}`,
`envMetric(e, f)(·,·;U)` is the Weyl infimum `(e^{ξ(F_N + f)}·D_{h(e)})_U` of the cut-off weight `F_N`. -/
theorem internal_envMetric_eq (hW : EnvWeyl D ξ a e) {f : C(Rd d, ℝ)}
    (hMC : IsMonoCauchy (fun n => envCutMetric D γ a ξ n e f)) {U : Set (Rd d)} (hU : IsOpen U) {N : ℕ}
    (hUN : ∀ x ∈ U, 1 / ((N : ℝ) + 1) ≤ ‖x‖) (z w : Rd d) :
    (envMetric D γ a ξ e f).internal U z w = weylScaleOn ξ (envCutW γ a ξ N e + f) (D (envField a e)) U z w := by
  have hint : (envMetric D γ a ξ e f).internal U = (envCutMetric D γ a ξ N e f).internal U := by
    refine internal_limMetric_eq hMC fun n hn P hP hPU => ?_
    rw [ContMetric.len_def, ContMetric.len_def,
      curveLength_eq_weightedLength_of_weyl (ofReal_envCutMetric hW n f) hP,
      curveLength_eq_weightedLength_of_weyl (ofReal_envCutMetric hW N f) hP]
    refine weightedLength_congr_weight fun s hs => ?_
    simp only [Function.comp_apply, ContMetric.weylWeight_pt, ContinuousMap.add_apply]
    rw [envCutW_eq_of_le hn (hUN _ (hPU hs))]
  rw [hint]
  exact (weylScaleOn_eq_internal _ (ofReal_envCutMetric hW N f) hU z w).symm

/-- **Internal metrics of `envD'` away from the root**: on an open set `U ⊆ {|x| ≥ e^s ρ/20}`,
`(J₀ · envMetric(e, 0))(·,·;U) = (e^{ξ weightAt s}·D_{h(e)})_U`. -/
theorem internal_envD'_eq (hW : EnvWeyl D ξ a e) (hMC : IsMonoCauchy (fun n => envCutMetric D γ a ξ n e 0))
    (hξ : 0 < ξ) {s : ℝ} {U : Set (Rd d)} (hU : IsOpen U)
    (hUs : U ⊆ {x | Real.exp s * (2 * Marks.cutR) ≤ ‖x‖}) (z w : Rd d) :
    (envD' D γ a ξ e).internal U z w = weylScaleOn ξ (Marks.weightAt γ a s) (D (envField a e)) U z w := by
  have hc : 0 < Real.exp s * Marks.cutR := mul_pos (Real.exp_pos s) Marks.cutR_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
  have hUN : ∀ x ∈ U, 1 / ((N : ℝ) + 1) ≤ ‖x‖ := fun x hx => by
    have := hUs hx
    simp only [mem_ofPred_eq] at this
    nlinarith [Marks.cutR_pos, Real.exp_pos s]
  rw [envD', ContMetric.internal_smul, internal_envMetric_eq hW hMC hU hUN]
  have hexp : Real.exp (Real.log (jInt ξ e 0)) = Real.exp (ξ * (ξ⁻¹ * Real.log (jInt ξ e 0))) := by
    rw [← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
  rw [hexp, ← weylScaleOn_add_const]
  refine weylScaleOn_congr fun x hx => ?_
  have hx1 := hUN x hx
  have hx2 : Real.exp s * Marks.cutR ≤ ‖x‖ := by
    have := hUs hx
    simp only [mem_ofPred_eq] at this
    nlinarith [Marks.cutR_pos, Real.exp_pos s]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply, envCutW_apply,
    Marks.weightAt_apply, max_eq_left hx1, max_eq_left hx2]
  ring

/-- Properness of the environment metric for a bounded perturbation, from properness of `D(h + g)` for all weights
`g ≥ C − γ log max(|·|, 1)` (PB-PROP's `ae_properSpace_addFun_of_logWeight`). -/
theorem properSpace_envMetric_of
    (hP : ∀ g : C(Rd d, ℝ), (∃ C : ℝ, ∀ x : Rd d, C - γ * Real.log (max ‖x‖ 1) ≤ g x) →
      ProperSpace (D (addFun (envField a e) g)).Space) {f : C(Rd d, ℝ)} {c : ℝ} (hf : ∀ z, |f z| ≤ c) :
    ProperSpace (envMetric D γ a ξ e f).Space := by
  have : ProperSpace (envCutMetric D γ a ξ 0 e f).Space := by
    refine hP (envCutW γ a ξ 0 e + f) ⟨-(a * Field.cK d) - ξ⁻¹ * Real.log (jInt ξ e 0) - c, fun x => ?_⟩
    have hfx : -c ≤ f x := (abs_le.1 (hf x)).1
    rw [ContinuousMap.add_apply, envCutW_apply]
    norm_num
    linarith
  exact properSpace_envMetric

end Det

section Family

variable {D : DistRd d → ContMetric d} {γ ξ : ℝ}

/-- **The (M3) link for `envD'`**: `P₀`-a.s., for every `t`, `M(t) = cellMark (envD' ω) Θ ⌈t − Θ⌉ (−ξ w(t))`. -/
theorem ae_mark_eq_envD' (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hξ : 0 < ξ) {Q a : ℝ}
    (hQ : a + γ = Q) (hD : IsStrongExpMetric d ξ Q D) :
    ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ t : ℝ,
      Marks.envMark (Covariant.covVersion ξ Q D) a γ ξ t ω =
        Marks.cellMark (envD' D γ a ξ ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t) := by
  have hL := Covariant.isCovariantVersion_covVersion hD
  have hh : IsLGFPlusCont (envField a) (envLaw₀ d a (residualLaw d)) :=
    (Field.isWholeSpaceLGF_envField a).isLGFPlusCont
  have hLw : ∀ᵐ ω ∂(envLaw₀ d a (residualLaw d)), ∀ k : ℤ, ∀ z w : Rd d,
      weylScale ξ (Marks.weightAt γ a ((k : ℝ) + Marks.envPhase ω)) (Covariant.covVersion ξ Q D (envField a ω)) z w =
        ENNReal.ofReal ((Covariant.covVersion ξ Q D
          (addFun (envField a ω) (Marks.weightAt γ a ((k : ℝ) + Marks.envPhase ω)))).1 (z, w)) :=
    ae_all_iff.2 fun k => hL.ae_weylScale hD _ hh
      (Marks.measurable_weightAt_comp γ a (measurable_const.add Marks.measurable_envPhase))
  filter_upwards [hD.weyl _ (envField a) hh, ae_isMonoCauchy_envCut hd hγ hγ2 hξ hD a 0, hL.ae_eq _ hh, hLw,
    Marks.ae_envMark_eq_cellMark a γ hQ hL hD] with e hW hM hLD hLwe hlink t
  rw [(hlink t).2]
  refine Marks.cellMark_congr _ _ _ fun V hV => ?_
  set k := ⌈t - Marks.envPhase e⌉ with hk
  obtain ⟨ho, hsub⟩ := hV.smul (Marks.cellScale_pos (Marks.envPhase e) k)
  have hsub' : Marks.cellScale (Marks.envPhase e) k • V ⊆
      {x | Real.exp ((k : ℝ) + Marks.envPhase e) * (2 * Marks.cutR) ≤ ‖x‖} := hsub
  funext z w
  rw [internal_envD'_eq hW hM hξ ho hsub']
  have hD' : ∀ x y : Rd d, ENNReal.ofReal ((Covariant.covVersion ξ Q D (Marks.cellField a γ k e)).1 (x, y)) =
      weylScale ξ (Marks.weightAt γ a ((k : ℝ) + Marks.envPhase e)) (D (envField a e)) x y := fun x y => by
    rw [← hLD]; exact (hLwe k x y).symm
  exact (weylScaleOn_eq_internal _ hD' ho z w).symm

/-- **The bridge** (packet PB-12; PB-IF item (ii)): with `a = d/γ − γ/2`, `Q = d/γ + γ/2`, `L = covVersion ξ Q D`,
the environment metric `envMetric D γ a ξ` and `envD' = J₀ · envMetric(·, 0)` form a metric family tied to the marks. -/
theorem isEnvMetricFamily_envMetric (hd : 2 ≤ d) (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) :
    IsEnvMetricFamily d ξ ((d : ℝ) / γ - γ / 2) γ (Covariant.covVersion ξ ((d : ℝ) / γ + γ / 2) D)
      (envD' D γ ((d : ℝ) / γ - γ / 2) ξ) (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ) := by
  set a : ℝ := (d : ℝ) / γ - γ / 2 with ha_def
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQ_def
  have hγ2 : γ ^ 2 < 2 * d := by
    have h2d : (0 : ℝ) ≤ 2 * d := by positivity
    have := (Real.lt_sqrt hγ.le).1 hγd
    linarith
  have hγQ : γ < Q := by
    have hdγ : γ / 2 < (d : ℝ) / γ := by
      rw [lt_div_iff₀ hγ]
      nlinarith
    linarith
  have hQ : a + γ = Q := by rw [ha_def, hQ_def]; ring
  have hh : IsLGFPlusCont (envField a) (envLaw₀ d a (residualLaw d)) :=
    (Field.isWholeSpaceLGF_envField a).isLGFPlusCont
  have hWeyl := hD.weyl _ (envField a) hh
  have hprop := ae_properSpace_addFun_of_logWeight hd hξ hγ.le hγQ hD _ (envField a)
    (Field.isWholeSpaceLGF_envField a)
  have hMC0 := ae_isMonoCauchy_envCut hd hγ hγ2 hξ hD a 0
  have h0 : ∀ z : Rd d, |(0 : C(Rd d, ℝ)) z| ≤ 0 := fun z => by simp
  refine ⟨⟨ae_mark_eq_envD' hd hγ hγ2 hξ hQ hD, ?_, ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [hWeyl, hMC0, hprop] with e hW hM hP
    have := properSpace_envMetric_of (ξ := ξ) hP h0
    exact ContMetric.isLength_smul _ (isLength_envMetric hW hM)
  · filter_upwards [hprop] with e hP
    have := properSpace_envMetric_of (ξ := ξ) hP h0
    exact properSpace_smul _ _
  · intro f c hf
    filter_upwards [hWeyl, hMC0, ae_isMonoCauchy_envCut hd hγ hγ2 hξ hD a f,
      ae_goodSet (d := d) a (residualLaw d)] with e hW hM0 hMf hg x y
    have hJ : Real.exp (Real.log (jInt ξ e 0)) = jInt ξ e 0 := Real.exp_log (jInt_pos hξ (by linarith) hg 0)
    have hJ0 : 0 ≤ jInt ξ e 0 := (jInt_pos hξ (by linarith) hg 0).le
    have h1 := envMetric_le_exp_mul hW hMf hM0 (c := ξ * c) (fun z => by
      have := (abs_le.1 (hf z)).2
      simp only [ContinuousMap.zero_apply, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left this hξ.le) (x, y)
    have h2 := envMetric_le_exp_mul hW hM0 hMf (c := ξ * c) (fun z => by
      have := (abs_le.1 (hf z)).1
      simp only [ContinuousMap.zero_apply, mul_zero]
      nlinarith) (x, y)
    show jInt ξ e 0 * (envMetric D γ a ξ e f).1 (x, y) ≤
        Real.exp (ξ * c) * (Real.exp (Real.log (jInt ξ e 0)) * (envMetric D γ a ξ e 0).1 (x, y)) ∧
      Real.exp (Real.log (jInt ξ e 0)) * (envMetric D γ a ξ e 0).1 (x, y) ≤
        Real.exp (ξ * c) * (jInt ξ e 0 * (envMetric D γ a ξ e f).1 (x, y))
    rw [hJ]
    constructor
    · calc jInt ξ e 0 * (envMetric D γ a ξ e f).1 (x, y)
          ≤ jInt ξ e 0 * (Real.exp (ξ * c) * (envMetric D γ a ξ e 0).1 (x, y)) :=
            mul_le_mul_of_nonneg_left h1 hJ0
        _ = Real.exp (ξ * c) * (jInt ξ e 0 * (envMetric D γ a ξ e 0).1 (x, y)) := by ring
    · calc jInt ξ e 0 * (envMetric D γ a ξ e 0).1 (x, y)
          ≤ jInt ξ e 0 * (Real.exp (ξ * c) * (envMetric D γ a ξ e f).1 (x, y)) :=
            mul_le_mul_of_nonneg_left h2 hJ0
        _ = Real.exp (ξ * c) * (jInt ξ e 0 * (envMetric D γ a ξ e f).1 (x, y)) := by ring
  · intro f c hf
    filter_upwards [hWeyl, ae_isMonoCauchy_envCut hd hγ hγ2 hξ hD a f, hprop] with e hW hM hP
    have := properSpace_envMetric_of (ξ := ξ) hP hf
    exact isLength_envMetric hW hM
  · intro f c hf
    filter_upwards [hprop] with e hP
    exact properSpace_envMetric_of (ξ := ξ) hP hf

end Family

end ConformalDimension.Radial.PB12
