import ConformalDimension.Field.Env
import LBMHigherDim.Frozen.LogDist

/-!
# The field identities (3.3) and (3.8) at the level of distributions (blueprint B Lemma B4.4, Corollary B4.5)

* `projPDist_pathShift_apply`: `⟨P(w(s + ·) − w(s)), φ⟩ = ⟨P(w)(e^s ·), φ⟩ − w(s) ∫ φ` ((3.3) integrated);
* `distDilate_logDist`: `log|e^s ·| = log|·| + s` as distributions;
* `fieldH Q w g = P(w) + g − Q log|·|` and `fieldH_pathShift`:
  `fieldH Q (w(s+·) − w(s)) (g(e^s ·)) = fieldH Q w g (e^s ·) + Qs − w(s)`;
* on the environment space: `envH a Q ω = P(w) + g − Q log|·|` (`P` on `Ω_good`), `envF a Q ξ ω = H − ξ⁻¹ log J₀`, and
  **Corollary B4.5 (3.8)** `envH_envFlow`: `H(θ_s ω) = H(ω)(e^s ·) + Qs − w(s)`, `envF_envFlow`:
  `F(θ_s ω) = F(ω)(e^s ·) + Qs − u(s)(ω)` on `Ω_good`;
* `envH_eq`: `H = h − (Q − a) log|·| − a c_K` with `h = P(w − a·) + g` (`= h − γ log|·| − a c_K` when `Q − a = γ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (DistRd TestRd addConst)
open ConformalDimension.Radial (envSpace goodSet distDilate envFlow jInt uClock driftAdd)

namespace ConformalDimension.Field

variable {d : ℕ}

/-! ## Dilations of functions and distributions -/

theorem dilTest_eq_testAffinePull (s : ℝ) (φ : TestRd d) :
    HigherDimLQGMetric.testAffinePull (Real.exp s) 0 φ = dilTest s φ := rfl

/-- `∫ φ(e^{-s} y) f(y) dy = e^{ds} ∫ φ(x) f(e^s x) dx`. -/
theorem integral_dilTest_mul (s : ℝ) (φ : TestRd d) (f : Rd d → ℝ) :
    ∫ y, dilTest s φ y * f y = Real.exp (d * s) * ∫ x, φ x * f (Real.exp s • x) := by
  rw [integral_eq_exp_mul_integral_comp s]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dilTest_apply, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem exp_pow_inv_mul_exp (s : ℝ) : (Real.exp s ^ d)⁻¹ * Real.exp (d * s) = 1 := by
  rw [← Real.exp_nat_mul, inv_mul_cancel₀ (Real.exp_pos _).ne']

/-- Dilation of a distribution given by a locally integrable function. -/
theorem distDilate_ofFun_apply (s : ℝ) {f : Rd d → ℝ} (hf : LocallyIntegrable f volume) (φ : TestRd d) :
    distDilate s (Distribution.ofFun ⊤ f volume ⊤) φ = ∫ x, φ x * f (Real.exp s • x) := by
  rw [Radial.distDilate_apply, Distribution.ofFun_apply (hf.locallyIntegrableOn _)]
  simp only [smul_eq_mul]
  rw [dilTest_eq_testAffinePull, integral_dilTest_mul, ← mul_assoc, exp_pow_inv_mul_exp, one_mul]

/-! ## (3.3) as distributions -/

theorem integrable_mul_one_add_abs_log (hd : 1 ≤ d) (φ : TestRd d) :
    Integrable fun x : Rd d => φ x * (1 + |Real.log ‖x‖|) := by
  have h := (locallyIntegrable_one_add_abs_log hd).integrable_smul_left_of_hasCompactSupport
    φ.continuous φ.hasCompactSupport
  simpa only [smul_eq_mul] using h

theorem integrable_mul_log (hd : 1 ≤ d) (φ : TestRd d) : Integrable fun x : Rd d => φ x * Real.log ‖x‖ := by
  refine (integrable_mul_one_add_abs_log hd φ).norm.mono'
    (φ.continuous.measurable.mul measurable_norm.log).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |Real.log ‖x‖| ≤ abs (1 + |Real.log ‖x‖|) := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 + |Real.log ‖x‖| by positivity)]; linarith
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem integrable_mul_projP (hd : 1 ≤ d) {v : ℝ → ℝ} (hv : LinGrowth v) (hvm : Measurable v)
    (φ : TestRd d) : Integrable fun x : Rd d => φ x * projP v x := by
  have h := (locallyIntegrable_projP hd hv hvm).integrable_smul_left_of_hasCompactSupport
    φ.continuous φ.hasCompactSupport
  simpa only [smul_eq_mul] using h

/-- **(3.3) integrated**: `⟨P(w(s + ·) − w(s)), φ⟩ = ⟨P(w)(e^s ·), φ⟩ − w(s) ∫ φ`. -/
theorem projPDist_pathShift_apply (hd : 1 ≤ d) {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s : ℝ) (φ : TestRd d) :
    projPDist (d := d) (GMCTilings.pathShift s w) φ =
      distDilate s (projPDist w) φ - w s * ∫ x, φ x := by
  have hws : LinGrowth (GMCTilings.pathShift s w) := hw.comp_add s
  rw [projPDist_apply hd hws (GMCTilings.pathShift s w).continuous.measurable,
    show (projPDist w : DistRd d) = Distribution.ofFun ⊤ (projP w) volume ⊤ from rfl,
    distDilate_ofFun_apply s (locallyIntegrable_projP hd hw w.continuous.measurable)]
  have hi1 : Integrable fun x : Rd d => φ x * projP w (Real.exp s • x) := by
    have h := integrable_mul_projP hd hw w.continuous.measurable (dilTest s φ)
    have h2 : Integrable fun x : Rd d => dilTest s φ (Real.exp s • x) * projP w (Real.exp s • x) :=
      h.comp_smul (Real.exp_pos s).ne'
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only [dilTest_apply, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  rw [← integral_const_mul, ← integral_sub hi1 ((HigherDimLQGMetric.integrable_testOn φ).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero hd] with x hx
  have h := projP_exp_smul_sub hw w.continuous.measurable hx s
  have e : (GMCTilings.pathShift s w : ℝ → ℝ) = fun t => w (s + t) - w s := rfl
  rw [e, ← h]
  ring

/-- `log|e^s ·| = log|·| + s` as distributions. -/
theorem distDilate_logDist (hd : 1 ≤ d) (s : ℝ) :
    distDilate s (LBMHigherDim.logDist d 0) = addConst (LBMHigherDim.logDist d 0) s := by
  have hl : LocallyIntegrable (fun y : Rd d => Real.log ‖y - 0‖) volume := by
    simpa only [sub_zero] using HigherDimLQGMetric.markov_locallyIntegrable_log_norm hd
  ext φ
  rw [LBMHigherDim.logDist, distDilate_ofFun_apply s hl, HigherDimLQGMetric.addConst_apply,
    Distribution.ofFun_apply (hl.locallyIntegrableOn _)]
  simp only [smul_eq_mul, sub_zero]
  rw [← integral_const_mul, ← integral_add (integrable_mul_log hd φ)
    ((HigherDimLQGMetric.integrable_testOn φ).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero hd] with x hx
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le,
    Real.log_mul (Real.exp_pos s).ne' (norm_ne_zero_iff.2 hx), Real.log_exp]
  ring

/-! ## The field `H = P(w) + g − Q log|·|` -/

/-- `H = P(w) + g − Q log|·|`. -/
def fieldH (Q : ℝ) (w : C(ℝ, ℝ)) (g : DistRd d) : DistRd d :=
  projPDist w + g - Q • LBMHigherDim.logDist d 0

theorem distDilate_add (s : ℝ) (h k : DistRd d) : distDilate s (h + k) = distDilate s h + distDilate s k :=
  HigherDimLQGMetric.affineComp_add _ _ h k

theorem distDilate_sub (s : ℝ) (h k : DistRd d) : distDilate s (h - k) = distDilate s h - distDilate s k :=
  HigherDimLQGMetric.affineComp_sub _ _ h k

theorem distDilate_smul (s c : ℝ) (h : DistRd d) : distDilate s (c • h) = c • distDilate s h :=
  HigherDimLQGMetric.affineComp_smul _ _ c h

theorem distDilate_addConst (s : ℝ) (h : DistRd d) (c : ℝ) :
    distDilate s (addConst h c) = addConst (distDilate s h) c :=
  HigherDimLQGMetric.affineComp_addConst (Real.exp_pos s) 0 h c

/-- **(3.8) for `H`**: `H(w(s+·) − w(s), g(e^s·)) = H(w, g)(e^s ·) + Qs − w(s)`. -/
theorem fieldH_pathShift (hd : 1 ≤ d) (Q : ℝ) {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s : ℝ) (g : DistRd d) :
    fieldH Q (GMCTilings.pathShift s w) (distDilate s g) =
      addConst (distDilate s (fieldH Q w g)) (Q * s - w s) := by
  ext φ
  rw [fieldH, fieldH, HigherDimLQGMetric.addConst_apply, distDilate_sub, distDilate_add,
    distDilate_smul, distDilate_logDist hd]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, HigherDimLQGMetric.addConst_apply,
    projPDist_pathShift_apply hd hw s φ]
  ring

/-! ## The canonical fields on the environment space -/

/-- `H(ω) = P(w) + g − Q log|·|` on the environment space (`P(w)` on `Ω_good`, `0` elsewhere). -/
def envH (a Q : ℝ) (ω : envSpace d) : DistRd d :=
  (goodSet d a).indicator (fun ω => projPDist ω.1) ω + ω.2.1 - Q • LBMHigherDim.logDist d 0

/-- `F(ω) = H(ω) − ξ⁻¹ log J₀(ω)`. -/
def envF (a Q ξ : ℝ) (ω : envSpace d) : DistRd d :=
  addConst (envH a Q ω) (-(ξ⁻¹ * Real.log (jInt ξ ω 0)))

theorem envH_of_mem {a Q : ℝ} {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    envH a Q ω = fieldH Q ω.1 ω.2.1 := by
  rw [envH, indicator_of_mem hω, fieldH]

theorem measurable_envH [NeZero d] (a Q : ℝ) : Measurable (envH (d := d) a Q) := by
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun ω : envSpace d => envH a Q ω φ) = fun ω =>
      (goodSet d a).indicator (fun ω => ∫ t, ω.1 t * psiPhi φ t) ω + ω.2.1 φ -
        Q * LBMHigherDim.logDist d 0 φ := by
    funext ω
    simp only [envH, sub_apply, add_apply,
      smul_apply, smul_eq_mul]
    congr 2
    by_cases hω : ω ∈ goodSet d a
    · rw [indicator_of_mem hω, indicator_of_mem hω,
        projPDist_apply_eq_integral_psi one_le_of_neZero (linGrowth_fst_of_mem_goodSet hω)
          ω.1.continuous.measurable]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]; rfl
  rw [e]
  have hj : Measurable fun p : envSpace d × ℝ => p.1.1 p.2 * psiPhi φ p.2 :=
    measurable_path_uncurry.mul ((continuous_psiPhi φ).measurable.comp measurable_snd)
  refine ((Measurable.indicator hj.stronglyMeasurable.integral_prod_right'.measurable
    (Radial.measurableSet_goodSet a)).add ?_).sub measurable_const
  exact (HigherDimLQGMetric.measurable_distOn_apply φ).comp (measurable_fst.comp measurable_snd)

theorem measurable_envF [NeZero d] (a Q ξ : ℝ) : Measurable (envF (d := d) a Q ξ) :=
  HigherDimLQGMetric.Measurable.addConst (measurable_envH a Q)
    ((measurable_const.mul (Radial.measurable_jInt ξ 0).log).neg)

/-- **Corollary B4.5, (3.8) for `H`**: `H(θ_s ω) = H(ω)(e^s ·) + Qs − w(s)` on `Ω_good`. -/
theorem envH_envFlow [NeZero d] {a : ℝ} (Q s : ℝ) {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    envH a Q (envFlow s ω) = addConst (distDilate s (envH a Q ω)) (Q * s - ω.1 s) := by
  rw [envH_of_mem (Radial.envFlow_mem_goodSet hω s), envH_of_mem hω, Radial.envFlow_fst,
    Radial.envFlow_snd_fst]
  exact fieldH_pathShift one_le_of_neZero Q (linGrowth_fst_of_mem_goodSet hω) s ω.2.1

/-- **Corollary B4.5, (3.8)**: `F(θ_s ω) = F(ω)(e^s ·) + Qs − u(s)(ω)` on `Ω_good`. -/
theorem envF_envFlow [NeZero d] {a ξ : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (Q s : ℝ) {ω : envSpace d}
    (hω : ω ∈ goodSet d a) :
    envF a Q ξ (envFlow s ω) = addConst (distDilate s (envF a Q ξ ω)) (Q * s - uClock ξ a ω s) := by
  have hJs := Radial.jInt_pos hξ ha hω s
  have hJ0 := Radial.jInt_pos hξ ha hω 0
  rw [envF, envF, envH_envFlow Q s hω, distDilate_addConst, HigherDimLQGMetric.addConst_addConst,
    HigherDimLQGMetric.addConst_addConst, Radial.jInt_envFlow, add_zero, Radial.uClock_of_mem hω]
  congr 1
  rw [Real.log_mul (Real.exp_pos _).ne' hJs.ne', Real.log_exp, Real.log_div hJs.ne' hJ0.ne']
  field_simp
  ring

/-! ## `H = h − (Q − a) log|·| − a c_K` -/

theorem projP_add {v₁ v₂ : ℝ → ℝ} (h₁ : LinGrowth v₁) (h₂ : LinGrowth v₂) (hm₁ : Measurable v₁)
    (hm₂ : Measurable v₂) (x : Rd d) : projP (fun t => v₁ t + v₂ t) x = projP v₁ x + projP v₂ x := by
  rw [projP, projP, projP, ← integral_add (integrable_mul_kdot h₁ hm₁.aestronglyMeasurable x)
    (integrable_mul_kdot h₂ hm₂.aestronglyMeasurable x)]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

/-- `⟨P(a ·), φ⟩ = a ⟨log|·|, φ⟩ − a c_K ∫ φ` ((3.3), linear paths). -/
theorem projPDist_const_mul_id_apply [NeZero d] (a : ℝ) (φ : TestRd d) :
    projPDist (d := d) (fun t => a * t) φ = a * LBMHigherDim.logDist d 0 φ - a * cK d * ∫ x, φ x := by
  have hd := one_le_of_neZero (d := d)
  have hl : LocallyIntegrable (fun y : Rd d => Real.log ‖y - 0‖) volume := by
    simpa only [sub_zero] using HigherDimLQGMetric.markov_locallyIntegrable_log_norm hd
  rw [projPDist_apply hd (linGrowth_const_mul_id a) (measurable_const.mul measurable_id),
    LBMHigherDim.logDist, Distribution.ofFun_apply (hl.locallyIntegrableOn _)]
  simp only [smul_eq_mul, sub_zero]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((integrable_mul_log hd φ).const_mul a)
    ((HigherDimLQGMetric.integrable_testOn φ).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero hd] with x hx
  rw [projP_const_mul_id a hx]
  ring

/-- **`H = h − (Q − a) log|·| − a c_K`** on `Ω_good`, with `h = P(w − a·) + g` (`envField`). For `Q − a = γ` this is the
canonical `γ`-inserted field `h − γ log|·| − a c_K` (blueprint B, end of §B4; blueprint C §C.7.3.2). -/
theorem envH_eq [NeZero d] {a : ℝ} (Q : ℝ) {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    envH a Q ω = addConst (envField a ω - (Q - a) • LBMHigherDim.logDist d 0) (-(a * cK d)) := by
  have hd := one_le_of_neZero (d := d)
  have hl₁ := linGrowth_of_mem_goodSet hω
  ext φ
  rw [envH_of_mem hω, fieldH, envField, envRadial, indicator_of_mem hω,
    HigherDimLQGMetric.addConst_apply]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul]
  have hsplit : projPDist (d := d) ω.1 φ = projPDist (driftAdd (-a) ω.1) φ +
      projPDist (d := d) (fun t => a * t) φ := by
    rw [projPDist_apply hd (linGrowth_fst_of_mem_goodSet hω) ω.1.continuous.measurable,
      projPDist_apply hd hl₁ (driftAdd (-a) ω.1).continuous.measurable,
      projPDist_apply hd (linGrowth_const_mul_id a) (measurable_const.mul measurable_id),
      ← integral_add (integrable_mul_projP hd hl₁ (driftAdd (-a) ω.1).continuous.measurable φ)
        (integrable_mul_projP hd (linGrowth_const_mul_id a) (measurable_const.mul measurable_id) φ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : (ω.1 : ℝ → ℝ) = fun t => driftAdd (-a) ω.1 t + a * t := by
      funext t; simp only [Radial.driftAdd_apply]; ring
    simp only
    rw [e, projP_add hl₁ (linGrowth_const_mul_id a) (driftAdd (-a) ω.1).continuous.measurable
      (measurable_const.mul measurable_id)]
    ring
  rw [hsplit, projPDist_const_mul_id_apply]
  ring

end ConformalDimension.Field
