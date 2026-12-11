import GMCTilings.GMC.InsertWeights
import GMCTilings.GMC.NegLimit

/-!
# Deterministic estimates for T3 Lemma 4.C(d): the logarithmic energies of spheres

`lrS r x = ∫ ℓ(x + r u) dσ(u)`, the bound `I(σ_{r,x}, σ_{s,y}) ≤ -log|x-y| + C` for all radii, the limit `I(σ_{r,x}, σ_{r,y}) → -log|x-y|`, and the same for a sphere against a mollifier.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A continuous function is `σ`-integrable. -/
theorem integrable_unitSphereProb (hd : 1 ≤ d) {f : Rd d → ℝ} (hf : Continuous f) : Integrable f (unitSphereProb d) := by
  have := isProbabilityMeasure_unitSphereProb hd
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Rd d) 1).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
  exact hC u (by simp [hu])

/-- Averages of a nearly constant function. -/
theorem abs_integral_sub_le_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hi : Integrable f μ) {c ε : ℝ}
    (hb : ∀ᵐ u ∂μ, |f u - c| ≤ ε) : |(∫ u, f u ∂μ) - c| ≤ ε := by
  have e : (∫ u, f u ∂μ) - c = ∫ u, (f u - c) ∂μ := by
    rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [e]
  have := norm_integral_le_of_norm_le (integrable_const ε) (f := fun u => f u - c) (hb.mono fun u hu => by simpa using hu)
  simpa using this

/-- The constant of `sphPot_le_neg_log`. -/
noncomputable def cSph (d : ℕ) : ℝ := 2 ^ d + Real.log 2

theorem cSph_nonneg (d : ℕ) : 0 ≤ cSph d := by
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  unfold cSph
  positivity

/-- `ℓ(w) ≤ -log|w| + C`. -/
theorem sphPot_le_neg_log (hd : 2 ≤ d) (w : Rd d) : sphPot d w ≤ -Real.log ‖w‖ + cSph d := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h2d : (0 : ℝ) ≤ 2 ^ d := by positivity
  unfold cSph
  by_cases hw : 2 ≤ ‖w‖
  · have hb : ∀ᵐ u ∂(unitSphereProb d), -Real.log ‖w - u‖ ≤ -Real.log ‖w‖ + Real.log 2 := by
      filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
      have h1 : ‖w‖ / 2 ≤ ‖w - u‖ := by
        have := norm_sub_norm_le w u
        rw [hu] at this
        linarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_div (by linarith) (by norm_num)] at h2
      linarith
    have hi := (integrable_log_norm_sub_unitSphereProb hd w).neg
    have := integral_mono_ae hi (integrable_const (-Real.log ‖w‖ + Real.log 2)) hb
    simp only [integral_const, probReal_univ, one_smul] at this
    have e : sphPot d w = ∫ u, -Real.log ‖w - u‖ ∂(unitSphereProb d) := rfl
    rw [e]
    have hc : ∫ u, (-Real.log ‖w - u‖) ∂(unitSphereProb d) ≤ -Real.log ‖w‖ + Real.log 2 := this
    linarith
  · have h1 := sphPot_le hd w
    have h3 : Real.log ‖w‖ ≤ Real.log 2 := by
      by_cases h0 : ‖w‖ = 0
      · rw [h0, Real.log_zero]
        exact hlog2
      · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) (not_le.1 hw).le
    linarith

/-- `v ↦ -log|w - r v|` is `σ`-integrable. -/
theorem integrable_neg_log_sub_smul (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (w : Rd d) :
    Integrable (fun u : Rd d => -Real.log ‖w - r • u‖) (unitSphereProb d) := by
  have hpt : ∀ᵐ v ∂(unitSphereProb d), -Real.log ‖w - r • v‖ = -Real.log r + -Real.log ‖r⁻¹ • w - v‖ := by
    filter_upwards [ae_ne_of_smallBall (unitSphereProb_smallBall hd) (r⁻¹ • w)] with v hv
    have hne : ‖r⁻¹ • w - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hv))
    have e : w - r • v = r • (r⁻¹ • w - v) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr, Real.log_mul hr.ne' hne]
    ring
  have := isProbabilityMeasure_unitSphereProb (show 1 ≤ d by omega)
  exact ((integrable_const (-Real.log r)).add (integrable_log_norm_sub_unitSphereProb hd (r⁻¹ • w)).neg).congr
    (hpt.mono fun v hv => hv.symm)

/-- `∫ -log|x + r u - y| dσ(u) ≤ -log|x - y| + C`, with the integrability. -/
theorem integral_neg_log_add_smul_le (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {x y : Rd d} (hxy' : x ≠ y) :
    Integrable (fun u => -Real.log ‖x + r • u - y‖) (unitSphereProb d) ∧
      ∫ u, -Real.log ‖x + r • u - y‖ ∂(unitSphereProb d) ≤ -Real.log ‖x - y‖ + cSph d := by
  have hne : ∀ u : Rd d, ‖x + r • u - y‖ = ‖(y - x) - r • u‖ := fun u => by
    rw [← norm_neg]
    congr 1
    abel
  simp_rw [hne]
  have hi := integrable_neg_log_sub_smul hd hr (y - x)
  refine ⟨hi, ?_⟩
  rw [integral_neg_log_norm_sub_smul hd hr]
  have h1 := sphPot_le_neg_log hd (r⁻¹ • (y - x))
  have hn : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hxy'))
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, Real.log_mul (inv_ne_zero hr.ne') hn, Real.log_inv] at h1
  rw [norm_sub_rev x y]
  linarith

/-- `ℓ_r(x) = ∫ ℓ(x + r u) dσ(u) = I(σ_{r,x}, σ_{1,0})`. -/
noncomputable def lrS (r : ℝ) (x : Rd d) : ℝ := ∫ u, sphPot d (x + r • u) ∂(unitSphereProb d)

theorem logEnergy_sphMeas_one (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (x : Rd d) : logEnergy (sphMeas r x) (sphMeas 1 0) = lrS r x := by
  rw [logEnergy_sphMeas hd hr one_pos x 0, Real.log_one, neg_zero, zero_add]
  unfold lrS
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp

theorem measurable_lrS (hd : 2 ≤ d) (r : ℝ) : Measurable (lrS (d := d) r) := by
  have hc := continuous_sphPot (d := d) hd
  have hm : Measurable fun q : Rd d × Rd d => sphPot d (q.1 + r • q.2) := (hc.comp (by fun_prop)).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitSphereProb d)).measurable

theorem abs_lrS_le (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {R : ℝ} {x : Rd d} (hx : ‖x‖ ≤ R) : |lrS r x| ≤ 2 ^ d + Real.log (R + 2) := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have h := abs_integral_sphPot_le hd hr one_pos x 0 (L := R) hr1 (by simpa using hx)
  unfold lrS
  refine le_of_eq_of_le ?_ h
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp

theorem tendsto_lrS (hd : 2 ≤ d) (x : Rd d) : Tendsto (fun r => lrS r x) (𝓝[>] 0) (𝓝 (sphPot d x)) := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  have hc := continuous_sphPot (d := d) hd
  have e : sphPot d x = ∫ _u : Rd d, sphPot d x ∂(unitSphereProb d) := by simp
  rw [e]
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 ^ d + Real.log (‖x‖ + 1 + 1)) (Eventually.of_forall fun r => ?_) ?_
    (integrable_const _) (ae_of_all _ fun u => ?_)
  · exact (hc.comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hI] with r hr
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    rw [Real.norm_eq_abs]
    refine (abs_sphPot_le hd _).trans (add_le_add le_rfl (Real.log_le_log (by positivity) ?_))
    have h1 := norm_add_le x (r • u)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hu, mul_one] at h1
    linarith [hr.2]
  · refine hc.continuousAt.tendsto.comp ?_
    have h0 : Tendsto (fun r : ℝ => x + r • u) (𝓝 0) (𝓝 (x + (0 : ℝ) • u)) := (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds

/-- **`I(σ_{r,x}, σ_{s,y}) ≤ -log|x-y| + 2C`, for all radii.** -/
theorem logEnergy_sphMeas_le (hd : 2 ≤ d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {x y : Rd d} (hxy : x ≠ y) :
    logEnergy (sphMeas r x) (sphMeas s y) ≤ -Real.log ‖x - y‖ + 2 * cSph d := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  obtain ⟨hi, hb⟩ := integral_neg_log_add_smul_le hd hr hxy
  rw [logEnergy_sphMeas hd hr hs x y]
  have hc := continuous_sphPot (d := d) hd
  have hi2 : Integrable (fun u => sphPot d (s⁻¹ • (x + r • u - y))) (unitSphereProb d) :=
    integrable_unitSphereProb hd1 (hc.comp (by fun_prop))
  have hle : ∀ᵐ u ∂(unitSphereProb d), sphPot d (s⁻¹ • (x + r • u - y)) ≤ Real.log s + (-Real.log ‖x + r • u - y‖ + cSph d) := by
    filter_upwards [ae_ne_of_smallBall (unitSphereProb_smallBall hd) (r⁻¹ • (y - x))] with u hu
    have hne : x + r • u - y ≠ 0 := by
      intro h0
      apply hu
      have h1 : r • u = y - x := by
        have : x + r • u - y = r • u - (y - x) := by abel
        rw [this, sub_eq_zero] at h0
        exact h0
      rw [← h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have h1 := sphPot_le_neg_log hd (s⁻¹ • (x + r • u - y))
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, Real.log_mul (inv_ne_zero hs.ne') (norm_ne_zero_iff.2 hne), Real.log_inv] at h1
    linarith
  have i1 : Integrable (fun u => -Real.log ‖x + r • u - y‖ + cSph d) (unitSphereProb d) := hi.add (integrable_const _)
  have i2 : Integrable (fun u => Real.log s + (-Real.log ‖x + r • u - y‖ + cSph d)) (unitSphereProb d) := (integrable_const _).add i1
  have h3 := integral_mono_ae hi2 i2 hle
  rw [integral_add (integrable_const _) i1, integral_add hi (integrable_const _)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

/-- For `x ≠ y`: `I(σ_{r,x}, σ_{r,y}) → -log|x-y|`. -/
theorem tendsto_logEnergy_sphMeas (hd : 2 ≤ d) {x y : Rd d} (hxy : x ≠ y) :
    Tendsto (fun r => logEnergy (sphMeas r x) (sphMeas r y)) (𝓝[>] 0) (𝓝 (-Real.log ‖x - y‖)) := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
  set D := ‖x - y‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 hne
  have hc := continuous_sphPot (d := d) hd
  have hkey : ∀ r, 0 < r → 4 * r ≤ D → |logEnergy (sphMeas r x) (sphMeas r y) - -Real.log D| ≤ 4 * r / D := by
    intro r hr hrD
    rw [logEnergy_sphMeas hd hr hr x y]
    have hi3 : Integrable (fun u => sphPot d (r⁻¹ • (x + r • u - y))) (unitSphereProb d) :=
      integrable_unitSphereProb hd1 (hc.comp (by fun_prop))
    have hi4 : Integrable (fun u => -Real.log r + sphPot d (r⁻¹ • (x + r • u - y))) (unitSphereProb d) := (integrable_const _).add hi3
    have e : -Real.log r + ∫ u, sphPot d (r⁻¹ • (x + r • u - y)) ∂(unitSphereProb d) =
        ∫ u, (-Real.log r + sphPot d (r⁻¹ • (x + r • u - y))) ∂(unitSphereProb d) := by
      rw [integral_add (integrable_const _) hi3, integral_const, probReal_univ, one_smul]
    rw [e]
    refine abs_integral_sub_le_of_ae hi4 ?_
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    rw [← integral_neg_log_norm_sub_smul hd hr (x + r • u - y)]
    refine abs_integral_sub_le_of_ae (integrable_neg_log_sub_smul hd hr _) ?_
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with v hv
    set p : Rd d := r • u - r • v with hp
    have hpn : ‖p‖ ≤ 2 * r := by
      have h1 := norm_sub_le (r • u) (r • v)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, hv] at h1
      rw [hp]
      linarith
    have e2 : x + r • u - y - r • v = (x - y) + p := by rw [hp]; abel
    have h3 := abs_log_norm_add_sub_le hne (p := p) (by rw [← hD]; linarith)
    rw [← e2, ← hD] at h3
    have e3 : -Real.log ‖x + r • u - y - r • v‖ - -Real.log D = -(Real.log ‖x + r • u - y - r • v‖ - Real.log D) := by ring
    rw [e3, abs_neg]
    refine h3.trans ?_
    rw [div_le_div_iff_of_pos_right hD0]
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < min (D / 4) (ε * D / 8) := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
  have h1 : r < D / 4 := hr.2.trans_le (min_le_left _ _)
  have h2 : r < ε * D / 8 := hr.2.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  refine (hkey r hr.1 (by linarith)).trans_lt ?_
  rw [div_lt_iff₀ hD0]
  have hεD : 0 < ε * D := mul_pos hε hD0
  linarith

theorem measurable_logEnergy_sphMeas (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    Measurable fun p : Rd d × Rd d => logEnergy (sphMeas r p.1) (sphMeas r p.2) := by
  have hc := continuous_sphPot (d := d) hd
  have e : (fun p : Rd d × Rd d => logEnergy (sphMeas r p.1) (sphMeas r p.2)) =
      fun p => -Real.log r + ∫ u, sphPot d (r⁻¹ • (p.1 + r • u - p.2)) ∂(unitSphereProb d) := by
    funext p
    exact logEnergy_sphMeas hd hr hr p.1 p.2
  rw [e]
  have hm : Measurable fun q : (Rd d × Rd d) × Rd d => sphPot d (r⁻¹ • (q.1.1 + r • q.2 - q.1.2)) := (hc.comp (by fun_prop)).measurable
  exact measurable_const.add (hm.stronglyMeasurable.integral_prod_right' (ν := unitSphereProb d)).measurable

/-- `∫ pot(m)(x + r u) dσ(u)`. -/
noncomputable def potS (m : TestRd d) (r : ℝ) (x : Rd d) : ℝ := ∫ u, markovLogPot m (x + r • u) ∂(unitSphereProb d)

theorem measurable_potS_mollTest (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Measurable fun p : Rd d × Rd d => potS (mollTest δ p.2) r p.1 := by
  have hQ := continuous_markovLogPot hd (mollTest δ (0 : Rd d))
  have e : (fun p : Rd d × Rd d => potS (mollTest δ p.2) r p.1) =
      fun p => ∫ u, markovLogPot (mollTest δ (0 : Rd d)) (p.1 + r • u - p.2) ∂(unitSphereProb d) := by
    funext p
    unfold potS
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    exact markovLogPot_mollTest_translate hδ p.2 _
  rw [e]
  have hm : Measurable fun q : (Rd d × Rd d) × Rd d => markovLogPot (mollTest δ (0 : Rd d)) (q.1.1 + r • q.2 - q.1.2) := (hQ.comp (by fun_prop)).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitSphereProb d)).measurable

/-- The bound of the sphere against the mollifier, for all radii. -/
theorem potS_mollTest_le (hd : 2 ≤ d) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) {x y : Rd d} (hxy : x ≠ y) :
    potS (mollTest δ y) r x ≤ -Real.log ‖x - y‖ + cSph d + cPotUp d := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  obtain ⟨hi, hb⟩ := integral_neg_log_add_smul_le hd hr hxy
  have hc := continuous_markovLogPot hd1 (mollTest δ y)
  have hi2 : Integrable (fun u => markovLogPot (mollTest δ y) (x + r • u)) (unitSphereProb d) :=
    integrable_unitSphereProb hd1 (hc.comp (by fun_prop))
  have hle : ∀ᵐ u ∂(unitSphereProb d), markovLogPot (mollTest δ y) (x + r • u) ≤ -Real.log ‖x + r • u - y‖ + cPotUp d := by
    filter_upwards [ae_ne_of_smallBall (unitSphereProb_smallBall hd) (r⁻¹ • (y - x))] with u hu
    have hne : x + r • u - y ≠ 0 := by
      intro h0
      apply hu
      have h1 : r • u = y - x := by
        have : x + r • u - y = r • u - (y - x) := by abel
        rw [this, sub_eq_zero] at h0
        exact h0
      rw [← h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have h1 := markovLogPot_mollTest_le hd1 hδ y (x + r • u)
    have h2 : Real.log ‖x + r • u - y‖ ≤ Real.log (max ‖x + r • u - y‖ δ) :=
      Real.log_le_log (norm_pos_iff.2 hne) (le_max_left _ _)
    linarith
  have i1 : Integrable (fun u => -Real.log ‖x + r • u - y‖ + cPotUp d) (unitSphereProb d) := hi.add (integrable_const _)
  have h3 := integral_mono_ae hi2 i1 hle
  rw [integral_add hi (integrable_const _)] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  unfold potS
  linarith

/-- For `x ≠ y`: the energy of the sphere against the mollifier tends to `-log|x-y|`. -/
theorem tendsto_potS_mollTest (hd : 2 ≤ d) {x y : Rd d} (hxy : x ≠ y) :
    Tendsto (fun r => potS (mollTest r y) r x) (𝓝[>] 0) (𝓝 (-Real.log ‖x - y‖)) := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
  set D := ‖x - y‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 hne
  have hkey : ∀ r, 0 < r → 4 * r ≤ D → |potS (mollTest r y) r x - -Real.log D| ≤ 4 * r / D := by
    intro r hr hrD
    have hc := continuous_markovLogPot hd1 (mollTest r y)
    have hi0 : Integrable (fun u => markovLogPot (mollTest r y) (x + r • u)) (unitSphereProb d) :=
      integrable_unitSphereProb hd1 (hc.comp (by fun_prop))
    refine abs_integral_sub_le_of_ae hi0 ?_
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    have e : markovLogPot (mollTest r y) (x + r • u) = ∫ v, mollTest r y v * -Real.log ‖x + r • u - v‖ := by
      unfold markovLogPot
      exact integral_congr_ae (ae_of_all _ fun v => mul_comm _ _)
    rw [e]
    have hi2 : Integrable fun v => mollTest r y v * -Real.log ‖x + r • u - v‖ :=
      (integrable_mul_log hd1 (mollTest r y) (x + r • u)).congr (ae_of_all _ fun v => mul_comm _ _)
    refine abs_integral_mollTest_sub_le hr hi2 fun v hv => ?_
    set p : Rd d := r • u - (v - y) with hp
    have hpn : ‖p‖ ≤ 2 * r := by
      have h1 := norm_sub_le (r • u) (v - y)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one] at h1
      rw [hp]
      linarith
    have e2 : x + r • u - v = (x - y) + p := by rw [hp]; abel
    have h3 := abs_log_norm_add_sub_le hne (p := p) (by rw [← hD]; linarith)
    rw [← e2, ← hD] at h3
    have e3 : -Real.log ‖x + r • u - v‖ - -Real.log D = -(Real.log ‖x + r • u - v‖ - Real.log D) := by ring
    rw [e3, abs_neg]
    refine h3.trans ?_
    rw [div_le_div_iff_of_pos_right hD0]
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < min (D / 4) (ε * D / 8) := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
  have h1 : r < D / 4 := hr.2.trans_le (min_le_left _ _)
  have h2 : r < ε * D / 8 := hr.2.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  refine (hkey r hr.1 (by linarith)).trans_lt ?_
  rw [div_lt_iff₀ hD0]
  have hεD : 0 < ε * D := mul_pos hε hD0
  linarith

/-! ### The kernels -/

/-- `|f(x)| |g(y)| |x-y|^{-κ}` is integrable. -/
theorem integrable_mul_rz (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < d) {f g : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * rz κ (p.1 - p.2) := by
  obtain ⟨R₁, hR₁⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨R₂, hR₂⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max (max R₁ R₂) 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hfR : ∀ x, ¬ ‖x‖ ≤ R → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₁ hm : ‖x‖ ≤ R₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hgR : ∀ x, ¬ ‖x‖ ≤ R → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₂ hm : ‖x‖ ≤ R₂).trans ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨A₁, hA₁⟩ := hf.bounded_above_of_compact_support hfc
  obtain ⟨A₂, hA₂⟩ := hg.bounded_above_of_compact_support hgc
  have hT := integrable_triKer (d := d) (α₁ := 0) (α₂ := 0) (α₃ := κ) (R := R) hd le_rfl hκ0 (by linarith)
    (by norm_num; omega) (z := 0) (by simpa using hR0)
  have hmeas : Measurable fun p : Rd d × Rd d => f p.1 * g p.2 * rz κ (p.1 - p.2) :=
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).measurable.mul ((measurable_rz _).comp (measurable_fst.sub measurable_snd))
  refine (hT.const_mul (A₁ * A₂)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h3 : 0 ≤ A₁ := by simpa using (norm_nonneg _).trans (hA₁ 0)
  have h4 : 0 ≤ A₂ := by simpa using (norm_nonneg _).trans (hA₂ 0)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (rz_nonneg _ _)]
  by_cases hmem : p ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
  · unfold triKer
    rw [indicator_of_mem hmem]
    have e : rz (0 : ℝ) (p.1 - (0 : Rd d)) * rz (0 : ℝ) (p.2 - (0 : Rd d)) * rz κ (p.1 - p.2) = rz κ (p.1 - p.2) := by
      simp [rz]
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hA₁ _) (hA₂ _) (norm_nonneg _) h3) (rz_nonneg _ _)
  · have h0 : ‖f p.1‖ * ‖g p.2‖ = 0 := by
      have : ¬ (‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) := by simpa [mem_prod] using hmem
      by_cases h1 : ‖p.1‖ ≤ R
      · have h2 : ¬ ‖p.2‖ ≤ R := fun h2 => this ⟨h1, h2⟩
        simp [hgR _ h2]
      · simp [hfR _ h1]
    rw [h0, zero_mul]
    exact mul_nonneg (mul_nonneg h3 h4) (triKer_nonneg _ _ _ _ _ _)

/-- **Dominated convergence for the two-point kernels.** -/
theorem tendsto_integral_kernel (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < d) {f g : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) {K : ℝ → Rd d × Rd d → ℝ} {K₀ : Rd d × Rd d → ℝ} (hKm : ∀ᶠ r in 𝓝[>] (0 : ℝ), Measurable (K r))
    (hK0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p, 0 ≤ K r p)
    (hdom : ∀ R : ℝ, ∃ c : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : Rd d × Rd d, ‖p.1‖ ≤ R → ‖p.2‖ ≤ R → p.1 ≠ p.2 → K r p ≤ c * rz κ (p.1 - p.2))
    (hlim : ∀ᵐ p : Rd d × Rd d, Tendsto (fun r => K r p) (𝓝[>] 0) (𝓝 (K₀ p))) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * K r p) ∧
      Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * K r p) (𝓝[>] 0) (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * K₀ p)) := by
  obtain ⟨R₁, hR₁⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨R₂, hR₂⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Rd d)
  set R := max R₁ R₂ with hRdef
  have hfR : ∀ x, ¬ ‖x‖ ≤ R → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₁ hm : ‖x‖ ≤ R₁).trans (le_max_left _ _))
  have hgR : ∀ x, ¬ ‖x‖ ≤ R → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hm =>
    hx ((by simpa using hR₂ hm : ‖x‖ ≤ R₂).trans (le_max_right _ _))
  obtain ⟨c, hc⟩ := hdom R
  have hI := integrable_mul_rz hd hκ0 hκ hf.norm (hfc.norm) hg.norm (hgc.norm)
  have hbound : Integrable fun p : Rd d × Rd d => ‖f p.1‖ * ‖g p.2‖ * rz κ (p.1 - p.2) * |c| := hI.mul_const _
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ p : Rd d × Rd d, ‖f p.1 * g p.2 * K r p‖ ≤ ‖f p.1‖ * ‖g p.2‖ * rz κ (p.1 - p.2) * |c| := by
    filter_upwards [hc, hK0] with r h1 h2
    filter_upwards [ae_fst_ne_snd hd] with p hp
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (h2 p)]
    by_cases h3 : ‖p.1‖ ≤ R
    · by_cases h4 : ‖p.2‖ ≤ R
      · have h5 := (h1 p h3 h4 hp).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (rz_nonneg _ _))
        calc ‖f p.1‖ * ‖g p.2‖ * K r p ≤ ‖f p.1‖ * ‖g p.2‖ * (|c| * rz κ (p.1 - p.2)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring
      · simp [hgR _ h4]
    · simp [hfR _ h3]
  have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), Measurable fun p : Rd d × Rd d => f p.1 * g p.2 * K r p := by
    filter_upwards [hKm] with r hr
    exact ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).measurable.mul hr
  refine ⟨?_, ?_⟩
  · filter_upwards [hb, hmeas] with r h1 h2
    exact hbound.mono' h2.aestronglyMeasurable h1
  · refine tendsto_integral_filter_of_dominated_convergence _ (hmeas.mono fun r hr => hr.aestronglyMeasurable) hb hbound ?_
    filter_upwards [hlim] with p hp
    exact hp.const_mul _

end GMCTilings
