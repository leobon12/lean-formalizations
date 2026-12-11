import LBMHigherDim.GMC.L1Phase.MollIdent

/-!
# Log bounds for spherical averages, two scales (packet LBM-GMC1; blueprint L1, Lemma L1.3 (a) for spheres)

For the unit sphere law `σ`, `σ_{r,x}` its image under `u ↦ x + r u`, GMCTilings' mollifier `ρ_{t,z}`:
* `logEnergy_sphMeas_le_max`: `I(σ_{r,x}, σ_{s,y}) ≤ −log max(r, s, |x−y|) + 2 c_σ`;
* `potS_mollTest_le_max`: `∫ U_{ρ_{t,z}}(x + εu) dσ(u) ≤ −log max(ε, t, |x−z|) + c_σ + c_ρ` (`U_ρ` the log potential);
* `potS_mollTest_ge`: `∫ U_{ρ_{t,z}}(x + εu) dσ(u) ≥ −log(|x−z| + ε + t)`;
* `tendsto_potS_zero`: `∫ U_m(x + εu) dσ(u) → U_m(x)` as `ε ↓ 0`; `continuous_lrS`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem two_pow_le_cSph (d : ℕ) : (2 : ℝ) ^ d ≤ cSph d := by
  unfold cSph
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

/-- `I(σ_{r,x}, σ_{s,y}) ≤ −log max(r, s, |x−y|) + 2c_σ`. -/
theorem logEnergy_sphMeas_le_max (hd : 2 ≤ d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : Rd d) :
    logEnergy (sphMeas r x) (sphMeas s y) ≤ -Real.log (max (max r s) ‖x - y‖) + 2 * cSph d := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  have hc := cSph_nonneg d
  have h2d := two_pow_le_cSph d
  -- the bound `−log s + 2^d`
  have hS : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (p q : Rd d),
      logEnergy (sphMeas a p) (sphMeas b q) ≤ -Real.log b + cSph d := by
    intro a b ha hb p q
    rw [logEnergy_sphMeas hd ha hb p q]
    have hi : ∫ u, sphPot d (b⁻¹ • (p + a • u - q)) ∂(unitSphereProb d) ≤ 2 ^ d := by
      calc ∫ u, sphPot d (b⁻¹ • (p + a • u - q)) ∂(unitSphereProb d) ≤ ∫ _u, (2 : ℝ) ^ d ∂(unitSphereProb d) :=
            integral_mono (integrable_unitSphereProb hd1 ((continuous_sphPot hd).comp (by fun_prop)))
              (integrable_const _) fun u => sphPot_le hd _
        _ = 2 ^ d := by simp
    linarith
  have h1 := hS r s hr hs x y
  have h2 : logEnergy (sphMeas r x) (sphMeas s y) ≤ -Real.log r + cSph d := by
    rw [logEnergy_comm]
    exact hS s r hs hr y x
  rcases eq_or_ne x y with hxy | hxy
  · subst hxy
    rw [sub_self, norm_zero, max_eq_left (le_max_of_le_left hr.le)]
    rcases le_total r s with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · have h3 := logEnergy_sphMeas_le hd hr hs hxy
    have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rcases le_total (max r s) ‖x - y‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]
      rcases le_total r s with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith

/-- `U_{ρ_{t,z}}(w) ≥ −log(|w − z| + t)`. -/
theorem markovLogPot_mollTest_ge (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (z w : Rd d) :
    -Real.log (‖w - z‖ + t) ≤ markovLogPot (mollTest t z) w := by
  unfold markovLogPot
  have hb : ∀ᵐ v ∂(volume : Measure (Rd d)), mollTest t z v * (-Real.log (‖w - z‖ + t)) ≤
      -Real.log ‖w - v‖ * mollTest t z v := by
    filter_upwards [ae_ne_point hd w] with v hvw
    by_cases hv : t ≤ ‖v - z‖
    · rw [mollTest_eq_zero ht hv]
      simp
    · have hv' : ‖v - z‖ < t := not_le.1 hv
      have hn : ‖w - v‖ ≤ ‖w - z‖ + t := by
        have e : w - v = (w - z) - (v - z) := by abel
        rw [e]
        linarith [norm_sub_le (w - z) (v - z)]
      have hpos : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw.symm)
      have h3 : Real.log ‖w - v‖ ≤ Real.log (‖w - z‖ + t) := Real.log_le_log hpos hn
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (mollTest_nonneg ht z v)
  have h4 := integral_mono_ae ((integrable_mollTest t z).mul_const _) (integrable_mul_log hd _ w) hb
  rwa [integral_mul_const, integral_mollTest ht, one_mul] at h4

/-- `∫ U_{ρ_{t,z}}(x + εu) dσ(u) ≥ −log(|x − z| + ε + t)`. -/
theorem potS_mollTest_ge (hd : 2 ≤ d) {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (z x : Rd d) :
    -Real.log (‖x - z‖ + ε + t) ≤ potS (mollTest t z) ε x := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  unfold potS
  have hc := continuous_markovLogPot hd1 (mollTest t z)
  have hi : Integrable (fun u => markovLogPot (mollTest t z) (x + ε • u)) (unitSphereProb d) :=
    integrable_unitSphereProb hd1 (hc.comp (by fun_prop))
  have hb : ∀ᵐ u ∂(unitSphereProb d), -Real.log (‖x - z‖ + ε + t) ≤ markovLogPot (mollTest t z) (x + ε • u) := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    refine le_trans ?_ (markovLogPot_mollTest_ge hd1 ht z (x + ε • u))
    have hn : ‖x + ε • u - z‖ + t ≤ ‖x - z‖ + ε + t := by
      have e : x + ε • u - z = (x - z) + ε • u := by abel
      rw [e]
      have := norm_add_le (x - z) (ε • u)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, hu, mul_one] at this
      linarith
    have hpos : 0 < ‖x + ε • u - z‖ + t := by positivity
    have := Real.log_le_log hpos hn
    linarith
  have := integral_mono_ae (integrable_const _) hi hb
  simpa using this

/-- `∫ U_{ρ_{t,z}}(x + εu) dσ(u) ≤ −log max(ε, t, |x−z|) + c_σ + c_ρ`. -/
theorem potS_mollTest_le_max (hd : 2 ≤ d) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (z x : Rd d) :
    potS (mollTest t z) ε x ≤ -Real.log (max (max ε t) ‖x - z‖) + cSph d + cPotUp d := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  have hc := cSph_nonneg d
  have h2d := two_pow_le_cSph d
  have hcP := continuous_markovLogPot hd1 (mollTest t z)
  have hi : Integrable (fun u => markovLogPot (mollTest t z) (x + ε • u)) (unitSphereProb d) :=
    integrable_unitSphereProb hd1 (hcP.comp (by fun_prop))
  -- the bound `−log t`
  have h1 : potS (mollTest t z) ε x ≤ -Real.log t + cPotUp d := by
    unfold potS
    have hb : ∀ u, markovLogPot (mollTest t z) (x + ε • u) ≤ -Real.log t + cPotUp d := fun u => by
      have h := markovLogPot_mollTest_le hd1 ht z (x + ε • u)
      have := Real.log_le_log ht (le_max_right ‖x + ε • u - z‖ t)
      linarith
    have := integral_mono hi (integrable_const _) hb
    simpa using this
  -- the bound `−log ε + 2^d`
  have h2 : potS (mollTest t z) ε x ≤ -Real.log ε + cSph d + cPotUp d := by
    unfold potS
    have hb : ∀ᵐ u ∂(unitSphereProb d), markovLogPot (mollTest t z) (x + ε • u) ≤
        -Real.log ‖(z - x) - ε • u‖ + cPotUp d := by
      filter_upwards [ae_ne_of_smallBall (unitSphereProb_smallBall hd) (ε⁻¹ • (z - x))] with u hu
      have hne : (z - x) - ε • u ≠ 0 := by
        intro h0
        apply hu
        rw [sub_eq_zero] at h0
        rw [h0, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      have h := markovLogPot_mollTest_le hd1 ht z (x + ε • u)
      have e : ‖x + ε • u - z‖ = ‖(z - x) - ε • u‖ := by rw [← norm_neg]; congr 1; abel
      rw [e] at h
      have := Real.log_le_log (norm_pos_iff.2 hne) (le_max_left ‖(z - x) - ε • u‖ t)
      linarith
    have hi2 := integrable_neg_log_sub_smul hd hε (z - x)
    have := integral_mono_ae hi (g := fun u => -Real.log ‖(z - x) - ε • u‖ + cPotUp d)
      (by exact hi2.add (integrable_const (cPotUp d))) hb
    rw [integral_add hi2 (integrable_const _), integral_neg_log_norm_sub_smul hd hε] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    have := sphPot_le hd (ε⁻¹ • (z - x))
    linarith
  rcases eq_or_ne x z with hxz | hxz
  · subst hxz
    rw [sub_self, norm_zero, max_eq_left (le_max_of_le_left hε.le)]
    rcases le_total ε t with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · have h3 := potS_mollTest_le hd ht hε hxz
    rcases le_total (max ε t) ‖x - z‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]
      rcases le_total ε t with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith

/-- `∫ U_m(x + εu) dσ(u) → U_m(x)` as `ε ↓ 0`. -/
theorem tendsto_potS_zero (hd : 2 ≤ d) (m : TestRd d) (x : Rd d) :
    Tendsto (fun ε => potS m ε x) (𝓝[>] 0) (𝓝 (markovLogPot m x)) := by
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_unitSphereProb hd1
  have hc : Continuous fun ε : ℝ => ∫ u, markovLogPot m (x + ε • u) ∂(unitSphereProb d) :=
    continuous_integral_unitSphereProb (g := fun ε u => markovLogPot m (x + ε • u))
      ((continuous_markovLogPot hd1 m).comp (by fun_prop))
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [potS] using h0

theorem continuous_lrS (hd : 2 ≤ d) (r : ℝ) : Continuous (lrS (d := d) r) :=
  continuous_integral_unitSphereProb (g := fun x u => sphPot d (x + r • u))
    ((continuous_sphPot hd).comp (by fun_prop))

end LBMHigherDim
