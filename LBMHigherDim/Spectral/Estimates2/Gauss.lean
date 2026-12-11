import LBMHigherDim.Spectral.Estimates.TheoremB

/-!
# Block SPEC, part 3: elementary tools for Lemma L3.11 and Lemma 5.18 (packet LBM-SPEC3)

* `SpecEst2.setLIntegral_Ioi_one_le_tsum`: for `a` nonincreasing on `(1,∞)` with `a ≤ 1`,
  `∫_1^∞ a(t) dt/t ≤ 1 + 3 Σ_m a(2·4^m)` (dyadic blocks; no measurability of `a` needed);
* `SpecEst2.min_inv_mul_le`: `min(1,(λY)^{-1}) ≤ 1{λ < v} + v^{-1} Y^{-1}`;
* `SpecEst2.measure_le_exp_le_of_hasGaussianLaw`: Markov's inequality for `e^{aZ}`, `Z` a centred Gaussian;
* `SpecEst2.normLGFLaw_zoomFactor_lt_le`: the Gaussian lower tail of `λ_{2^m}` at LARGE scales (blueprint L3, Lemma L3.11,
  F6 for `c ≥ 1`): `P(λ_{2^m} < 2^{mϰ/2}) ≤ e^{sV₀} (e^{−sL})^m`, `s = ϰ²/(8α²)`, `L = log 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace SpecEst2

variable {d : ℕ}

/-- Dyadic blocks for a nonincreasing integrand against `dt/t` on `(1,∞)`. -/
theorem setLIntegral_Ioi_one_le_tsum (a : ℝ → ℝ≥0∞) (ha : ∀ s t : ℝ, 1 < s → s ≤ t → a t ≤ a s)
    (ha1 : ∀ t, a t ≤ 1) :
    ∫⁻ t in Ioi (1 : ℝ), a t * ENNReal.ofReal t⁻¹ ≤ 1 + 3 * ∑' m : ℕ, a (2 * 4 ^ m) := by
  set b : ℕ → ℝ≥0∞ := fun m => a (2 * 4 ^ m) * ENNReal.ofReal (1 / (2 * 4 ^ m)) with hb
  set g : ℝ → ℝ≥0∞ := fun t => (Ioo (1 : ℝ) 2).indicator 1 t +
    ∑' m : ℕ, (Ico (2 * 4 ^ m : ℝ) (2 * 4 ^ (m + 1))).indicator (fun _ => b m) t with hg
  have hgm : Measurable g :=
    (measurable_one.indicator measurableSet_Ioo).add
      (Measurable.tsum fun m => measurable_const.indicator measurableSet_Ico)
  have hle : ∀ t ∈ Ioi (1 : ℝ), a t * ENNReal.ofReal t⁻¹ ≤ g t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := ht
    rcases lt_or_ge t 2 with h2 | h2
    · refine le_trans ?_ (le_add_right (le_of_eq (indicator_of_mem (show t ∈ Ioo (1 : ℝ) 2 from ⟨ht1, h2⟩) _).symm))
      have : ENNReal.ofReal t⁻¹ ≤ 1 := ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ht1.le)
      simpa using mul_le_mul' (ha1 t) this
    · obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ t / 2 by linarith) (show (1 : ℝ) < 4 by norm_num)
      refine le_trans ?_ (le_add_left (ENNReal.le_tsum m))
      have hmem : t ∈ Ico (2 * 4 ^ m : ℝ) (2 * 4 ^ (m + 1)) := ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hmem]
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      refine mul_le_mul' (ha _ _ (by linarith) (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
  calc ∫⁻ t in Ioi (1 : ℝ), a t * ENNReal.ofReal t⁻¹ ≤ ∫⁻ t in Ioi (1 : ℝ), g t := setLIntegral_mono hgm hle
    _ ≤ ∫⁻ t, g t := setLIntegral_le_lintegral _ _
    _ = 1 + 3 * ∑' m : ℕ, a (2 * 4 ^ m) := by
      rw [hg, lintegral_add_left (measurable_one.indicator measurableSet_Ioo), lintegral_indicator_one measurableSet_Ioo,
        Real.volume_Ioo, lintegral_tsum fun m => (measurable_const.indicator measurableSet_Ico).aemeasurable]
      simp_rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
      rw [← ENNReal.tsum_mul_left]
      congr 1
      · norm_num
      · refine tsum_congr fun m => ?_
        rw [hb, mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (3 : ℝ≥0∞)]
        congr 1
        rw [show (1 : ℝ) / (2 * 4 ^ m) * (2 * 4 ^ (m + 1) - 2 * 4 ^ m) = 3 by
          rw [pow_succ]; field_simp; ring]
        norm_num

/-- `min(1,(λY)^{-1}) ≤ 1{λ < v} + v^{-1} Y^{-1}`. -/
theorem min_inv_mul_le {l v : ℝ} (hv : 0 < v) (Y : ℝ≥0∞) :
    min 1 (ENNReal.ofReal l * Y)⁻¹ ≤ {x : ℝ | x < v}.indicator 1 l + ENNReal.ofReal v⁻¹ * Y⁻¹ := by
  by_cases h : l < v
  · rw [indicator_of_mem (show l ∈ {x : ℝ | x < v} from h)]
    exact (min_le_left _ _).trans (le_add_right le_rfl)
  · rw [indicator_of_notMem (show l ∉ {x : ℝ | x < v} from h), zero_add]
    refine (min_le_right _ _).trans ?_
    rw [ENNReal.ofReal_inv_of_pos hv, ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hv).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact ENNReal.inv_le_inv.2 (mul_le_mul' (ENNReal.ofReal_le_ofReal (not_lt.1 h)) le_rfl)

/-- Markov's inequality for `e^{aZ}`, `Z` a centred Gaussian with `Var Z ≤ V`:
`P(T ≤ e^{aZ}) ≤ e^{V (pa)²/2} / T^p`. -/
theorem measure_le_exp_le_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hm : P[Z] = 0) {V : ℝ} (hV : Var[Z; P] ≤ V) (a : ℝ) {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) :
    P {ω | T ≤ Real.exp (a * Z ω)} ≤ ENNReal.ofReal (Real.exp (V * (p * a) ^ 2 / 2) / T ^ p) := by
  have hi := integrable_exp_mul_of_hasGaussianLaw hZ (p * a)
  have hEm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (p * a * Z ω))) P :=
    (Real.measurable_exp.comp_aemeasurable (hZ.aemeasurable.const_mul (p * a))).ennreal_ofReal
  have hsub : {ω | T ≤ Real.exp (a * Z ω)} ⊆
      {ω | ENNReal.ofReal (T ^ p) ≤ ENNReal.ofReal (Real.exp (p * a * Z ω))} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (p * a * Z ω) = Real.exp (a * Z ω) ^ p := by
      rw [← Real.exp_mul]; ring_nf
    rw [this]
    exact Real.rpow_le_rpow hT.le hω hp.le
  have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div hEm (by simpa using hTp) ENNReal.ofReal_ne_top).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => (Real.exp_pos _).le),
    ← ENNReal.ofReal_div_of_pos hTp]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hTp.le)
  rw [integral_exp_mul_of_hasGaussianLaw hZ hm]
  exact Real.exp_le_exp.2 (by have := sq_nonneg (p * a); nlinarith)

/-- **The Gaussian lower tail of `λ_{2^m}`** (blueprint L3, Lemma L3.11, F6 at large scales): with `L = log 2`,
`s = ϰ²/(8α²)` and `V₀ = 2 E_d + 2 log 2`, `P(λ_{2^m} < 2^{mϰ/2}) ≤ e^{s V₀} (e^{−sL})^m`. -/
theorem normLGFLaw_zoomFactor_lt_le (hd : 2 ≤ d) {α β : ℝ} (hα : 0 < α) (hκ : 0 < specKappa α β) (m : ℕ) :
    normLGFLaw d {g | zoomFactor α β ((2 : ℝ) ^ m) g < Real.exp (m * Real.log 2 * specKappa α β / 2)} ≤
      ENNReal.ofReal (Real.exp ((2 * sphEnergy d + 2 * Real.log 2) * (specKappa α β ^ 2 / (8 * α ^ 2))) *
        Real.exp (-(specKappa α β ^ 2 / (8 * α ^ 2) * Real.log 2)) ^ m) := by
  have hP := (normLGFLaw_spec d hd).1
  have hh := (normLGFLaw_spec d hd).2.1
  set κ := specKappa α β with hκdef
  set L := Real.log 2 with hL
  have hLpos : 0 < L := Real.log_pos (by norm_num)
  set V₀ : ℝ := 2 * sphEnergy d + 2 * L with hV₀
  set c : ℝ := (2 : ℝ) ^ m with hc
  have hcpos : 0 < c := by positivity
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hG := hh.1.hasGaussianLaw_sphereAvg_sub hd one_pos hcpos (0 : Rd d) 0
  simp only [id] at hG
  set Z : DistRd d → ℝ := fun g => sphereAvg g 1 0 - sphereAvg g c 0 with hZ
  have hV : Var[Z; normLGFLaw d] ≤ m * L + V₀ := by
    have h := hh.1.variance_sphereAvg_sub_le_log hd one_pos hcpos (0 : Rd d) 0
    simp only [id, sub_self, norm_zero, zero_div, zero_add, div_one] at h
    refine h.trans ?_
    have h1 : Real.log c = m * L := by rw [hc, Real.log_pow]
    have h2 : Real.log (1 / c + 1) ≤ L := Real.log_le_log (by positivity)
      (by have := (div_le_one hcpos).2 hc1; linarith)
    rw [h1, hV₀]; linarith
  set p : ℝ := κ / (2 * α ^ 2) with hp
  have hppos : 0 < p := by positivity
  set T : ℝ := Real.exp (m * L * κ / 2) with hT
  have hsub : {g : DistRd d | zoomFactor α β c g < T} ≤ᵐ[normLGFLaw d] {g | T ≤ Real.exp (α * Z g)} := by
    filter_upwards [hh.2] with g hg1 hg
    have hg1' : sphereAvg g 1 0 = 0 := hg1
    change zoomFactor α β c g < T at hg
    change T ≤ Real.exp (α * Z g)
    unfold zoomFactor at hg
    rw [Real.rpow_def_of_pos hcpos, ← Real.exp_add, hT, Real.exp_lt_exp, hc, Real.log_pow] at hg
    rw [hT, Real.exp_le_exp, hZ]
    simp only [hg1', zero_sub]
    rw [← hκdef] at hg
    nlinarith
  refine (measure_mono_ae hsub).trans ((measure_le_exp_le_of_hasGaussianLaw hG.1 hG.2 hV α (Real.exp_pos _) hppos).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [← Real.exp_mul, ← Real.exp_sub, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [hp]
  field_simp
  ring

end SpecEst2

end LBMHigherDim
