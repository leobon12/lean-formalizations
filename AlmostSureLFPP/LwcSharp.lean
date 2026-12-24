import AlmostSureLFPP.LwcSpec
import AlmostSureLFPP.NeaSharp

/-!
# Step C5 (`Lwc`), part 2: the increments of the sharp cutoff in Fourier form

The sharp cutoff at the depth `v` contains all scales `t > 2^{-v}`. At the scale `t` the variance of the increment over `w` is `2(1 - C_K(w/t)) dt/t`, and `2(1 - C_K(u)) = ∫ 2(1 - cos 2π⟨u,ζ⟩) K̂(ζ)² dζ` (`two_sub_cov`, Plancherel).
So the density is `mZ K r ζ = ∫_r^∞ t^{d-1} K̂(tζ)² dt` (`var_idx`). With `r = 0` this is `c|ζ|^{-d}` (`mZ_zero`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP (IsLFPPKernel bandVecM bandVec)
open scoped FourierTransform SchwartzMap

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

/-- the transform of a noise kernel is real -/
theorem fourier_ker (K : NoiseKernel d) (ζ : Space d) : 𝓕 (fun x => (K.1 x : ℂ)) ζ = (cosT K.1 ζ : ℂ) := Fat.fourier_eq K.2.integrable K.2.neg ζ

/-- a smooth function with compact support as a complex Schwartz function -/
def csch (f : Space d → ℝ) (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (h2 : HasCompactSupport f) : 𝓢(Space d, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((f x : ℝ) : ℂ)) (h2.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)) (Complex.ofRealCLM.contDiff.comp h1)

theorem continuous_ker (K : NoiseKernel d) : Continuous (cosT K.1) := by
  have h : cosT K.1 = fun ζ => ((𝓕 (csch K.1 K.2.contDiff K.2.hasCompactSupport)) ζ).re := funext fun ζ => by
    rw [SchwartzMap.fourier_coe]
    exact (congrArg Complex.re (fourier_ker K ζ)).symm
  rw [h]; exact Complex.continuous_re.comp (𝓕 (csch K.1 K.2.contDiff K.2.hasCompactSupport)).continuous

/-- `2(1 - C_K(u)) = ∫ 2(1 - cos 2π⟨u,ζ⟩) K̂(ζ)² dζ` -/
theorem two_sub_cov (K : NoiseKernel d) (u : Space d) :
    Integrable (fun ζ => osc u ζ * cosT K.1 ζ ^ 2) ∧ 2 * (1 - kernelCovariance K u) = ∫ ζ, osc u ζ * cosT K.1 ζ ^ 2 := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => K.1 (y + u) - K.1 y := (K.2.contDiff.comp (contDiff_id.add contDiff_const)).sub K.2.contDiff
  have h2 : HasCompactSupport fun y => K.1 (y + u) - K.1 y := (K.2.hasCompactSupport.comp_homeomorph (Homeomorph.addRight u)).sub K.2.hasCompactSupport
  have hF : ∀ ζ, ‖(𝓕 (csch _ h1 h2)) ζ‖ ^ 2 = osc u ζ * cosT K.1 ζ ^ 2 := fun ζ => by
    have e : 𝓕 (fun y => ((K.1 (y + u) - K.1 y : ℝ) : ℂ)) ζ = Complex.exp (((2 * Real.pi * inner ℝ u ζ : ℝ) : ℂ) * Complex.I) * (cosT K.1 ζ : ℂ) - Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (cosT K.1 ζ : ℂ) := by
      have hi : ∀ g : Space d → ℝ, Integrable g → Integrable fun y => Complex.exp (↑(-2 * Real.pi * inner ℝ y ζ) * Complex.I) • (g y : ℂ) := fun g hg => by
        refine hg.ofReal.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun y => ?_)
        rw [Complex.norm_exp_ofReal_mul_I]
      have hsh : ∫ y, Complex.exp (↑(-2 * Real.pi * inner ℝ y ζ) * Complex.I) • (K.1 (y + u) : ℂ) = Complex.exp (((2 * Real.pi * inner ℝ u ζ : ℝ) : ℂ) * Complex.I) * (cosT K.1 ζ : ℂ) := by
        rw [← fourier_ker, Real.fourier_eq', ← integral_const_mul, ← integral_add_right_eq_self (fun y => Complex.exp (((2 * Real.pi * inner ℝ u ζ : ℝ) : ℂ) * Complex.I) * Complex.exp (↑(-2 * Real.pi * inner ℝ y ζ) * Complex.I) • (K.1 y : ℂ)) u]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [smul_eq_mul]
        rw [← mul_assoc, ← Complex.exp_add, inner_add_left]
        congr 2
        push_cast; ring
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, ← hsh]
      have h0 := fourier_ker K ζ
      rw [Real.fourier_eq'] at h0
      rw [← h0, Real.fourier_eq', ← integral_sub (hi _ (K.2.integrable.comp_add_right u)) (hi _ K.2.integrable)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [smul_eq_mul]; push_cast; ring
    rw [SchwartzMap.fourier_coe]
    change ‖𝓕 (fun y => ((K.1 (y + u) - K.1 y : ℝ) : ℂ)) ζ‖ ^ 2 = _
    rw [e, ← sub_mul, norm_mul, mul_pow, norm_exp_sub_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero, osc]
  have hP := SchwartzMap.integral_norm_sq_fourier (csch _ h1 h2)
  simp only [hF] at hP
  have hI : Integrable fun ζ => ‖(𝓕 (csch _ h1 h2)) ζ‖ ^ 2 := (memLp_two_iff_integrable_sq_norm (𝓕 (csch _ h1 h2)).continuous.aestronglyMeasurable).1 ((𝓕 (csch _ h1 h2)).memLp 2 volume)
  simp only [hF] at hI
  refine ⟨hI, ?_⟩
  rw [hP, kernelCovariance, HigherDimLFPP.one_sub_autoCorr_eq K.2, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ = ‖((K.1 (y + u) - K.1 y : ℝ) : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- the spectral density of the scales `> r` -/
def mZ (K : NoiseKernel d) (r : ℝ) (ζ : Space d) : ℝ := ∫ t in Ioi r, t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2

/-- one scale -/
theorem slice (hd : 1 ≤ d) (K : NoiseKernel d) {t : ℝ} (ht : 0 < t) (w : Space d) :
    Integrable (fun ζ => osc w ζ * (t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2)) ∧ ∫ ζ, osc w ζ * (t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2) = 2 * (1 - kernelCovariance K (t⁻¹ • w)) / t := by
  obtain ⟨h1, h2⟩ := two_sub_cov K (t⁻¹ • w)
  have e : ∀ ζ : Space d, osc w ζ * (t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2) = t ^ (d - 1) * (fun η => osc (t⁻¹ • w) η * cosT K.1 η ^ 2) (t • ζ) := fun ζ => by
    simp only [osc_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; ring
  simp only [e]
  refine ⟨(h1.comp_smul ht.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun η => osc (t⁻¹ • w) η * cosT K.1 η ^ 2) t (hR := ht.le), ← h2]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

theorem cov_div (K : NoiseKernel d) {r : ℝ} (hr : 0 < r) (w : Space d) : IntegrableOn (fun t => 2 * (1 - kernelCovariance K (t⁻¹ • w)) / t) (Ioi r) := by
  obtain ⟨L, hL0, hL⟩ := kernelCovariance_quadraticBound K
  have h3 : IntegrableOn (fun t : ℝ => (2 * L * ‖w‖ ^ 2) * t ^ (-3 : ℝ)) (Ioi r) := (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul _
  have hm : ContinuousOn (fun t : ℝ => 2 * (1 - kernelCovariance K (t⁻¹ • w)) / t) (Ioi r) := by
    have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Ioi r) := continuousOn_inv₀.mono fun t ht => (hr.trans ht).ne'
    exact (continuousOn_const.mul (continuousOn_const.sub ((HigherDimLFPP.continuous_autoCorr K.2).comp_continuousOn (hi.smul continuousOn_const)))).div continuousOn_id fun t ht => (hr.trans ht).ne'
  refine h3.mono' (hm.aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
  have ht0 : 0 < t := hr.trans ht
  obtain ⟨h1, h2⟩ := hL (t⁻¹ • w)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)] at h2
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) ht0.le), show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  calc 2 * (1 - kernelCovariance K (t⁻¹ • w)) / t ≤ 2 * (L * (t⁻¹ * ‖w‖) ^ 2) / t := by gcongr
    _ = _ := by field_simp

/-- Tonelli over the scales -/
theorem incV_mZ (hd : 1 ≤ d) (K : NoiseKernel d) {r : ℝ} (hr : 0 < r) (w : Space d) :
    Integrable (fun ζ => osc w ζ * mZ K r ζ) ∧ incV (mZ K r) w = ∫ t in Ioi r, 2 * (1 - kernelCovariance K (t⁻¹ • w)) / t := by
  have hF : Continuous fun p : ℝ × Space d => osc w p.2 * (p.1 ^ (d - 1) * cosT K.1 (p.1 • p.2) ^ 2) :=
    ((continuous_osc w).comp continuous_snd).mul ((continuous_fst.pow _).mul (((continuous_ker K).comp (continuous_fst.smul continuous_snd)).pow 2))
  have hI : Integrable (fun p : ℝ × Space d => osc w p.2 * (p.1 ^ (d - 1) * cosT K.1 (p.1 • p.2) ^ 2)) ((volume.restrict (Ioi r)).prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).2 ⟨(ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => (slice hd K (hr.trans ht) w).1), ?_⟩
    refine (cov_div K hr w).congr ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have ht0 : 0 < t := hr.trans ht
    refine (slice hd K ht0 w).2.symm.trans (integral_congr_ae (ae_of_all _ fun ζ => (Real.norm_of_nonneg ?_).symm))
    exact mul_nonneg (osc_nonneg _ _) (mul_nonneg (pow_nonneg ht0.le _) (sq_nonneg _))
  have e : ∀ ζ : Space d, ∫ t in Ioi r, osc w ζ * (t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2) = osc w ζ * mZ K r ζ := fun ζ => integral_const_mul _ _
  refine ⟨hI.integral_prod_right.congr (ae_of_all _ e), ?_⟩
  rw [incV, ← integral_congr_ae (ae_of_all _ e), ← integral_integral_swap (f := fun t ζ => osc w ζ * (t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2)) hI]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (slice hd K (hr.trans ht) w).2

/-- the vector of the increment contains the scales `> 2^{-v}` -/
theorem idx_sub (K : NoiseKernel d) {v : ℝ} (hv : 0 < v) (x y : Space d) :
    Nea.idx K v x - Nea.idx K v y = bandVecM K.1 (Ioi ((2 : ℝ) ^ (-v))) (Measure.dirac x) (Measure.dirac y) := by
  have ha := Jsh.two_rpow_pos (-v)
  have ha1 : (2 : ℝ) ^ (-v) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hp : ∀ z : Space d, HigherDimLFPP.IsPairable K.1 (Ioo ((2 : ℝ) ^ (-v)) 1) (Measure.dirac z) 0 := fun z => HigherDimLFPP.isPairable_of_subset_Icc K.2 measurableSet_Ioo ha Ioo_subset_Icc_self _ _
  have h1 : Jsh.sharpVec K.1 v x - Jsh.sharpVec K.1 v y = bandVecM K.1 (Ioo ((2 : ℝ) ^ (-v)) 1) (Measure.dirac x) (Measure.dirac y) := by
    rw [Jsh.sharpVec, Jsh.sharpVec, ← HigherDimLFPP.bandVecM_dirac_zero, ← HigherDimLFPP.bandVecM_dirac_zero, HigherDimLFPP.bandVecM_sub_bandVecM K.2 (hp x) (hp y), add_zero, zero_add]
  have hU : Ioo ((2 : ℝ) ^ (-v)) 1 ∪ Ici 1 = Ioi ((2 : ℝ) ^ (-v)) := Ioo_union_Ici_eq_Ioi ha1
  have h3 := HigherDimLFPP.bandVecM_union (κ := K.1) (S₁ := Ioo ((2 : ℝ) ^ (-v)) 1) (S₂ := Ici 1) measurableSet_Ioo measurableSet_Ici (Set.disjoint_left.2 fun t ht h => absurd ht.2 (not_lt.2 h))
    (μ := Measure.dirac x) (ν := Measure.dirac y) (by rw [hU]; exact (coarse_pairable K ⟨_, ha⟩ x y).mono_set measurableSet_Ioi Ioi_subset_Ici_self)
  rw [← hU, h3, ← h1, ← coarseVector_sub K ⟨1, one_pos⟩ x y, Nea.idx, Nea.idx]
  abel

/-- **the increments of the sharp cutoff** -/
theorem var_idx (hd : 1 ≤ d) (K : NoiseKernel d) {v : ℝ} (hv : 0 < v) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hε : (2 : ℝ) ^ (-v) = δ * r) (x y : Space d) :
    ‖Nea.idx K v x - Nea.idx K v y‖ ^ 2 = incV (mZ K r) (δ⁻¹ • (x - y)) := by
  have ha := Jsh.two_rpow_pos (-v)
  have hp : HigherDimLFPP.IsPairable K.1 (Ioi ((2 : ℝ) ^ (-v))) (Measure.dirac x) (Measure.dirac y) := (coarse_pairable K ⟨_, ha⟩ x y).mono_set measurableSet_Ioi Ioi_subset_Ici_self
  rw [idx_sub K hv, ← HigherDimLFPP.scaleCov_self, HigherDimLFPP.scaleCov_eq_integral K.2 measurableSet_Ioi (fun t ht => ha.trans ht) hp hp, (incV_mZ hd K hr _).2]
  simp only [scalePair_dirac]
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => 2 * (1 - kernelCovariance K (t⁻¹ • (x - y))) / t) r hδ
  rw [← hε, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hδ.ne'] at h
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := hr.trans ht
  simp only [smul_smul]
  rw [show (δ * t)⁻¹ = t⁻¹ * δ⁻¹ by rw [mul_inv, mul_comm]]
  field_simp

/-- all scales together: `∫_0^∞ t^{d-1} K̂(tζ)² dt = c|ζ|^{-d}` -/
theorem mZ_zero (h3 : 3 ≤ d) (K : NoiseKernel d) {ζ : Space d} (hζ : ζ ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2) (Ioi 0) ∧ mZ K 0 ζ = radialSpectralCoefficient ⟨d, h3⟩ K * ‖ζ‖ ^ (-(d : ℝ)) := by
  have hz : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have he : ‖HigherDimLFPP.e₁ d‖ = 1 := HigherDimLFPP.norm_e₁ (by omega)
  have hF := Fat.fourier_eq K.2.integrable K.2.neg
  have hrad : ∀ a b : Space d, ‖a‖ = ‖b‖ → cosT K.1 a = cosT K.1 b := fun a b hab => by
    let T := Submodule.reflection (Submodule.span ℝ {a - b})ᗮ
    have hT : T a = b := Submodule.reflection_sub hab
    have h2 := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding fun z => K.1 z * Real.cos (2 * Real.pi * inner ℝ z b)
    rw [cosT, cosT, ← h2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change K.1 z * Real.cos (2 * Real.pi * inner ℝ z a) = K.1 (T z) * Real.cos (2 * Real.pi * inner ℝ (T z) b)
    rw [K.2.radial (T z) z (T.norm_map z), ← hT, T.inner_map_map]
  let g : ℝ → ℝ := fun s => s ^ (d - 1) * cosT K.1 (s • HigherDimLFPP.e₁ d) ^ 2
  have hg : ∀ s ∈ Ioi (0 : ℝ), s ^ ((d : ℝ) - 1) * ‖𝓕 (fun x : Space d => (K.1 x : ℂ)) (s • HigherDimLFPP.e₁ d)‖ ^ 2 = g s := fun s hs => by
    rw [fourier_ker, Complex.norm_real, Real.norm_eq_abs, sq_abs, show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one], Real.rpow_natCast]
  have hgi : IntegrableOn g (Ioi 0) := (radialSpectralCoefficient_integrable ⟨d, h3⟩ K).congr_fun hg measurableSet_Ioi
  have hgc : ∫ s in Ioi 0, g s = radialSpectralCoefficient ⟨d, h3⟩ K := (setIntegral_congr_fun measurableSet_Ioi hg).symm
  have e : ∀ t ∈ Ioi (0 : ℝ), (‖ζ‖ ^ (d - 1))⁻¹ * g (‖ζ‖ * t) = t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2 := fun t ht => by
    have ht0 : 0 < t := ht
    simp only [g]
    rw [hrad ((‖ζ‖ * t) • HigherDimLFPP.e₁ d) (t • ζ) (by rw [norm_smul, norm_smul, he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht0.le]; ring), mul_pow]
    field_simp
  have hs := (integrableOn_Ioi_comp_mul_left_iff g 0 hz).2 (by rw [mul_zero]; exact hgi)
  refine ⟨IntegrableOn.congr_fun (hs.const_mul _) e measurableSet_Ioi, ?_⟩
  rw [mZ, ← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_comp_mul_left_Ioi g 0 hz, mul_zero, hgc, smul_eq_mul, Real.rpow_neg hz.le, Real.rpow_natCast]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

end AlmostSureLFPP.Lwc
