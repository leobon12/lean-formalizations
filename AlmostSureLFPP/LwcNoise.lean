import AlmostSureLFPP.LwcSharp
import AlmostSureLFPP.NeaFou
import AlmostSureLFPP.SpcMain
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Step C5 (`Lwc`), part 3: the density of the added noise

`n = (density of the comparison family) - (density of h ∗ ϱ)` at the scale one is a spectral density (`isSpec_sub`): it is `≥ 0`, `O(|ζ|^{2-d})` at the origin and `O(|ζ|^{-d-3})` at infinity.
`exists_kernel`: for `d ≥ 3` and every `ϱ` there are a noise kernel `K` and `L` such that this holds for the scales `> 2^{-L}` of `K`. `isSpec_mol`: the same for a second mollifier.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP (IsLFPPKernel)
open scoped FourierTransform SchwartzMap

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

theorem one_sub_sq_le (ϱ : Mollifier d) : ∃ C : ℝ, 0 < C ∧ ∀ ζ : Space d, 1 - cosT ϱ.1 ζ ^ 2 ≤ C * ‖ζ‖ ^ 2 := by
  obtain ⟨r, _, hr⟩ := Nea.exists_sup ϱ
  refine ⟨2 * (2 * Real.pi ^ 2 * r ^ 2) + 1, by positivity, fun ζ => ?_⟩
  have h1 : 1 - cosT ϱ.1 ζ ≤ 2 * Real.pi ^ 2 * r ^ 2 * ‖ζ‖ ^ 2 := Nea.one_sub_ct_le hr ζ
  have h2 := abs_le.1 (Fat.abs_cosT_le ϱ ζ)
  nlinarith [sq_nonneg ‖ζ‖]

theorem even_cosT (f : Space d → ℝ) (ζ : Space d) : cosT f (-ζ) = cosT f ζ := by simp only [cosT, inner_neg_right, mul_neg, Real.cos_neg]

theorem isSpec_sub (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (ϱ : Mollifier d) {s : Space d → ℝ} (hm : AEStronglyMeasurable s volume) (he : ∀ ζ, s (-ζ) = s ζ) (h1 : ∀ ζ, ζ ≠ 0 → s ζ ≤ c * ‖ζ‖ ^ (-(d : ℝ)))
    {A : ℝ} (hA : 0 ≤ A) (h2 : ∀ ζ, 1 ≤ ‖ζ‖ → s ζ ≤ A * ‖ζ‖ ^ (-((d : ℝ) + 3))) (hge : ∀ ζ, mY c ϱ 1 ζ ≤ s ζ) : IsSpec fun ζ => s ζ - mY c ϱ 1 ζ := by
  have : NeZero d := ⟨by omega⟩
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC, hq⟩ := one_sub_sq_le ϱ
  have hmY : Measurable (mY c ϱ 1) := by
    unfold mY
    exact measurable_const.mul ((measurable_norm.pow_const _).mul (((Fat.continuous_cosT ϱ).comp (continuous_const_smul 1)).measurable.pow_const _))
  have hM : AEStronglyMeasurable (fun ζ : Space d => (1 + ‖ζ‖) ^ 2 * (s ζ - mY c ϱ 1 ζ)) volume :=
    ((continuous_const.add continuous_norm).pow 2).aestronglyMeasurable.mul (hm.sub hmY.aestronglyMeasurable)
  refine ⟨fun ζ => sub_nonneg.2 (hge ζ), fun ζ => ?_, ?_⟩
  · simp only [he, mY, norm_neg, smul_neg, even_cosT]
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : Space d) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_ball_of_norm_le_rpow (C := 4 * (c * C)) (α := (d : ℝ) - 2) (by simp only [finrank_euclideanSpace, Fintype.card_fin]; omega) (by simp only [finrank_euclideanSpace, Fintype.card_fin]; linarith) ?_ hM
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ?_
    filter_upwards [Measure.ae_ne volume (0 : Space d)] with ζ hζ hb
    have hz : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have hz1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hb
    have h0 := sub_nonneg.2 (hge ζ)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
    have h3 : s ζ - mY c ϱ 1 ζ ≤ c * C * ‖ζ‖ ^ (-((d : ℝ) - 2)) := by
      have h4 : s ζ - mY c ϱ 1 ζ ≤ c * ‖ζ‖ ^ (-(d : ℝ)) * (1 - cosT ϱ.1 ζ ^ 2) := by
        have := h1 ζ hζ
        simp only [mY, one_smul]; linarith
      refine h4.trans ((mul_le_mul_of_nonneg_left (hq ζ) (mul_nonneg hc.le (Real.rpow_nonneg hz.le _))).trans_eq ?_)
      rw [show -((d : ℝ) - 2) = -(d : ℝ) + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hz, Real.rpow_natCast]; ring
    have h5 : (1 + ‖ζ‖) ^ 2 ≤ 4 := by nlinarith
    calc _ ≤ 4 * (c * C * ‖ζ‖ ^ (-((d : ℝ) - 2))) := mul_le_mul h5 h3 h0 (by norm_num)
      _ = _ := by ring
  · have hI : Integrable fun ζ : Space d => (2 : ℝ) ^ ((d : ℝ) + 3) * A * (1 + ‖ζ‖) ^ (-((d : ℝ) + 1)) :=
      (integrable_one_add_norm (by simp only [finrank_euclideanSpace, Fintype.card_fin]; linarith)).const_mul _
    refine hI.integrableOn.mono' hM.restrict ((ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).2 (ae_of_all _ fun ζ hb => ?_))
    have hz1 : 1 ≤ ‖ζ‖ := by simpa using hb
    have h0 := sub_nonneg.2 (hge ζ)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
    have h3 : s ζ - mY c ϱ 1 ζ ≤ A * ‖ζ‖ ^ (-((d : ℝ) + 3)) := (sub_le_self _ (mY_nonneg hc.le ϱ 1 ζ)).trans (h2 ζ hz1)
    have h4 : ‖ζ‖ ^ (-((d : ℝ) + 3)) ≤ (2 : ℝ) ^ ((d : ℝ) + 3) * (1 + ‖ζ‖) ^ (-((d : ℝ) + 3)) := by
      have h5 : (1 + ‖ζ‖) / 2 ≤ ‖ζ‖ := by linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by positivity) two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]
    calc _ ≤ (1 + ‖ζ‖) ^ 2 * (A * ((2 : ℝ) ^ ((d : ℝ) + 3) * (1 + ‖ζ‖) ^ (-((d : ℝ) + 3)))) := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hA)) (sq_nonneg _)
      _ = _ := by
        have e : (1 + ‖ζ‖) ^ (-((d : ℝ) + 1)) = (1 + ‖ζ‖) ^ (-((d : ℝ) + 3)) * (1 + ‖ζ‖) ^ 2 := by
          rw [show -((d : ℝ) + 1) = -((d : ℝ) + 3) + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add (by positivity), Real.rpow_natCast]
        rw [e]; ring

/-- a power against a cosine transform with rapid decay -/
theorem le_of_decay {N : ℕ} {C a x : ℝ} (hx : 0 < x) (h : x ^ N * |a| ≤ C) : |a| ≤ C * (x ^ N)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx N), mul_comm]; exact h

theorem isSpec_mol (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (ϱ κ : Mollifier d) {r : ℝ} (hr : 0 < r) (h : ∀ t : Space d, |cosT ϱ.1 t| ≤ cosT κ.1 (r • t)) : IsSpec fun ζ => mY c κ r ζ - mY c ϱ 1 ζ := by
  obtain ⟨C, hC, hdec⟩ := Fat.decay κ (d + 3)
  refine isSpec_sub hd hc ϱ (A := c * (C * (r ^ (d + 3))⁻¹)) ?_ (fun ζ => by simp only [mY, norm_neg, smul_neg, even_cosT]) (fun ζ _ => ?_) (by positivity) (fun ζ hζ => ?_) fun ζ => ?_
  · unfold mY
    exact (measurable_const.mul ((measurable_norm.pow_const _).mul (((Fat.continuous_cosT κ).comp (continuous_const_smul r)).measurable.pow_const _))).aestronglyMeasurable
  · have h1 := abs_le.1 (Fat.abs_cosT_le κ (r • ζ))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (by nlinarith)) hc.le
  · have hz : 0 < ‖ζ‖ := one_pos.trans_le hζ
    have hn : ‖r • ζ‖ = r * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h1 := le_of_decay (by rw [hn]; positivity) (hdec (r • ζ))
    have h2 := Fat.abs_cosT_le κ (r • ζ)
    have h3 : cosT κ.1 (r • ζ) ^ 2 ≤ |cosT κ.1 (r • ζ)| := by rw [← sq_abs]; nlinarith [abs_nonneg (cosT κ.1 (r • ζ))]
    have h4 : ‖ζ‖ ^ (-(d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hζ (by simp)
    have h5 : ‖ζ‖ ^ (-((d : ℝ) + 3)) = (‖ζ‖ ^ (d + 3))⁻¹ := by rw [Real.rpow_neg hz.le, ← Real.rpow_natCast]; push_cast; rfl
    rw [hn, mul_pow, mul_inv] at h1
    rw [mY, h5, mul_assoc c, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    exact (mul_le_of_le_one_left (sq_nonneg _) h4).trans (h3.trans h1)
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)) hc.le
    rw [one_smul, ← sq_abs (cosT ϱ.1 ζ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h ζ) 2

/-! ### The sharp cutoff -/

theorem decay_ker (K : NoiseKernel d) (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ζ, ‖ζ‖ ^ N * |cosT K.1 ζ| ≤ C := by
  obtain ⟨C, hC, h⟩ := (𝓕 (csch K.1 K.2.contDiff K.2.hasCompactSupport)).decay N 0
  refine ⟨C, hC, fun ζ => ?_⟩
  have h1 := h ζ
  rw [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe] at h1
  change ‖ζ‖ ^ N * ‖𝓕 (fun x => (K.1 x : ℂ)) ζ‖ ≤ C at h1
  rwa [fourier_ker, Complex.norm_real, Real.norm_eq_abs] at h1

theorem mZ_nonneg (K : NoiseKernel d) {r : ℝ} (hr : 0 ≤ r) (ζ : Space d) : 0 ≤ mZ K r ζ :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg (hr.trans (le_of_lt ht)) _) (sq_nonneg _)

theorem measurable_mZ (K : NoiseKernel d) (r : ℝ) : StronglyMeasurable (mZ K r) := by
  have h : Continuous fun p : Space d × ℝ => p.2 ^ (d - 1) * cosT K.1 (p.2 • p.1) ^ 2 := (continuous_snd.pow _).mul (((continuous_ker K).comp (continuous_snd.smul continuous_fst)).pow 2)
  exact h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi r))

theorem mZ_decay (hd : 1 ≤ d) (K : NoiseKernel d) {r : ℝ} (hr : 0 < r) : ∃ A : ℝ, 0 ≤ A ∧ ∀ ζ, 1 ≤ ‖ζ‖ → mZ K r ζ ≤ A * ‖ζ‖ ^ (-((d : ℝ) + 3)) := by
  obtain ⟨C, hC, hdec⟩ := decay_ker K (d + 3)
  have hI : IntegrableOn (fun t : ℝ => C ^ 2 * t ^ (-((d : ℝ) + 7))) (Ioi r) := (integrableOn_Ioi_rpow_of_lt (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) hr).const_mul _
  refine ⟨∫ t in Ioi r, C ^ 2 * t ^ (-((d : ℝ) + 7)), setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hr.trans ht).le _), fun ζ hζ => ?_⟩
  have hz : 0 < ‖ζ‖ := one_pos.trans_le hζ
  have h5 : ‖ζ‖ ^ (-((d : ℝ) + 3)) = (‖ζ‖ ^ (d + 3))⁻¹ := by rw [Real.rpow_neg hz.le, ← Real.rpow_natCast]; push_cast; rfl
  have hb : ∀ t ∈ Ioi r, t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2 ≤ C ^ 2 * t ^ (-((d : ℝ) + 7)) * ‖ζ‖ ^ (-((d : ℝ) + 3)) := fun t ht => by
    have ht0 : 0 < t := hr.trans ht
    have hn : ‖t • ζ‖ = t * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have h1 := le_of_decay (by rw [hn]; positivity) (hdec (t • ζ))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, hn] at h2
    have h6 : t ^ (-((d : ℝ) + 7)) = (t ^ (d + 7))⁻¹ := by rw [Real.rpow_neg ht0.le, ← Real.rpow_natCast]; push_cast; rfl
    have h7 : ((‖ζ‖ ^ (d + 3))⁻¹) ^ 2 ≤ (‖ζ‖ ^ (d + 3))⁻¹ := by
      have : (‖ζ‖ ^ (d + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hζ)
      have h0 : 0 ≤ (‖ζ‖ ^ (d + 3))⁻¹ := by positivity
      nlinarith
    rw [h5, h6]
    calc _ ≤ t ^ (d - 1) * (C * ((t * ‖ζ‖) ^ (d + 3))⁻¹) ^ 2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg ht0.le _)
      _ = C ^ 2 * (t ^ (d + 7))⁻¹ * ((‖ζ‖ ^ (d + 3))⁻¹) ^ 2 := by
        obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
        rw [Nat.add_sub_cancel, mul_pow]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  rw [mZ, ← integral_mul_const]
  refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => mul_nonneg (pow_nonneg (hr.trans ht).le _) (sq_nonneg _))) (hI.mul_const _) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hb))

/-- the noise kernel `k/‖k‖₂` -/
theorem exists_ker (k : Mollifier d) : ∃ (K : NoiseKernel d) (m : ℝ), 0 < m ∧ ∀ ζ, cosT K.1 ζ = m * cosT k.1 ζ := by
  have hc : Continuous (k.1 : Space d → ℝ) := k.1.contDiff.continuous
  have hI : 0 < ∫ x, k.1 x ^ 2 := by
    have h0 : ∃ x, k.1 x ≠ 0 := by
      by_contra h; push Not at h
      have := k.2.2.2
      simp [h] at this
    obtain ⟨x, hx⟩ := h0
    have h := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := (volume : Measure (Space d))) (f := fun x => k.1 x ^ 2) (hc.pow 2)
      (k.1.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)) (fun x => sq_nonneg _) (x := x) (pow_ne_zero 2 hx)
    exact h
  set I := ∫ x, k.1 x ^ 2
  have hs : 0 < √I := Real.sqrt_pos.2 hI
  refine ⟨⟨fun x => (√I)⁻¹ * k.1 x, contDiff_const.mul k.1.contDiff, fun z => mul_nonneg (by positivity) (k.2.1 z), k.1.hasCompactSupport.mul_left, fun z w h => by simp only [k.2.2.1 z w h], ?_⟩, (√I)⁻¹, by positivity, fun ζ => ?_⟩
  · simp only [mul_pow]
    rw [integral_const_mul, inv_pow, Real.sq_sqrt hI.le]
    exact inv_mul_cancel₀ hI.ne'
  · simp only [cosT, mul_assoc]
    rw [integral_const_mul]

/-- **the density for `d ≥ 3`** -/
theorem exists_kernel (h3 : 3 ≤ d) {c : ℝ} (hc : 0 < c) (hK : ∀ K : NoiseKernel d, radialSpectralCoefficient ⟨d, h3⟩ K = c) (ϱ : Mollifier d) :
    ∃ (K : NoiseKernel d) (L : ℕ), IsSpec fun ζ => mZ K ((2 : ℝ) ^ L)⁻¹ ζ - mY c ϱ 1 ζ := by
  obtain ⟨k, hk0, hk⟩ := Fat.main d (by omega) ϱ
  obtain ⟨K, m, hm, hKk⟩ := exists_ker k
  -- the far part
  set a : ℝ := m / (√c * 2 ^ d) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨S₁, h1⟩ := hk (1 / 2) (by norm_num)
  obtain ⟨S₂, h2⟩ := hk a ha0
  set S : ℝ := max (max S₁ S₂) 1 with hSd
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS : 0 < S := one_pos.trans_le hS1
  obtain ⟨q, hq, hquad⟩ := Nea.exists_quad ϱ hS fun s hs => by
    have h := h1 s s (((le_max_left _ _).trans (le_max_left _ _)).trans hs) le_rfl
    have := (le_abs_self _).trans (Fat.abs_cosT_le k s)
    exact h.trans (by linarith)
  -- the level
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (m ^ 2 * S ^ d / (c * q)) (one_lt_two (α := ℝ))
  set L := L₀ + 1
  set r : ℝ := ((2 : ℝ) ^ L)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, one_div]; exact inv_anti₀ two_pos (by simpa using pow_le_pow_right₀ one_le_two (show 1 ≤ L by omega))
  have hrL : m ^ 2 * S ^ d * r ≤ c * q := by
    have h4 : m ^ 2 * S ^ d / (c * q) < 2 ^ L := hL₀.trans_le (pow_le_pow_right₀ one_le_two (by omega))
    rw [div_lt_iff₀ (by positivity)] at h4
    rw [hr, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  refine ⟨K, L, ?_⟩
  obtain ⟨A, hA, hdec⟩ := mZ_decay (by omega) K hr0
  have hle : ∀ ζ : Space d, ζ ≠ 0 → mZ K r ζ ≤ c * ‖ζ‖ ^ (-(d : ℝ)) := fun ζ hζ => by
    obtain ⟨g1, g2⟩ := mZ_zero h3 K hζ
    rw [← hK K, ← g2]
    exact setIntegral_mono_set g1 ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => mul_nonneg (pow_nonneg (le_of_lt ht) _) (sq_nonneg _))) (Ioi_subset_Ioi hr0.le).eventuallyLE
  refine isSpec_sub (by omega) hc ϱ (measurable_mZ K r).aestronglyMeasurable (fun ζ => by simp only [mZ, smul_neg, even_cosT]) hle hA hdec fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | hζ
  · have : mY c ϱ 1 (0 : Space d) = 0 := by
      rw [mY, norm_zero, Real.zero_rpow (by simp; omega), zero_mul, mul_zero]
    rw [this]; exact mZ_nonneg K hr0.le 0
  have hz : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  obtain ⟨g1, g2⟩ := mZ_zero h3 K hζ
  rw [hK K] at g2
  have hrp : ‖ζ‖ ^ (-(d : ℝ)) = (‖ζ‖ ^ d)⁻¹ := by rw [Real.rpow_neg hz.le, Real.rpow_natCast]
  rcases le_total S ‖ζ‖ with hs | hs
  · -- far away: the scales in `(1/2, 1]`
    have h4 : ∀ t ∈ Ioc (1 / 2 : ℝ) 1, (2 ^ d)⁻¹ * (c * (2 ^ d) ^ 2 * cosT ϱ.1 ζ ^ 2) ≤ t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2 := fun t ht => by
      have ht0 : 0 < t := by have := ht.1; linarith
      have h5 := h2 ζ (t • ζ) (((le_max_right _ _).trans (le_max_left _ _)).trans hs) (by rw [norm_smul, Real.norm_of_nonneg ht0.le]; exact mul_le_of_le_one_left hz.le ht.2)
      have h6 : √c * 2 ^ d * |cosT ϱ.1 ζ| ≤ cosT K.1 (t • ζ) := by
        rw [hKk]
        calc _ ≤ √c * 2 ^ d * (a * cosT k.1 (t • ζ)) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by rw [ha]; field_simp
      have h7 := pow_le_pow_left₀ (by positivity) h6 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, sq_abs] at h7
      refine mul_le_mul ?_ h7 (by positivity) (pow_nonneg ht0.le _)
      calc ((2 : ℝ) ^ d)⁻¹ ≤ (1 / 2) ^ (d - 1) := by
            rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _))
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht.1.le _
    have h8 : (2 ^ d)⁻¹ * (c * (2 ^ d) ^ 2 * cosT ϱ.1 ζ ^ 2) * (1 / 2) ≤ mZ K r ζ := by
      have hsub : Ioc (1 / 2 : ℝ) 1 ⊆ Ioi r := fun t ht => hr1.trans_lt ht.1
      have hin : IntegrableOn (fun t : ℝ => t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2) (Ioi r) := g1.mono_set (Ioi_subset_Ioi hr0.le)
      refine le_trans ?_ (setIntegral_mono_set hin ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => mul_nonneg (pow_nonneg (hr0.trans ht).le _) (sq_nonneg _))) hsub.eventuallyLE)
      refine le_trans (le_of_eq ?_) (setIntegral_mono_on (s := Ioc (1 / 2 : ℝ) 1) (f := fun _ => (2 ^ d)⁻¹ * (c * (2 ^ d) ^ 2 * cosT ϱ.1 ζ ^ 2)) (integrableOn_const measure_Ioc_lt_top.ne) (hin.mono_set hsub) measurableSet_Ioc h4)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    refine le_trans ?_ h8
    have h9 : ‖ζ‖ ^ (-(d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hS1.trans hs) (by simp)
    have h2d : (2 : ℝ) ≤ 2 ^ d := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ d by omega)
    simp only [mY, one_smul]
    calc _ ≤ c * (1 * cosT ϱ.1 ζ ^ 2) := by gcongr
      _ = c * cosT ϱ.1 ζ ^ 2 * 1 := by ring
      _ ≤ c * cosT ϱ.1 ζ ^ 2 * (2 ^ d * (1 / 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  · -- near the origin: the missing scales have mass `≤ m² r^d`
    have hsplit : mZ K 0 ζ = (∫ t in Ioc 0 r, t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2) + mZ K r ζ := by
      rw [mZ, ← Ioc_union_Ioi_eq_Ioi hr0.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (g1.mono_set Ioc_subset_Ioi_self) (g1.mono_set (Ioi_subset_Ioi hr0.le))]; rfl
    have h4 : ∫ t in Ioc 0 r, t ^ (d - 1) * cosT K.1 (t • ζ) ^ 2 ≤ m ^ 2 * r := by
      refine (setIntegral_mono_on (g1.mono_set Ioc_subset_Ioi_self) (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_ : _ ≤ ∫ t in Ioc 0 r, m ^ 2).trans (le_of_eq ?_)
      · have h5 := abs_le.1 (Fat.abs_cosT_le k (t • ζ))
        have h6 : cosT k.1 (t • ζ) ^ 2 ≤ 1 := by nlinarith
        have h7 : t ^ (d - 1) ≤ 1 := pow_le_one₀ ht.1.le (by linarith [ht.2])
        rw [hKk, mul_pow]
        calc _ ≤ 1 * (m ^ 2 * 1) := by gcongr
          _ = _ := by ring
      · rw [setIntegral_const, Real.volume_real_Ioc_of_le hr0.le, smul_eq_mul]; ring
    have h5 : |cosT ϱ.1 ζ| ≤ 1 - q * ‖ζ‖ ^ 2 := hquad ζ hs
    have h6 : cosT ϱ.1 ζ ^ 2 ≤ 1 - q * ‖ζ‖ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (cosT ϱ.1 ζ), Fat.abs_cosT_le ϱ ζ]
    have h7 : m ^ 2 * r ≤ c * (‖ζ‖ ^ d)⁻¹ * (q * ‖ζ‖ ^ 2) := by
      rw [← div_eq_mul_inv c, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h8 : ‖ζ‖ ^ d ≤ S ^ d * ‖ζ‖ ^ 2 := by
        obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
        rw [pow_add]
        refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hz.le hs n).trans (pow_le_pow_right₀ hS1 (by omega))) (sq_nonneg _)
      calc m ^ 2 * r * ‖ζ‖ ^ d ≤ m ^ 2 * r * (S ^ d * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = m ^ 2 * S ^ d * r * ‖ζ‖ ^ 2 := by ring
        _ ≤ c * q * ‖ζ‖ ^ 2 := mul_le_mul_of_nonneg_right hrL (sq_nonneg _)
        _ = _ := by ring
    have h8 : c * (‖ζ‖ ^ d)⁻¹ * cosT ϱ.1 ζ ^ 2 ≤ c * (‖ζ‖ ^ d)⁻¹ * (1 - q * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left h6 (by positivity)
    simp only [mY, one_smul]
    rw [hrp] at g2 ⊢
    linarith

/-- **the covariance of the noise tends to zero** (Riemann–Lebesgue) -/
theorem cov_small {s : Space d → ℝ} (hs : IsSpec s) {γ : ℝ} (hγ : 0 < γ) : ∃ A : ℝ, 0 < A ∧ ∀ x : Space d, A < ‖x‖ → |cosT s x| ≤ γ := by
  have h := tendsto_integral_exp_inner_smul_cocompact (V := Space d) (fun x => (s x : ℂ))
  have h1 : ∀ᶠ x in cocompact (Space d), |cosT s x| < γ := by
    filter_upwards [(Metric.tendsto_nhds.1 h) γ hγ] with x hx
    have e : ∫ v, Real.fourierChar (-inner ℝ v x) • (s v : ℂ) = (cosT s x : ℂ) := by rw [← Fat.fourier_eq (Spc.integrable hs) hs.even x]; rfl
    rwa [e, dist_zero_right, Complex.norm_real] at hx
  obtain ⟨R, hR⟩ := hasBasis_cocompact.eventually_iff.1 h1
  obtain ⟨A, hA⟩ := hR.1.isBounded.subset_closedBall (0 : Space d)
  refine ⟨max A 1, by positivity, fun x hx => (hR.2 fun hxR => ?_).le⟩
  exact absurd (mem_closedBall_zero_iff.1 (hA hxR)) (not_le.2 ((le_max_left _ _).trans_lt hx))

end AlmostSureLFPP.Lwc
