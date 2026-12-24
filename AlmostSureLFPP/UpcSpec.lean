import AlmostSureLFPP.UpcPair
import AlmostSureLFPP.NeaFou
import AlmostSureLFPP.FatConv
import HigherDimLQGMetric.LogEnergy.Fourier

/-!
# The spectral density of the micro-noise, `d = 2`

`dens c ϱ κ k ζ = c |ζ|^{-2} (ϱ̂(ζ)² - κ̂(2^k ζ)²)`. Under `|κ̂(2^k t)| ≤ |ϱ̂(t)|` it is a spectral density (`dens_spec`); near `0` the difference is `O(|ζ|²)`. The field with this density has bounded variance and covariances which tend to `0` (Riemann-Lebesgue).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal FourierTransform

namespace AlmostSureLFPP.Upc

theorem one_sub_cosT_le {d : ℕ} (κ : Mollifier d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Space d, 1 - cosT κ.1 t ≤ C * ‖t‖ ^ 2 := by
  obtain ⟨r, hr, hs⟩ := Nea.exists_sup κ
  refine ⟨(2 * Real.pi * r) ^ 2 / 2, by positivity, fun t => ?_⟩
  have h1 : 1 - cosT κ.1 t = ∫ x, κ.1 x * (1 - Real.cos (2 * Real.pi * inner ℝ x t)) := Nea.one_sub_ct κ t
  rw [h1]
  calc _ ≤ ∫ x, κ.1 x * ((2 * Real.pi * r) ^ 2 / 2 * ‖t‖ ^ 2) := by
        refine integral_mono (Nea.mol_int_mul κ (continuous_const.sub (Nea.cont_cos t))) ((Nea.mol_int κ).mul_const _) fun x => ?_
        by_cases hx : r < ‖x‖
        · simp only [hs x hx, zero_mul, le_refl]
        · refine mul_le_mul_of_nonneg_left ?_ (κ.2.1 x)
          have h2 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * inner ℝ x t)
          have h3 : |inner ℝ x t| ≤ r * ‖t‖ := (abs_real_inner_le_norm x t).trans (mul_le_mul_of_nonneg_right (not_lt.1 hx) (norm_nonneg t))
          have h4 : (inner ℝ x t) ^ 2 ≤ (r * ‖t‖) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
          have h5 : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h4 h5]
    _ = _ := by rw [integral_mul_const, κ.2.2.2, one_mul]

theorem cosT_neg {d : ℕ} (f : Space d → ℝ) (ζ : Space d) : cosT f (-ζ) = cosT f ζ := by
  simp only [cosT, inner_neg_right, mul_neg, Real.cos_neg]

/-- the spectral density of the micro-noise -/
def dens (c : ℝ) (ϱ κ : Mollifier 2) (k : ℕ) (ζ : Space 2) : ℝ := c * (‖ζ‖ ^ (-((2 : ℕ) : ℝ)) * (cosT ϱ.1 ζ ^ 2 - cosT κ.1 ((2 : ℝ) ^ k • ζ) ^ 2))

theorem rpow_neg_two (n : ℝ) (hn : 0 ≤ n) : n ^ (-((2 : ℕ) : ℝ)) = (n ^ 2)⁻¹ := by rw [Real.rpow_neg hn, Real.rpow_natCast]

theorem dens_spec {c : ℝ} (hc : 0 < c) (ϱ κ : Mollifier 2) (k : ℕ) (h : ∀ t : Space 2, |cosT κ.1 ((2 : ℝ) ^ k • t)| ≤ |cosT ϱ.1 t|) : IsSpec (dens c ϱ κ k) := by
  have hg0 : ∀ ζ : Space 2, 0 ≤ cosT ϱ.1 ζ ^ 2 - cosT κ.1 ((2 : ℝ) ^ k • ζ) ^ 2 := fun ζ => sub_nonneg.2 (sq_le_sq.2 (h ζ))
  have hn : ∀ ζ, 0 ≤ dens c ϱ κ k ζ := fun ζ => mul_nonneg hc.le (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hg0 ζ))
  refine ⟨hn, fun ζ => by simp only [dens, norm_neg, smul_neg, cosT_neg], ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := one_sub_cosT_le κ
  obtain ⟨C₂, hC₂, h2⟩ := Fat.decay ϱ 3
  set C₃ : ℝ := 2 * C₁ * ((2 : ℝ) ^ k) ^ 2 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hg1 : ∀ ζ : Space 2, cosT ϱ.1 ζ ^ 2 - cosT κ.1 ((2 : ℝ) ^ k • ζ) ^ 2 ≤ C₃ * ‖ζ‖ ^ 2 := fun ζ => by
    have a1 := Fat.abs_cosT_le ϱ ζ
    have a2 := abs_le.1 (Fat.abs_cosT_le κ ((2 : ℝ) ^ k • ζ))
    have a3 := h1 ((2 : ℝ) ^ k • ζ)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at a3
    have a4 : cosT ϱ.1 ζ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 a1
    rw [hC₃]
    nlinarith
  have hint : Integrable (fun ζ : Space 2 => c * (32 * (C₃ + C₂ ^ 2)) * (1 + ‖ζ‖) ^ (-(3 : ℝ))) := (integrable_one_add_norm (by simp; norm_num)).const_mul _
  have hm : Measurable (dens c ϱ κ k) := by
    unfold dens
    exact measurable_const.mul ((measurable_norm.pow_const _).mul (((Fat.continuous_cosT ϱ).measurable.pow_const 2).sub (((Fat.continuous_cosT κ).measurable.comp (measurable_const_smul _)).pow_const 2)))
  refine hint.mono' (((measurable_const.add measurable_norm).pow_const 2).mul hm).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hn ζ))]
  set n := ‖ζ‖ with hndef
  have hn0 : 0 ≤ n := norm_nonneg _
  have e3 : (1 + n) ^ (-(3 : ℝ)) = ((1 + n) ^ 3)⁻¹ := by rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [e3, ← div_eq_mul_inv, le_div_iff₀ (by positivity), dens, ← hndef, rpow_neg_two n hn0]
  set g := cosT ϱ.1 ζ ^ 2 - cosT κ.1 ((2 : ℝ) ^ k • ζ) ^ 2 with hg
  have hg0' : 0 ≤ g := hg0 ζ
  have key : (1 + n) ^ 5 * ((n ^ 2)⁻¹ * g) ≤ 32 * (C₃ + C₂ ^ 2) := by
    rcases eq_or_lt_of_le hn0 with h0 | h0
    · rw [← h0]; simp; positivity
    rcases le_total n 1 with hle | hge
    · have b1 : (n ^ 2)⁻¹ * g ≤ C₃ := by rw [inv_mul_le_iff₀ (by positivity)]; linarith [hg1 ζ]
      have b2 : (1 + n) ^ 5 ≤ 32 := by
        calc (1 + n) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
          _ = 32 := by norm_num
      calc _ ≤ 32 * C₃ := mul_le_mul b2 b1 (by positivity) (by norm_num)
        _ ≤ _ := by nlinarith [sq_nonneg C₂]
    · have b2 : (1 + n) ^ 5 ≤ 32 * n ^ 5 := by
        calc (1 + n) ^ 5 ≤ (2 * n) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
          _ = 32 * n ^ 5 := by ring
      have b3 : (n ^ 3) ^ 2 * g ≤ C₂ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (h2 ζ) 2
        rw [mul_pow, sq_abs] at this
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) this
        exact sub_le_self _ (sq_nonneg _)
      have b4 : n ^ 5 * ((n ^ 2)⁻¹ * g) ≤ C₂ ^ 2 := by
        have : n ^ 5 * ((n ^ 2)⁻¹ * g) = n ^ 3 * g := by field_simp
        rw [this]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hg0') b3
        exact le_self_pow₀ (one_le_pow₀ hge) two_ne_zero
      calc _ ≤ 32 * n ^ 5 * ((n ^ 2)⁻¹ * g) := mul_le_mul_of_nonneg_right b2 (by positivity)
        _ ≤ 32 * C₂ ^ 2 := by nlinarith
        _ ≤ _ := by nlinarith
  calc (1 + n) ^ 2 * (c * ((n ^ 2)⁻¹ * g)) * (1 + n) ^ 3 = c * ((1 + n) ^ 5 * ((n ^ 2)⁻¹ * g)) := by ring
    _ ≤ c * (32 * (C₃ + C₂ ^ 2)) := mul_le_mul_of_nonneg_left key hc.le
    _ = _ := by ring

theorem spec_integrable {d : ℕ} {s : Space d → ℝ} (hs : IsSpec s) (hm : AEStronglyMeasurable s volume) : Integrable s :=
  hs.integrable.mono hm (Eventually.of_forall fun ζ => by
    rw [Real.norm_of_nonneg (hs.nonneg ζ), Real.norm_of_nonneg (mul_nonneg (by positivity) (hs.nonneg ζ))]
    exact le_mul_of_one_le_left (hs.nonneg ζ) (one_le_pow₀ (by linarith [norm_nonneg ζ])))

/-- **Riemann-Lebesgue** for the cosine transform -/
theorem cosT_tendsto {d : ℕ} {s : Space d → ℝ} (hs : IsSpec s) (hi : Integrable s) : ∀ γ : ℝ, 0 < γ → ∃ R : ℝ, 0 < R ∧ ∀ z : Space d, R < ‖z‖ → |cosT s z| ≤ γ := by
  intro γ hγ
  have h := tendsto_integral_exp_inner_smul_cocompact (fun x : Space d => (s x : ℂ))
  rw [← Metric.cobounded_eq_cocompact] at h
  obtain ⟨R, -, hR⟩ := ((Metric.hasBasis_cobounded_compl_closedBall (0 : Space d)).tendsto_iff Metric.nhds_basis_closedBall).1 h γ hγ
  refine ⟨|R| + 1, by positivity, fun z hz => ?_⟩
  have h1 := hR z (by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith [le_abs_self R])
  rw [mem_closedBall_zero_iff] at h1
  have h2 : ∫ v, Real.fourierChar (-inner ℝ v z) • (s v : ℂ) = (cosT s z : ℂ) := by
    rw [← Fat.fourier_eq hi hs.even z, Real.fourier_eq]
  rw [h2] at h1
  simpa using h1

theorem cbox_far {d : ℕ} {x y : Space d} {A : ℝ} (h : y ∉ cbox x A) : A < ‖x - y‖ := by
  by_contra hno
  refine h fun i => ?_
  have h2 : |y i - x i| ≤ ‖y - x‖ := by simpa using PiLp.norm_apply_le (y - x) i
  rw [norm_sub_rev] at h2
  exact h2.trans (not_lt.1 hno)

/-- the field with an integrable spectral density is a micro-noise, also after a dilation -/
theorem micro_of_spec {d : ℕ} {s : Space d → ℝ} (hs : IsSpec s) (hi : Integrable s) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → C(Space d, ℝ)} (hN : IsCGauss P N) (hsp : HasSpec P N s) {r : ℝ} (hr : 0 < r) :
    Micro P (fun ω => dil r (N ω)) √(cosT s 0) := by
  have h0 : 0 ≤ cosT s 0 := by
    have := hsp 0 0
    rw [sub_zero] at this
    rw [← this]
    exact integral_nonneg fun ω => mul_self_nonneg _
  refine ⟨⟨(measurable_dil r).comp hN.measurable, hN.gaussian.comp_right fun x => r • x, fun x => hN.centered _⟩, fun x => ?_, fun γ hγ => ?_⟩
  · have := hsp (r • x) (r • x)
    rw [sub_self] at this
    rw [Real.sq_sqrt h0, ← this]
    refine le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
    simp only [dil_apply]; ring
  · obtain ⟨R, hR, H⟩ := cosT_tendsto hs hi γ hγ
    refine ⟨R / r, by positivity, fun x y hxy => ?_⟩
    have h1 := hsp (r • x) (r • y)
    simp only [dil_apply]
    rw [h1]
    refine H _ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    have := cbox_far hxy
    rw [div_lt_iff₀ hr] at this
    linarith

end AlmostSureLFPP.Upc
