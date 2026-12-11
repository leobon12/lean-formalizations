import PositiveQMetric.S09.GaussianTruncation
import PositiveQMetric.S09.PenaltyEnergy
import PositiveQMetric.S09.CoarseAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# Coarse averaging and core/relative-arm energy

SV-09.16–SV-09.18, paper (9.12)–(9.13), pp. 35–36, text lines
1910–1942. The functions below are the actual ratios supplied by the
surgery application when that construction is available. The analytic
lemmas use the pointwise truncation, summed-ratio and arm-overlap data;
they do not assert independence of the selected graph from coarse noise.
-/

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric

/-- Cauchy–Schwarz applied before any spatial maximum, with explicit
integrability of the dominated nonnegative core ratio. -/
theorem coarse_integral_le_mul_sqrt_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u E T : Ω → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hE : MemLp E 2 μ) (hT : MemLp T 2 μ)
    (hE0 : ∀ᵐ ω ∂μ, 0 ≤ E ω) (hT0 : ∀ᵐ ω ∂μ, 0 ≤ T ω)
    (hum : AEStronglyMeasurable u μ) (hu0 : ∀ᵐ ω ∂μ, 0 ≤ u ω)
    (hbound : ∀ᵐ ω ∂μ, u ω ≤ A * (E ω * T ω)) :
    Integrable u μ ∧ (∫ ω, u ω ∂μ) ≤
      A * Real.sqrt (∫ ω, E ω ^ 2 ∂μ) * Real.sqrt (∫ ω, T ω ^ 2 ∂μ) := by
  have hprod : Integrable (fun ω => E ω * T ω) μ := hE.integrable_mul hT
  have hI : Integrable u μ := (hprod.const_mul A).mono_nonneg hum hu0 hbound
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    hE0 hT0 (by simpa using hE) (by simpa using hT)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  refine ⟨hI, ?_⟩
  calc
    (∫ ω, u ω ∂μ) ≤ ∫ ω, A * (E ω * T ω) ∂μ :=
      integral_mono_ae hI (hprod.const_mul A) hbound
    _ = A * ∫ ω, E ω * T ω ∂μ := integral_const_mul _ _
    _ ≤ A * (Real.sqrt (∫ ω, E ω ^ 2 ∂μ) * Real.sqrt (∫ ω, T ω ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left hcs hA
    _ = _ := by ring

/-- SV-09.16 at one deterministic block center, using the proved
SV-09.14 Gaussian truncation and the SV-09.15 oscillation moment. -/
theorem averaged_core_ratio_individual_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u G X : Ω → ℝ) (K : ℕ) {a ξ C A H : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hG : AEStronglyMeasurable G μ)
    (hX : HasLaw X (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) μ)
    (hG2 : Integrable (fun ω => Real.exp (2 * C * G ω)) μ)
    (hosc : (∫ ω, Real.exp (2 * C * G ω) ∂μ) ≤ H * Real.exp (H * Real.sqrt K))
    (hum : AEStronglyMeasurable u μ) (hu0 : ∀ᵐ ω ∂μ, 0 ≤ u ω)
    (hbound : ∀ᵐ ω ∂μ, u ω ≤ A * (Real.exp (C * G ω) *
      min 1 ((2 : ℝ) ^ (-a * (K : ℝ)) * Real.exp (ξ * X ω)))) :
    Integrable u μ ∧ (∫ ω, u ω ∂μ) ≤
      A * Real.sqrt H * Real.sqrt 2 *
        Real.exp (-gaussianTruncationRate a ξ * (K : ℝ) / 2 + H * Real.sqrt K / 2) := by
  let _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let E : Ω → ℝ := fun ω => Real.exp (C * G ω)
  let T : Ω → ℝ := fun ω =>
    min 1 ((2 : ℝ) ^ (-a * (K : ℝ)) * Real.exp (ξ * X ω))
  have hEm : AEStronglyMeasurable E μ := by dsimp [E]; fun_prop
  have hTm : AEStronglyMeasurable T μ := by
    have := hX.aemeasurable
    dsimp [T]
    fun_prop
  have hEsq : (fun ω => E ω ^ 2) = fun ω => Real.exp (2 * C * G ω) := by
    funext ω
    dsimp [E]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hT0 (ω : Ω) : 0 ≤ T ω := by dsimp [T]; positivity
  have hT1 (ω : Ω) : T ω ≤ 1 := min_le_left _ _
  have hTsq : Integrable (fun ω => T ω ^ 2) μ := by
    apply (integrable_const (1 : ℝ)).mono_nonneg (hTm.pow 2)
      (ae_of_all _ fun ω => sq_nonneg _)
    exact ae_of_all _ fun ω => by
      change T ω ^ 2 ≤ 1
      nlinarith [hT0 ω, hT1 ω]
  have hE2 : MemLp E 2 μ := (memLp_two_iff_integrable_sq hEm).mpr (hEsq.symm ▸ hG2)
  have hT2 : MemLp T 2 μ := (memLp_two_iff_integrable_sq hTm).mpr hTsq
  have h := coarse_integral_le_mul_sqrt_moments μ u E T hA hE2 hT2
    (ae_of_all _ fun ω => Real.exp_nonneg _) (ae_of_all _ hT0) hum hu0 hbound
  have htrunc : (∫ ω, T ω ^ 2 ∂μ) ≤
      2 * Real.exp (-gaussianTruncationRate a ξ * (K : ℝ)) :=
    gaussian_truncated_exp_sq_le K ha hξ hX
  have hsqrt (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hEsq]
  calc
    A * Real.sqrt (∫ ω, Real.exp (2 * C * G ω) ∂μ) * Real.sqrt (∫ ω, T ω ^ 2 ∂μ) ≤
        A * Real.sqrt (H * Real.exp (H * Real.sqrt K)) *
          Real.sqrt (2 * Real.exp (-gaussianTruncationRate a ξ * (K : ℝ))) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul hH, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hsqrt, hsqrt,
        Real.exp_add]
      ring

/-- SV-09.16's spatial maximum is taken after each deterministic-center
coarse integral has been estimated. `F S` is frozen fine-noise data. -/
theorem averaged_core_ratio_max_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (hs : s.Nonempty)
    (u X : ι → Ω → ℝ) (G : Ω → ℝ) (F : ι → ℝ) (K : ℕ) {a ξ C A H M : ℝ}
    (ha : 0 < a) (hξ : 0 < ξ) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hF : ∀ S ∈ s, 0 ≤ F S) (hFM : ∀ S ∈ s, F S ≤ M)
    (hG : AEStronglyMeasurable G μ)
    (hX : ∀ S ∈ s, HasLaw (X S) (gaussianReal 0 ((K : ℝ) * Real.log 2).toNNReal) μ)
    (hG2 : Integrable (fun ω => Real.exp (2 * C * G ω)) μ)
    (hosc : (∫ ω, Real.exp (2 * C * G ω) ∂μ) ≤ H * Real.exp (H * Real.sqrt K))
    (hum : ∀ S ∈ s, AEStronglyMeasurable (u S) μ)
    (hu0 : ∀ S ∈ s, ∀ᵐ ω ∂μ, 0 ≤ u S ω)
    (hbound : ∀ S ∈ s, ∀ᵐ ω ∂μ, u S ω ≤ (A * F S) * (Real.exp (C * G ω) *
      min 1 ((2 : ℝ) ^ (-a * (K : ℝ)) * Real.exp (ξ * X S ω)))) :
    (∀ S ∈ s, Integrable (u S) μ) ∧
      s.sup' hs (fun S => ∫ ω, u S ω ∂μ) ≤ A * M * Real.sqrt H * Real.sqrt 2 *
        Real.exp (-gaussianTruncationRate a ξ * (K : ℝ) / 2 + H * Real.sqrt K / 2) := by
  have hi (S : ι) (hS : S ∈ s) := averaged_core_ratio_individual_le μ (u S) G (X S) K
    ha hξ (mul_nonneg hA (hF S hS)) hH hG (hX S hS) hG2 hosc
    (hum S hS) (hu0 S hS) (hbound S hS)
  refine ⟨fun S hS => (hi S hS).1, Finset.sup'_le hs _ fun S hS => ?_⟩
  refine (hi S hS).2.trans ?_
  gcongr
  exact hFM S hS

/-- SV-09.16 integrates the already-summed core bound, rather than
summing individual maxima. No factor counting the blocks is introduced. -/
theorem averaged_core_ratio_sum_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (u : ι → Ω → ℝ) (G : Ω → ℝ)
    {C A M H : ℝ} (K : ℕ)
    (hGint : Integrable (fun ω => Real.exp (C * G ω)) μ)
    (hosc : (∫ ω, Real.exp (C * G ω) ∂μ) ≤ H * Real.exp (H * Real.sqrt K))
    (hum : ∀ S ∈ s, AEStronglyMeasurable (u S) μ)
    (hu0 : ∀ ω S, S ∈ s → 0 ≤ u S ω)
    (hbound : ∀ ω, (∑ S ∈ s, u S ω) ≤ A * M * Real.exp (C * G ω))
    (hAM : 0 ≤ A * M) :
    (∀ S ∈ s, Integrable (u S) μ) ∧
      (∑ S ∈ s, ∫ ω, u S ω ∂μ) ≤ A * M * H * Real.exp (H * Real.sqrt K) := by
  have hI : ∀ S ∈ s, Integrable (u S) μ := by
    intro S hS
    refine (hGint.const_mul (A * M)).mono_nonneg (hum S hS)
      (ae_of_all _ fun ω => hu0 ω S hS) ?_
    exact ae_of_all _ fun ω =>
      (Finset.single_le_sum (fun T hT => hu0 ω T hT) hS).trans (hbound ω)
  refine ⟨hI, ?_⟩
  calc
    (∑ S ∈ s, ∫ ω, u S ω ∂μ) = ∫ ω, ∑ S ∈ s, u S ω ∂μ :=
      (integral_finsetSum s hI).symm
    _ ≤ ∫ ω, A * M * Real.exp (C * G ω) ∂μ :=
      integral_mono (integrable_finsetSum s hI) (hGint.const_mul (A * M)) hbound
    _ = A * M * ∫ ω, Real.exp (C * G ω) ∂μ := integral_const_mul _ _
    _ ≤ A * M * (H * Real.exp (H * Real.sqrt K)) :=
      mul_le_mul_of_nonneg_left hosc hAM
    _ = _ := by ring

/-- SV-09.18: Jensen and the pointwise summed arm bound control the
coarse-averaged arm energy, even when every arm depends on both noises. -/
theorem sum_averaged_arm_ratio_sq_le {H F ι : Type*}
    [MeasurableSpace H] [MeasurableSpace F]
    (μH : Measure H) (μF : Measure F) [IsProbabilityMeasure μH] [IsProbabilityMeasure μF]
    (s : Finset ι) (θ : ι → H × F → ℝ) (G : H → ℝ) {A B C : ℝ}
    (hB : 0 ≤ B) (hG : Measurable G)
    (hθ : ∀ S ∈ s, Measurable (θ S))
    (hθ0 : ∀ ω S, S ∈ s → 0 ≤ θ S ω)
    (hθsum : ∀ ω, ∑ S ∈ s, θ S ω ≤ B)
    (hG2 : Integrable (fun h => Real.exp (2 * C * G h)) μH) :
    (∀ S ∈ s, Integrable (fun f =>
      coarseAverage μH (fun ω => A * Real.exp (C * G ω.1) * θ S ω) f ^ 2) μF) ∧
      (∑ S ∈ s, ∫ f,
        coarseAverage μH (fun ω => A * Real.exp (C * G ω.1) * θ S ω) f ^ 2 ∂μF) ≤
        A ^ 2 * B ^ 2 * ∫ h, Real.exp (2 * C * G h) ∂μH := by
  let w (S : ι) (ω : H × F) : ℝ := A * Real.exp (C * G ω.1) * θ S ω
  have hwm (S : ι) (hS : S ∈ s) : Measurable (w S) := by dsimp [w]; fun_prop
  have hsum (ω : H × F) : ∑ S ∈ s, w S ω ^ 2 ≤
      A ^ 2 * B ^ 2 * Real.exp (2 * C * G ω.1) := by
    have hsθ : ∑ S ∈ s, θ S ω ^ 2 ≤ B ^ 2 := by
      apply (Finset.sum_sq_le_sq_sum_of_nonneg (fun S hS => hθ0 ω S hS)).trans
      exact (sq_le_sq₀ (Finset.sum_nonneg (fun S hS => hθ0 ω S hS)) hB).mpr (hθsum ω)
    have hexp : Real.exp (C * G ω.1) ^ 2 = Real.exp (2 * C * G ω.1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    calc
      ∑ S ∈ s, w S ω ^ 2 =
          (A ^ 2 * Real.exp (2 * C * G ω.1)) * ∑ S ∈ s, θ S ω ^ 2 := by
        simp only [w, mul_pow, hexp, Finset.mul_sum]
      _ ≤ (A ^ 2 * Real.exp (2 * C * G ω.1)) * B ^ 2 :=
        mul_le_mul_of_nonneg_left hsθ (by positivity)
      _ = _ := by ring
  have hdom := sum_integral_sq_le_of_sum_sq_le (μH.prod μF) s w
    (fun ω => A ^ 2 * B ^ 2 * Real.exp (2 * C * G ω.1))
    (fun S hS => (hwm S hS).aestronglyMeasurable)
    ((hG2.comp_fst μF).const_mul _) (ae_of_all _ hsum)
  have hjensen (S : ι) (hS : S ∈ s) := memLp_coarseAverage_and_mean μH μF (hwm S hS)
    ((memLp_two_iff_integrable_sq (hwm S hS).aestronglyMeasurable).mpr (hdom.1 S hS))
  refine ⟨fun S hS => (hjensen S hS).1.integrable_sq, ?_⟩
  calc
    (∑ S ∈ s, ∫ f, coarseAverage μH (w S) f ^ 2 ∂μF) ≤
        ∑ S ∈ s, ∫ ω, w S ω ^ 2 ∂(μH.prod μF) :=
      Finset.sum_le_sum fun S hS => (hjensen S hS).2.2
    _ ≤ ∫ ω, A ^ 2 * B ^ 2 * Real.exp (2 * C * G ω.1) ∂(μH.prod μF) := hdom.2
    _ = A ^ 2 * B ^ 2 * ∫ h, Real.exp (2 * C * G h) ∂μH := by
      rw [integral_const_mul]
      congr 1
      simpa using integral_prod_mul (μ := μH) (ν := μF)
        (fun h => Real.exp (2 * C * G h)) (fun _ : F => (1 : ℝ))

/-- The exponential rate in paper (9.13), with the explicit positive
choice `a₂ = 2 c log 2`. -/
theorem sum_averaged_arm_ratio_sq_le_exp {H F ι : Type*}
    [MeasurableSpace H] [MeasurableSpace F]
    (μH : Measure H) (μF : Measure F) [IsProbabilityMeasure μH] [IsProbabilityMeasure μF]
    (s : Finset ι) (θ : ι → H × F → ℝ) (G : H → ℝ)
    (K : ℕ) {R B C c L D : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hG : Measurable G) (hθ : ∀ S ∈ s, Measurable (θ S))
    (hθ0 : ∀ ω S, S ∈ s → 0 ≤ θ S ω)
    (hθsum : ∀ ω, ∑ S ∈ s, θ S ω ≤ B)
    (hG2 : Integrable (fun h => Real.exp (2 * C * G h)) μH)
    (hosc : (∫ h, Real.exp (2 * C * G h) ∂μH) ≤ D * Real.exp (D * Real.sqrt K)) :
    0 < 2 * c * Real.log 2 ∧
      (∀ S ∈ s, Integrable (fun f =>
        coarseAverage μH (fun ω =>
          (R * (2 : ℝ) ^ (-c * L)) * Real.exp (C * G ω.1) * θ S ω) f ^ 2) μF) ∧
      (∑ S ∈ s, ∫ f,
        coarseAverage μH (fun ω =>
          (R * (2 : ℝ) ^ (-c * L)) * Real.exp (C * G ω.1) * θ S ω) f ^ 2 ∂μF) ≤
        R ^ 2 * B ^ 2 * D * Real.exp (-(2 * c * Real.log 2) * L + D * Real.sqrt K) := by
  have h := sum_averaged_arm_ratio_sq_le μH μF s θ G (A := R * (2 : ℝ) ^ (-c * L))
    hB hG hθ hθ0 hθsum hG2
  refine ⟨by positivity, h.1, h.2.trans ?_⟩
  have hpow : ((2 : ℝ) ^ (-c * L)) ^ 2 = Real.exp (-(2 * c * Real.log 2) * L) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  calc
    (R * (2 : ℝ) ^ (-c * L)) ^ 2 * B ^ 2 *
        (∫ h, Real.exp (2 * C * G h) ∂μH) ≤
        (R * (2 : ℝ) ^ (-c * L)) ^ 2 * B ^ 2 *
          (D * Real.exp (D * Real.sqrt K)) :=
      mul_le_mul_of_nonneg_left hosc (by positivity)
    _ = _ := by rw [mul_pow, hpow, Real.exp_add]; ring

/-- SV-09.17: a fixed high moment controls the second moment of the
finite maximum. Jensen is applied without any independence assumption. -/
theorem fine_core_max_second_moment_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (hs : s.Nonempty)
    (F : ι → Ω → ℝ) (q : ℕ) (hq : 1 ≤ q)
    (hFm : ∀ S ∈ s, Measurable (F S))
    (hF0 : ∀ ω S, S ∈ s → 0 ≤ F S ω)
    (hFq : ∀ S ∈ s, Integrable (fun ω => F S ω ^ (2 * q)) μ) :
    Integrable (fun ω => (s.sup' hs (fun S => F S ω)) ^ 2) μ ∧
      (∫ ω, (s.sup' hs (fun S => F S ω)) ^ 2 ∂μ) ≤
        (∑ S ∈ s, ∫ ω, F S ω ^ (2 * q) ∂μ) ^ ((q : ℝ)⁻¹) := by
  let M (ω : Ω) := s.sup' hs (fun S => F S ω)
  have hMm : Measurable M := by
    have heq : M = s.sup' hs F := funext fun ω => (Finset.sup'_apply hs F ω).symm
    rw [heq]
    exact Finset.measurable_sup' hs hFm
  have hM0 (ω : Ω) : 0 ≤ M ω := by
    obtain ⟨S, hS⟩ := hs
    exact (hF0 ω S hS).trans (Finset.le_sup' (fun S => F S ω) hS)
  have hpoint (ω : Ω) : M ω ^ (2 * q) ≤ ∑ S ∈ s, F S ω ^ (2 * q) := by
    obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup' hs (fun S => F S ω)
    change (s.sup' hs (fun S => F S ω)) ^ (2 * q) ≤ _
    rw [heq]
    exact Finset.single_le_sum (fun T hT => pow_nonneg (hF0 ω T hT) _) hS
  have hMq : Integrable (fun ω => M ω ^ (2 * q)) μ :=
    (integrable_finsetSum s hFq).mono_nonneg (hMm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω => pow_nonneg (hM0 ω) _) (ae_of_all _ hpoint)
  have hlow (ω : Ω) : M ω ^ 2 ≤ 1 + M ω ^ (2 * q) := by
    by_cases hM1 : M ω ≤ 1
    · have hsq : M ω ^ 2 ≤ 1 := by nlinarith [hM0 ω]
      linarith [pow_nonneg (hM0 ω) (2 * q)]
    · have hM1' : 1 ≤ M ω := le_of_lt (lt_of_not_ge hM1)
      have := pow_le_pow_right₀ hM1' (show 2 ≤ 2 * q by omega)
      linarith
  have hM2 : Integrable (fun ω => M ω ^ 2) μ :=
    ((integrable_const 1).add hMq).mono_nonneg (hMm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hlow)
  have hcomp : Integrable ((fun x : ℝ => x ^ q) ∘ (fun ω => M ω ^ 2)) μ := by
    simpa only [Function.comp_def, ← pow_mul] using hMq
  have hJ := (convexOn_pow q).map_integral_le (continuous_pow q).continuousOn isClosed_Ici
    (ae_of_all μ fun ω => Set.mem_Ici.mpr (sq_nonneg (M ω))) hM2 hcomp
  have hsum0 : 0 ≤ ∑ S ∈ s, ∫ ω, F S ω ^ (2 * q) ∂μ :=
    Finset.sum_nonneg fun S hS => integral_nonneg fun ω => pow_nonneg (hF0 ω S hS) _
  refine ⟨hM2, ?_⟩
  apply (Real.le_rpow_inv_iff_of_pos (integral_nonneg fun _ => sq_nonneg _)
    hsum0 (show (0 : ℝ) < q by exact_mod_cast (show 0 < q by omega))).mpr
  rw [Real.rpow_natCast]
  refine hJ.trans ?_
  simp only [← pow_mul]
  calc
    (∫ ω, M ω ^ (2 * q) ∂μ) ≤ ∫ ω, ∑ S ∈ s, F S ω ^ (2 * q) ∂μ :=
      integral_mono hMq (integrable_finsetSum s hFq) hpoint
    _ = _ := integral_finsetSum s hFq

/-- Cauchy–Schwarz supplies the `2q` moment of an exterior product from
the `4q` moments of its two factors, without independence. -/
theorem core_product_high_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y Z : Ω → ℝ) (q : ℕ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hZ0 : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (hYq : Integrable (fun ω => Y ω ^ (4 * q)) μ)
    (hZq : Integrable (fun ω => Z ω ^ (4 * q)) μ) :
    Integrable (fun ω => (Y ω * Z ω) ^ (2 * q)) μ ∧
      (∫ ω, (Y ω * Z ω) ^ (2 * q) ∂μ) ≤
        Real.sqrt (∫ ω, Y ω ^ (4 * q) ∂μ) * Real.sqrt (∫ ω, Z ω ^ (4 * q) ∂μ) := by
  have heq : 2 * q * 2 = 4 * q := by omega
  have hY2 : MemLp (fun ω => Y ω ^ (2 * q)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hY.pow _)).mpr
    simpa only [Pi.pow_apply, ← pow_mul, heq] using hYq
  have hZ2 : MemLp (fun ω => Z ω ^ (2 * q)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hZ.pow _)).mpr
    simpa only [Pi.pow_apply, ← pow_mul, heq] using hZq
  have h := coarse_integral_le_mul_sqrt_moments μ (fun ω => (Y ω * Z ω) ^ (2 * q))
    (fun ω => Y ω ^ (2 * q)) (fun ω => Z ω ^ (2 * q)) (A := 1) (by norm_num) hY2 hZ2
    (hY0.mono fun _ h => pow_nonneg h _) (hZ0.mono fun _ h => pow_nonneg h _)
    ((hY.mul hZ).pow _)
    (hY0.and hZ0 |>.mono fun _ h => pow_nonneg (mul_nonneg h.1 h.2) _)
    (ae_of_all _ fun _ => by simp only [mul_pow, one_mul, le_refl])
  simpa only [← pow_mul, heq, one_mul] using h

/-- The energy step in SV-09.17 is `Σ z² ≤ (max z) Σ z`, followed by
integration against the second moment of the same fine maximum `M`. -/
theorem sum_core_energy_le_of_max_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (z : ι → Ω → ℝ) (M : Ω → ℝ) {A D : ℝ}
    (hA : 0 ≤ A) (hM0 : ∀ ω, 0 ≤ M ω)
    (hM2 : Integrable (fun ω => M ω ^ 2) μ)
    (hzm : ∀ S ∈ s, AEStronglyMeasurable (z S) μ)
    (hz0 : ∀ ω S, S ∈ s → 0 ≤ z S ω)
    (hzmax : ∀ ω S, S ∈ s → z S ω ≤ A * M ω)
    (hzsum : ∀ ω, ∑ S ∈ s, z S ω ≤ D * M ω) :
    (∀ S ∈ s, Integrable (fun ω => z S ω ^ 2) μ) ∧
      (∑ S ∈ s, ∫ ω, z S ω ^ 2 ∂μ) ≤ A * D * ∫ ω, M ω ^ 2 ∂μ := by
  have hpoint (ω : Ω) : ∑ S ∈ s, z S ω ^ 2 ≤ A * D * M ω ^ 2 := by
    calc
      ∑ S ∈ s, z S ω ^ 2 ≤ ∑ S ∈ s, (A * M ω) * z S ω := by
        apply Finset.sum_le_sum
        intro S hS
        nlinarith [mul_le_mul_of_nonneg_right (hzmax ω S hS) (hz0 ω S hS)]
      _ = (A * M ω) * ∑ S ∈ s, z S ω := (Finset.mul_sum ..).symm
      _ ≤ (A * M ω) * (D * M ω) :=
        mul_le_mul_of_nonneg_left (hzsum ω) (mul_nonneg hA (hM0 ω))
      _ = _ := by ring
  have h := sum_integral_sq_le_of_sum_sq_le μ s z (fun ω => A * D * M ω ^ 2)
    hzm (hM2.const_mul _) (ae_of_all _ hpoint)
  refine ⟨h.1, ?_⟩
  simpa only [integral_const_mul] using h.2

/-- The block-cardinality and fixed moment bounds in SV-09.17 produce
an explicit exponential second-moment estimate for the fine maximum. -/
theorem fine_core_max_second_moment_le_exp {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (hs : s.Nonempty)
    (F : ι → Ω → ℝ) (q K : ℕ) (hq : 1 ≤ q) {N g E L : ℝ} (hN : 0 ≤ N)
    (hFm : ∀ S ∈ s, Measurable (F S))
    (hF0 : ∀ ω S, S ∈ s → 0 ≤ F S ω)
    (hFq : ∀ S ∈ s, Integrable (fun ω => F S ω ^ (2 * q)) μ)
    (hcard : (s.card : ℝ) ≤ N * Real.exp (g * K))
    (hmoment : ∀ S ∈ s, (∫ ω, F S ω ^ (2 * q) ∂μ) ≤ Real.exp (E * L)) :
    Integrable (fun ω => (s.sup' hs (fun S => F S ω)) ^ 2) μ ∧
      (∫ ω, (s.sup' hs (fun S => F S ω)) ^ 2 ∂μ) ≤
        N ^ ((q : ℝ)⁻¹) * Real.exp ((g * K + E * L) * (q : ℝ)⁻¹) := by
  have h := fine_core_max_second_moment_le μ s hs F q hq hFm hF0 hFq
  have hsum0 : 0 ≤ ∑ S ∈ s, ∫ ω, F S ω ^ (2 * q) ∂μ :=
    Finset.sum_nonneg fun S hS => integral_nonneg fun ω => pow_nonneg (hF0 ω S hS) _
  have hsum : (∑ S ∈ s, ∫ ω, F S ω ^ (2 * q) ∂μ) ≤ N * Real.exp (g * K + E * L) := by
    calc
      (∑ S ∈ s, ∫ ω, F S ω ^ (2 * q) ∂μ) ≤ ∑ _S ∈ s, Real.exp (E * L) :=
        Finset.sum_le_sum hmoment
      _ = (s.card : ℝ) * Real.exp (E * L) := by simp
      _ ≤ (N * Real.exp (g * K)) * Real.exp (E * L) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = N * Real.exp (g * K + E * L) := by rw [Real.exp_add]; ring
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    (∑ S ∈ s, ∫ ω, F S ω ^ (2 * q) ∂μ) ^ ((q : ℝ)⁻¹) ≤
        (N * Real.exp (g * K + E * L)) ^ ((q : ℝ)⁻¹) :=
      Real.rpow_le_rpow hsum0 hsum (by positivity)
    _ = _ := by rw [Real.mul_rpow hN (Real.exp_nonneg _), ← Real.exp_mul]

/-- The high-moment order is chosen from the fixed rate constants alone,
before any cutoff or surgery parameter is quantified. -/
theorem exists_fixed_core_moment_order (g : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ q : ℕ, 1 ≤ q ∧ g / (q : ℝ) < b / 4 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max 1 (4 * g / b))
  have hq1 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hquot : 4 * g / b < (q : ℝ) := (le_max_right _ _).trans_lt hq
  have hmul : 4 * g < (q : ℝ) * b := (div_lt_iff₀ hb).mp hquot
  refine ⟨q, by exact_mod_cast hq1.le, (div_lt_iff₀ hq0).mpr ?_⟩
  nlinarith

/-- SV-09.17, paper (9.12), assembled from fixed exterior moments,
the block count, and the two coarse-averaged bounds of SV-09.16.
The explicit remaining decay rate is `b/4 > 0`. -/
theorem sum_averaged_core_ratio_sq_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (hs : s.Nonempty)
    (F z : ι → Ω → ℝ) (q K : ℕ) (hq : 1 ≤ q)
    {N g E L R b Cmax Csum : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (hb : 0 < b)
    (hqrate : g / (q : ℝ) ≤ b / 4)
    (hFm : ∀ S ∈ s, Measurable (F S))
    (hF0 : ∀ ω S, S ∈ s → 0 ≤ F S ω)
    (hFq : ∀ S ∈ s, Integrable (fun ω => F S ω ^ (2 * q)) μ)
    (hcard : (s.card : ℝ) ≤ N * Real.exp (g * K))
    (hmoment : ∀ S ∈ s, (∫ ω, F S ω ^ (2 * q) ∂μ) ≤ Real.exp (E * L))
    (hzm : ∀ S ∈ s, AEStronglyMeasurable (z S) μ)
    (hz0 : ∀ ω S, S ∈ s → 0 ≤ z S ω)
    (hzmax : ∀ ω S, S ∈ s → z S ω ≤
      R * (s.sup' hs (fun T => F T ω)) * Real.exp (-b * K / 2 + Cmax * Real.sqrt K))
    (hzsum : ∀ ω, (∑ S ∈ s, z S ω) ≤
      R * (s.sup' hs (fun T => F T ω)) * Real.exp (Csum * Real.sqrt K)) :
    0 < b / 4 ∧ (∀ S ∈ s, Integrable (fun ω => z S ω ^ 2) μ) ∧
      (∑ S ∈ s, ∫ ω, z S ω ^ 2 ∂μ) ≤ R ^ 2 * N ^ ((q : ℝ)⁻¹) *
        Real.exp ((E * (q : ℝ)⁻¹) * L - (b / 4) * K + (Cmax + Csum) * Real.sqrt K) := by
  let M (ω : Ω) := s.sup' hs (fun T => F T ω)
  let A := R * Real.exp (-b * K / 2 + Cmax * Real.sqrt K)
  let D := R * Real.exp (Csum * Real.sqrt K)
  have hM := fine_core_max_second_moment_le_exp μ s hs F q K hq hN hFm hF0 hFq hcard hmoment
  have hM0 (ω : Ω) : 0 ≤ M ω := by
    obtain ⟨S, hS⟩ := hs
    exact (hF0 ω S hS).trans (Finset.le_sup' (fun T => F T ω) hS)
  have hmax : ∀ ω S, S ∈ s → z S ω ≤ A * M ω := by
    intro ω S hS
    convert hzmax ω S hS using 1
    dsimp [A, M]
    ring
  have hsum : ∀ ω, ∑ S ∈ s, z S ω ≤ D * M ω := by
    intro ω
    convert hzsum ω using 1
    dsimp [D, M]
    ring
  have henergy := sum_core_energy_le_of_max_sum μ s z M
    (by dsimp [A]; positivity) hM0 hM.1 hzm hz0 hmax hsum
  refine ⟨by positivity, henergy.1, henergy.2.trans ?_⟩
  have hrate : g * (q : ℝ)⁻¹ ≤ b / 4 := by simpa only [div_eq_mul_inv] using hqrate
  have hexp : -b * K / 2 + Cmax * Real.sqrt K + Csum * Real.sqrt K +
      (g * K + E * L) * (q : ℝ)⁻¹ ≤
      (E * (q : ℝ)⁻¹) * L - (b / 4) * K + (Cmax + Csum) * Real.sqrt K := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrate) (show (0 : ℝ) ≤ K by positivity)]
  calc
    A * D * (∫ ω, M ω ^ 2 ∂μ) ≤
        A * D * (N ^ ((q : ℝ)⁻¹) * Real.exp ((g * K + E * L) * (q : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left hM.2 (by dsimp [A, D]; positivity)
    _ = R ^ 2 * N ^ ((q : ℝ)⁻¹) * Real.exp
        (-b * K / 2 + Cmax * Real.sqrt K + Csum * Real.sqrt K +
          (g * K + E * L) * (q : ℝ)⁻¹) := by
      dsimp [A, D]
      simp only [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

end PositiveQMetric

#print axioms PositiveQMetric.averaged_core_ratio_max_le
#print axioms PositiveQMetric.averaged_core_ratio_sum_le
#print axioms PositiveQMetric.sum_averaged_arm_ratio_sq_le_exp
#print axioms PositiveQMetric.fine_core_max_second_moment_le
#print axioms PositiveQMetric.core_product_high_moment_le
#print axioms PositiveQMetric.exists_fixed_core_moment_order
#print axioms PositiveQMetric.sum_averaged_core_ratio_sq_le
