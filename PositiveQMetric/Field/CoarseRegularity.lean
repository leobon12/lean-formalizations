import PositiveQMetric.Field.Coarse
import PositiveQMetric.Field.CoarseDerivatives

/-! # Local Kolmogorov regularity with independent noise and parameter dimensions -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric

namespace PositiveQMetric

/-- A small generalization of `wns_exists_version`: the noise dimension and parameter dimension
may differ, and the Hilbert-space Lipschitz bound need only hold on each compact box. -/
theorem exists_whiteNoiseVersion_of_local_bound {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (u : (Fin m → ℝ) → WhiteNoiseIndex d)
    (hu : ∀ R : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ q ∈ QuantumZipper.KolmD.boxD R,
      ∀ q' ∈ QuantumZipper.KolmD.boxD R,
      ‖u q - u q'‖ ^ 2 ≤ c * ‖q - q'‖ ^ 2) :
    ∃ Y : (Fin m → ℝ) → Ω → ℝ, (∀ ω, Continuous fun q => Y q ω) ∧
      (∀ q, Measurable (Y q)) ∧ ∀ q, Y q =ᵐ[P] W (u q) := by
  set Z : (Fin m → ℝ) → Ω → ℝ := fun q => W (u q)
  set M : ℝ := QuantumZipper.gaussianAbsMoment (2 * (m + 1))
  have hM0 : 0 ≤ M := QuantumZipper.gaussianAbsMoment_nonneg _
  have hmom : ∀ R : ℕ, ∃ C, 0 ≤ C ∧
      QuantumZipper.KolmG.MomentBoundG Z P (2 * (m + 1))
        ((2 * (m + 1) : ℕ) : ℝ) C R := by
    intro R
    obtain ⟨c, hc, hcu⟩ := hu R
    refine ⟨c ^ (m + 1) * M, by positivity, fun q hq q' hq' => ?_⟩
    have hE := QuantumZipper.KolmG.lintegral_pow_two_mul_of_map_eq (P := P)
      ((hW.measurable _).sub (hW.measurable _)) (m + 1) (hW.hasLaw_sub (u q) (u q')).map_eq
    simp only [Pi.sub_apply] at hE
    change (∫⁻ ω, ENNReal.ofReal (|W (u q) ω - W (u q') ω| ^ (2 * (m + 1))) ∂P) ≤ _
    rw [hE]
    apply ENNReal.ofReal_le_ofReal
    have hvar : ‖u q - u q'‖ ^ 2 ≤ c * ‖q - q'‖ ^ 2 := hcu q hq q' hq'
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.rpow_natCast]
    calc
      (‖u q - u q'‖ ^ 2) ^ (m + 1) * M ≤
          (c * ‖q - q'‖ ^ 2) ^ (m + 1) * M := by gcongr
      _ = c ^ (m + 1) * M * ‖q - q'‖ ^ (2 * (m + 1)) := by ring
  exact LQGMetric.WhiteNoise.exists_meas_continuous_modification_N
    (fun q => hW.measurable _) (p := 2 * (m + 1)) (by omega)
    (by push_cast; linarith : (m : ℝ) < ((2 * (m + 1) : ℕ) : ℝ)) hmom

theorem norm_toLp_le_sqrt_dim_mul_norm {d : ℕ} (q : Fin d → ℝ) :
    ‖(WithLp.toLp 2 q : Space d)‖ ≤ √(d : ℝ) * ‖q‖ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : (√(d : ℝ) * ‖q‖) ^ 2 = (d : ℝ) * ‖q‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd]
  have hs : 0 ≤ √(d : ℝ) * ‖q‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h := HigherDimLFPP.norm_toLp_sq_le_dim_mul q
  nlinarith [norm_nonneg (WithLp.toLp 2 q : Space d)]

/-- Every positive-order formal derivative integrand has a continuous, measurable Gaussian
version. The remaining pathwise differentiation argument can use these versions jointly. -/
theorem exists_coarseDerivativeVersion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (n : ℕ) (v : Fin (n + 1) → Space d) :
    ∃ Y : Space d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧
      (∀ x, Measurable (Y x)) ∧ ∀ x, Y x =ᵐ[P] W (coarseDerivativeVector K n v x) := by
  obtain ⟨L, ρ, hρ0, hbound⟩ := exists_coarseDerivativeVector_local_bound K n v
  have hu : ∀ R : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ q ∈ QuantumZipper.KolmD.boxD R, ∀ q' ∈ QuantumZipper.KolmD.boxD R,
      ‖coarseDerivativeVector K n v (WithLp.toLp 2 q) -
        coarseDerivativeVector K n v (WithLp.toLp 2 q')‖ ^ 2 ≤ c * ‖q - q'‖ ^ 2 := by
    intro R
    set S : ℝ := √(d : ℝ) * R
    set A : ℝ := (L : ℝ) * ‖coarseEnvelopeVector (d := d) (S + ρ)‖
    refine ⟨A ^ 2 * d, by positivity, fun q hq q' hq' => ?_⟩
    have hqR : ∀ a : Fin d → ℝ, a ∈ QuantumZipper.KolmD.boxD R →
        ‖(WithLp.toLp 2 a : Space d)‖ ≤ S := by
      intro a ha
      have haR : ‖a‖ ≤ (R : ℝ) := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 ha
      have ht := HigherDimLFPP.norm_toLp_sq_le_dim_mul a
      have ha2 : ‖a‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) haR 2
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have hs : S ^ 2 = (d : ℝ) * (R : ℝ) ^ 2 := by
        dsimp only [S]
        rw [mul_pow, Real.sq_sqrt hd]
      have hS : 0 ≤ S := by positivity
      have hsq := ht.trans (mul_le_mul_of_nonneg_left ha2 hd)
      nlinarith [norm_nonneg (WithLp.toLp 2 a : Space d)]
    have h := hbound S (WithLp.toLp 2 q) (WithLp.toLp 2 q') (hqR q hq) (hqR q' hq')
    have he : (L : ℝ) * ‖(WithLp.toLp 2 q : Space d) - WithLp.toLp 2 q'‖ *
        ‖coarseEnvelopeVector (d := d) (S + ρ)‖ =
        A * ‖(WithLp.toLp 2 (q - q') : Space d)‖ := by
      rw [WithLp.toLp_sub]
      dsimp only [A]
      ring
    rw [he] at h
    calc
      _ ≤ (A * ‖(WithLp.toLp 2 (q - q') : Space d)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ A ^ 2 * ((d : ℝ) * ‖q - q'‖ ^ 2) := by
        rw [mul_pow]
        gcongr
        exact HigherDimLFPP.norm_toLp_sq_le_dim_mul _
      _ = (A ^ 2 * d) * ‖q - q'‖ ^ 2 := by ring
  obtain ⟨Y, hc, hm, he⟩ := exists_whiteNoiseVersion_of_local_bound hW
    (fun q => coarseDerivativeVector K n v (WithLp.toLp 2 q)) hu
  refine ⟨fun x => Y (WithLp.ofLp x), fun ω => (hc ω).comp (PiLp.continuous_ofLp 2 _),
    fun x => hm _, fun x => ?_⟩
  simpa only [WithLp.toLp_ofLp] using he (WithLp.ofLp x)

end PositiveQMetric
