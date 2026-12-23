import NonposCharge.Proofs.S08CloRat
import NonposCharge.Proofs.S08CloPos

/-!
# Theorem 8.6 (`thm:closure`): `normalizers_comparable`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

namespace Clo

/-- `C^{-1} a_t ≤ A_t ≤ C a_t`. -/
theorem exists_comparison (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ENNReal.ofReal (C⁻¹ * S.a ξ t) ≤ S.A ξ t ∧ S.A ξ t ≤ ENNReal.ofReal (C * S.a ξ t) := by
  obtain ⟨C, hC1, hC⟩ := exists_A_le hd K hξ hq
  obtain ⟨-, ⟨c, hc, hlow⟩, -⟩ := inserted_distance_comparison.{0, _, 0, 0} hd K hξ hq
  have hC0 : 0 < C := by linarith
  refine ⟨C + c⁻¹, by positivity, fun {Ω _ P} S t => ⟨?_, ?_⟩⟩
  · refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (S.a_pos hξ t).le)).trans (hlow S t)
    rw [inv_le_comm₀ (by positivity) hc]; linarith
  · exact (hC S t).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (S.a_pos hξ t).le))

/-- Part (b) of the theorem. -/
theorem exists_moments (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ∫⁻ ω, ((S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ u + (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ (-u)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨Cb, K₀, _, hCb, hprof⟩ := exists_profile hd K hξ hq
  obtain ⟨C₁, hC₁, hpos⟩ := crossing_moment hd K hξ hq K₀ hu
  obtain ⟨C₂, hC₂, hneg⟩ := (inverse_tail.{0, _} hd K hξ).2 u hu
  refine ⟨Cb ^ u * C₁ + C₂, by positivity, fun {Ω _ P} S t => ?_⟩
  have ha := S.a_pos hξ t
  have h1 := hpos S univ _ (hprof S).1 t (mem_univ _)
  have e : ∀ ω, (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ u = ENNReal.ofReal (Cb ^ u) * (S.T ξ t ω / ENNReal.ofReal (Cb * S.a ξ t)) ^ u := fun ω => by
    have h0 : ENNReal.ofReal Cb ≠ 0 := (ENNReal.ofReal_pos.2 hCb).ne'
    rw [← ENNReal.ofReal_rpow_of_pos hCb, ← ENNReal.mul_rpow_of_nonneg _ _ hu.le, ENNReal.ofReal_mul hCb.le, ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ h0 ENNReal.ofReal_ne_top]
  rw [lintegral_add_left (((S.measurable_T ξ t).div_const _).pow_const _), ENNReal.ofReal_add (by positivity) hC₂.le]
  refine add_le_add ?_ (hneg S t)
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (p := Cb ^ u) (q := C₁) (by positivity)]
  exact mul_le_mul' le_rfl h1

end Clo

/-- **Theorem 8.6** (`thm:closure`). -/
theorem normalizers_comparable (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ENNReal.ofReal (C⁻¹ * S.a ξ t) ≤ S.A ξ t ∧ S.A ξ t ≤ ENNReal.ofReal (C * S.a ξ t)) ∧
    (∃ Cb K₀ ρ : ℝ, 0 < Cb ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      IsUpperProfile S ξ univ K₀ (fun t => Cb * S.a ξ t) ∧ ∀ t : ℝ≥0, S.rho ξ (fun t => Cb * S.a ξ t) t ≤ ρ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t u : ℝ≥0),
      C⁻¹ * (2 : ℝ) ^ (-(chi K ξ + δ) * u) ≤ S.a ξ (t + u) / S.a ξ t ∧
        S.a ξ (t + u) / S.a ξ t ≤ C * (2 : ℝ) ^ (-(chi K ξ - δ) * u)) ∧
    ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ∫⁻ ω, ((S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ u + (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ (-u)) ∂P ≤
        ENNReal.ofReal C :=
  ⟨Clo.exists_comparison hd K hξ hq, Clo.exists_profile hd K hξ hq, fun _ hδ => Clo.exists_ratio hd K hξ hq hδ, fun _ hu => Clo.exists_moments hd K hξ hq hu⟩

end NonposCharge.Proofs
