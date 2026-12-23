import NonposCharge.Proofs.S12Loc
import NonposCharge.Proofs.S13Exi
import NonposCharge.Proofs.S13Hme
import NonposCharge.Proofs.S13Res
import NonposCharge.Proofs.S14Unq
import NonposCharge.Defs.S15

/-!
# Theorem 1.10 (`thm:main`): the main theorem

`main_exists`, `main_convergence`, `main_unique` are the three parts and `main_theorem` is their conjunction. The metric of (i) and (ii) is the map `η ↦ D_η` of Theorem 13.8 for data as in Section 13 (`Mai16.exists_contactLimit`).
For (iii) two strong metrics are compared with this one by Theorem 14.5: `D_η = c₁ D⁰_η` and `E_η = c₂ D⁰_η`, so `E_η = (c₂/c₁) D_η`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

/-- The metric of Theorem 13.8: a strong metric which is the limit, locally regular and with the contact property. -/
theorem Mai16.exists_contactLimit {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ D : Distribution d → LSCMetric (Space d), IsContactLimit K ξ D := by
  obtain ⟨Dinf, hDinf⟩ := (local_convergence (K := K) hd hξ hq).1
  obtain ⟨⟨Ψ⟩, -, C₃, -, hC₃⟩ := residual_projection hd K
  obtain ⟨⟨t, ht⟩, h2⟩ := limit_function_of_field hd K hξ hq hDinf C₃
  obtain ⟨Φ₀, e, he⟩ := h2 hC₃ t ht
  obtain ⟨θ, hθ⟩ := exists_isCutoff (d := d)
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  let A : EtaData K := ⟨t, fun n => (toPos (S₀.a ξ (t n)))⁻¹, e, Ψ, θ⟩
  have hA : A.Good ξ Dinf C₃ Φ₀ := ⟨ht, fun S n => by
    change ((toPos (S₀.a ξ (t n)))⁻¹ : PosReal).1 = _
    rw [S.a_eq S₀]
    change ((toPos (S₀.a ξ (t n)) : PosReal) : ℝ)⁻¹ = _
    rw [coe_toPos (S₀.a_pos hξ _)], he, hθ⟩
  exact ⟨A.map ξ, exists_strongExpMetric hd K hξ hq hDinf A hA⟩

/-- **Theorem 1.10(i)** (`thm:main`, existence). -/
theorem main_exists {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) :
    ∃ D : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ (charge K ξ) D :=
  (Mai16.exists_contactLimit hd K hξ hq).imp fun _ h => h.1.1

/-- **Theorem 1.10(ii)** (`thm:main`, convergence). -/
theorem main_convergence {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) :
    (∃ D : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ (charge K ξ) D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
        TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop (fun ω => (D (S.h ω)).toEpigraph)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s : ℝ),
      Tendsto (fun t : ℝ => S.a ξ (t + s).toNNReal / S.a ξ t.toNNReal) atTop
        (𝓝 ((2 : ℝ) ^ (-(1 - ξ * charge K ξ) * s))) := by
  refine ⟨(Mai16.exists_contactLimit hd K hξ hq).imp fun _ h => h.1, fun S s => ?_⟩
  rw [neg_mul]
  exact (local_convergence (K := K) hd hξ hq).2 S s

/-- **Theorem 1.10(iii)** (`thm:main`, uniqueness). -/
theorem main_unique {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) (D E : Distribution d → LSCMetric (Space d))
    (hD : IsStrongExpMetric ξ (charge K ξ) D) (hE : IsStrongExpMetric ξ (charge K ξ) E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (η : Ω → Distribution d), IsLGFPlusCont η P →
        ∀ᵐ ω ∂P, ∀ x y : Space d, E (η ω) (x, y) = ENNReal.ofReal c * D (η ω) (x, y) := by
  obtain ⟨D₀, hD₀⟩ := Mai16.exists_contactLimit hd K hξ hq
  obtain ⟨c₁, h1, hc₁⟩ := uniqueness hd K hξ hq hD hD₀.1
  obtain ⟨c₂, h2, hc₂⟩ := uniqueness hd K hξ hq hE hD₀.1
  refine ⟨c₂ / c₁, div_pos h2 h1, fun P _ η hη => ?_⟩
  filter_upwards [hc₁ P η hη, hc₂ P η hη] with ω e1 e2 x y
  rw [e1, e2, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos h2 h1).le, div_mul_cancel₀ _ h1.ne']

/-- **Theorem 1.10** (`thm:main`), all three parts. -/
theorem main_theorem {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    (hq : charge K ξ ≤ 0) :
    (∃ D : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ (charge K ξ) D) ∧
    ((∃ D : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ (charge K ξ) D ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
          TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop (fun ω => (D (S.h ω)).toEpigraph)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s : ℝ),
        Tendsto (fun t : ℝ => S.a ξ (t + s).toNNReal / S.a ξ t.toNNReal) atTop
          (𝓝 ((2 : ℝ) ^ (-(1 - ξ * charge K ξ) * s)))) ∧
    ∀ D E : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ (charge K ξ) D →
      IsStrongExpMetric ξ (charge K ξ) E →
      ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (η : Ω → Distribution d), IsLGFPlusCont η P →
          ∀ᵐ ω ∂P, ∀ x y : Space d, E (η ω) (x, y) = ENNReal.ofReal c * D (η ω) (x, y) :=
  ⟨main_exists hd K hξ hq, main_convergence hd K hξ hq, main_unique hd K hξ hq⟩

end NonposCharge.Proofs
