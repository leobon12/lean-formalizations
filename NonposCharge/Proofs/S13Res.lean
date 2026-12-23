import NonposCharge.Proofs.S13ResGap
import NonposCharge.Proofs.S13ResPsi

/-!
# Lemma 13.1 (`lem:residual`): the projection of `h_t`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

theorem residual_projection (hd : 3 ≤ d) (K : NoiseKernel d) :
    Nonempty (ResidKernel K) ∧
    (∀ (Ψ : ResidKernel K) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      (∃ Y, IsResidField S Ψ Y) ∧ ∀ Y, IsResidField S Ψ Y →
        (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y t ω) ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.ht t ω - Y t ω)) ∧
        IndepFun (fun ω (t : ℝ≥0) => S.ht t ω - Y t ω) S.h P) ∧
    ∃ C₃ : ℝ≥0, 0 < C₃ ∧ IsTailGap K C₃ := by
  refine ⟨S13Res.nonempty_residKernel K (by omega), fun Ψ Ω _ P S => ?_, 1, one_pos, S13Res.isTailGap_one hd K⟩
  obtain ⟨Y₀, hY₀, h₀⟩ := S13Res.exists_isResidField Ψ hd S
  refine ⟨⟨Y₀, hY₀⟩, fun Y hY => ⟨fun t => ?_, S13Res.indepFun_resid hd hY⟩⟩
  filter_upwards [S13Res.residField_unique Ψ hY hY₀ t, (h₀ t).1] with ω h1 h2
  rw [h1]; exact h2

end NonposCharge.Proofs
