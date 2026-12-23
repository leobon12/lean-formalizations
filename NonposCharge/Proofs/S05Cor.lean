import NonposCharge.Proofs.S05CorB
import NonposCharge.Proofs.S05CorM

/-!
# Proposition 5.8 (`prop:core`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Proposition 5.8** (`prop:core`). -/
theorem core_graph (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d) (K₀ : ℝ) {P₀ : Polynomial ℝ}
    (hP₀ : IsRoutePoly d P₀) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C₀ : ℝ, C₂ ≤ C₀ → ∃ (c₁ : ℝ) (m₁ : ℕ), 0 < c₁ ∧ ∀ (m₀ : ℕ), m₁ ≤ m₀ →
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
        (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ, ∀ᵐ ω ∂P,
        let D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩
        ∀ M : ℕ, X.depth D t ω = M → ∀ v : Space d → Zd d, (∀ x ∈ G.core, (X.labels D t ω).IsNear M x (v x)) →
          ∃ (N : ℕ) (Q : Fin N → ℝ → Space d) (p p' : Fin N → Space d),
            (∀ i, IsPolygonal (Q i) (p i) (p' i) ∧ MapsTo (Q i) (Icc 0 1) G.dom) ∧
            IsConnected (⋃ i, Q i '' Icc 0 1) ∧ (∀ x ∈ G.core, X.pt t M (v x) ω ∈ ⋃ i, Q i '' Icc 0 1) ∧
            ∑ i, weightedLength ξ (S.sharp t ω) (Q i) ≤ ENNReal.ofReal (X.coreY D c₁ t ω * B t)) ∧
      ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ)
          (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ), IsUpperProfile S ξ Θ K₀ B → ∀ t ∈ Θ,
          ∫⁻ ω in {ω | X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω < ⊤}, ENNReal.ofReal (X.coreY ⟨G, C₀, P₀, m₀, B⟩ c₁ t ω ^ u) ∂P ≤
            ENNReal.ofReal C := by
  obtain ⟨C₂, hC₂, hmom⟩ := S05Cor.core_moments hd K hξ hq G K₀ hP₀
  refine ⟨C₂, hC₂, fun C₀ hC₀ => ?_⟩
  obtain ⟨m₁, hm₁⟩ := S05Cor.core_length (K := K) hd hξ G K₀ hP₀ (hC₂.trans_le hC₀)
  exact ⟨S05Cor.cOne K ξ, m₁, S05Cor.cOne_pos K ξ, fun m₀ hm₀ => ⟨hm₁ m₀ hm₀, fun u hu => hmom C₀ hC₀ _ m₀ u hu⟩⟩

end NonposCharge.Proofs
