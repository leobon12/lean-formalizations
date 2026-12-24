import AlmostSureLFPP.SkelChB

/-!
# The steps B6, B8 and the rate at the charge

`StXXc` is `StXX` with the hypothesis `IsCh d ψ q` ("`q` is the charge") directly before `IsLQGMetric ψ q D`; nothing else is changed. All users have this hypothesis. `StXX.c : StXX → StXXc`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Skel

/-- `StB6` with `IsCh`; see there -/
def StB6c (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₀ γ : ℝ, 1 ≤ C₀ ∧ 0 < γ ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → ∃ (C v₁ : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ (m : ℕ) (J : Finset ℕ) (K : ℝ), m₀ ≤ m → 8 * (m : ℝ) ≤ v → J ⊆ band m → m ≤ 10 * J.card → 0 < K →
      ((∀ j ∈ J, kap ψ q a v j ≤ K) → P {ω | ¬ AllPart (W.M D ω) (W.T o ψ a v ω) R M (C₀ * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))) ∧
      ((∀ j ∈ J, (kap ψ q a v j)⁻¹ ≤ K) → P {ω | ¬ AllPart (W.T o ψ a v ω) (W.M D ω) R M (C₀ * K) ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))))
theorem StB6.c {d : ℕ} [NeZero d] : StB6 d → StB6c d := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩

/-- `StB8` with `IsCh`; see there -/
def StB8c (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), IsCh d ψ q → IsLQGMetric ψ q D → ∀ Λ u : ℝ, 1 ≤ Λ → 0 < u → ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ), Tendsto v atTop atTop → Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0) → (∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)) →
    W.AvgLm o ψ a D v → NoGain P (fun ω => D (W.h ω)) (fun n => W.T (o n) ψ (a n) (v n)) →
    ∀ R M : ℝ, 1 ≤ R → 0 < M → ∀ᶠ n in atTop, P (W.badGeo (o n) ψ (a n) D (v n) R M u ((2 : ℝ) ^ (-(α * v n)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * v n)))
theorem StB8.c {d : ℕ} [NeZero d] : StB8 d → StB8c d := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩

/-- **Rate**, `q` the charge: convergence in probability `T_ε/a_ε → D(h)` implies, for every `u > 0`, partners with factor `1+u`, errors `2^{-αv}` and failure probability `2^{-γv}` for all large `v`; `α, γ` depend on `u`. -/
def StRatec (d : ℕ) [NeZero d] : Prop := 2 ≤ d → ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), 0 < ψ → IsCh d ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P) (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ →
  ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) → ConvP P ψ a (W.cut o) (fun ω => D (W.h ω)) → ∀ u : ℝ, 0 < u → ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → ∃ v₁ : ℝ, ∀ v ≥ v₁, P (W.badGeo o ψ a D v R M u ((2 : ℝ) ^ (-(α * v)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * v)))

end AlmostSureLFPP.Skel
