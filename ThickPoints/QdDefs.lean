import Mathlib

/-!
# Steps M4, M5, M6: words and statements, as in `SkelRT8.lean`

* M4: isometries which depend on the past do not change the law of independent white noises.
* M5: sums with small balls.
* M6: exponential moment of a small Gaussian family; the number of the variables does not enter.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qd

/-- `ξ` is an isonormal process of the Hilbert space `E`. -/
structure Isonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : E → Ω → ℝ) : Prop where
  measurable : ∀ f, Measurable (ξ f)
  hasLaw : ∀ {ι : Type} [Fintype ι] (f : ι → E) (c : ι → ℝ), HasLaw (fun ω => ∑ i, c i * ξ (f i) ω) (gaussianReal 0 (‖∑ i, c i • f i‖ ^ 2).toNNReal) P

/-- M4: isometries which depend on the past keep the law of independent white noises. -/
def StM4 : Prop :=
  ∀ {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] (n : ℕ) (Ω : Fin n → Type) [∀ l, MeasurableSpace (Ω l)]
    (P : ∀ l, Measure (Ω l)) [∀ l, IsProbabilityMeasure (P l)] (ξ : ∀ l, E → Ω l → ℝ), (∀ l, Isonormal (P l) (ξ l)) →
    ∀ (Q : Type) [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] (σ : Fin n → (∀ l, Ω l) → Q) (T : Fin n → Q → E' →ₗᵢ[ℝ] E), (∀ l, Measurable (σ l)) →
      (∀ l ω ω', (∀ l' < l, ω l' = ω' l') → σ l ω = σ l ω') → ∀ h : Fin n → E',
        HasLaw (fun ω => ∑ l, ξ l (T l (σ l ω) (h l)) (ω l)) (gaussianReal 0 (∑ l, ‖h l‖ ^ 2).toNNReal) (Measure.pi P)

/-- M5: sums with small balls. -/
def StM5 : Prop :=
  ∀ B Γ : ℝ, 0 < B → 0 < Γ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (r : ℕ) (X N : Fin r → Ω → ℝ),
    (∀ l, Measurable (X l)) → (∀ l, Measurable (N l)) → (∀ l ω, 0 ≤ X l ω) → (∀ l ω, 0 ≤ N l ω) → iIndepFun (fun l ω => (X l ω, N l ω)) P →
    (∀ l, ∀ x > 0, P {ω | X l ω ≤ x} ≤ ENNReal.ofReal (B * x)) → (∀ l, ∫⁻ ω, ENNReal.ofReal (Real.exp (N l ω)) ∂P ≤ ENNReal.ofReal B) →
      P {ω | ∑ l, (X l ω - δ * N l ω) ≤ c * r} ≤ ENNReal.ofReal (Real.exp (-(Γ * r)))

/-- M6: exponential moment of a small finite Gaussian family. -/
def StM6 : Prop :=
  ∀ (D : ℕ) (β : ℝ), 0 ≤ β → ∃ a > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (J : ℕ) (X : Fin (J + 1) → Ω → ℝ) (x : Fin (J + 1) → Fin D → ℝ),
    IsGaussianProcess X P → (∀ i, ∫ ω, X i ω ∂P = 0) → (∀ i k, |x i k| ≤ 1) → (∀ i, Var[X i; P] ≤ a ^ 2) → (∀ i j, ∫ ω, (X i ω - X j ω) ^ 2 ∂P ≤ a ^ 2 * ‖x i - x j‖) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ⨆ i, |X i ω|)) ∂P ≤ 2

end ThickPoints.Qd
