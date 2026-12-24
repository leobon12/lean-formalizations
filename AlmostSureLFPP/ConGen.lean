import AlmostSureLFPP.SkelChB2

/-!
# Step B8: the steps which are used and the statement, with a condition `Cd ψ q` on the parameters

`Cd = IsCh d` gives the statements `StXXc`, `Cd = True` the statements `StXX`; so one proof serves both forms.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF normLGFLaw ofCont)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Con

/-- `StMANY` under the condition `Cd ψ q` -/
def GMANY (d : ℕ) [NeZero d] (Cd : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ (k : Option (NoiseKernel d)) (δ cs A : ℝ), 0 < δ → 0 < cs → ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∃ B b : ℝ, 0 ≤ B ∧ 0 ≤ b ∧ ∀ t : Tst, t.Ok → ∃ v₀ C : ℝ, 1 ≤ v₀ ∧ 0 < C ∧
  ∀ (q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ), W.Adm o ρ₀ → ∀ a : Scale → ℝ, (∀ ε, 0 < a ε) →
  ∀ (v R : ℝ) (m : ℕ) (J : Finset ℕ), 1 ≤ R → (∀ j ∈ J, j ≤ m ∧ v₀ * vk ρ₀ ≤ v - j ∧ P (W.badHyp o ψ a D t B (v - j)) ≤ ENNReal.ofReal p₀) → cs * m ≤ J.card →
    P {ω | ∃ z ∈ mesh d m ∩ cbox 0 R, δ * J.card < ({j | j ∈ J ∧ ¬ (t.loose b).At ψ q a v (W.M D ω) (W.T o ψ a v ω) z j}.ncard : ℝ)} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(A * m)))
theorem gMANY_t {d : ℕ} [NeZero d] : StMANY d → GMANY d fun _ _ => True := fun H hd k δ cs A h1 h2 => let ⟨p, hp, h⟩ := H hd k δ cs A h1 h2; ⟨p, hp, fun ψ hψ => let ⟨B, b, hB, hb, h⟩ := h ψ hψ; ⟨B, b, hB, hb, fun t ht => let ⟨v, C, hv, hC, h⟩ := h t ht; ⟨v, C, hv, hC, fun q D _ hD => h q D hD⟩⟩⟩

/-- `StB5l` under the condition `Cd ψ q` -/
def GB5l (d : ℕ) [NeZero d] (Cd : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ A₀ c C v₁ : ℝ, 0 < A₀ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    ∀ (j : ℕ) (R : ℝ), 1 ≤ j → 4 * (j : ℝ) ≤ v → 1 ≤ R → P {ω | ¬ (LongGE (W.M D ω) R (rad j) ((2 : ℝ) ^ (-(A₀ * j))) ∧ LongGE (W.T o ψ a v ω) R (rad j) ((2 : ℝ) ^ (-(A₀ * j))))} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(c * j)))
theorem gB5l_t {d : ℕ} [NeZero d] : StB5l d → GB5l d fun _ _ => True := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩

/-- `StB4r` under the condition `Cd ψ q` -/
def GB4r (d : ℕ) [NeZero d] (Cd : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ Λ τ p : ℝ, 1 ≤ Λ → 0 < τ → 0 < p → ∃ H v₁ : ℝ, 0 < H ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ (v + 5) → v₁ * vk ρ₀ ≤ v →
    P (W.badHyp o ψ a D (.root H τ) 0 v) ≤ ENNReal.ofReal p
theorem gB4r_t {d : ℕ} [NeZero d] : StB4r d → GB4r d fun _ _ => True := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩

/-- `StB4j` under the condition `Cd ψ q` -/
def GB4j (d : ℕ) [NeZero d] (Cd : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (p : ℝ), 0 < p → ∃ η v₁ : ℝ, 0 < η ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v →
    P (W.badHyp o ψ a D (.junc η C N) 0 v) ≤ ENNReal.ofReal p
theorem gB4j_t {d : ℕ} [NeZero d] : StB4j d → GB4j d fun _ _ => True := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩

/-- `StB6b` under the condition `Cd ψ q` -/
def GB6b (d : ℕ) [NeZero d] (Cd : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C₀ γ : ℝ, 1 ≤ C₀ ∧ 0 < γ ∧ ∀ R M : ℝ, 1 ≤ R → 0 < M → ∃ (C v₁ : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ v₁ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : Option (Mollifier d)) (ρ₀ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ₀ Λ p₀ v → v₁ * vk ρ₀ ≤ v → ∀ m : ℕ, m₀ ≤ m → 8 * (m : ℝ) ≤ v →
      P {ω | ¬ AllPart (W.M D ω) (W.T o ψ a v ω) R M C₀ ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m))) ∧
      P {ω | ¬ AllPart (W.T o ψ a v ω) (W.M D ω) R M C₀ ((2 : ℝ) ^ (-((m : ℝ) / 8)))} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(γ * m)))
theorem gB6b_t {d : ℕ} [NeZero d] : StB6b d → GB6b d fun _ _ => True := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D _ hD => h ψ q D hD⟩

/-- `StB8` under the condition `Cd ψ q` -/
def GB8 (d : ℕ) [NeZero d] (Cd : ℝ → ℝ → Prop) : Prop := 2 ≤ d → ∀ k : Option (NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)), Cd ψ q → IsLQGMetric ψ q D → ∀ Λ u : ℝ, 1 ≤ Λ → 0 < u → ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (ρ : ℕ → ℝ) (a : ℕ → Scale → ℝ) (v : ℕ → ℝ), Tendsto v atTop atTop → Tendsto (fun n => vk (ρ n) / v n) atTop (𝓝 0) → (∀ n, W.Fam (o n) ψ (a n) D (ρ n) Λ p₀ (v n)) →
    W.AvgLm o ψ a D v → NoGain P (fun ω => D (W.h ω)) (fun n => W.T (o n) ψ (a n) (v n)) →
    ∀ R M : ℝ, 1 ≤ R → 0 < M → ∀ᶠ n in atTop, P (W.badGeo (o n) ψ (a n) D (v n) R M u ((2 : ℝ) ^ (-(α * v n)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * v n)))
theorem gB8_t {d : ℕ} [NeZero d] : (GB8 d fun _ _ => True) → StB8 d := fun H hd k => let ⟨p, hp, h⟩ := H hd k; ⟨p, hp, fun ψ q D hD => h ψ q D trivial hD⟩

end AlmostSureLFPP.Con
