import ThickPoints.StatementDefs
import ThickPoints.StatementDim
import HigherDimLQGMetric.DGZ.Concentration
import HigherDimLFPP.Perc.Defs

/-! Sections 2 and 3: the exact statements of the steps F1 to F10. The proofs are listed in `JnInputs.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal ENNReal RealInnerProductSpace

namespace ThickPoints.RT1

variable {d : ℕ}

/-! ### Words -/

/-- `E_n = √(n log(n+2))`. -/
def errE (n : ℕ) : ℝ := √(n * Real.log (n + 2))

/-- The closed cube `{x : |x - z|_∞ ≤ b}`. -/
def cubeAt (z : Space d) (b : ℝ) : Set (Space d) := {x | ∀ i, |x i - z i| ≤ b}

/-- A model: a white noise and its bands `H_0, H_1, …`. -/
structure Model (K : Space d → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ) : Prop where
  noise : IsWhiteNoise P W
  bands : IsBandSequence P W K H

/-- A band as a random continuous function. -/
def bandMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : Space d → ℝ} {s t : ℝ} {H : Space d → Ω → ℝ}
    (h : IsBand P W K s t H) (ω : Ω) : C(Space d, ℝ) := ⟨fun x => H x ω, h.continuous ω⟩

/-- The function `V_φ` of F9a for a test `φ` on `ℝ^j` and an affine isometry `ι : ℝ^j → ℝ^d`. -/
def traceFun {j : ℕ} (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d) (φ : Space j → ℝ) (p : ℝ × Space d) : ℝ :=
  if 0 < p.1 then p.1 ^ (-((d : ℝ) + 1) / 2) * ∫ x, φ x * (K (p.1⁻¹ • (ι x - p.2)) - if 1 ≤ p.1 then K (p.1⁻¹ • (ι 0 - p.2)) else 0) else 0

/-! ### Tools -/

/-- F1: supremum of a Gaussian field on a cube, Hölder metric. -/
def StF1 : Prop :=
  ∀ (d : ℕ) (ν : ℝ), 0 < ν → ν ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Space d → Ω → ℝ), IsGaussianProcess X P → (∀ x, ∫ ω, X x ω ∂P = 0) → (∀ ω, Continuous fun x => X x ω) →
      ∀ (z : Space d) (b A : ℝ), 0 < b → 0 ≤ A →
        (∀ x ∈ cubeAt z b, ∀ y ∈ cubeAt z b, ∫ ω, (X x ω - X y ω) ^ 2 ∂P ≤ A ^ 2 * (‖x - y‖ / b) ^ (2 * ν)) →
        ∀ u : ℝ, 0 ≤ u → P {ω | ∃ x ∈ cubeAt z b, C * A * (1 + u) < |X x ω - X z ω|} ≤ ENNReal.ofReal (Real.exp (-u ^ 2))

/-- F4: two colours on the square. -/
def StF4 : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (ε : ℝ), Continuous f → 0 < ε →
    (∃ γ : C(I, ℝ × ℝ), (∀ t, γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧ (γ 0).1 = 0 ∧ (γ 1).1 = 1 ∧ ∀ t, -ε < f (γ t)) ∨
    ∃ γ : C(I, ℝ × ℝ), (∀ t, γ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧ (γ 0).2 = 0 ∧ (γ 1).2 = 1 ∧ ∀ t, f (γ t) < ε

/-! ### Section 2 -/

/-- F6: the laws of the bands: sum, independence of scales, similarity and sign, finite range, law of the sequence. -/
def StF6 : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W →
    (∀ (s t u : ℝ) (H₁ H₂ H : Space d → Ω → ℝ), s ≤ t → t ≤ u → IsBand P W K s t H₁ → IsBand P W K t u H₂ → IsBand P W K s u H → ∀ᵐ ω ∂P, ∀ x, H x ω = H₁ x ω + H₂ x ω) ∧
    (∀ {J : Type} [Fintype J] (s t : J → ℝ) (H : J → Space d → Ω → ℝ) (h : ∀ i, IsBand P W K (s i) (t i) (H i)), Pairwise (fun i k => t i ≤ s k ∨ t k ≤ s i) →
      iIndepFun (fun i => bandMap (h i)) P) ∧
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (W' : WhiteNoiseIndex d → Ω' → ℝ), IsWhiteNoise P' W' → ∀ (s t c : ℝ) (U : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d)
      (H : Space d → Ω → ℝ) (H' : Space d → Ω' → ℝ) (h : IsBand P W K s t H) (h' : IsBand P' W' K (s - c) (t - c) H') (g : C(Space d, Space d)),
      (∀ x, g x = z + (2 : ℝ) ^ (-c) • U x) →
      P.map (fun ω => (bandMap h ω).comp g) = P'.map (bandMap h') ∧ P.map (fun ω => -(bandMap h ω).comp g) = P'.map (bandMap h')) ∧
    (∀ {J : Type} [Fintype J] (A : J → Set (Space d)) (s t : ℝ) (H : Space d → Ω → ℝ) (h : IsBand P W K s t H), (∀ i, IsCompact (A i)) →
      Pairwise (fun i k => ∀ x ∈ A i, ∀ y ∈ A k, 2 * (2 : ℝ) ^ (-s) < ‖x - y‖) → iIndepFun (fun i ω => (bandMap h ω).restrict (A i)) P)

/-- F6, last part: the law of the sequence of bands is the same in all models, in all universes. -/
def StF6seq.{u, v} : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    (W : WhiteNoiseIndex d → Ω → ℝ) (W' : WhiteNoiseIndex d → Ω' → ℝ) (H : ℕ → Space d → Ω → ℝ) (H' : ℕ → Space d → Ω' → ℝ), IsWhiteNoise P W → IsWhiteNoise P' W' →
    ∀ (h : IsBandSequence P W K H) (h' : IsBandSequence P' W' K H'), P.map (fun ω n => bandMap (h n) ω) = P'.map (fun ω n => bandMap (h' n) ω)

/-- F7: (2.2) and (2.3). -/
def StF7 : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∃ ν C : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 0 ≤ C ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W → ∀ (s t : ℝ) (H : Space d → Ω → ℝ), s ≤ t → IsBand P W K s t H →
      (∀ x y, ∫ ω, (H x ω - H y ω) ^ 2 ∂P ≤ C * ((2 : ℝ) ^ t * ‖x - y‖) ^ (2 * ν)) ∧
      (s = 0 → ∀ x y, ∫ ω, (H x ω - H y ω) ^ 2 ∂P ≤ C * (1 + max 0 (Real.log ((2 : ℝ) ^ t * ‖x - y‖))))) ∧
    ∀ (n : ℕ) (x y : Space d), 0 ≤ bandCov K 0 n x y ∧ |bandCov K 0 n x y - max 0 (Real.log (1 / max ‖x - y‖ ((2 : ℝ)⁻¹ ^ n)))| ≤ C

/-- F8 (i), (ii), (iii): Lemma 2.1. -/
def StF8 : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ κ L : ℕ, ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
    Model K P W H → ∀ N : ℕ, 1 ≤ N →
      P {ω | ∃ k ≤ N, ∃ x ∈ cube ((N : ℝ) ^ κ), ∃ y ∈ cube ((N : ℝ) ^ κ), (∀ i, |x i - y i| ≤ (N : ℝ) ^ κ * (2 : ℝ)⁻¹ ^ k) ∧ C * errE N < |H k x ω - H k y ω|} ≤
        ENNReal.ofReal (C * Real.exp (-(L * N))) ∧
      (∀ (s t : ℝ) (G : Space d → Ω → ℝ), -(κ : ℝ) ≤ s → s ≤ t → t ≤ κ * N → IsBand P W K s t G →
        P {ω | ∃ x ∈ cube ((N : ℝ) ^ κ), C * √(N * (1 + t - s)) < |G x ω|} ≤ ENNReal.ofReal (C * Real.exp (-(L * N)))) ∧
      ∀ (x : Space d), ∀ k ≤ N, P {ω | C * errE N < |H k x ω|} ≤ ENNReal.ofReal (C / (N : ℝ) ^ L)

/-- F8 (iv): the almost sure form. -/
def StF8as : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), Model K P W H →
    ∀ᵐ ω ∂P, ∀ R κ : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (x : Space d), ‖x‖ ≤ R → |H n x ω| ≤ C * (n + 1) ∧
      ∀ y, ‖x - y‖ ≤ ((n : ℝ) + 2) ^ κ * (2 : ℝ)⁻¹ ^ n → |H n x ω - H n y ω| ≤ C * √((n + 1) * Real.log (n + 2))

/-- F9a: the log field on `ℝ^j` from the white noise on `ℝ^d`, `ι : ℝ^j → ℝ^d` an affine isometry. -/
def StF9a : Prop :=
  ∀ {d j : ℕ} (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d), IsBandKernel K → 1 ≤ j →
    (∀ φ : Test j, MemLp (traceFun K ι φ) 2 volume) ∧
    (∀ φ ψ : Test j, ∫ x, φ x = 0 → ∫ x, ψ x = 0 → ∫ p, traceFun K ι φ p * traceFun K ι ψ p = HigherDimLQGMetric.logCovRd φ ψ) ∧
    ∃ θ : Test j, ∫ x, θ x = 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W →
      ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ (φ : Test j) (v v' : WhiteNoiseIndex d), v =ᵐ[volume] traceFun K ι φ → v' =ᵐ[volume] traceFun K ι θ →
        ∀ᵐ ω ∂P, h ω φ = W v ω - (∫ x, φ x) * W v' ω

/-- F9b: (2.5) for the field and for its traces. -/
def StF9b : Prop :=
  ∀ {d j : ℕ} (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d), IsBandKernel K → 1 ≤ j →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), Model K P W H →
      ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ ρ : SmoothDensity j, ∀ᵐ ω ∂P, ∀ R : ℝ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ε : Scale,
        (2 : ℝ)⁻¹ ^ (n + 1) ≤ ε.1 → ε.1 ≤ (2 : ℝ)⁻¹ ^ n → ∀ x, ‖x‖ ≤ R → |smoothed ρ ε (h ω) x - H n (ι x) ω| ≤ C * √n

/-- F10a: the thick sets through the bands, for one field `h` and all densities, levels and points. -/
def StF10a : Prop :=
  ∀ {d j : ℕ} (K : Space d → ℝ) (ι : Space j →ᵃⁱ[ℝ] Space d), IsBandKernel K → 1 ≤ j →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), Model K P W H →
      ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ ρ : SmoothDensity j, ∀ᵐ ω ∂P, ∀ (α : ℝ) (x : Space j),
        x ∈ thick ρ (h ω) α ↔ (α : EReal) ≤ liminf (fun n : ℕ => ((H n (ι x) ω / (n * Real.log 2) : ℝ) : EReal)) atTop

/-- F10b: traces on an affine plane, in terms of laws; `j = d` compares two densities. -/
def StF10b : Prop :=
  ∀ {d j : ℕ} (ι : Space j →ᵃⁱ[ℝ] Space d) (ρ : SmoothDensity d) (ρ' : SmoothDensity j), 2 ≤ j → j ≤ d → ∀ Φ : (ℝ → Set (Space j)) → Prop,
    (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw j, Φ (thick ρ' g)) → ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw d, Φ fun α => ι ⁻¹' thick ρ h α

end ThickPoints.RT1
