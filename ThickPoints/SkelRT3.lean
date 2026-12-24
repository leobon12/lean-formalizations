import ThickPoints.StatementDefs
import NonposCharge.Defs.S05
import NonposCharge.Defs.S16

/-! Sections 5 and 6: the exact statements of the steps E0 to E6. The proofs are listed in `JnInputs.lean`.

The library field `S.H 0 n` has the cost `e^{+ξ H}`, the paper has `e^{-ξ H}`: in E2 to E6 the band `H_n` of the paper is `-S.H 0 n`.
`Small`, `disp`, `Osc`, `RoutesAt`, `GoodBands` have the same bodies as the words of `SkelRT4.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.RT3

variable {d : ℕ}

/-! ### Words -/

/-- An error `e n = o(n)`. -/
def Small (e : ℕ → ℝ) : Prop := Tendsto (fun n => e n / n) atTop (𝓝 0)

/-- The displacement `C (n+2)^q 2^{-n}`. -/
def disp (C : ℝ) (q n : ℕ) : ℝ := C * ((n : ℝ) + 2) ^ q * (2 : ℝ)⁻¹ ^ n

/-- Oscillation `o(n)` at distance `C (n+2)^q 2^{-n}`, on every ball. -/
def Osc (H : ℕ → Space d → ℝ) : Prop :=
  ∀ (R C : ℝ) (q : ℕ), ∃ e, Small e ∧ ∀ n x y, ‖x‖ ≤ R → ‖x - y‖ ≤ disp C q n → |H n x - H n y| ≤ e n

/-- The one-step data on the ball of radius `R`: the map `p_n`, the short routes (7.6), the chain from `x` to `p_n(x)`, (7.8). -/
def RoutesAt (H : ℕ → Space d → ℝ) (a R C : ℝ) (q : ℕ) (e : ℕ → ℝ) (p : ℕ → Space d → Space d) (n₀ : ℕ) : Prop :=
  Small e ∧ ∀ n ≥ n₀, ∀ x, ‖x‖ ≤ R →
    ‖p n x - x‖ ≤ disp C q n ∧
    (∀ y, ‖y‖ ≤ R → ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ∃ γ : Path (p n x) (p n y), ∀ t, ‖γ t - x‖ ≤ disp C q n ∧
      ∀ j ∈ Icc n (2 * n), H n x + a * ((j - n : ℝ) * Real.log 2) - e n ≤ H j (γ t)) ∧
    ∃ γ : Path x (p n x), ∀ t, ∃ k ∈ Icc n (2 * n), ‖γ t - x‖ ≤ disp C q k ∧
      ∀ j ∈ Icc k (2 * n), H k x + a * ((j - k : ℝ) * Real.log 2) - e n ≤ H j (γ t)

/-- What Section 7 needs from Sections 2 to 6. -/
structure GoodBands (H : ℕ → Space d → ℝ) (a : ℝ) : Prop where
  cont : ∀ n, Continuous (H n)
  osc : Osc H
  routes : ∀ R : ℝ, ∃ C q e p n₀, RoutesAt H a R C q e p n₀

/-- The estimate (7.1) for all points of a level-`l` piece near `x`, final cutoff `N`. -/
def Tube (H : ℕ → Space d → ℝ) (a err C : ℝ) (q N l : ℕ) (x : Space d) : Set (Space d) :=
  {z | ‖z - x‖ ≤ disp C q l ∧ ∀ j ∈ Icc l N, H l x + a * ((j - l : ℝ) * Real.log 2) - err ≤ H j z}

/-- `(SL)`: the number `a` is reached by the charges: for every `η > 0` some `ξ ≥ 1/η` has `charge ≤ 0` and `-charge ≥ a - η`. -/
def SlopeBelow [NeZero d] (K : NoiseKernel d) (a : ℝ) : Prop := ∀ η > 0, ∃ ξ : ℝ, 1 / η ≤ ξ ∧ charge K ξ ≤ 0 ∧ a - η ≤ -charge K ξ

/-! ### The steps -/

/-- E0a: the slope `a` of the annular heights and the charges: `a - d/ξ ≤ -Q̃(ξ) ≤ a`. -/
def StE0a : Prop :=
  ∀ {d : ℕ} [NeZero d] (K : NoiseKernel d) (a : ℝ), 3 ≤ d →
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K.1 H →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n x ω) / (n * Real.log 2)) atTop (𝓝 a)) →
    ∀ ξ : ℝ, 0 < ξ → a - d / ξ ≤ -charge K ξ ∧ -charge K ξ ≤ a

/-- E0b: `(SL)` from E0a and `a > 0`. -/
def StE0b : Prop :=
  ∀ {d : ℕ} [NeZero d] (K : NoiseKernel d) (a : ℝ), 0 < a → (∀ ξ : ℝ, 0 < ξ → a - d / ξ ≤ -charge K ξ) → SlopeBelow K a

/-- E1: a path from the middle of a small shell to the outside pays for the crossing of the shell. -/
def StE1 : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {ξ : ℝ}, 0 < ξ → ∀ (f g : Space d → ℝ), Continuous f → Continuous g →
    ∀ (m : ℕ) (w p p' : Space d) (Q : ℝ → Space d) (b : ℝ), NonposCharge.IsPolygonal Q p p' →
      (∃ s ∈ Icc (0 : ℝ) 1, Q s ∈ cbox w ((2 : ℝ) ^ (-(m : ℝ)))) → (∃ s ∈ Icc (0 : ℝ) 1, Q s ∉ obox w ((2 : ℝ) ^ (1 - (m : ℝ)))) →
      (∀ y ∈ cbox w ((2 : ℝ) ^ (1 - (m : ℝ))), b + g y ≤ f y) →
      ENNReal.ofReal (Real.exp (ξ * b)) * shellCross ξ g m w ≤ weightedLength ξ f Q

/-- E2: (7.1) at one outcome: a cheap level-`k` edge near `x` with separated ends is good at all later depths. Sign of the library: low is good. -/
def StE2 : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ (P₀ : Polynomial ℝ), IsRoutePoly d P₀ → ∀ C₁ : ℝ, 0 < C₁ →
    ∃ N₁ : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (D : DepthParam d) (ω : Ω) (N k : ℕ), D.P₀ = P₀ → N₁ ≤ N → k ≤ N →
      (∀ j : ℕ, j ≤ N → ∀ y, S.H 0 N y ω = S.H 0 j y ω + S.H j N y ω) →
      (∀ j : ℕ, k ≤ j → j ≤ N → S.eventS ξ D (N : ℝ≥0) j ω ∧ S.eventO ξ D (N : ℝ≥0) j ω) →
      ∀ x : Space d, cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) ⊆ D.geo.dom →
        ∀ (Q : ℝ → Space d) (p p' : Space d), NonposCharge.IsPolygonal Q p p' → MapsTo Q (Icc 0 1) (cbox x (P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)))) →
          (∃ i, 3 * (2 : ℝ) ^ (-(k : ℝ)) ≤ |p i - p' i|) →
          weightedLength ξ (fun y => S.H k N y ω) Q ≤ ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(k : ℝ)) * S.a ξ ((N : ℝ≥0) - k)) →
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : ℕ, k ≤ j → j ≤ N →
            S.H 0 j (Q s) ω ≤ S.H 0 k x ω + charge K ξ * ((j - k : ℝ) * Real.log 2) + N / ξ

/-- E3a: routes and chains at one outcome, on the event `depth ≤ n` at the final cutoff `2n`. `C, q` depend on `d`, `P₀` only. -/
def StE3a : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (P₀ : Polynomial ℝ), IsRoutePoly d P₀ → ∃ (C : ℝ) (q : ℕ), ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 →
    ∀ (G : Geometry d) (C₀ Cb : ℝ), 0 < C₀ → 0 < Cb → ∃ m₁ : ℕ, ∀ m₀ : ℕ, m₁ ≤ m₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (X : MeshPoints S ξ)
      (ω : Ω) (n : ℕ), 1 ≤ n → (∀ j : ℕ, j ≤ 2 * n → ∀ y, S.H 0 (2 * n) y ω = S.H 0 j y ω + S.H j (2 * n) y ω) →
      X.depth ⟨G, C₀, P₀, m₀, fun t => Cb * S.a ξ t⟩ ((2 * n : ℕ) : ℝ≥0) ω ≤ n → ∃ p : Space d → Space d, ∀ x ∈ G.core,
        ‖p x - x‖ ≤ disp C q n ∧
        (∀ y ∈ G.core, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n →
          JoinedIn (Tube (fun m z => -S.H 0 m z ω) (-charge K ξ) (2 * n / ξ) C q (2 * n) n x) (p x) (p y)) ∧
        JoinedIn (⋃ k ∈ Icc n (2 * n), Tube (fun m z => -S.H 0 m z ω) (-charge K ξ) (2 * n / ξ) C q (2 * n) k x) x (p x)

/-- E3b: routes and chains for one `ξ` with `charge ≤ 0`, almost surely for all large `n`, final cutoff `2n`, error `2n/ξ`. `C, q` depend on `d` only. -/
def StE3b : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∃ (C : ℝ) (q : ℕ), ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ (R : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ p : Space d → Space d, ∀ x, ‖x‖ ≤ R →
      ‖p x - x‖ ≤ disp C q n ∧
      (∀ y, ‖y‖ ≤ R → ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n →
        JoinedIn (Tube (fun m z => -S.H 0 m z ω) (-charge K ξ) (2 * n / ξ) C q (2 * n) n x) (p x) (p y)) ∧
      JoinedIn (⋃ k ∈ Icc n (2 * n), Tube (fun m z => -S.H 0 m z ω) (-charge K ξ) (2 * n / ξ) C q (2 * n) k x) x (p x)

/-- E4: one error `o(n)` from an error `n/(m+1)` for each `m`. -/
def StE4 : Prop :=
  ∀ Φ : ℕ → ℝ → Prop, (∀ n η η', η ≤ η' → Φ n η → Φ n η') → (∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Φ n (n / (m + 1))) → ∃ e, Small e ∧ ∀ᶠ n in atTop, Φ n (e n)

/-- E5: the oscillation, almost surely, for all radii and all polynomials at once. -/
def StE5 : Prop :=
  ∀ {d : ℕ} [NeZero d] (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, Osc fun n x => -S.H 0 n x ω

/-- E6: the output of Sections 5 and 6 for Section 7. -/
def StE6 : Prop :=
  ∀ {d : ℕ} [NeZero d] (K : NoiseKernel d) (a : ℝ), 3 ≤ d → SlopeBelow K a → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    ∀ᵐ ω ∂P, GoodBands (fun n x => -S.H 0 n x ω) a

/-- E6b: E6 in the words of the statements, for every white noise and every band sequence. -/
def StE6b : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ) (hK : HigherDimLFPP.IsLFPPKernel K) (a : ℝ), 3 ≤ d → (∀ [NeZero d], SlopeBelow (⟨K, hK⟩ : NoiseKernel d) a) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      ∀ᵐ ω ∂P, GoodBands (fun n x => H n x ω) a

end ThickPoints.RT3
