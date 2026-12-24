import ThickPoints.StatementBDefs
import AlmostSureLFPP.StatementField
import NonposCharge.Defs.S05
import NonposCharge.Defs.S16
import NonposCharge.Defs.Crossing
import HigherDimLQGMetric.DGZ.ConcentrationFunctionals

/-! Section 10: the exact statements of the steps L1 to L9. The proofs are listed in `JnInputs.lean`.

The library weighs a path by `e^{+ξ·field}`, the paper by `e^{-ξ·field}`: steps in library words (L1, L2, L3, L3a, L3b) are used for the noise `-W`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric.DGZ (acrossDist lfppSetDist)
open HigherDimLFPP.DGZ (cbox)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.RT6

/-! ### Words -/

/-- "`D_n` is at most of order `c`": `D_n ≤ e^{(c+ε) t_n}` for every `ε > 0` and all large `n`. -/
def AtMost (D : ℕ → ℝ≥0∞) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, D n ≤ ENNReal.ofReal (Real.exp ((c + ε) * bandTime n))

/-- "`D_n` is at least of order `c`". -/
def AtLeast (D : ℕ → ℝ≥0∞) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp ((c - ε) * bandTime n)) ≤ D n

/-- The cutoff `r_n = 2^{-n}`. -/
def rad (n : ℕ) : Scale := ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩

/-- The slope of the annular heights for the kernel `K` is `a` (the same as `RT4.BandSlope`). -/
def Slope (d : ℕ) (K : Space d → ℝ) (a : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n x ω) / bandTime n) atTop (𝓝 a)

/-- `q` is the charge at `ξ`: the number of `AlmostSureLFPP`, for one (equivalently every) mollifier and size of the shell. -/
def IsCharge (d : ℕ) (ξ q : ℝ) : Prop := ∃ (ϱ : Mollifier d) (a : ℝ), 0 < a ∧ a < 1 / (100 * √d) ∧ q = AlmostSureLFPP.lfppCharge ξ ϱ a

/-! ### Steps in the words of the libraries -/

/-- L1: almost sure shell exponents of the smoothed field, `d ≥ 2`. -/
def StL1 : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {ψ : ℝ}, 0 < ψ → ∀ (ϱ : Mollifier d) {a : ℝ}, 0 < a → a < 1 / (100 * √d) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), HigherDimLQGMetric.IsNormalizedLGF h P →
      ∀ (z : Space d) {r : ℝ}, 0 < r →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (acrossDist ψ (mollify ϱ (rad n) (h ω)) z (2 * r) r) / bandTime n) atTop (𝓝 (ψ * AlmostSureLFPP.lfppCharge ψ ϱ a - 1))

/-- L2a: two points of a connected open set lie in the core of a good geometry inside it. -/
def StL2a : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, ∃ G : Geometry d, x ∈ G.core ∧ y ∈ G.core ∧ G.dom ⊆ U

/-- L2: inserted endpoints, charge `≤ 0`, one strength `b > -charge`. -/
def StL2 : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ (G : Geometry d) {b : ℝ}, 0 ≤ b → 0 < charge K ξ + b →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ x ∈ G.core, ∀ y ∈ G.core,
      ∀ᵐ ω ∂P, AtMost (fun n => weightedDistanceIn ξ (S.insertedB b (n : ℝ≥0) x y ω) G.dom x y) (-1 + ξ * charge K ξ)

/-- L3a: polynomial tail of the edge `z + 2^{-k}u → z + 2^{-k}v` in `z + 2^{-k}V₀` for the band `H_{k,n}`, charge `> 0`. -/
def StL3a : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → 0 < charge K ξ →
    ∀ (V₀ : Set (Space d)) (u v : Space d), IsOpen V₀ → Convex ℝ V₀ → Bornology.IsBounded V₀ → u ∈ V₀ → v ∈ V₀ → u ≠ v →
      ∃ p > 0, ∀ δ > 0, ∃ C : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k n : ℕ), k ≤ n → ∀ (z : Space d) (s : ℝ),
        P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) + ξ * charge K ξ * (n - k) + s)) <
            weightedDistanceIn ξ (fun w => S.H k n w ω) ((fun w => z + (2 : ℝ)⁻¹ ^ k • w) '' V₀) (z + (2 : ℝ)⁻¹ ^ k • u) (z + (2 : ℝ)⁻¹ ^ k • v)} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-p * (s - δ * (n - k))))

/-- L3b: near a fixed point all coarse fields are `o(n)`. -/
def StL3b : Prop :=
  ∀ {d : ℕ} [NeZero d] (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (x : Space d) (R : ℝ),
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, ∀ z : Space d, ‖z - x‖ ≤ R * (2 : ℝ)⁻¹ ^ k → |S.H 0 k z ω| ≤ δ * n

/-- L3: point to point for charge `> 0`, all real `β` at once, in a bounded open part of `U`. -/
def StL3 : Prop :=
  ∀ {d : ℕ} [NeZero d], 3 ≤ d → ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → 0 < charge K ξ → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ β : ℝ,
      AtMost (fun n => weightedDistanceIn ξ (S.insertedB β (n : ℝ≥0) x y ω) V x y) (-1 - ξ * min (-charge K ξ) β)

/-- L5a: from all rational `λ > a` to all real `β`. -/
def StL5a : Prop :=
  ∀ {ξ a M : ℝ} (D : ℝ → ℕ → ℝ≥0∞), 0 < ξ →
    (∀ (β lam : ℝ) (n : ℕ), β ≤ lam → D lam n ≤ D β n ∧ D β n ≤ ENNReal.ofReal (Real.exp (ξ * (lam - β) * (bandTime n + M))) * D lam n) →
    (∀ lam : ℚ, a < lam → AtMost (D lam) (-1 - ξ * a)) → ∀ β : ℝ, AtMost (D β) (-1 - ξ * min a β)

/-! ### Steps in the words of the statements -/

/-- L4: (2.2), the bounds for the potentials. -/
def StL4 : Prop :=
  ∀ {d : ℕ} (K : Space d → ℝ), IsBandKernel K → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ (n : ℕ) (x z : Space d),
    0 ≤ bandCov K 0 n z x ∧ bandCov K 0 n z x ≤ bandTime n ∧ (z ≠ x → bandCov K 0 n z x ≤ max 0 (Real.log (1 / ‖z - x‖)) + M) ∧
      ∀ k ≤ n, ‖z - x‖ ≤ R * (2 : ℝ)⁻¹ ^ k → bandTime k - M ≤ bandCov K 0 n z x

/-- L5b: lower bounds for the inserted distances from one shell about `x` and the field near `x`, all `β` at once. -/
def StL5b : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {ξ a ρ : ℝ} {x y : Space d} (f : ℕ → Space d → ℝ), 0 < ξ → 0 < ρ → y ∉ cbox x (2 * ρ) → (∀ n, Continuous (f n)) →
    (∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n → |f n z| ≤ δ * n) →
    AtLeast (fun n => ENNReal.ofReal (acrossDist ξ (fun z => -f n z) x (2 * ρ) ρ)) (-1 - ξ * a) →
    ∀ (β : ℝ) (U : Set (Space d)), AtLeast (fun n => passageDist ξ (fun z => f n z + β * insertion n x y z) (pathsBetween {x} {y} U)) (-1 - ξ * min a β)

/-- L6: an almost sure measurable property of the bands, stable under errors `o(n)` on compact sets, does not depend on the kernel. -/
def StL6 : Prop :=
  ∀ {d : ℕ} (K K' : Space d → ℝ), 2 ≤ d → IsBandKernel K → IsBandKernel K' → ∀ 𝒢 : Set (ℕ → C(Space d, ℝ)), MeasurableSet 𝒢 →
    (∀ f ∈ 𝒢, ∀ g : ℕ → C(Space d, ℝ), (∀ R δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z, ‖z‖ ≤ R → |f n z - g n z| ≤ δ * n) → g ∈ 𝒢) →
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      ∀ᵐ ω ∂P, ∃ f ∈ 𝒢, ∀ n z, f n z = H n z ω) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K' H →
      ∀ᵐ ω ∂P, ∃ f ∈ 𝒢, ∀ n z, f n z = H n z ω

/-- L7a: a path which is not small has at least the length given by its height. -/
def StL7a : Prop :=
  ∀ {d : ℕ} {ξ o r : ℝ} (f : Space d → ℝ) (P : Curve d), 0 < ξ → 0 < r → Continuous f → (∃ s t, 2 * r ≤ ‖P s - P t‖) →
    (∀ (t : I) (w : Space d), ‖P t - w‖ ≤ r → |f (P t) - f w| ≤ o) → ENNReal.ofReal (r * Real.exp (-ξ * (height f P + o))) ≤ passageLength ξ f P

/-- L7b: a crossing can be replaced by a polygon through at most `4^d 2^{dn}` grid cubes. -/
def StL7b : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {ξ o : ℝ} (n : ℕ) (f : Space d → ℝ), 0 < ξ → Continuous f → (∀ z ∈ cube 2, ∀ w ∈ cube 2, ‖z - w‖ ≤ √d * (2 : ℝ)⁻¹ ^ n → |f z - f w| ≤ o) →
    ∀ P ∈ crossings d, ∃ P' ∈ crossings d, passageLength ξ f P' ≤ ENNReal.ofReal (√d * 4 ^ d * 2 ^ (d * n) * (2 : ℝ)⁻¹ ^ n * Real.exp (-ξ * (height f P - o)))

/-- L9: the distances of the statements are those of the libraries (weight `e^{ξ·(-f)}`). -/
def StL9 : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {ξ : ℝ} (f : Space d → ℝ), 0 < ξ → Continuous f →
    (∀ U : Set (Space d), IsOpen U → ∀ x y, passageDist ξ f (pathsBetween {x} {y} U) = weightedDistanceIn ξ (fun z => -f z) U x y) ∧
    passageDist ξ f (crossings d) = ENNReal.ofReal (acrossDist ξ (fun z => -f z) 0 2 1) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → A.Nonempty → B.Nonempty → passageDist ξ f (pathsBetween A B univ) = ENNReal.ofReal (lfppSetDist ξ (fun z => -f z) univ A B)

/-- L8a: almost sure shell exponents of the bands of any band kernel, `d ≥ 2`; and `A_n^ξ / t_n → -q`. -/
def StL8a : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {ξ q : ℝ}, 0 < ξ → IsCharge d ξ q → ∀ K : Space d → ℝ, IsBandKernel K →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
      (∀ (z : Space d) (r : ℝ), 0 < r → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun x => -H n x ω) z (2 * r) r) / bandTime n) atTop (𝓝 (ξ * q - 1))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun x => H n x ω) (crossings d) / bandTime n) atTop (𝓝 (-q))

/-- L8b: the comparison (10.1), `d ≥ 2`. -/
def StL8b : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {ξ q a : ℝ}, 0 < ξ → IsCharge d ξ q → ∀ K : Space d → ℝ, IsBandKernel K → Slope d K a → a - d / ξ ≤ -q ∧ -q ≤ a

/-- L8b in the plane (P16), from `lfppCharge_plane`. -/
def StL8bPlane : Prop := ∀ (K : Space 2 → ℝ) (a : ℝ), IsBandKernel K → Slope 2 K a → a ≤ 0

/-- L8c: the upper bound for the inserted distances of the ball bands, all real `β` at once, in a bounded open part of `U`. -/
def StL8c : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ {ξ q : ℝ}, 0 < ξ → IsCharge d ξ q → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W (ballKernel d) H →
        ∀ᵐ ω ∂P, ∀ β : ℝ, AtMost (fun n => passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} V)) (-1 - ξ * min (-q) β)

/-- L8d: the exponent exists, is unique, and is the charge. (With it `distance_exponents` of `Proofs.lean`, by the same proof.) -/
def StL8d : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ {ξ q : ℝ}, 0 < ξ → IsCharge d ξ q → IsLFPPExponent d ξ q ∧ (∀ Q, IsLFPPExponent d ξ Q → Q = q) ∧ lfppExponent d ξ = q ∧ ∀ K : NoiseKernel d, annularQ K ξ = q

/-- L8e: Theorem 10.1(ii), (10.2), as in `Proofs.lean`. -/
def StL8e : Prop :=
  ∀ {d : ℕ}, 3 ≤ d → ∀ {ξ : ℝ}, 0 < ξ → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W →
    IsBandSequence P W (ballKernel d) H → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ᵐ ω ∂P, ∀ β : ℝ,
      Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
        (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β))

end ThickPoints.RT6
