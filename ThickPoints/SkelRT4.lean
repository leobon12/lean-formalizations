import ThickPoints.StatementDefs
import ThickPoints.StatementDim

/-! Section 7: the exact statements of the steps P1 to P18. The proofs are listed in `JnInputs.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.RT4

variable {d : ℕ}

/-! ### Words of Section 7 (all deterministic) -/

/-- An error `e n = o(n)`. (The value at `n = 0` is free.) -/
def Small (e : ℕ → ℝ) : Prop := Tendsto (fun n => e n / n) atTop (𝓝 0)

/-- The displacement `K (n+2)^q 2^{-n}`; the paper has `q = 3`. -/
def disp (K : ℝ) (q n : ℕ) : ℝ := K * ((n : ℝ) + 2) ^ q * (2 : ℝ)⁻¹ ^ n

/-- The oscillation bound for a sequence of functions: at distance `K (n+2)^q 2^{-n}` it is `o(n)`, on every ball. -/
def Osc (H : ℕ → Space d → ℝ) : Prop :=
  ∀ (R K : ℝ) (q : ℕ), ∃ e, Small e ∧ ∀ n x y, ‖x‖ ≤ R → ‖x - y‖ ≤ disp K q n → |H n x - H n y| ≤ e n

/-- The one-step data on the ball of radius `R`: `p n` is the map `p_n`; short routes (7.6); the chain from `x` to `p_n(x)`, page 20. -/
def RoutesAt (H : ℕ → Space d → ℝ) (a R K : ℝ) (q : ℕ) (e : ℕ → ℝ) (p : ℕ → Space d → Space d) (n₀ : ℕ) : Prop :=
  Small e ∧ ∀ n ≥ n₀, ∀ x, ‖x‖ ≤ R →
    ‖p n x - x‖ ≤ disp K q n ∧
    (∀ y, ‖y‖ ≤ R → ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → ∃ γ : Path (p n x) (p n y), ∀ t, ‖γ t - x‖ ≤ disp K q n ∧
      ∀ j ∈ Icc n (2 * n), H n x + a * ((j - n : ℝ) * Real.log 2) - e n ≤ H j (γ t)) ∧
    ∃ γ : Path x (p n x), ∀ t, ∃ k ∈ Icc n (2 * n), ‖γ t - x‖ ≤ disp K q k ∧
      ∀ j ∈ Icc k (2 * n), H k x + a * ((j - k : ℝ) * Real.log 2) - e n ≤ H j (γ t)

/-- The input of the limiting construction. -/
structure GoodBands (H : ℕ → Space d → ℝ) (a : ℝ) : Prop where
  cont : ∀ n, Continuous (H n)
  osc : Osc H
  routes : ∀ R : ℝ, ∃ K q e p n₀, RoutesAt H a R K q e p n₀

/-- The output: `Q` is a curve as in Proposition 7.2, in the form which contains (7.7) for all `λ ≥ 0`. -/
def IsCritical (H : ℕ → Space d → ℝ) (a : ℝ) (Q : Curve d) : Prop :=
  ∃ (e : ℕ → ℝ) (K : ℝ) (q : ℕ) (C : ℝ), Small e ∧
    (∀ t ∈ Ioo (0 : I) 1, ∃ C', ∀ j : ℕ, a * (j * Real.log 2) - e j - C' ≤ H j (Q t)) ∧
    ∀ t (j : ℕ), a * (j * Real.log 2) - e j - C ≤ H j (Q t) ∨
      ∃ v, (v = Q 0 ∨ v = Q 1) ∧ ∃ k ≤ j, ‖Q t - v‖ ≤ disp K q k ∧ H k v + a * ((j - k : ℝ) * Real.log 2) - e j ≤ H j (Q t)

/-- `liminf_n H_n(x)/t_n`. -/
def lowSlope (H : ℕ → Space d → ℝ) (x : Space d) : EReal := liminf (fun n : ℕ => ((H n x / (n * Real.log 2) : ℝ) : EReal)) atTop

/-- `liminf_n min_P H_n/t_n`. -/
def lowCurveSlope (H : ℕ → Space d → ℝ) (P : Curve d) : EReal := liminf (fun n : ℕ => ⨅ t : I, ((H n (P t) / (n * Real.log 2) : ℝ) : EReal)) atTop

/-- Each curve is a uniform limit of curves with the same endpoints and the property `G`. -/
def Approx (G : Curve d → Prop) : Prop := ∀ P : Curve d, ∀ δ > 0, ∃ Q : Curve d, Q 0 = P 0 ∧ Q 1 = P 1 ∧ (∀ t, ‖Q t - P t‖ < δ) ∧ G Q

/-- All that Theorem 1.1 and (1.2) need, for one outcome of the field, with a number `a`. -/
def Package (ρ : SmoothDensity d) (h : Distribution d) (a : ℝ) : Prop :=
  Approx (fun Q => (∀ t ∈ Ioo (0 : I) 1, Q t ∈ thick ρ h a) ∧ min (a : EReal) (min (slope ρ h (Q 0)) (slope ρ h (Q 1))) ≤ curveSlope ρ h Q) ∧
  ∀ α > a, coveringDim (thick ρ h α) ≤ 0

/-- `a` is the almost sure slope of the annular heights for the kernel `K` (Proposition 3.2). -/
def BandSlope (d : ℕ) (K : Space d → ℝ) (a : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K H →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => annularHeight (fun x => H n x ω) / (n * Real.log 2)) atTop (𝓝 a)

/-! ### Without probability -/

/-- P1: errors `o(n)`: monotone majorant, sums over doublings; displacements: sums over doublings, comparison of two levels. -/
def StP1 : Prop :=
  (∀ e : ℕ → ℝ, Small e → ∃ e', Small e' ∧ Monotone e' ∧ ∀ n, 0 ≤ e' n ∧ e n ≤ e' n) ∧
  (∀ e : ℕ → ℝ, Small e → ∃ e', Small e' ∧ ∀ n i j : ℕ, 1 ≤ n → 2 ^ i * n ≤ j → ∑ h ∈ Finset.range (i + 1), e (2 ^ h * n) ≤ e' j) ∧
  (∀ q : ℕ, ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ i : ℕ, ∑ h ∈ Finset.range i, disp 1 q (2 ^ h * n) ≤ 2 * disp 1 q n) ∧
  (∀ q : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ j k : ℕ, j ≤ k → disp 1 q k ≤ C * disp 1 q j) ∧
  ∀ (K : ℝ) (q : ℕ), Tendsto (disp K q) atTop (𝓝 0)

/-- P2a: chaining along a curve: a rule for short pairs gives a curve over the whole of `P`, with the same junctions. -/
def StP2a : Prop :=
  ∀ {d : ℕ} (P : Curve d) (δ : ℝ) (f : Space d → Space d) (G : Space d → Set (Space d)), 0 < δ →
    (∀ x ∈ range P, ∀ y ∈ range P, ‖x - y‖ ≤ δ → ∃ γ : Path (f x) (f y), ∀ t, γ t ∈ G x) →
    ∃ P' : Curve d, P' 0 = f (P 0) ∧ P' 1 = f (P 1) ∧ ∀ u, ∃ s, ‖P u - P s‖ ≤ δ ∧ P' u ∈ G (P s)

/-- P2b: infinite concatenation, on `[0,∞)` and, if the pieces shrink to a point, on `[0,1]`. -/
def StP2b : Prop :=
  ∀ {d : ℕ} (z : ℕ → Space d) (β : ∀ n, Path (z n) (z (n + 1))),
    (∃ R : C(ℝ≥0, Space d), R 0 = z 0 ∧ (∀ n : ℕ, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → t ≤ n + 1 → R t ∈ range (β n)) ∧ ∀ t, ∃ n, R t ∈ range (β n)) ∧
    ∀ x : Space d, (∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t, ‖β n t - x‖ < δ) →
      ∃ Γ : Curve d, Γ 0 = x ∧ Γ 1 = z 0 ∧ ∀ u, u ≠ 0 → ∃ n, Γ u ∈ range (β n)

/-- P2c: two short tails and a middle part near `P` give a curve near `P` with the endpoints of `P`. -/
def StP2c : Prop :=
  ∀ {d : ℕ} (P M A B : Curve d) (η η' : ℝ), 0 < η' → A 0 = P 0 → B 0 = P 1 → A 1 = M 0 → B 1 = M 1 →
    (∀ t, ‖M t - P t‖ ≤ η) → (∀ t, ‖A t - P 0‖ ≤ η) → (∀ t, ‖B t - P 1‖ ≤ η) →
    ∃ Q : Curve d, Q 0 = P 0 ∧ Q 1 = P 1 ∧ (∀ t, ‖Q t - P t‖ < η + η') ∧
      ∀ t ∈ Ioo (0 : I) 1, Q t ∈ range M ∨ (∃ s, s ≠ 0 ∧ Q t = A s) ∨ ∃ s, s ≠ 0 ∧ Q t = B s

/-- P4a: Lemma 7.1. The comparison is pointwise: each point of `P*` is compared with one point of `P`. -/
def StP4a : Prop :=
  ∀ {d : ℕ} (H : ℕ → Space d → ℝ) (a R K : ℝ) (q : ℕ) (e : ℕ → ℝ) (p : ℕ → Space d → Space d) (n₀ : ℕ), (∀ n, Continuous (H n)) → Osc H →
    RoutesAt H a (R + 1) K q e p n₀ →
    ∃ (π : ℕ → Space d → Space d) (K' : ℝ) (e' : ℕ → ℝ) (n₁ : ℕ), Small e' ∧ ∀ n ≥ n₁,
      (∀ x, ‖x‖ ≤ R → π n x = π (2 * n) (p n x) ∧ ‖π n x - x‖ ≤ disp K' q n) ∧
      ∀ P : Curve d, (∀ t, ‖P t‖ ≤ R) → ∃ P' : Curve d, P' 0 = π n (P 0) ∧ P' 1 = π n (P 1) ∧ ∀ u, ‖P' u - P u‖ ≤ disp K' q n ∧
        ∀ j ≥ n, ∃ s, ‖P' u - P s‖ ≤ disp K' q n ∧ H n (P s) + a * ((j - n : ℝ) * Real.log 2) - e' j ≤ H j (P' u)

/-- P4b: the connector from `y_{i+1}` to `y_i`, pages 19 and 20, (7.8), for all depths `j` at once. -/
def StP4b : Prop :=
  ∀ {d : ℕ} (H : ℕ → Space d → ℝ) (a R : ℝ), GoodBands H a →
    ∃ (π : ℕ → Space d → Space d) (K : ℝ) (q : ℕ) (e : ℕ → ℝ) (n₁ : ℕ), Small e ∧ ∀ n ≥ n₁,
      (∀ P : Curve d, (∀ t, ‖P t‖ ≤ R) → ∃ P' : Curve d, P' 0 = π n (P 0) ∧ P' 1 = π n (P 1) ∧ ∀ u, ‖P' u - P u‖ ≤ disp K q n ∧
        ∀ j ≥ n, ∃ s, H n (P s) + a * ((j - n : ℝ) * Real.log 2) - e j ≤ H j (P' u)) ∧
      ∀ x, ‖x‖ ≤ R → ∃ Λ : Path (π (2 * n) x) (π n x), ∀ u (j : ℕ), ∃ k ∈ Icc n (2 * n), ‖Λ u - x‖ ≤ disp K q k ∧
        H (min j k) x + a * ((j - (min j k : ℕ) : ℝ) * Real.log 2) - e j ≤ H j (Λ u)

/-- P5: Proposition 7.2. -/
def StP5 : Prop := ∀ {d : ℕ} (H : ℕ → Space d → ℝ) (a : ℝ), GoodBands H a → Approx (IsCritical H a)

/-- P6: the consequence (7.10), one curve for all `β ≥ 0` and all potentials `V` with the lower bound (7.9). -/
def StP6 : Prop :=
  ∀ {d : ℕ} (H : ℕ → Space d → ℝ) (a : ℝ) (Q : Curve d), IsCritical H a Q →
    (∀ t ∈ Ioo (0 : I) 1, (a : EReal) ≤ lowSlope H (Q t)) ∧
    min (a : EReal) (min (lowSlope H (Q 0)) (lowSlope H (Q 1))) ≤ lowCurveSlope H Q ∧
    ∀ V : ℕ → Space d → ℝ, (∀ j z, 0 ≤ V j z) →
      (∀ (K : ℝ) (q : ℕ), ∃ e, Small e ∧ ∀ j : ℕ, ∀ k ≤ j, ∀ z v, (v = Q 0 ∨ v = Q 1) → ‖z - v‖ ≤ disp K q k → k * Real.log 2 - e j ≤ V j z) →
      ∀ β : ℝ, 0 ≤ β → min (a : EReal) (min (lowSlope H (Q 0) + β) (lowSlope H (Q 1) + β)) ≤ lowCurveSlope (fun j z => H j z + β * V j z) Q

/-- P7a: topology of a set which can be reached from everywhere: (i), (ii) of Theorem 1.1 and the supersets. -/
def StP7a : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    (∀ G : Curve d → Prop, Approx G → ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, ∃ Q : Curve d, Q 0 = x ∧ Q 1 = y ∧ (∀ t, Q t ∈ U) ∧ G Q) ∧
    ∀ T : Set (Space d), Approx (fun Q => ∀ t ∈ Ioo (0 : I) 1, Q t ∈ T) → Dense T ∧ ∀ S : Set (Space d), T ⊆ S →
      LocallyPathConnectedSpace S ∧ IsPathConnected S ∧ ∀ x ∈ S, ∃ γ : C(ℝ≥0, Space d), γ 0 = x ∧ (∀ t, γ t ∈ S) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop

/-- P7b: crossings of boxes. -/
def StP7b : Prop :=
  ∀ {d : ℕ} (T : Set (Space d)), Approx (fun Q => ∀ t ∈ Ioo (0 : I) 1, Q t ∈ T) →
    ∀ a b : Fin d → ℝ, (∀ j, a j < b j) → ∀ i : Fin d, ∃ γ : Curve d, γ 0 i = a i ∧ γ 1 i = b i ∧ (∀ t j, γ t j ∈ Icc (a j) (b j)) ∧ ∀ t, γ t ∈ T

/-- P8: from the bands along the integers to the smoothings along `ε ↓ 0`, uniformly over bounded families of points. -/
def StP8 : Prop :=
  ∀ {d : ℕ} (H : ℕ → Space d → ℝ) (f : Scale → Space d → ℝ),
    (∀ R : ℝ, ∃ e, Small e ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : Scale, (2 : ℝ)⁻¹ ^ (n + 1) ≤ ε.1 → ε.1 ≤ (2 : ℝ)⁻¹ ^ n → ∀ x, ‖x‖ ≤ R → |f ε x - H n x| ≤ e n) →
    (∀ R : ℝ, ∃ C : ℝ, ∀ n x, ‖x‖ ≤ R → |H n x| ≤ C * (n + 1)) →
    ∀ {ι : Type} [Nonempty ι] (P : ι → Space d), (∃ R : ℝ, ∀ i, ‖P i‖ ≤ R) →
      liminf (fun ε : Scale => ⨅ i, ((f ε (P i) / Real.log (1 / ε.1) : ℝ) : EReal)) smallScales =
        liminf (fun n : ℕ => ⨅ i, ((H n (P i) / (n * Real.log 2) : ℝ) : EReal)) atTop

/-- P9: an almost sure property of `X₁` depends on the law of `X₁` only; the property need not be measurable. -/
def StP9 : Prop :=
  ∀ {Ω₁ Ω₂ S : Type} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S] [StandardBorelSpace S]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂) (X₁ : Ω₁ → S) (X₂ : Ω₂ → S), Measurable X₁ → AEMeasurable X₂ P₂ →
    P₂.map X₂ = P₁.map X₁ → ∀ q : S → Prop, (∀ᵐ ω ∂P₁, q (X₁ ω)) → ∀ᵐ ω ∂P₂, q (X₂ ω)

/-- P10: everything in Theorem 1.1, (1.2) and the paragraph after it, for one outcome, from the package. -/
def StP10 : Prop :=
  ∀ {d : ℕ} (ρ : SmoothDensity d) (h : Distribution d) (a : ℝ), 1 ≤ d → Package ρ h a →
    (∀ α > a, IsTotallyDisconnected (thick ρ h α) ∧ ((thick ρ h α).Nonempty → coveringDim (thick ρ h α) = 0)) ∧
    ({α | HasNonsingletonComponent (thick ρ h α)} = Iic a ∧ {α | HasNonconstantPath (thick ρ h α)} = Iic a ∧
      {α | HasUnboundedComponent (thick ρ h α)} = Iic a ∧ {α | HasPathToInfinity (thick ρ h α)} = Iic a) ∧
    (∀ P : Curve d, P 0 ≠ P 1 → curveSlope ρ h P ≤ min (a : EReal) (min (slope ρ h (P 0)) (slope ρ h (P 1)))) ∧
    ∀ P : Curve d, P 0 ≠ P 1 → ∀ δ > 0, ∃ Q : Curve d, Q 0 = P 0 ∧ Q 1 = P 1 ∧ (∀ t, ‖Q t - P t‖ < δ) ∧ (∀ t ∈ Ioo (0 : I) 1, Q t ∈ thick ρ h a) ∧
      curveSlope ρ h Q = min (a : EReal) (min (slope ρ h (P 0)) (slope ρ h (P 1)))

/-- P11: a decreasing sequence of compact sets, each with a connected subset from `A` to `B`: the intersection has one. -/
def StP11 : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] (F : ℕ → Set X) (A B : Set X), (∀ n, IsCompact (F n)) → Antitone F → IsClosed A → IsClosed B →
    (∀ n, ∃ C ⊆ F n, IsConnected C ∧ (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty) → ∃ C ⊆ ⋂ n, F n, IsConnected C ∧ (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty

/-! ### With probability -/

/-- P13: the package for the field. -/
def StP13 : Prop :=
  ∀ {d : ℕ} (a : ℝ), 3 ≤ d → BandSlope d (ballKernel d) a → 0 < a → ∀ ρ : SmoothDensity d, ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw d, Package ρ h a

/-- P14: the threshold is the slope of the annular heights, `d ≥ 3`. -/
def StP14 : Prop := ∀ {d : ℕ} (a : ℝ), 3 ≤ d → BandSlope d (ballKernel d) a → 0 < a → alphaC d = a

/-- P15: the slope does not depend on the kernel. -/
def StP15 : Prop := ∀ {d : ℕ} (K K' : Space d → ℝ) (a : ℝ), 2 ≤ d → IsBandKernel K → IsBandKernel K' → BandSlope d K a → BandSlope d K' a

/-- P16: in the plane the slope is at most `0`. -/
def StP16 : Prop := ∀ a : ℝ, BandSlope 2 (ballKernel 2) a → a ≤ 0

/-- P17: a nonsingleton component at every level below the slope, for every `d ≥ 2`, from Section 3 alone. -/
def StP17 : Prop :=
  ∀ {d : ℕ} (a : ℝ), 2 ≤ d → BandSlope d (ballKernel d) a → ∀ α < a, ∀ ρ : SmoothDensity d, ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw d, HasNonsingletonComponent (thick ρ h α)

/-- P18: the planar endpoint. -/
def StP18 : Prop :=
  alphaC 2 = 0 ∧ BandSlope 2 (ballKernel 2) 0 ∧ ∀ ρ : SmoothDensity 2, ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw 2, ∀ α > 0, coveringDim (thick ρ h α) ≤ 0

end ThickPoints.RT4
