import ThickPoints.StatementDim
import ThickPoints.StatementDefs
import ThickPoints.StatementBDefs
import ThickPoints.StatementCheckFit
import ThickPoints.DcDefs
import LBMHigherDim.GMC.Canon
import LBMHigherDim.GMC.Moments.FieldFacts
import ConformalDimension.Chaos.Facts
import ConformalDimension.Brouwer.PoincareMiranda

/-! Sections 8 and 9: the exact statements of the steps D1 to D19. The proofs are listed in `JnInputs.lean`. -/

set_option autoImplicit false
open Set MeasureTheory Filter Topology
open PositiveQMetric
open scoped ENNReal unitInterval
namespace ThickPoints.RT5
abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- D1a: countable sum of closed zero-dimensional pieces. -/
def StD1a : Prop := ∀ (Y : Type) [MetricSpace Y] [SecondCountableTopology Y] (A : ℕ → Set Y),
  (∀ n, IsClosed (A n)) → (∀ n, TopologicalSpace.IsTopologicalBasis {s : Set (A n) | IsClopen s}) → ⋃ n, A n = univ →
  ∀ (m : ℕ) (U : Fin m → Set Y), (∀ l, IsOpen (U l)) → ⋃ l, U l = univ →
    ∃ V : Fin m → Set Y, (∀ l, IsOpen (V l)) ∧ (∀ l, V l ⊆ U l) ∧ ⋃ l, V l = univ ∧ Pairwise (Function.onFun Disjoint V)

/-- D1b: slicing by rational coordinate planes. -/
def StD1b : Prop := ∀ (d j : ℕ), j ≤ d → ∀ (K : ℕ → Set (Sp d)), (∀ n, IsClosed (K n)) →
  (∀ (n : ℕ) (J : Finset (Fin d)) (q : Fin d → ℚ), J.card = d - j → IsTotallyDisconnected (K n ∩ {x | ∀ i ∈ J, x i = q i})) →
  ∀ T : Set (Sp d), T ⊆ ⋃ n, K n → coveringDim T ≤ ((d - j : ℕ) : WithBot ℕ∞)

/-- D2: a connected set with two points has dimension at least 1. -/
def StD2 : Prop := ∀ (X : Type) [TopologicalSpace X] [T1Space X] (S C : Set X), C ⊆ S → IsPreconnected C → C.Nontrivial → 1 ≤ coveringDim S

/-- D3: a path between distinct points contains an arc. -/
def StD3 : Prop := ∀ (X : Type) [MetricSpace X] (f : C(I, X)), f 0 ≠ f 1 → ∃ g : C(I, X), Function.Injective g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧ range g ⊆ range f

/-- D4: simple closed curves from connecting paths. -/
def StD4 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ T : Set (Sp d),
  (∀ U : Set (Sp d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, ∃ P : C(I, Sp d), P 0 = x ∧ P 1 = y ∧ (∀ t, P t ∈ U) ∧ ∀ t, t ≠ 0 → t ≠ 1 → P t ∈ T) →
  ∀ U : Set (Sp d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Sp d), Function.Injective γ ∧ range γ ⊆ T ∩ U

/-- D5: mass distribution along dyadic radii. -/
def StD5 : Prop := ∀ (d : ℕ) (μ : Measure (Sp d)) (s : ℝ), 0 < s → ∀ A : Set (Sp d), μ A ≠ 0 →
  (∀ x ∈ A, ∀ᶠ n : ℕ in atTop, μ (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)) → ENNReal.ofReal s ≤ dimH A

/-- D6: covering bound. -/
def StD6 : Prop := ∀ (d : ℕ) (s C : ℝ), 0 < s → 0 < C → ∀ (F : ℕ → Finset (Sp d)),
  Summable (fun n => ((F n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ s) →
  ∀ A : Set (Sp d), (∀ x ∈ A, ∀ᶠ n : ℕ in atTop, ∃ c ∈ F n, dist x c ≤ C * (1 / 2 : ℝ) ^ n) → dimH A ≤ ENNReal.ofReal s

/-- D7: Lebesgue's covering theorem for the cube. -/
def StD7 : Prop := ∀ k : ℕ, (k : WithBot ℕ∞) ≤ coveringDim (ConformalDimension.Brouwer.unitCube (Fin k))

/-- D8: small balls of a random measure from a moment bound. -/
def StD8 : Prop := ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (μ : Ω → Measure (Sp d)) (p s ξ : ℝ), 0 < p →
  d + p * s < ξ → 
  (∀ R : ℝ, ∃ K : ℝ, ∀ z : Sp d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → AEMeasurable (fun ω => μ ω (Metric.ball z r)) P ∧
      ∫⁻ ω, μ ω (Metric.ball z r) ^ (1 + p) ∂P ≤ ENNReal.ofReal (K * r ^ ξ)) →
  ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ ω), ∀ᶠ n : ℕ in atTop, μ ω (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)

/-- D9: the chaos has local dimension at least `d - b²/2` at almost every point. -/
def StD9 : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ b : ℝ, 0 < b → b < √(2 * d) →
  ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw d), ∀ s : ℝ, s < d - b ^ 2 / 2 → ∀ᵐ x ∂(LBMHigherDim.canonGMC b g), ∀ᶠ n : ℕ in atTop,
    LBMHigherDim.canonGMC b g (Metric.ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s)
/-! ### Steps with the field and the bands -/

/-- D10: an almost sure property of `x ↦ liminf H_n(x)/t_n` is one of the lower slope of the field (Lemma 2.2 with a transfer of laws). -/
def StD10 : Prop := ∀ {d : ℕ}, 2 ≤ d → ∀ Φ : (Space d → EReal) → Prop,
  (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W (ballKernel d) H →
    ∀ᵐ ω ∂P, Φ (bandSlope fun n z => H n z ω)) →
  ∀ ρ : SmoothDensity d, ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, Φ (slope ρ g)

/-- D11a: a fixed point has slope zero. -/
def StD11a : Prop := ∀ {d : ℕ}, 1 ≤ d → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
  IsWhiteNoise P W → IsBandSequence P W (ballKernel d) H → ∀ x : Space d, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => H n x ω / bandTime n) atTop (𝓝 0)

/-- D11: almost every point of the chaos of parameter `b` has slope exactly `b`. -/
def StD11 : Prop := ∀ {d : ℕ}, 2 ≤ d → ∀ b : ℝ, 0 < b → b < √(2 * d) → ∀ ρ : SmoothDensity d,
  ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, ∀ᵐ x ∂(LBMHigherDim.canonGMC b g), slope ρ g x = (b : EReal)

/-- D12: the lower bound in (1.3), for all levels below `√(2d)`. -/
def StD12 : Prop := ∀ {d : ℕ}, 2 ≤ d → ∀ ρ : SmoothDensity d, ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d,
  ∀ α : ℝ, 0 ≤ α → α < √(2 * d) → ∀ U : Set (Space d), IsOpen U → U.Nonempty → ENNReal.ofReal (d - α ^ 2 / 2) ≤ dimH (thick ρ g α ∩ U)

/-- D13a: the upper bound in (1.3) for the bands. -/
def StD13a : Prop := ∀ {d : ℕ}, 1 ≤ d → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
  IsWhiteNoise P W → IsBandSequence P W (ballKernel d) H → ∀ᵐ ω ∂P, ∀ α : ℝ, 0 < α → α ^ 2 ≤ 2 * d →
    dimH {x : Space d | (α : EReal) ≤ bandSlope (fun n z => H n z ω) x} ≤ ENNReal.ofReal (d - α ^ 2 / 2)

/-- D14: (1.3), for all levels `0 < α < √(2d)` and all open sets at once. -/
def StD14 : Prop := ∀ {d : ℕ}, 2 ≤ d → ∀ ρ : SmoothDensity d, ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d,
  ∀ α : ℝ, 0 < α → α < √(2 * d) → ∀ U : Set (Space d), IsOpen U → U.Nonempty → dimH (thick ρ g α ∩ U) = ENNReal.ofReal (d - α ^ 2 / 2)

/-- D15a: the trace on a rational coordinate plane: its slopes have the law of the slopes of the field on `ℝ^j` (Lemma 2.2, second part). -/
def StD15a : Prop := ∀ {d j : ℕ}, 2 ≤ j → j ≤ d → ∀ (e : Fin j ↪ Fin d) (q : Fin d → ℚ) (ρ : SmoothDensity d) (ρ' : SmoothDensity j) (Φ : (Space j → EReal) → Prop),
  (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw j, Φ (slope ρ' g)) → ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, Φ fun u => slope ρ g (Dc.planeMap e q u)

/-- D15b: for one outcome: the points above a level lie in countably many compact totally disconnected sets, if the sets above it are totally disconnected. -/
def StD15b : Prop := ∀ {j : ℕ} (ρ : SmoothDensity j) (g : Distribution j) (a : ℝ), (∀ α > a, IsTotallyDisconnected (thick ρ g α)) →
  ∃ K : ℕ → Set (Space j), (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ {x | (a : EReal) < slope ρ g x} ⊆ ⋃ n, K n

/-- D15: the upper bound in (1.4) and for the union of the positive levels, for all sections `j` and all subsets at once. -/
def StD15 : Prop := ∀ {d : ℕ}, 2 ≤ d → ∀ ρ : SmoothDensity d, ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d,
  ∀ j : ℕ, 2 ≤ j → j ≤ d → ∀ T : Set (Space d), T ⊆ {x | (alphaC j : EReal) < slope ρ g x} → coveringDim T ≤ ((d - j : ℕ) : WithBot ℕ∞)

/-- D17: Theorem 1.2 without the monotonicity, the embedded disks, and Theorem 12.1 (last sentence), for one outcome with (i) of Theorem 1.1, D15 and (1.3). -/
def StD17 : Prop := ∀ {d : ℕ}, 3 ≤ d → alphaC 2 = 0 → ∀ (ρ : SmoothDensity d) (g : Distribution d), ST.Joining (thick ρ g (alphaC d)) →
  (∀ j : ℕ, 2 ≤ j → j ≤ d → ∀ T : Set (Space d), T ⊆ {x | (alphaC j : EReal) < slope ρ g x} → coveringDim T ≤ ((d - j : ℕ) : WithBot ℕ∞)) →
  (∀ α, 0 < α → α ≤ alphaC d → ∀ U : Set (Space d), IsOpen U → U.Nonempty →
    1 ≤ coveringDim ↥(thick ρ g α ∩ U) ∧ coveringDim ↥(thick ρ g α ∩ U) ≤ ((d - sectionDim d α : ℕ) : WithBot ℕ∞)) ∧
  (∀ α ∈ Ioc (alphaC (d - 1)) (alphaC d), ∀ U : Set (Space d), IsOpen U → U.Nonempty → coveringDim ↥(thick ρ g α ∩ U) = 1) ∧
  coveringDim ↥(⋃ α ∈ Ioi (0 : ℝ), thick ρ g α) ≤ ((d - 2 : ℕ) : WithBot ℕ∞) ∧
  (∀ U : Set (Space d), IsOpen U → U.Nonempty → ∃ γ : C(Circle, Space d), Function.Injective γ ∧ ∀ s, γ s ∈ thick ρ g (alphaC d) ∩ U) ∧
  ∀ α > 0, ¬ ∃ f : C(Metric.closedBall (0 : Space (d - 1)) 1, Space d), Function.Injective f ∧ ∀ v, f v ∈ thick ρ g α

/-! ### Corollary 9.1 -/

/-- D18p: (2.2) for the ball kernel: the potential is the truncated logarithm up to a constant. -/
def StD18p : Prop := ∀ {d : ℕ}, 1 ≤ d → ∃ C : ℝ, ∀ (n : ℕ) (x y : Space d), 0 ≤ bandCov (ballKernel d) 0 n x y ∧
  |bandCov (ballKernel d) 0 n x y - max 0 (Real.log (1 / max ‖x - y‖ ((1 / 2 : ℝ) ^ n)))| ≤ C

/-- D18a: a rational annulus between the endpoints bounds the inserted height by the annular slope; no probability. -/
def StD18a : Prop := ∀ {d : ℕ}, 1 ≤ d → ∀ (H : ℕ → Space d → ℝ) (a : ℝ), (∀ n, Continuous (H n)) →
  (∀ (c : Fin d → ℚ) (s : ℚ), 0 < s → ∀ η > 0, ∀ᶠ n : ℕ in atTop,
    annularHeight (fun z => H n ((WithLp.toLp 2 fun i => (c i : ℝ)) + (s : ℝ) • z)) ≤ (a + η) * bandTime n) →
  ∀ (U : Set (Space d)) (x y : Space d), x ≠ y → ∀ β : ℝ, 0 ≤ β → ∀ η > 0, ∀ᶠ j : ℕ in atTop, ∀ γ ∈ pathsBetween {x} {y} U,
    height (fun z => H j z + β * insertion j x y z) γ ≤ (a + η) * bandTime j

/-- D18b: one curve for all `β ≥ 0`: the lower bound in (9.1). -/
def StD18b : Prop := ∀ {d : ℕ}, 3 ≤ d → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
  IsWhiteNoise P W → IsBandSequence P W (ballKernel d) H → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β →
      min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β)) ≤ bandCurveSlope (fun j z => H j z ω + β * insertion j x y z) γ

/-- D18: (9.1) and its attainment by one curve. -/
def StD18 : Prop := ∀ {d : ℕ}, 3 ≤ d → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
  IsWhiteNoise P W → IsBandSequence P W (ballKernel d) H → ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeight β x y U j (fun z => H j z ω) / bandTime j : ℝ) : EReal)) atTop =
      min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))) ∧
    ∃ γ ∈ pathsBetween {x} {y} U, ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z ω + β * insertion j x y z) γ =
      min (alphaC d : EReal) (min (bandSlope (fun j z => H j z ω) x + β) (bandSlope (fun j z => H j z ω) y + β))

/-- D18c: (9.2), for a fixed pair and all real `β`. -/
def StD18c : Prop := ∀ {d : ℕ}, 3 ≤ d → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ),
  IsWhiteNoise P W → IsBandSequence P W (ballKernel d) H → ∀ x y : Space d, x ≠ y → ∀ᵐ ω ∂P, ∀ β : ℝ, ∀ U : Set (Space d), IsOpen U → IsConnected U → x ∈ U → y ∈ U →
    Tendsto (fun j : ℕ => insertedHeight β x y U j (fun z => H j z ω) / bandTime j) atTop (𝓝 (min (alphaC d) β))

/-! ### Corollary 9.2 -/

/-- D19a: every version of the chaos is the canonical one, for every representative of the field. -/
def StD19a : Prop := ∀ {d : ℕ}, 2 ≤ d → ∀ {b : ℝ}, 0 < b → b < √(2 * d) → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (h : Ω → Distribution d) (M : Ω → Measure (Space d)), IsLogField h P → IsChaos P b h M → ∀ᵐ ω ∂P, M ω = LBMHigherDim.canonGMC b (h ω)

/-- D19: Corollary 9.2. -/
def StD19 : Prop := ∀ {d : ℕ}, 3 ≤ d → ∀ {b : ℝ}, 0 < b → b < √(2 * d) → ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (h : Ω → Distribution d) (M : Ω → Measure (Space d)), IsLogField h P → IsChaos P b h M → ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P,
    (Dense (thick ρ (h ω) (min (alphaC d) b)) ∧ IsPathConnected (thick ρ (h ω) (min (alphaC d) b)) ∧ M ω (thick ρ (h ω) (min (alphaC d) b))ᶜ = 0) ∧
    ∃ S : Set (Space d), M ω Sᶜ = 0 ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ γ : Curve d, γ 0 = x ∧ γ 1 = y ∧ ((min (alphaC d) b : ℝ) : EReal) ≤ curveSlope ρ (h ω) γ

end ThickPoints.RT5
