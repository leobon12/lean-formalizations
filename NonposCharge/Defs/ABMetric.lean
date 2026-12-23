import NonposCharge.Defs.Axioms
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Nonsingular points, their component, continua (the paper, Section 1.2 and Theorem B, pages 2 to 4)

Definition 1.1 of the paper is `IsStrongExpMetric` of `Defs/Axioms.lean`; compared word by word, nothing has to be changed:

| paper, page 3 | Lean |
|---|---|
| Borel map from distributions to lsc extended metrics | `measurable` and the type of `D` |
| (A1) length metric | `length` |
| (A2) `g\|_U` determines the internal metric on `U` on all pairs at once | `locality`, with a Borel function of `g\|_U`; Theorem 14.10 (page 85) proves this form |
| (A3) (1.3), all `f ∈ C(ℝ^d)` at once; `w · D` over `D`-continuous paths of finite `D`-length | `weyl` and the function `weyl` of `Defs/Metric.lean` |
| (A4) (1.4) | `covariance` |
| (A5s), disjoint compact balls of positive radius in a connected open `U` | `ball_finite` |

This file has the notions of Theorem B. A point is singular if it has distance `∞` from every other point (page 3); that is
`¬ D.Nonsingular x` (`not_nonsingular_iff'`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace NonposCharge

variable {d : ℕ}

/-- A singular point: "its distance to every other point is infinite", page 3. -/
def IsSingular (D : ExtMetric (Space d)) (x : Space d) : Prop := ∀ y, y ≠ x → D (x, y) = ∞

/-- The set of nonsingular points. -/
def nonsing (D : ExtMetric (Space d)) : Set (Space d) := {x | ¬ IsSingular D x}

theorem not_nonsingular_iff' (D : ExtMetric (Space d)) (x : Space d) : ¬ D.Nonsingular x ↔ IsSingular D x := by
  simp only [ExtMetric.Nonsingular, ExtMetric.FiniteDist, not_exists, not_and, not_lt, top_le_iff, IsSingular]

theorem mem_nonsing_iff {D : ExtMetric (Space d)} {x : Space d} : x ∈ nonsing D ↔ ∃ y, y ≠ x ∧ D (x, y) < ∞ := by
  change ¬ IsSingular D x ↔ _
  rw [← not_nonsingular_iff', not_not]; rfl

/-- `D(A,B;U) = inf_{x ∈ A, y ∈ B} D(x,y;U)` with the internal distance in `U`, page 2. -/
def distIn (D : ExtMetric (Space d)) (U A B : Set (Space d)) : ℝ≥0∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, internalEDist (D.pt '' U) (D.pt x) (D.pt y)

/-- Theorem B, first sentence: "the nonsingular points form one separable, Euclidean-dense component". One component: any two of them
have finite distance (every point at finite distance from one of them is nonsingular or that point itself, so this is a whole
finite-distance component). Separable: for the metric `D`. Dense implies that there are nonsingular points. -/
structure OneSeparableDenseComponent (D : ExtMetric (Space d)) : Prop where
  finite : ∀ x ∈ nonsing D, ∀ y ∈ nonsing D, D (x, y) < ∞
  separable : ∃ C ⊆ nonsing D, C.Countable ∧ ∀ x ∈ nonsing D, ∀ e : ℝ≥0∞, 0 < e → ∃ c ∈ C, D (x, c) < e
  dense : Dense (nonsing D)

/-- The component of nonsingular points is complete for the metric `D`. -/
def ComponentComplete (D : ExtMetric (Space d)) : Prop := IsComplete (D.pt '' nonsing D)

/-- "Every finite pair is joined by a geodesic": a path parametrized by `D`-length whose pieces realize the distance. It is an isometry
into `D`, hence continuous for `D`; Euclidean continuity is part of the statement (proof of Corollary 21.4, page 119). -/
def FinitePairsGeodesic (D : ExtMetric (Space d)) : Prop :=
  ∀ x y : Space d, D (x, y) < ∞ → ∃ γ : ℝ → Space d, γ 0 = x ∧ γ (D (x, y)).toReal = y ∧
    ContinuousOn γ (Icc 0 (D (x, y)).toReal) ∧
    ∀ s ∈ Icc 0 (D (x, y)).toReal, ∀ t ∈ Icc 0 (D (x, y)).toReal, D (γ s, γ t) = ENNReal.ofReal |s - t|

/-- "Every metric-bounded set is Euclidean-bounded": metric-bounded means that the `D`-diameter is finite. -/
def BoundedSetsBounded (D : ExtMetric (Space d)) : Prop :=
  ∀ A : Set (Space d), (∃ L : ℝ≥0, ∀ x ∈ A, ∀ y ∈ A, D (x, y) ≤ L) → Bornology.IsBounded A

/-- "A finite-length curve escaping to Euclidean infinity": `γ : [0,1) → ℝ^d`, continuous for the Euclidean metric and for `D`, of finite
`D`-length, with `|γ(t)| → ∞` as `t ↑ 1` (Proposition 22.1, page 120). -/
def HasEscapingCurve (D : ExtMetric (Space d)) : Prop :=
  ∃ γ : ℝ → Space d, ContinuousOn γ (Ico 0 1) ∧ (∀ b ∈ Ico (0 : ℝ) 1, D.IsCurve γ 0 b) ∧
    (⨆ b ∈ Ico (0 : ℝ) 1, D.len γ 0 b) < ∞ ∧ Tendsto (fun t => ‖γ t‖) (𝓝[<] 1) atTop

/-- A solid set: compact with nonempty interior, page 3. -/
def IsSolid (A : Set (Space d)) : Prop := IsCompact A ∧ (interior A).Nonempty

/-- A closed Euclidean ball or a closed cube, of positive radius. Section 20.3 (page 113) proves the convergence for cubes in every
position ("the appropriate rotated maximum norm"), so rotated cubes are admitted. -/
def IsBallOrCube (A : Set (Space d)) : Prop :=
  ∃ (z : Space d) (r : ℝ), 0 < r ∧ (A = Metric.closedBall z r ∨ ∃ O : Space d ≃ₗᵢ[ℝ] Space d, A = (fun x => z + O x) '' cbox 0 r)

/-- A compact connected set with more than one point ("compact connected nonsingleton", page 3; empty sets are not connected). -/
structure IsContinuum (A : Set (Space d)) : Prop where
  compact : IsCompact A
  connected : IsConnected A
  nontrivial : A.Nontrivial

/-- **Condition (1.5)**, page 3, for the random metric `ω ↦ D ω`: for every deterministic connected open `U` and all disjoint compact
connected nonsingletons `K₁, K₂ ⊆ U`, almost surely `D(K₁,K₂;U) < ∞`. -/
def ContinuaFinite {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → ExtMetric (Space d)) : Prop :=
  ∀ U : Opens (Space d), IsConnected (U : Set (Space d)) → ∀ K₁ K₂ : Set (Space d), IsContinuum K₁ → IsContinuum K₂ →
    K₁ ⊆ U → K₂ ⊆ U → Disjoint K₁ K₂ → ∀ᵐ ω ∂P, distIn (D ω) U K₁ K₂ < ∞

/-- `E` has `σ`-finite `𝓗^s` measure: it is covered by countably many sets of finite `𝓗^s` measure. `E` need not be measurable (`𝓗^s` is
an outer measure). Mathlib's `μH[s]` has no normalizing constant, which does not matter for finiteness. -/
def SigmaFiniteHausdorff (s : ℝ) (E : Set (Space d)) : Prop := ∃ F : ℕ → Set (Space d), E ⊆ ⋃ n, F n ∧ ∀ n, μH[s] (F n) < ∞

/-- If all points of `A` are singular, then `D(A,B;U) = ∞` for `B` disjoint from `A`. -/
theorem distIn_eq_top_of_singular {D : ExtMetric (Space d)} {A B : Set (Space d)} (U : Set (Space d)) (hA : ∀ x ∈ A, IsSingular D x)
    (hAB : Disjoint A B) : distIn D U A B = ∞ := by
  refine top_le_iff.1 (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
  have hne : y ≠ x := fun h => Set.disjoint_left.1 hAB hx (h ▸ hy)
  calc (∞ : ℝ≥0∞) = D (x, y) := (hA x hx y hne).symm
    _ ≤ _ := edist_le_internalEDist _ (D.pt x) (D.pt y)

/-- A segment has finite `𝓗^s` measure for every `s ≥ 1`. -/
theorem sigmaFiniteHausdorff_segment {s : ℝ} (hs : 1 ≤ s) (a b : Space d) : SigmaFiniteHausdorff s (segment ℝ a b) := by
  refine ⟨fun _ => segment ℝ a b, subset_iUnion (fun _ : ℕ => segment ℝ a b) 0, fun _ => ?_⟩
  refine (Measure.hausdorffMeasure_mono hs _).trans_lt ?_
  rw [hausdorffMeasure_segment]
  exact edist_lt_top a b

/-- A point has `𝓗^s` measure zero for `s > 0`. -/
theorem sigmaFiniteHausdorff_singleton {s : ℝ} (hs : 0 < s) (x : Space d) : SigmaFiniteHausdorff s {x} := by
  refine ⟨fun _ => {x}, subset_iUnion (fun _ : ℕ => ({x} : Set (Space d))) 0, fun _ => ?_⟩
  have := Measure.nullSingletonClass_hausdorff (Space d) hs
  rw [measure_singleton]
  exact ENNReal.zero_lt_top

theorem isContinuum_segment {a b : Space d} (hab : a ≠ b) : IsContinuum (segment ℝ a b) where
  compact := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  connected := (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩
  nontrivial := ⟨a, left_mem_segment ℝ a b, b, right_mem_segment ℝ a b, hab⟩

end NonposCharge
