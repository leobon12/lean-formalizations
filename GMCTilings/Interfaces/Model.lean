import GMCTilings.Prototype.Statement
import GMCTilings.Prototype.Bridges

/-!
# Interfaces: the model objects shared by the `…Input` predicates

The objects of (7.2) that are not on the statement surface: the speed ratio `g(v) = ν(P_v)/π(v)`, the i.i.d. exponential marks, and the
law of `(g(V_j), E_j)_j` along the walk. Also the two deterministic classes of the inputs: the mass bounds of Lemma 3.1 (`IsMassBounded`)
and the good sets of nuclei of T1 (`IsGoodNuclei`), and the patches of Voronoi cells that bridges 1 and 2 of ruling G9 produce
(`IsCompletePatch`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-- i.i.d. mean-one exponential marks `(E_j)`. -/
noncomputable def expIid : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => expMeasure 1

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure expIid := by unfold expIid; infer_instance

/-- `g(v) = ν(P_v)/π(v)`, T6 §7.1, with the closed cell (boundaries are `ν`-null by Lemma 3.1). -/
noncomputable def speedRatio (ν : Measure (Euc d)) (S : Set (Euc d)) (v : Euc d) : ℝ≥0∞ :=
  ν (voronoiCell S v) / voronoiPi S v

/-- The sequence `g(V_j)` along a trajectory. -/
noncomputable def speedSeq (ν : Measure (Euc d)) (S : Set (Euc d)) (x : ℕ → Euc d) (j : ℕ) : ℝ≥0∞ :=
  speedRatio ν S (x j)

/-- The law of the walk together with its speed ratios. -/
noncomputable def walkSpeedLaw (ν : Measure (Euc d)) (S : Set (Euc d)) : Measure ((ℕ → Euc d) × (ℕ → ℝ≥0∞)) :=
  (walkTrajLaw S).map fun x => (x, speedSeq ν S x)

/-- The law of `(g(V_j), E_j)_{j ≥ 0}`, with `(E_j)` independent of the walk. -/
noncomputable def clockLaw (ν : Measure (Euc d)) (S : Set (Euc d)) : Measure ((ℕ → ℝ≥0∞) × (ℕ → ℝ)) :=
  ((walkTrajLaw S).map (speedSeq ν S)).prod expIid

/-- `s_n = ∑_{j<n} g_j E_j`. -/
noncomputable def clockSum (p : (ℕ → ℝ≥0∞) × (ℕ → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n, p.1 j * ENNReal.ofReal (p.2 j)

/-- The event `|n⁻¹ s_n - 1/Z| ≥ η` of Lemma 7.1. -/
def clockDeviation (Z : ℝ≥0∞) (n : ℕ) (η : ℝ) : Set ((ℕ → ℝ≥0∞) × (ℕ → ℝ)) :=
  {p | η ≤ |(clockSum p n).toReal / n - 1 / Z.toReal|}

/-- The conclusions of Lemma 3.1 for the pair `(M, ν)`, with `δ = 3/4` and `ℓ = 2d + 1`. -/
structure IsMassBounded (M ν : Measure (Euc d)) : Prop where
  locallyFinite_left : IsLocallyFiniteMeasure M
  locallyFinite_right : IsLocallyFiniteMeasure ν
  bounds : ∀ R : ℝ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z ∈ Metric.closedBall (0 : Euc d) R, ∀ r : ℝ, 0 < r → r ≤ 1 →
    M (Metric.ball z r) + ν (Metric.ball z r) ≤ ENNReal.ofReal (C * r ^ ((d : ℝ) - 3 / 4)) ∧
    ENNReal.ofReal (c * r ^ (2 * d + 1)) ≤ M (Metric.ball z r) ∧
    ENNReal.ofReal (c * r ^ (2 * d + 1)) ≤ ν (Metric.ball z r)
  hyperplane : ∀ (u : Euc d) (a : ℝ), u ≠ 0 →
    M {x | inner ℝ u x = a} = 0 ∧ ν {x | inner ℝ u x = a} = 0
  sphere : ∀ (y : Euc d) (r : ℝ), 0 < r → M (Metric.sphere y r) = 0 ∧ ν (Metric.sphere y r) = 0

/-- `S` is a good set of nuclei (T1, Definition 1.L and Lemma 3.2(iii)–(v)): locally finite, bounded cells, `0 < π < ∞` at every
nucleus, and `0` has a unique nearest nucleus. -/
structure IsGoodNuclei (S : Set (Euc d)) : Prop where
  locallyFinite : ∀ R : ℝ, (S ∩ Metric.closedBall 0 R).Finite
  bounded_cell : ∀ v ∈ S, Bornology.IsBounded (voronoiCell S v)
  pi_ne_zero : ∀ v ∈ S, voronoiPi S v ≠ 0
  pi_ne_top : ∀ v ∈ S, voronoiPi S v ≠ ⊤
  existsUnique_root : ∃! o, o ∈ S ∧ (0 : Euc d) ∈ voronoiCell S o

/-- The finite tiling `T` is a patch of the Voronoi tessellation of `S` that is complete around `U` and whose cells meeting `U` lie in
`D`. This is what bridge 4 of ruling G9 uses from bridges 1 and 2 (T6 Remark 7.7.b(1),(2)). -/
structure IsCompletePatch (S : Set (Euc d)) (T : OrthogonalTiling d) (U D : Set (Euc d)) : Prop where
  patch : IsVoronoiPatch S T
  vertex_of_meets : ∀ v ∈ S, (voronoiCell S v ∩ U).Nonempty → ∃ i : T.V, T.pos i = v
  vertex_of_neighbor : ∀ i : T.V, ((T.cell i).carrier ∩ U).Nonempty → ∀ w ∈ S, w ≠ T.pos i →
    voronoiCond S (T.pos i) w ≠ 0 → ∃ j : T.V, T.pos j = w
  cell_subset : ∀ i : T.V, ((T.cell i).carrier ∩ U).Nonempty → (T.cell i).carrier ⊆ D

/-- Two-sided Brownian motion from `0`, as two independent Brownian motions (Mathlib's `IsBrownianReal`). -/
structure IsTwoSidedBM {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  cont : ∀ᵐ ω ∂P, Continuous fun t => B t ω
  forward : IsBrownianReal (fun (t : ℝ≥0) ω => B t ω) P
  backward : IsBrownianReal (fun (t : ℝ≥0) ω => B (-t) ω) P
  indep : IndepFun (fun ω (t : ℝ≥0) => B t ω) (fun ω (t : ℝ≥0) => B (-t) ω) P

/-- The Poisson marks of T1, Definition 1.K: i.i.d. uniform on `(0,1)`. The process with marks has this intensity on `ℝ^d × ℝ`. -/
noncomputable def markedIntensity (M : Measure (Euc d)) : Measure (Euc d × ℝ) :=
  M.prod (volume.restrict (Set.Ioo 0 1))

/-- `U_R = ℝ^d \ B̄_R`. -/
def exteriorSet (R : ℕ) : Set (Euc d) := (Metric.closedBall 0 R)ᶜ

/-- `𝓔_R = σ(h|_{U_R}, 𝒫|_{U_R})` of Theorem 2.5, the process with its marks. -/
@[instance_reducible] noncomputable def exteriorSigma {Ω : Type*} [MeasurableSpace Ω] (R : ℕ) (h : Ω → DistRd d)
    (N : Ω → Config (Euc d × ℝ)) : MeasurableSpace Ω :=
  (⨆ φ : {φ : TestRd d // tsupport φ ⊆ exteriorSet R}, MeasurableSpace.comap (fun ω => h ω φ.1) inferInstance) ⊔
    ⨆ A : {A : Set (Euc d × ℝ) // MeasurableSet A ∧ A ⊆ exteriorSet R ×ˢ Set.univ},
      MeasurableSpace.comap (fun ω => N ω A.1) inferInstance

/-- The two-sided LBM of T4 Lemma 5.1, T5: the two branches are the same functional of the field and of two Brownian paths, so they are
conditionally i.i.d. given the field. It is a process indexed by `ℝ`, with the product σ-algebra. -/
noncomputable def twoSidedLBM (ν : Measure (Euc d)) (wp wn : BrownianPath d) (t : ℝ) : Euc d :=
  if 0 ≤ t then (lbmPath ν wp).path t.toNNReal else (lbmPath ν wn).path (-t).toNNReal

end GMCTilings
