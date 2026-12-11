import PositiveQMetric.Metric.Length
import PositiveQMetric.Field.WhiteNoise
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Inputs to the backward proof of SV-19

These are explicitly conditional internal interfaces. They are not assertions
that the corresponding earlier blueprint steps have been proved.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S19

/-- SV-19.19, first conclusion, verbatim: "some selected shell connector
satisfies cost_E ≤ c μ(J_j) + A s, A = 1 + (1-q)H. It avoids the support
and deletion removes all visits." The current chronological parameter is
`[0,T]`; an actual connector is parametrized on its contact interval.
The geometric hypotheses producing this conclusion remain the obligation
of SV-19.15 and SV-19.17–SV-19.19. This is not a literature input. -/
def SV19_19RestorationInput {X : Type*} [TopologicalSpace X]
    (E : ExtMetric X) (P : ℝ → X) (μ : Measure ℝ)
    (T c q H s : ℝ) (work support : Set X) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧
    (∀ t ∈ Icc (0 : ℝ) T, P t ∈ support → t ∈ Icc a b) ∧
    ∃ γ : ℝ → X, ContinuousOn γ (Icc a b) ∧ E.IsCurve γ a b ∧
      γ a = P a ∧ γ b = P b ∧
      MapsTo γ (Icc a b) (work \ support) ∧
      E.len γ a b ≤ ENNReal.ofReal c * μ (Icc a b) +
        ENNReal.ofReal ((1 + (1 - q) * H) * s)

/-- SV-19.13: "local scales comparable to ρ 2^(−j)" and "total
vertices/edges ... at most K 2^((d−1)j)". `δ` is the relative patch scale;
the working scale `ρ` has been divided out. The unused geometric mesh
clauses remain with their producer. -/
def SV19_13MeshQuantitiesInput {ι : Type*} (nodes : ℕ → Finset ι)
    (δ : ℕ → ι → ℝ) (d : ℕ) (lo hi count : ℝ) : Prop :=
  0 < lo ∧ 0 < hi ∧ 0 ≤ count ∧ ∀ j : ℕ,
    ((nodes j).card : ℝ) ≤ count * (2 : ℝ) ^ ((d - 1) * j) ∧
      ∀ i ∈ nodes j, lo * (2 : ℝ) ^ (-(j : ℝ)) ≤ δ j i ∧
        δ j i ≤ hi * (2 : ℝ) ^ (-(j : ℝ))

/-- SV-19.13, location part ("The shells and all buffers below lie in `U_work`",
normalized coordinates `(x−z)/ρ`): every mesh centre lies within `L ρ` of the
centre `z`. -/
def SV19_13MeshCentersInput {d : ℕ} {ι : Type*} (nodes : ℕ → Finset ι)
    (x : ℕ → ι → Space d) (z : Space d) (ρ L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ j : ℕ, ∀ i ∈ nodes j, ‖x j i - z‖ ≤ L * ρ

/-- SV-19.14 and U4, the fixed positive moment of canonical normalized
vertex excess and edge budgets, uniform in each patch's own local unit:
the moment order is independent of the arm coefficient, while its bound
may depend on that coefficient. The finite index menu combines the vertex
and edge budgets used in SV-19.15. -/
def SV19_14BudgetMomentsInput {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (nodes : ℕ → Finset ι)
    (cost : ℝ → ℕ → ι → Ω → ℝ≥0∞) (m : ℝ) : Prop :=
  0 < m ∧ ∀ ε : ℝ, 0 < ε → ∃ Kε : ℝ≥0∞, Kε < ∞ ∧
    ∀ j i, i ∈ nodes j → (∫⁻ ω, cost ε j i ω ^ m ∂μ) ≤ Kε

/-- DISCHARGED from the library by `shellGaussianIncrements_of_field` (B_16).
U5 (2.1/2.5), specialized to the deterministic shell mesh: centered
Gaussian average increments have variance bounded by a constant times
the logarithmic scale gap plus a constant. For the dyadic shell menu
this is `K(j+1)`. No independence of increments or costs is asserted. -/
def U5ShellGaussianIncrementsInput {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (nodes : ℕ → Finset ι) (G : ℕ → ι → Ω → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ j i, i ∈ nodes j → ProbabilityTheory.HasGaussianLaw (G j i) μ ∧
    (∫ ω, G j i ω ∂μ) = 0 ∧
      ProbabilityTheory.variance (G j i) μ ≤ K * ((j : ℝ) + 1)

/-- DISCHARGED by the definition `unitRatio` (B_16; `unitRatio_eq_div`).
SV-19.5, the exact local-unit ratio supplied by affine covariance:
the relative scale contributes `δ^(ξQ)` and the average increment
contributes `exp(ξΔ)`. -/
def SV19_5UnitRatiosInput {Ω ι : Type*} (nodes : ℕ → Finset ι)
    (δ : ℕ → ι → ℝ) (G : ℕ → ι → Ω → ℝ)
    (ratio : ℕ → ι → Ω → ℝ≥0∞) (ξ Q : ℝ) : Prop :=
  ∀ j i, i ∈ nodes j → ∀ ω,
    ratio j i ω = ENNReal.ofReal (δ j i ^ (ξ * Q)) *
      ENNReal.ofReal (Real.exp (ξ * G j i ω))

/-- SV-19.15's explicit construction: "twice the sum over all vertex and
edge normalized budgets multiplied by their local units; divide that
total by s". The local-unit division is the supplied `ratio`. All
measurability uses the supplied completed local field measure, rather
than replacing it by a global sigma algebra. -/
def SV19_15ShellBudgetInput {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (nodes : ℕ → Finset ι)
    (ratio : ℕ → ι → Ω → ℝ≥0∞)
    (cost : ℝ → ℕ → ι → Ω → ℝ≥0∞) (H : ℝ → ℕ → Ω → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ j : ℕ,
    AEMeasurable (H ε j) μ ∧
      (∀ i ∈ nodes j, AEMeasurable (cost ε j i) μ) ∧
      ∀ ω, H ε j ω = 2 * ∑ i ∈ nodes j, ratio j i ω * cost ε j i ω


/-! ### Shared vocabulary of SV-19.14–SV-19.16 (used by the inputs below) -/

section Shared
variable {X κ : Type*}

/-- Internal distance between two points of `K`, and `∞` if one of them lies
outside `K`. -/
def pairInternal (E : ExtMetric X) (K : Set X) (x y : X) : ℝ≥0∞ :=
  open Classical in if h : x ∈ K ∧ y ∈ K then E.internal K (⟨x, h.1⟩, ⟨y, h.2⟩) else ∞

theorem pairInternal_comm (E : ExtMetric X) (K : Set X) (x y : X) :
    pairInternal E K x y = pairInternal E K y x := by
  unfold pairInternal
  by_cases h : x ∈ K ∧ y ∈ K
  · simp only [h.1, h.2, and_self, dite_true]
    exact E.internal_comm K _ _
  · have h' : ¬ (y ∈ K ∧ x ∈ K) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', dite_false]

/-- SV-19.15: the canonical buffered internal distance of a mesh edge, in the
edge's own small box. -/
def edgeInternal (E : ExtMetric X) (box : Sym2 κ → Set X) (u : κ → X) :
    Sym2 κ → ℝ≥0∞ :=
  Sym2.lift ⟨fun v w => pairInternal E (box s(v, w)) (u v) (u w), fun v w => by
    simp only
    rw [Sym2.eq_swap, pairInternal_comm]⟩

@[simp] theorem edgeInternal_mk (E : ExtMetric X) (box : Sym2 κ → Set X) (u : κ → X)
    (v w : κ) : edgeInternal E box u s(v, w) = pairInternal E (box s(v, w)) (u v) (u w) :=
  rfl

/-- `E(A₁, A₂; U)`: the internal distance in `U` between the images of two arms. -/
def curvesInternal (E : ExtMetric X) (U : Set X) (A₁ : ℝ → X) (a₁ b₁ : ℝ)
    (A₂ : ℝ → X) (a₂ b₂ : ℝ) : ℝ≥0∞ :=
  ⨅ t₁ ∈ Icc a₁ b₁, ⨅ t₂ ∈ Icc a₂ b₂, pairInternal E U (A₁ t₁) (A₂ t₂)

end Shared

section Codes
variable {X : Type*} [TopologicalSpace X]

/-- The affine code `t ↦ A (a + t (b - a))` of a Euclidean continuous curve on `[a,b]`. -/
def affCode (A : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn A (Icc a b)) :
    C(unitInterval, X) :=
  ⟨fun t => A (a + (t : ℝ) * (b - a)), by
    refine hc.comp_continuous (by fun_prop) fun t => ⟨?_, ?_⟩
    · nlinarith [t.2.1, t.2.2]
    · nlinarith [t.2.1, t.2.2]⟩

/-- An arm on `[a,b]` whose affine code lies in a given set of codes. -/
def codeArm (AC : Set C(unitInterval, X)) (A : ℝ → X) (a b : ℝ) : Prop :=
  ∃ (hab : a < b) (hc : ContinuousOn A (Icc a b)), affCode A hab.le hc ∈ AC

end Codes

/-! ### Named inputs of the assembled SV-19.14–SV-19.16 theorem -/

/-- U8 (Corollary 13.9, produced by SV-14.21 after SV-19.5), blueprint SV-19
conventions: "for every strong competitor `D` at the same `(ξ,Q)`, some
deterministic `C>0` satisfies `E≤CD` a.s. on all pairs. U8 contains no
competitor upper moment or deterministic-point upper estimate." -/
def U8ComparisonInput {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)

/-- U4 item 2, display (13.1) (SV-13.2; finite-family form of SV-11.22, XR-F02):
"In a fixed annular template, a finite connected rational core gives, for every
`ϵ > 0`, simultaneous connections of all crossing arms, with
`E(A₁, A₂; U) ≤ ϵ{len_E(A₁) + len_E(A₂)} + s_r Y_{r,ϵ}`, `sup_{r,z} E[Y_{r,ϵ}^p] < ∞`
for every fixed `p < ∞`." Instantiated on the patch templates `(j, v)`,
`v ∈ V j`, of the shell mesh: buffer `buf j v`, crossing arms `Arms j v`, own
local unit `sl j v`. Only one core mass per pair of arms is used (XR-F02). -/
def SV13_2CoreConnectionInput {Ω X κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric X) (V : ℕ → Finset κ) (buf : ℕ → κ → Set X)
    (Arms : ℕ → κ → (ℝ → X) → ℝ → ℝ → Prop) (sl : ℕ → κ → Ω → ℝ≥0∞)
    (Y : ℕ × κ → ℝ → Ω → ℝ≥0∞) : Prop :=
  (∀ θ : ℝ, 0 < θ → ∀ k : ℕ × κ, k.2 ∈ V k.1 → ∀ᵐ ω ∂P, ∀ (A₁ : ℝ → X) (a₁ b₁ : ℝ)
    (A₂ : ℝ → X) (a₂ b₂ : ℝ), Arms k.1 k.2 A₁ a₁ b₁ → Arms k.1 k.2 A₂ a₂ b₂ →
    (E ω).IsCurve A₁ a₁ b₁ → (E ω).IsCurve A₂ a₂ b₂ → (E ω).len A₁ a₁ b₁ < ∞ →
    (E ω).len A₂ a₂ b₂ < ∞ →
    curvesInternal (E ω) (buf k.1 k.2) A₁ a₁ b₁ A₂ a₂ b₂ ≤
      ENNReal.ofReal θ * ((E ω).len A₁ a₁ b₁ + (E ω).len A₂ a₂ b₂) + sl k.1 k.2 ω * Y k θ ω) ∧
  ∀ θ : ℝ, 0 < θ → ∀ q : ℝ, 0 < q → ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ k : ℕ × κ, k.2 ∈ V k.1 →
    AEMeasurable (Y k θ) P ∧ (∫⁻ ω, Y k θ ω ^ q ∂P) ≤ K

/-- U4 item 3 (SV-13.3): "deterministic-point distances in fixed buffered shapes
have some positive moment", normalized by the local unit and uniformly in the
radius and centre. Used at the reference pair `(u, u')` of every patch buffer
(SV-19.14) and along every mesh-edge box (SV-19.15). -/
def SV13_3PointMomentInput {Ω X κ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Ω → ExtMetric X) (V : ℕ → Finset κ) (Ed : ℕ → Finset (Sym2 κ))
    (buf : ℕ → κ → Set X) (u u' : ℕ → κ → X) (box : ℕ → Sym2 κ → Set X)
    (slV : ℕ → κ → Ω → ℝ≥0∞) (slE : ℕ → Sym2 κ → Ω → ℝ≥0∞) : Prop :=
  ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ K : ℝ≥0∞, K < ∞ ∧
    (∀ j, ∀ v ∈ V j,
      AEMeasurable (fun ω => pairInternal (E ω) (buf j v) (u j v) (u' j v) / slV j v ω) P ∧
      (∫⁻ ω, (pairInternal (E ω) (buf j v) (u j v) (u' j v) / slV j v ω) ^ q₀ ∂P) ≤ K) ∧
    (∀ j, ∀ e ∈ Ed j,
      AEMeasurable (fun ω => edgeInternal (E ω) (box j) (u j) e / slE j e ω) P ∧
      (∫⁻ ω, (edgeInternal (E ω) (box j) (u j) e / slE j e ω) ^ q₀ ∂P) ≤ K)

/-- SV-19.13, the geometric conclusions used by SV-19.14–SV-19.15 (blueprint
SV-19.13 target): "Every continuous crossing arm of the closed jth shell contains
a subarm crossing one patch annulus. The patches have rational anchors and a
connected finite nearest-neighbor anchor graph; every edge admits a buffered
small-box route lying strictly in `S_j`", with patch buffers inside the shell
("The shells and all buffers below lie in `U_work`"; clearance), compact buffers
and boxes, and (SV-19.14) "a second deterministic reference rational point on the
opposite side of the patch annulus", so that every continuous path from the
anchor to it inside the buffer contains a crossing portion. Crossing arms have
distinct endpoints. The card and scale clauses are `SV19_13MeshQuantitiesInput`
and `SV19_13MeshCentersInput`. -/
def SV19_13ShellGeometryInput {X κ : Type*} [TopologicalSpace X] (S : ℕ → Set X)
    (IsArm : ℕ → (ℝ → X) → ℝ → ℝ → Prop) (V : ℕ → Finset κ) (u u' : ℕ → κ → X)
    (buf : ℕ → κ → Set X) (PatchArm : ℕ → κ → (ℝ → X) → ℝ → ℝ → Prop)
    (G : ℕ → SimpleGraph κ) (Ed : ℕ → Finset (Sym2 κ)) (box : ℕ → Sym2 κ → Set X) : Prop :=
  (∀ j A a b, IsArm j A a b → A a ≠ A b) ∧
  (∀ j, ∀ v ∈ V j, buf j v ⊆ S j ∧ IsCompact (buf j v)) ∧
  (∀ j A a b, IsArm j A a b → ∃ v ∈ V j, ∃ a' b' : ℝ,
    a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ PatchArm j v A a' b') ∧
  (∀ j, ∀ v ∈ V j, ∀ (γ : ℝ → X) (c₀ c₁ : ℝ), c₀ ≤ c₁ → ContinuousOn γ (Icc c₀ c₁) →
    γ c₀ = u j v → γ c₁ = u' j v → MapsTo γ (Icc c₀ c₁) (buf j v) →
    ∃ c₀' c₁' : ℝ, c₀ ≤ c₀' ∧ c₀' ≤ c₁' ∧ c₁' ≤ c₁ ∧ PatchArm j v γ c₀' c₁') ∧
  (∀ j v w, (G j).Adj v w → s(v, w) ∈ Ed j) ∧
  (∀ j, ∀ v ∈ V j, ∀ w ∈ V j, (G j).Reachable v w) ∧
  (∀ j v w, (G j).Adj v w → box j s(v, w) ⊆ S j ∧
    u j v ∈ box j s(v, w) ∧ u j w ∈ box j s(v, w)) ∧
  (∀ j, ∀ e ∈ Ed j, IsCompact (box j e))

/-- U1 / U3 (12.4–12.5, 12.15–12.18, A.1): the canonical metric is a jointly
lower semicontinuous function of a measurable local coordinate with values in a
Polish space (the restriction of the field to `U_data` followed by the
input-only local Borel reconstruction). Joint lower semicontinuity also gives,
on every outcome, the Euclidean lower semicontinuity used for compact
separation. -/
def U3LocalReconstructionInput {Ω L X : Type*} [MeasurableSpace Ω] [TopologicalSpace L]
    [MeasurableSpace L] [TopologicalSpace X] (loc : Ω → L) (R : L → ExtMetric X)
    (E : Ω → ExtMetric X) : Prop :=
  Measurable loc ∧ LowerSemicontinuous (fun p : L × (X × X) => R p.1 p.2) ∧
    ∀ ω, E ω = R (loc ω)

end PositiveQMetric.S19
