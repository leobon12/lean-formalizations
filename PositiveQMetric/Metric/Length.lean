import PositiveQMetric.Metric.Basic
import LQGMetric.Metric.Internal
import HigherDimLQGMetric.Metric.Partition

/-! # Curves, lengths and actual internal metrics

Lengths and continuity use `D.Space`. The domain of `internal` is exactly `U × U`.
The global length predicate includes pairs in different finite-distance components.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.ExtMetric
variable {α : Type*}

/-- A curve in the extended metric, with its parameter interval. -/
def IsCurve (D : ExtMetric α) (P : ℝ → α) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn (D.pt ∘ P) (Icc a b)

/-- The actual supremum of metric partition sums, via the proved variation API. -/
def len (D : ExtMetric α) (P : ℝ → α) (a b : ℝ) : ℝ≥0∞ :=
  curveLength (D.pt ∘ P) a b

theorem len_eq_partitionLengthSup (D : ExtMetric α) (P : ℝ → α) (a b : ℝ) :
    D.len P a b = partitionLengthSup (D.pt ∘ P) a b :=
  curveLength_eq_partitionLengthSup _ _ _

@[simp] theorem len_self (D : ExtMetric α) (P : ℝ → α) (a : ℝ) : D.len P a a = 0 :=
  curveLength_self _ _

theorem le_len (D : ExtMetric α) (P : ℝ → α) {a b : ℝ} (hab : a ≤ b) :
    D (P a, P b) ≤ D.len P a b := edist_le_curveLength (D.pt ∘ P) hab

theorem len_add (D : ExtMetric α) (P : ℝ → α) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    D.len P a b + D.len P b c = D.len P a c := curveLength_add _ hab hbc

theorem len_reverse (D : ExtMetric α) (P : ℝ → α) {a b : ℝ} (hab : a ≤ b) :
    D.len (fun t => P (a + b - t)) a b = D.len P a b := curveLength_reverse _ hab

/-- The actual internal metric, including the empty-path infimum `∞` (§1). -/
def internal (D : ExtMetric α) (U : Set α) (p : U × U) : ℝ≥0∞ :=
  internalEDist (D.pt '' U) (D.pt p.1) (D.pt p.2)

theorem le_internal (D : ExtMetric α) (U : Set α) (p : U × U) :
    D (p.1, p.2) ≤ D.internal U p :=
  edist_le_internalEDist (D.pt '' U) (D.pt p.1) (D.pt p.2)

@[simp] theorem internal_self (D : ExtMetric α) (U : Set α) (x : U) :
    D.internal U (x, x) = 0 := internalEDist_self ⟨x, x.2, rfl⟩

theorem internal_comm (D : ExtMetric α) (U : Set α) (x y : U) :
    D.internal U (x, y) = D.internal U (y, x) := internalEDist_comm _ _ _

theorem internal_triangle (D : ExtMetric α) (U : Set α) (x y z : U) :
    D.internal U (x, z) ≤ D.internal U (x, y) + D.internal U (y, z) :=
  internalEDist_triangle _ _ _ _

/-- Internal distance is a genuine extended metric on its full carrier. -/
def internalMetric (D : ExtMetric α) (U : Set α) : ExtMetric U where
  dist := D.internal U
  isExtMetric := ⟨D.internal_self U, fun x y h => Subtype.ext <|
    (D.eq_zero_iff _ _).mp (le_zero_iff.mp ((D.le_internal U (x, y)).trans h.le)),
    D.internal_comm U, D.internal_triangle U⟩

theorem internal_anti (D : ExtMetric α) {U V : Set α} (hUV : U ⊆ V) (x y : U) :
    D.internal V (⟨x, hUV x.2⟩, ⟨y, hUV y.2⟩) ≤ D.internal U (x, y) :=
  internalEDist_anti (image_mono hUV) _ _

theorem internal_le_len (D : ExtMetric α) (U : Set α) {P : ℝ → α} {a b : ℝ}
    (hP : D.IsCurve P a b) (hU : MapsTo P (Icc a b) U) :
    D.internal U (⟨P a, hU (left_mem_Icc.mpr hP.1)⟩,
      ⟨P b, hU (right_mem_Icc.mpr hP.1)⟩) ≤ D.len P a b :=
  internalEDist_le_curveLength hP.1 hP.2 fun t ht => ⟨P t, hU ht, rfl⟩

/-- The source definition of a length metric, including infinite distances. -/
def IsLength (D : ExtMetric α) : Prop :=
  ∀ x y : α, internalEDist univ (D.pt x) (D.pt y) = D (x, y)

theorem internal_univ (D : ExtMetric α) (hD : D.IsLength) (x y : α) :
    D.internal univ (⟨x, mem_univ x⟩, ⟨y, mem_univ y⟩) = D (x, y) := by
  have hi : D.pt '' univ = univ := by
    ext z
    exact ⟨fun _ => mem_univ z, fun _ => ⟨D.val z, mem_univ _, rfl⟩⟩
  rw [internal, hi]
  exact hD x y

/-- Set-to-set actual internal distance (1.5); an empty set gives `∞`. -/
def internalSetDist (D : ExtMetric α) (U : Set α) (K₁ K₂ : Set U) : ℝ≥0∞ :=
  ⨅ (x ∈ K₁) (y ∈ K₂), D.internal U (x, y)

@[simp] theorem internalSetDist_empty_left (D : ExtMetric α) (U : Set α) (K : Set U) :
    D.internalSetDist U ∅ K = ∞ := by simp [internalSetDist]

@[simp] theorem internalSetDist_empty_right (D : ExtMetric α) (U : Set α) (K : Set U) :
    D.internalSetDist U K ∅ = ∞ := by simp [internalSetDist]

theorem internalSetDist_le (D : ExtMetric α) (U : Set α) {K₁ K₂ : Set U} {x y : U}
    (hx : x ∈ K₁) (hy : y ∈ K₂) : D.internalSetDist U K₁ K₂ ≤ D.internal U (x, y) :=
  iInf_le_of_le x <| iInf_le_of_le hx <| iInf_le_of_le y <| iInf_le_of_le hy le_rfl

theorem internalSetDist_anti_sets (D : ExtMetric α) (U : Set α) {K₁ K₂ L₁ L₂ : Set U}
    (h₁ : K₁ ⊆ L₁) (h₂ : K₂ ⊆ L₂) : D.internalSetDist U L₁ L₂ ≤ D.internalSetDist U K₁ K₂ :=
  le_iInf fun _ => le_iInf fun hx => le_iInf fun _ => le_iInf fun hy =>
    D.internalSetDist_le U (h₁ hx) (h₂ hy)

end PositiveQMetric.ExtMetric
