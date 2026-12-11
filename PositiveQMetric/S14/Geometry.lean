import PositiveQMetric.Metric.Internal
import LQGMetric.Metric.CurveNatural
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Literal annuli and path-length adapters for §13.2

SV-14.1, paper Lemmas 13.3 and 13.5, text lines 2860–2877 and
2929–2974. Cubes use the supremum norm on `Fin d → ℝ`. Metric continuity
uses the existing `ExtMetric.Space`; ambient continuity is stated separately.
Lengths are the existing partition lengths, with an explicit adapter to R1's
`HigherDimLQGMetric.curveLengthWith`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- The actual closed test band, including both boundary components. -/
def testBand {d : ℕ} (z : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | r ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ 2 * r}

/-- The fixed open working annulus of Lemma 13.7. -/
def workingAnnulus {d : ℕ} (z : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | r / 2 < ‖x - z‖ ∧ ‖x - z‖ < 3 * r}

/-- An oriented rectifiable arm, carrying its literal curve and both topologies. -/
structure RectArm {d : ℕ} (D : ExtMetric (Fin d → ℝ)) (z : Fin d → ℝ) (r : ℝ) where
  duration : ℝ
  duration_pos : 0 < duration
  curve : ℝ → (Fin d → ℝ)
  metric_curve : D.IsCurve curve 0 duration
  euclidean_continuous : ContinuousOn curve (Icc 0 duration)
  contained : MapsTo curve (Icc 0 duration) (testBand z r)
  inner : ‖curve 0 - z‖ = r
  outer : ‖curve duration - z‖ = 2 * r
  finite_length : D.len curve 0 duration < ∞

/-- The test band has positive clearance inside the working annulus. -/
theorem testBand_subset_workingAnnulus {d : ℕ} (z : Fin d → ℝ) {r : ℝ}
    (hr : 0 < r) : testBand z r ⊆ workingAnnulus z r := by
  intro x hx
  constructor <;> dsimp [testBand] at hx <;> linarith [hx.1, hx.2]

/-- The half-open convention determines one integer index in every coordinate. -/
def cellIndex {d : ℕ} (z : Fin d → ℝ) (ρ : ℝ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun j => ⌊(x j - z j) / ρ⌋

/-- Centers, distinct from the good lattice vertices used as representatives. -/
def meshCenter {d : ℕ} (z : Fin d → ℝ) (ρ : ℝ) (k : Fin d → ℤ) : Fin d → ℝ :=
  fun j => z j + ρ * ((k j : ℝ) + 1 / 2)

/-- The center of the unique half-open cell containing a point. -/
def cellCenter {d : ℕ} (z : Fin d → ℝ) (ρ : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  meshCenter z ρ (cellIndex z ρ x)

/-- Literal coordinate membership in the half-open mesh cell. -/
theorem cellIndex_spec {d : ℕ} (z : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) (j : Fin d) :
    z j + ρ * (cellIndex z ρ x j : ℝ) ≤ x j ∧
      x j < z j + ρ * ((cellIndex z ρ x j : ℝ) + 1) := by
  have hlo := (le_div_iff₀ hρ).mp (Int.floor_le ((x j - z j) / ρ))
  have hhi := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one ((x j - z j) / ρ))
  dsimp [cellIndex]
  constructor <;> nlinarith

/-- The half-open convention also proves uniqueness on mesh boundaries. -/
theorem cellIndex_unique {d : ℕ} (z : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) (k : Fin d → ℤ)
    (hk : ∀ j, z j + ρ * (k j : ℝ) ≤ x j ∧
      x j < z j + ρ * ((k j : ℝ) + 1)) : cellIndex z ρ x = k := by
  funext j
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hρ).mpr
    nlinarith [(hk j).1]
  · apply (div_lt_iff₀ hρ).mpr
    nlinarith [(hk j).2]

/-- The center is at most half a mesh spacing from the selected point. -/
theorem cellCenter_dist_le {d : ℕ} (z : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) : ‖x - cellCenter z ρ x‖ ≤ ρ / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ρ / 2)).mpr
  intro j
  have hs := cellIndex_spec z hρ x j
  simp only [Pi.sub_apply, Real.norm_eq_abs, cellCenter, meshCenter]
  rw [abs_le]
  constructor <;> nlinarith [hs.1, hs.2]

/-- Every center is a vertex at the next finer grid, with its exact integer index. -/
theorem meshCenter_finer_vertex {d : ℕ} (z : Fin d → ℝ) (ρ : ℝ) (k : Fin d → ℤ) :
    meshCenter z ρ k = fun j => z j + (ρ / 2) * (((2 * k j + 1 : ℤ) : ℝ)) := by
  funext j
  simp only [meshCenter, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  ring

/-- R1's generic length is exactly the shared vocabulary's actual metric length. -/
theorem len_eq_curveLengthWith {X : Type*} (D : ExtMetric X) (P : ℝ → X) (a b : ℝ) :
    D.len P a b = HigherDimLQGMetric.curveLengthWith (fun x y => D (x, y)) P a b := by
  exact (HigherDimLQGMetric.curveLengthWith_edist (D.pt ∘ P) a b).symm

/-- Restriction to a carrier containing the path preserves its literal length. -/
theorem len_restrict {X : Type*} (D : ExtMetric X) (U : Set X)
    (P : ℝ → U) (a b : ℝ) :
    (D.restrict U).len P a b = D.len (fun t => (P t : X)) a b :=
  D.len_restrict U P a b

/-- Reversal preserves the actual partition length. -/
theorem len_reverse {X : Type*} (D : ExtMetric X) (P : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) :
    D.len (fun t => P (a+b-t)) a b = D.len P a b := D.len_reverse P hab

/-- Increasing continuous reparametrization preserves the length between
its image endpoints. -/
theorem len_comp_monotone {X : Type*} (D : ExtMetric X) (P : ℝ → X)
    {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hm : MonotoneOn φ (Icc a b)) :
    D.len (P ∘ φ) a b = D.len P (φ a) (φ b) :=
  curveLength_comp_of_continuousOn_monotoneOn (D.pt ∘ P) hab hc hm

/-- An annular arm has strictly positive length by separation; this is the
strict reserve used to realize intrinsic infima in Proposition 13.8. -/
theorem RectArm.length_pos {d : ℕ} {D : ExtMetric (Fin d → ℝ)}
    {z : Fin d → ℝ} {r : ℝ} (P : RectArm D z r) (hr : 0 < r) :
    0 < D.len P.curve 0 P.duration := by
  have hne : P.curve 0 ≠ P.curve P.duration := by
    intro heq
    have hinner := P.inner
    rw [heq, P.outer] at hinner
    linarith
  exact (pos_iff_ne_zero.mpr fun hz => hne ((D.eq_zero_iff _ _).mp hz)).trans_le
    (D.le_len P.curve P.duration_pos.le)

/-- Arclength control implies the needed metric increment bound, including endpoints. -/
theorem increment_le_of_arclength {X : Type*} (D : ExtMetric X) (P : ℝ → X)
    {T : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      D.len P s t = ENNReal.ofReal (t - s)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t) :
    D (P s, P t) ≤ ENNReal.ofReal (t - s) := by
  rw [← h s hs t ht hst]
  exact D.le_len P hst

/-- A finite metric path has the library's unit-speed arclength parametrization. -/
theorem arclength_parameterization {X : Type*} (D : ExtMetric X) (P : ℝ → X)
    {a b : ℝ} (hP : D.IsCurve P a b) (hL : D.len P a b < ∞) :
    HasUnitSpeedOn (lengthParam (D.pt ∘ P) a b) (Icc 0 (D.len P a b).toReal) ∧
      LipschitzOnWith 1 (lengthParam (D.pt ∘ P) a b) (Icc 0 (D.len P a b).toReal) :=
  ⟨hasUnitSpeedOn_lengthParam hP.1 hP.2 hL.ne,
    lipschitzOnWith_lengthParam hP.1 hP.2 hL.ne⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.cellCenter_dist_le
#print axioms PositiveQMetric.S14.arclength_parameterization

#print axioms PositiveQMetric.S14.len_comp_monotone
#print axioms PositiveQMetric.S14.RectArm.length_pos
