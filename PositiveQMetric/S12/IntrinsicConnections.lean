import PositiveQMetric.S12.RationalPolycube
import PositiveQMetric.S12.Inputs
import PositiveQMetric.S12.IntrinsicCompact
import PositiveQMetric.Metric.Internal

/-!
# Finite rational intrinsic connections

SV-12.2, Proposition 12.11, paper pp. 45–46, text lines 2410–2446.
The finite overlap argument is deterministic on the single enhanced event.
All distances are the actual intrinsic metric from the shared vocabulary.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Relation
open scoped ENNReal

namespace PositiveQMetric

/-- A finite overlap chain of rational cubes propagates finite rational
intrinsic connections, without any event indexed by the ambient open set. -/
theorem intrinsic_rational_lt_top_of_cube_connections {d : ℕ}
    (D : ExtMetric (Space d))
    (hcube : ∀ (c : RationalCube d) (p q : Fin d → ℚ)
      (hp : HigherDimLFPP.ratPt p ∈ c.openSet)
      (hq : HigherDimLFPP.ratPt q ∈ c.openSet),
      D.internal (closure c.openSet)
        (⟨HigherDimLFPP.ratPt p, subset_closure hp⟩,
         ⟨HigherDimLFPP.ratPt q, subset_closure hq⟩) < ⊤)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    (p q : Fin d → ℚ) (hp : HigherDimLFPP.ratPt p ∈ U)
    (hq : HigherDimLFPP.ratPt q ∈ U) :
    D.internal U (⟨HigherDimLFPP.ratPt p, hp⟩,
      ⟨HigherDimLFPP.ratPt q, hq⟩) < ⊤ := by
  obtain ⟨a, b, hpa, hqb, hab⟩ := exists_rationalCube_chain hU hUc hp hq
  have hlocal : ∀ (c : BufferedRationalCube U) (p q : Fin d → ℚ)
      (hp : HigherDimLFPP.ratPt p ∈ c.1.openSet)
      (hq : HigherDimLFPP.ratPt q ∈ c.1.openSet),
      D.internal U (⟨HigherDimLFPP.ratPt p, c.2 (subset_closure hp)⟩,
        ⟨HigherDimLFPP.ratPt q, c.2 (subset_closure hq)⟩) < ⊤ := by
    intro c p q hp hq
    exact (D.internal_anti c.2 _ _).trans_lt (hcube c.1 p q hp hq)
  have hchain : ∀ (c c' : BufferedRationalCube U),
      ReflTransGen (fun a b : BufferedRationalCube U =>
        (a.1.openSet ∩ b.1.openSet).Nonempty) c c' →
      ∀ (p q : Fin d → ℚ) (hp : HigherDimLFPP.ratPt p ∈ c.1.openSet)
        (hq : HigherDimLFPP.ratPt q ∈ c'.1.openSet),
      D.internal U (⟨HigherDimLFPP.ratPt p, c.2 (subset_closure hp)⟩,
        ⟨HigherDimLFPP.ratPt q, c'.2 (subset_closure hq)⟩) < ⊤ := by
    intro c c' hcc
    induction hcc with
    | refl => exact hlocal c
    | @tail c' c'' hcc hover ih =>
      intro p q hp hq
      obtain ⟨r, hrc', hrc''⟩ := exists_rationalPoint_in_cube_overlap hover
      exact (D.internal_triangle U _ ⟨HigherDimLFPP.ratPt r,
        c'.2 (subset_closure hrc')⟩ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ih p r hp hrc', hlocal c'' r q hrc'' hq⟩)
  exact hchain a b hab p q hpa hqb

/-- Local intrinsic rational density extends rational finiteness to every
pair of nonsingular points in a connected open domain. -/
theorem intrinsic_lt_top_of_rational_connections {d : ℕ}
    (D : ExtMetric (Space d))
    (hdensity : ∀ (U : Set (Space d)), IsOpen U → ∀ (x : Space d) (hx : x ∈ U),
      D.Nonsingular x → ∀ η : ℝ, 0 < η → ∃ (q : Fin d → ℚ)
        (hq : HigherDimLFPP.ratPt q ∈ U),
        D.internal U (⟨x, hx⟩, ⟨HigherDimLFPP.ratPt q, hq⟩) < ENNReal.ofReal η)
    {U : Set (Space d)} (hU : IsOpen U)
    (hrat : ∀ (p q : Fin d → ℚ) (hp : HigherDimLFPP.ratPt p ∈ U)
      (hq : HigherDimLFPP.ratPt q ∈ U),
      D.internal U (⟨HigherDimLFPP.ratPt p, hp⟩,
        ⟨HigherDimLFPP.ratPt q, hq⟩) < ⊤)
    (x y : U) (hx : D.Nonsingular x) (hy : D.Nonsingular y) :
    D.internal U (x, y) < ⊤ := by
  obtain ⟨p, hp, hxp⟩ := hdensity U hU x x.2 hx 1 zero_lt_one
  obtain ⟨q, hq, hyq⟩ := hdensity U hU y y.2 hy 1 zero_lt_one
  have hxp' : D.internal U (x, ⟨HigherDimLFPP.ratPt p, hp⟩) < ⊤ :=
    hxp.trans_le le_top
  have hyq' : D.internal U (⟨HigherDimLFPP.ratPt q, hq⟩, y) < ⊤ := by
    rw [D.internal_comm]
    exact hyq.trans_le le_top
  exact (D.internal_triangle U x ⟨HigherDimLFPP.ratPt p, hp⟩ y).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hxp',
      (D.internal_triangle U ⟨HigherDimLFPP.ratPt p, hp⟩
        ⟨HigherDimLFPP.ratPt q, hq⟩ y).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hrat p q hp hq, hyq'⟩)⟩)

/-- SV-12.2: all rational points of every connected open domain have finite
actual intrinsic distance, using only the retained countable cube coordinates. -/
theorem intrinsic_rational_lt_top {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hcoordinate : FiniteRationalCubeCoordinateInput Dn)
    (hextract : CompactPathExtractionInput Dn D)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    (p q : Fin d → ℚ) (hp : HigherDimLFPP.ratPt p ∈ U)
    (hq : HigherDimLFPP.ratPt q ∈ U) :
    D.internal U (⟨HigherDimLFPP.ratPt p, hp⟩,
      ⟨HigherDimLFPP.ratPt q, hq⟩) < ⊤ :=
  intrinsic_rational_lt_top_of_cube_connections D
    (intrinsic_closedCube_lt_top Dn D hcoordinate hextract) hU hUc p q hp hq

/-- SV-12.2: the nonsingular points of every connected open domain belong
to a single finite component for the actual intrinsic metric. -/
theorem intrinsic_lt_top_of_nonsingular {d : ℕ}
    (Dn : ℕ → ExtMetric (Space d)) (D : ExtMetric (Space d))
    (hcoordinate : FiniteRationalCubeCoordinateInput Dn)
    (hextract : CompactPathExtractionInput Dn D)
    (hdensity : LocalIntrinsicRationalDensityInput D)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    (x y : U) (hx : D.Nonsingular x) (hy : D.Nonsingular y) :
    D.internal U (x, y) < ⊤ :=
  intrinsic_lt_top_of_rational_connections D hdensity hU
    (intrinsic_rational_lt_top Dn D hcoordinate hextract hU hUc) x y hx hy

end PositiveQMetric

#print axioms PositiveQMetric.intrinsic_rational_lt_top
#print axioms PositiveQMetric.intrinsic_lt_top_of_nonsingular
