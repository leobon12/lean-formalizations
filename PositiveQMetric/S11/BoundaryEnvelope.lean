import PositiveQMetric.S12.RationalCube
import PositiveQMetric.Appendix.A34
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The literal boundary envelope

SV-11.6 and the deterministic envelope part of SV-11.7; paper (12.3) and
Proposition 12.3, text lines 2233–2257. The boundary array is the scalar array
retained in SV-11.2. These helpers precede the triangle inequality: no metric
structure on the envelope is assumed or installed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal

namespace PositiveQMetric

/-- The countable supremum in (12.3), using the shared rational-cube carrier. -/
def boundaryEnvelope {d : ℕ} (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (x y : Space d) : ℝ≥0∞ :=
  ⨆ (V : RationalCube d) (W : RationalCube d) (_ : Disjoint V.openSet W.openSet)
    (_ : x ∈ V.openSet) (_ : y ∈ W.openSet), b V W

theorem le_boundaryEnvelope {d : ℕ}
    (b : RationalCube d → RationalCube d → ℝ≥0∞) {V W : RationalCube d}
    (hVW : Disjoint V.openSet W.openSet) {x y : Space d}
    (hx : x ∈ V.openSet) (hy : y ∈ W.openSet) :
    b V W ≤ boundaryEnvelope b x y :=
  le_iSup_of_le V <| le_iSup_of_le W <| le_iSup_of_le hVW <|
    le_iSup_of_le hx <| le_iSup_of_le hy le_rfl

/-- The empty index set on the diagonal gives zero, as required in (12.3). -/
@[simp] theorem boundaryEnvelope_self {d : ℕ}
    (b : RationalCube d → RationalCube d → ℝ≥0∞) (x : Space d) :
    boundaryEnvelope b x x = 0 := by
  apply le_zero_iff.mp
  refine iSup_le fun V => iSup_le fun W => iSup_le fun hVW =>
    iSup_le fun hx => iSup_le fun hy => ?_
  exact (Set.disjoint_left.mp hVW hx hy).elim

theorem boundaryEnvelope_comm {d : ℕ}
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hb : ∀ V W, b V W = b W V) (x y : Space d) :
    boundaryEnvelope b x y = boundaryEnvelope b y x := by
  have h : ∀ x y, boundaryEnvelope b x y ≤ boundaryEnvelope b y x := by
    intro x y
    refine iSup_le fun V => iSup_le fun W => iSup_le fun hVW =>
      iSup_le fun hx => iSup_le fun hy => ?_
    rw [hb V W]
    exact le_boundaryEnvelope b hVW.symm hy hx
  exact (h x y).antisymm (h y x)

/-- The open-product envelope is jointly lower semicontinuous. -/
theorem lowerSemicontinuous_boundaryEnvelope {d : ℕ}
    (b : RationalCube d → RationalCube d → ℝ≥0∞) :
    LowerSemicontinuous (fun xy : Space d × Space d => boundaryEnvelope b xy.1 xy.2) := by
  intro xy a ha
  simp only [boundaryEnvelope, lt_iSup_iff] at ha
  obtain ⟨V, W, hVW, hx, hy, hab⟩ := ha
  filter_upwards [(V.isOpen.prod W.isOpen).mem_nhds (show xy ∈ V.openSet ×ˢ W.openSet
    from ⟨hx, hy⟩)] with p hp
  exact hab.trans_le (le_boundaryEnvelope b hVW hp.1 hp.2)

/-- Scalar joint measurability follows from lower semicontinuity. Random-element
measurability in the epigraph space is a separate assertion of SV-11.7. -/
theorem measurable_boundaryEnvelope {d : ℕ}
    (b : RationalCube d → RationalCube d → ℝ≥0∞) :
    Measurable (fun xy : Space d × Space d => boundaryEnvelope b xy.1 xy.2) :=
  (lowerSemicontinuous_boundaryEnvelope b).measurable

/-- Distinct points have rational cube neighborhoods with disjoint closures. -/
theorem exists_disjoint_rationalCube_pair {d : ℕ} {x y : Space d} (hxy : x ≠ y) :
    ∃ V W : RationalCube d, x ∈ V.openSet ∧ y ∈ W.openSet ∧
      Disjoint (closure V.openSet) (closure W.openSet) := by
  have hδ : 0 < dist x y / 3 := div_pos (dist_pos.mpr hxy) (by norm_num)
  obtain ⟨V, hxV, hV⟩ := exists_rationalCube isOpen_ball (mem_ball_self hδ : x ∈ ball x _)
  obtain ⟨W, hyW, hW⟩ := exists_rationalCube isOpen_ball (mem_ball_self hδ : y ∈ ball y _)
  refine ⟨V, W, hxV, hyW, Set.disjoint_left.mpr fun z hzV hzW => ?_⟩
  have hxz := hV hzV
  have hyz := hW hzW
  have ht := dist_triangle x z y
  rw [mem_ball, dist_comm z x] at hxz
  rw [mem_ball] at hyz
  linarith

/-- Positivity uses only the positive boundary coordinates for separated cubes. -/
theorem boundaryEnvelope_pos {d : ℕ}
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hb : ∀ V W, Disjoint (closure V.openSet) (closure W.openSet) → 0 < b V W)
    {x y : Space d} (hxy : x ≠ y) : 0 < boundaryEnvelope b x y := by
  obtain ⟨V, W, hx, hy, hVW⟩ := exists_disjoint_rationalCube_pair hxy
  exact (hb V W hVW).trans_le
    (le_boundaryEnvelope b (hVW.mono subset_closure subset_closure) hx hy)

/-- The version of (12.3) with disjoint closures has the same supremum.
The sole array inequality here is the nesting inequality of SV-11.5. -/
theorem boundaryEnvelope_eq_disjointClosure {d : ℕ}
    (b : RationalCube d → RationalCube d → ℝ≥0∞)
    (hnest : ∀ V W V' W', Disjoint V.openSet W.openSet →
      closure V'.openSet ⊆ V.openSet → closure W'.openSet ⊆ W.openSet →
      b V W ≤ b V' W') (x y : Space d) :
    boundaryEnvelope b x y =
      ⨆ (V : RationalCube d) (W : RationalCube d) (_ : Disjoint (closure V.openSet) (closure W.openSet))
        (_ : x ∈ V.openSet) (_ : y ∈ W.openSet), b V W := by
  apply le_antisymm
  · refine iSup_le fun V => iSup_le fun W => iSup_le fun hVW =>
      iSup_le fun hx => iSup_le fun hy => ?_
    obtain ⟨V', hx', hV'⟩ := exists_rationalCube V.isOpen hx
    obtain ⟨W', hy', hW'⟩ := exists_rationalCube W.isOpen hy
    exact (hnest V W V' W' hVW hV' hW').trans
      (le_iSup_of_le V' <| le_iSup_of_le W' <|
        le_iSup_of_le (hVW.mono hV' hW') <| le_iSup_of_le hx' <|
          le_iSup_of_le hy' le_rfl)
  · refine iSup_le fun V => iSup_le fun W => iSup_le fun hVW =>
      iSup_le fun hx => iSup_le fun hy => ?_
    exact le_boundaryEnvelope b (hVW.mono subset_closure subset_closure) hx hy

end PositiveQMetric

#print axioms PositiveQMetric.lowerSemicontinuous_boundaryEnvelope
#print axioms PositiveQMetric.boundaryEnvelope_pos
#print axioms PositiveQMetric.boundaryEnvelope_eq_disjointClosure
