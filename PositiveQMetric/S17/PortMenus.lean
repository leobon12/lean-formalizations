import PositiveQMetric.S17.ContactCharts
import PositiveQMetric.S17.Hyperspace
import PositiveQMetric.S17.NetworkRecovery
import PositiveQMetric.S16.PendantAccess
import PositiveQMetric.S12.WeightedTopology
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Finite rational exterior/interior port menus

SV-17.11, Lemma 13.23 (paper pp. 72–73, text lines 3844–3868).
The limiting pendant arcs are the already proved strict-side arcs of
SV-16.4. Only their whole rational-endpoint paths are recovered; a recovered
path is not asserted to be embedded or to have a unique boundary contact.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- A literal finite menu of rational pendant ports. Its representatives are
distinct points, its contact neighborhoods are disjoint, and each witness
contains actual rational ports, the simple strict-side arc, and its exterior
access. A specified open safe region records all fixed wall clearances. -/
structure FinitePortMenu {d : ℕ} (E : ExtMetric (Space d)) (V : RationalCube d)
    (U safe : Set (Space d)) (η : ℝ) where
  representatives : Finset (Space d)
  neighborhood : representatives → Set (Space d)
  neighborhood_open : ∀ i, IsOpen (neighborhood i)
  representative_mem : ∀ i, i.val ∈ neighborhood i
  neighborhood_subset : ∀ i, neighborhood i ⊆ U ∩ safe
  neighborhood_disjoint : Pairwise (fun i j => Disjoint (neighborhood i) (neighborhood j))
  port : ∀ i, S16PendantWitness E V i.val (neighborhood i) η

namespace FinitePortMenu
variable {d : ℕ} {E : ExtMetric (Space d)} {V : RationalCube d}
  {U safe : Set (Space d)} {η : ℝ}

/-- The source's fixed exterior rational point at one menu entry. -/
def exteriorPoint (M : FinitePortMenu E V U safe η) (i : M.representatives) : Space d :=
  HigherDimLFPP.ratPt (M.port i).q

/-- The limiting pendant has exactly one collector-boundary contact. -/
theorem pendant_boundary_image (M : FinitePortMenu E V U safe η) (i : M.representatives) :
    (E.val '' range (M.port i).pendant) ∩ frontier V.openSet =
      {HigherDimLFPP.ratPt (M.port i).y} := by
  ext z
  constructor
  · rintro ⟨⟨_, ⟨t, rfl⟩, rfl⟩, hz⟩
    rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
    · exact ((M.port i).pendant_exterior t ht (frontier_subset_closure hz)).elim
    · have heq : t = (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) := Subtype.ext ht
      simpa only [heq, mem_singleton_iff] using (M.port i).pendant_midpoint
    · have hznot : E.val ((M.port i).pendant t) ∉ V.openSet := by
        have := hz
        rw [V.isOpen.frontier_eq] at this
        exact this.2
      exact (hznot ((M.port i).pendant_interior t ht)).elim
  · intro hz
    rw [mem_singleton_iff] at hz
    subst z
    exact ⟨⟨_, ⟨⟨1 / 2, by constructor <;> norm_num⟩, rfl⟩,
      (M.port i).pendant_midpoint⟩, (M.port i).y_boundary⟩

/-- The limiting pendant images are disjoint, by their actual ambient
containment in the disjoint chosen contact neighborhoods. -/
theorem pendant_images_disjoint (M : FinitePortMenu E V U safe η) :
    Pairwise (fun i j => Disjoint (E.val '' range (M.port i).pendant)
      (E.val '' range (M.port j).pendant)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨t, rfl⟩, heq⟩
  exact Set.disjoint_left.mp (M.neighborhood_disjoint hij)
    ((M.port i).pendant_range s) (heq ▸ (M.port j).pendant_range t)

/-- Closed-exterior contact coverage uses the actual intrinsic path infimum. -/
def CoversContacts {A : Type*} (contact : A → Space d) (K : Set A)
    (M : FinitePortMenu E V U safe η) (budget : ℝ) : Prop :=
  ∀ z ∈ K, ∃ i : M.representatives,
    internalEDist (E.pt '' (V.openSetᶜ ∩ U)) (E.pt (contact z))
      (E.pt (M.exteriorPoint i)) < ENNReal.ofReal budget

end FinitePortMenu

end PositiveQMetric.S17
