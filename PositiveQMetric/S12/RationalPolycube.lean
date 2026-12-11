import PositiveQMetric.S12.RationalCube
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.List.Chain

/-!
# Countable buffered rational polycubes

SV-12.1 of `blueprint/SV-12.md`; paper Proposition 12.11, (12.7),
text lines 2409–2438. The family is coded by finite sets of rational
coordinate cubes. Connectedness and endpoint membership are retained in
the buffer index. All topological properties refer to Euclidean space.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Relation

namespace PositiveQMetric

/-- Codes for all finite unions of rational coordinate cubes. -/
abbrev RationalPolycube (d : ℕ) := Finset (RationalCube d)

namespace RationalPolycube
variable {d : ℕ}

/-- The open finite union represented by a polycube code. -/
def openSet (V : RationalPolycube d) : Set (Space d) := ⋃ c ∈ V, c.openSet

theorem isOpen (V : RationalPolycube d) : IsOpen V.openSet :=
  isOpen_biUnion fun c _ => c.isOpen

theorem isCompact_closure (V : RationalPolycube d) : IsCompact (closure V.openSet) := by
  rw [openSet, V.closure_biUnion]
  exact V.isCompact_biUnion fun c _ => c.isCompact_closure

theorem isBounded (V : RationalPolycube d) : Bornology.IsBounded V.openSet :=
  V.isCompact_closure.isBounded.subset subset_closure

/-- Closure containment is checked cube by cube in the finite code. -/
theorem closure_subset {V : RationalPolycube d} {U : Set (Space d)}
    (hV : ∀ c ∈ V, closure c.openSet ⊆ U) : closure V.openSet ⊆ U := by
  rw [openSet, V.closure_biUnion]
  exact iUnion₂_subset hV

end RationalPolycube

/-- SV-12.1: the family of represented polycubical open sets is countable. -/
theorem countable_rationalPolycube_family (d : ℕ) :
    (range (RationalPolycube.openSet (d := d))).Countable := countable_range _

/-- The countable buffer index includes connectedness, both endpoints,
and closure containment in the target open set. -/
def BufferPolycube {d : ℕ} (U : Set (Space d)) (p q : Space d) :=
  {V : RationalPolycube d // IsConnected V.openSet ∧ p ∈ V.openSet ∧
    q ∈ V.openSet ∧ closure V.openSet ⊆ U}

instance {d : ℕ} (U : Set (Space d)) (p q : Space d) :
    Countable (BufferPolycube U p q) := by unfold BufferPolycube; infer_instance

/-- A compact connected set has a connected buffered rational polycube
neighborhood. This includes constant path images. -/
theorem exists_rationalPolycube_of_isCompact_isConnected {d : ℕ}
    {K U : Set (Space d)} (hK : IsCompact K) (hKc : IsConnected K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : RationalPolycube d, IsConnected V.openSet ∧ K ⊆ V.openSet ∧
      closure V.openSet ⊆ U := by
  classical
  let I := {c : RationalCube d // (K ∩ c.openSet).Nonempty ∧ closure c.openSet ⊆ U}
  have hcover : K ⊆ ⋃ c : I, c.1.openSet := by
    intro x hx
    obtain ⟨c, hxc, hcU⟩ := exists_rationalCube hU (hKU hx)
    exact mem_iUnion.mpr ⟨⟨c, ⟨⟨x, hx, hxc⟩, hcU⟩⟩, hxc⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun c : I => c.1.openSet)
    (fun c => c.1.isOpen) hcover
  let V : RationalPolycube d := s.image Subtype.val
  have hKV : K ⊆ V.openSet := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨c.1, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hxc⟩
  have hmeet : ∀ c ∈ V, (K ∩ c.openSet).Nonempty := by
    intro c hc
    obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hc
    exact c'.2.1
  have hVc : IsConnected V.openSet := by
    obtain ⟨x, hx⟩ := hKc.nonempty
    refine ⟨⟨x, hKV hx⟩, isPreconnected_of_forall x ?_⟩
    intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp hy
    refine ⟨K ∪ c.openSet, union_subset hKV (subset_biUnion_of_mem hc),
      Or.inl hx, Or.inr hyc, ?_⟩
    exact (hKc.union (hmeet c hc) c.isConnected).isPreconnected
  refine ⟨V, hVc, hKV, RationalPolycube.closure_subset ?_⟩
  intro c hc
  obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hc
  exact c'.2.2

/-- SV-12.1: a continuous path on `[0,1]` admits a connected rational
polycube buffer compactly contained in any open neighborhood of its image. -/
theorem exists_rationalPolycube_of_path {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) {P : unitInterval → Space d} (hP : Continuous P)
    (hPU : range P ⊆ U) :
    ∃ V : RationalPolycube d, IsConnected V.openSet ∧ range P ⊆ V.openSet ∧
      closure V.openSet ⊆ U :=
  exists_rationalPolycube_of_isCompact_isConnected (isCompact_range hP)
    (isConnected_range hP) hU hPU

/-- SV-12.1: any two points in a connected open set belong to one member
of the countable connected buffer family. -/
theorem nonempty_bufferPolycube {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d}
    (hx : x ∈ U) (hy : y ∈ U) : Nonempty (BufferPolycube U x y) := by
  have hpc := (hU.isConnected_iff_isPathConnected).mp hUc
  let γ : Path x y := (hpc.joinedIn x hx y hy).somePath
  obtain ⟨V, hVc, hPV, hVU⟩ := exists_rationalPolycube_of_path hU γ.continuous
    (fun z hz => by
      obtain ⟨t, rfl⟩ := hz
      exact (hpc.joinedIn x hx y hy).somePath_mem t)
  exact ⟨⟨V, hVc, hPV ⟨0, γ.source⟩, hPV ⟨1, γ.target⟩, hVU⟩⟩

/-- Rational cubes compactly contained in a specified domain. The index
remains countable for every domain, including a domain chosen afterwards. -/
def BufferedRationalCube {d : ℕ} (U : Set (Space d)) :=
  {c : RationalCube d // closure c.openSet ⊆ U}

instance {d : ℕ} (U : Set (Space d)) : Countable (BufferedRationalCube U) := by
  unfold BufferedRationalCube
  infer_instance

/-- SV-12.1: a connected open domain has a finite overlap chain of buffered
rational cubes between any two points. Reflexive transitive closure is the
finite-chain relation; its vertices already carry closure containment. -/
theorem exists_rationalCube_chain {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d}
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ a b : BufferedRationalCube U, x ∈ a.1.openSet ∧ y ∈ b.1.openSet ∧
      ReflTransGen (fun c c' : BufferedRationalCube U =>
        (c.1.openSet ∩ c'.1.openSet).Nonempty) a b := by
  obtain ⟨a, hxa, haU⟩ := exists_rationalCube hU hx
  obtain ⟨b, hyb, hbU⟩ := exists_rationalCube hU hy
  let a' : BufferedRationalCube U := ⟨a, haU⟩
  let b' : BufferedRationalCube U := ⟨b, hbU⟩
  have hcover : (⋃ c : BufferedRationalCube U, c.1.openSet) = U := by
    apply Subset.antisymm
    · exact iUnion_subset fun c => subset_closure.trans c.2
    · intro z hz
      obtain ⟨c, hzc, hcU⟩ := exists_rationalCube hU hz
      exact mem_iUnion.mpr ⟨⟨c, hcU⟩, hzc⟩
  have hconn : IsPreconnected (⋃ c : BufferedRationalCube U, c.1.openSet) := by
    rw [hcover]
    exact hUc.isPreconnected
  exact ⟨a', b', hxa, hyb,
    (hconn.transGen_of_iUnion (fun c => c.1.isOpen) a' b'
      ⟨x, hxa⟩ ⟨y, hyb⟩).to_reflTransGen⟩

/-- SV-12.1: the same finite chain as an actual nonempty list, explicitly
recording that every consecutive overlap is nonempty and open. -/
theorem exists_rationalCube_list_chain {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d}
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ (l : List (BufferedRationalCube U)) (hl : l ≠ []),
      x ∈ (l.head hl).1.openSet ∧ y ∈ (l.getLast hl).1.openSet ∧
      l.IsChain (fun c c' => (c.1.openSet ∩ c'.1.openSet).Nonempty ∧
        IsOpen (c.1.openSet ∩ c'.1.openSet)) := by
  obtain ⟨a, b, hxa, hyb, hab⟩ := exists_rationalCube_chain hU hUc hx hy
  obtain ⟨l, hl, hchain, hhead, hlast⟩ :=
    List.exists_isChain_ne_nil_of_relationReflTransGen hab
  refine ⟨l, hl, hhead ▸ hxa, hlast ▸ hyb, ?_⟩
  exact hchain.imp fun c c' h => ⟨h, c.1.isOpen.inter c'.1.isOpen⟩

/-- Every consecutive nonempty open cube overlap has a canonical rational
point available as a junction for the intrinsic concatenation argument. -/
theorem exists_rationalPoint_in_cube_overlap {d : ℕ} {c c' : RationalCube d}
    (h : (c.openSet ∩ c'.openSet).Nonempty) :
    ∃ q : Fin d → ℚ, HigherDimLFPP.ratPt q ∈ c.openSet ∧
      HigherDimLFPP.ratPt q ∈ c'.openSet :=
  HigherDimLFPP.denseRange_ratPt.exists_mem_open (c.isOpen.inter c'.isOpen) h

end PositiveQMetric
