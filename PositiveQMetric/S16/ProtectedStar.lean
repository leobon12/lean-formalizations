import PositiveQMetric.S16.PrivateAttachments

/-!
# SV-16.6: the protected star

Lemma 13.17, paper pp. 66–67, text lines 3562–3597. The private attachments of
SV-16.5 are joined to a rational hub by central wiring in the connected open
complement of the fixed forbidden set (all accesses, all attachments and the
protected-left portions `S i ([0, γ i])` of the marks). The growing central tree
is never added to the forbidden set. The result is a literal embedded finite
topological tree with a finite actual route budget, the protected incidence
(every other part of the tree misses each leaf's private part), short initial
leaf stubs of total original length below `κ`, and a compact central remainder
disjoint from all accesses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLFPP

/-- A one-point set is a finite topological tree (the point shape). -/
theorem s16_singleton_isFiniteTree {X : Type*} [TopologicalSpace X] (x : X) :
    Appendix.IsFiniteTopologicalTree ↥({x} : Set X) :=
  ⟨.point, ⟨@Homeomorph.homeomorphOfUnique _ Appendix.FiniteTreeShape.point.Realization _ _ _
    (inferInstanceAs (Unique Unit))⟩⟩

namespace S16JoiningArc
variable {X : Type*} {E : ExtMetric X}

/-- The image of an actual injective finite arc is a finite topological tree. -/
theorem isFiniteTree [TopologicalSpace X] [T2Space X] (a : S16JoiningArc E)
    (hEuclidean : Continuous E.val) : Appendix.IsFiniteTopologicalTree ↥a.carrier := by
  have h := s16_finiteTree_attach_arc {a.curve 0} (s16_singleton_isFiniteTree _)
    (a.continuousMap hEuclidean) (a.continuousMap_injective hEuclidean) rfl (by
      intro v hv
      have hv' : a.continuousMap hEuclidean v = a.continuousMap hEuclidean 0 := hv
      exact a.continuousMap_injective hEuclidean hv')
  have hset : ({a.curve 0} ∪ range (a.continuousMap hEuclidean) : Set X) = a.carrier := by
    rw [a.range_continuousMap hEuclidean]
    exact union_eq_right.mpr (singleton_subset_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  exact (congrArg (fun K : Set X => Appendix.IsFiniteTopologicalTree ↥K) hset).mp h

/-- Routes along an actual arc, at its own original length. -/
theorem carrierRoutes (a : S16JoiningArc E) :
    S16CarrierRoutes E a.carrier (E.len a.curve 0 1) :=
  s16_curve_carrier_routes E a.isCurve

end S16JoiningArc

/-- The literal forest component of a leaf: its full mark, its private bridge
and the retained terminal access stub `Fa i ([σ i, 1])`. -/
def S16LeafComponent {X : Type*} {E : ExtMetric X} {I : Type*}
    (S Fa e : I → S16JoiningArc E) (σ : I → ℝ) (i : I) : Set X :=
  (S i).carrier ∪ (e i).carrier ∪ (Fa i).curve '' Icc (σ i) 1

/-- The private part of a leaf: bridge, retained access stub and the
protected-left portion `S i ([0, γ i])` of its mark. -/
def S16LeafPrivate {X : Type*} {E : ExtMetric X} {I : Type*}
    (S Fa e : I → S16JoiningArc E) (σ γ : I → ℝ) (i : I) : Set X :=
  (e i).carrier ∪ (Fa i).curve '' Icc (σ i) 1 ∪ (S i).curve '' Icc 0 (γ i)

/-- The terminal access-stub arc `Fa ([σ,1])`, parametrized by the unit interval. -/
def S16JoiningArc.tailMap {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    (a : S16JoiningArc E) (hEuclidean : Continuous E.val) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) : C(unitInterval, X) :=
  ⟨fun v => a.curve (σ + (v : ℝ) * (1 - σ)),
    (hEuclidean.comp_continuousOn a.isCurve.2).comp_continuous
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) (by
        intro v
        constructor <;> nlinarith [v.2.1, v.2.2, hσ.1, hσ.2])⟩

theorem S16JoiningArc.tailMap_range {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    (a : S16JoiningArc E) (hEuclidean : Continuous E.val) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ1 : σ < 1) :
    range (a.tailMap hEuclidean hσ) = a.curve '' Icc σ 1 := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨σ + (v : ℝ) * (1 - σ), ⟨?_, ?_⟩, rfl⟩ <;> nlinarith [v.2.1, v.2.2]
  · rintro ⟨u, hu, rfl⟩
    have hpos : 0 < 1 - σ := by linarith
    refine ⟨⟨(u - σ) / (1 - σ), div_nonneg (by linarith [hu.1]) hpos.le,
      (div_le_one hpos).mpr (by linarith [hu.2])⟩, ?_⟩
    change a.curve (σ + (u - σ) / (1 - σ) * (1 - σ)) = a.curve u
    rw [div_mul_cancel₀ _ hpos.ne']
    ring_nf

theorem S16JoiningArc.tailMap_injective {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    (a : S16JoiningArc E) (hEuclidean : Continuous E.val) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ1 : σ < 1) :
    Function.Injective (a.tailMap hEuclidean hσ) := by
  intro v w hvw
  have hm (z : unitInterval) : σ + (z : ℝ) * (1 - σ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [z.2.1, z.2.2, hσ.1, hσ.2]
  have h := a.injective (hm v) (hm w) hvw
  apply Subtype.ext
  have hpos : 0 < 1 - σ := by linarith
  have : (v : ℝ) * (1 - σ) = (w : ℝ) * (1 - σ) := by linarith
  exact mul_right_cancel₀ hpos.ne' this

/-- A leaf component is a literal finite topological tree. -/
theorem s16_leafComponent_isFiniteTree {X : Type*} [TopologicalSpace X] [T2Space X]
    {E : ExtMetric X} (hEuclidean : Continuous E.val) (S e Fa : S16JoiningArc E)
    {θ σ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (he0 : e.curve 0 = S.curve θ) (he1 : e.curve 1 = Fa.curve σ)
    (heS : ∀ t ∈ Icc (0 : ℝ) 1, e.curve t ∈ S.carrier → t = 0)
    (heF : ∀ t ∈ Icc (0 : ℝ) 1, e.curve t ∈ Fa.carrier → t = 1)
    (hSF : Disjoint S.carrier Fa.carrier) :
    Appendix.IsFiniteTopologicalTree ↥(S.carrier ∪ e.carrier ∪ Fa.curve '' Icc σ 1) := by
  have h1 := s16_finiteTree_attach_arc S.carrier (S.isFiniteTree hEuclidean)
    (e.continuousMap hEuclidean) (e.continuousMap_injective hEuclidean)
    (show e.curve 0 ∈ S.carrier from he0 ▸ ⟨θ, hθ, rfl⟩) (by
      intro v hv
      exact Subtype.ext (heS v v.2 hv))
  rw [e.range_continuousMap hEuclidean] at h1
  rcases eq_or_lt_of_le hσ.2 with hσ1 | hσ1
  · subst hσ1
    have hset : (S.carrier ∪ e.carrier ∪ Fa.curve '' Icc 1 1 : Set X) =
        S.carrier ∪ e.carrier := by
      apply union_eq_left.mpr
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : u = 1 := le_antisymm hu.2 hu.1
      subst hu1
      exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, he1⟩
    exact (congrArg (fun K : Set X => Appendix.IsFiniteTopologicalTree ↥K) hset).mpr h1
  · have h2 := s16_finiteTree_attach_arc (S.carrier ∪ e.carrier) h1
      (Fa.tailMap hEuclidean hσ) (Fa.tailMap_injective hEuclidean hσ hσ1)
      (show Fa.curve (σ + (0 : ℝ) * (1 - σ)) ∈ S.carrier ∪ e.carrier by
        rw [zero_mul, add_zero, ← he1]
        exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (by
        intro v hv
        have hm : σ + (v : ℝ) * (1 - σ) ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [v.2.1, v.2.2, hσ.1, hσ.2]
        have hvF : Fa.tailMap hEuclidean hσ v ∈ Fa.carrier := ⟨_, hm, rfl⟩
        rcases hv with hvS | ⟨t, ht, hte⟩
        · exact (Set.disjoint_left.mp hSF hvS hvF).elim
        · have ht1 : t = 1 := heF t ht (hte ▸ hvF)
          subst ht1
          have hσeq := Fa.injective hm hσ (hte.symm.trans he1)
          apply Subtype.ext
          have hpos : 0 < 1 - σ := by linarith
          have : (v : ℝ) * (1 - σ) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hpos.ne')
    rwa [Fa.tailMap_range hEuclidean hσ hσ1] at h2

/-- Actual routes in a leaf component, at the sum of its three original lengths. -/
theorem s16_leafComponent_routes {X : Type*} {E : ExtMetric X}
    (S e Fa : S16JoiningArc E) {θ σ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (he0 : e.curve 0 = S.curve θ) (he1 : e.curve 1 = Fa.curve σ) :
    S16CarrierRoutes E (S.carrier ∪ e.carrier ∪ Fa.curve '' Icc σ 1)
      (E.len S.curve 0 1 + E.len e.curve 0 1 + E.len Fa.curve σ 1) := by
  have hSe := s16_union_carrier_routes E S.carrierRoutes e.carrierRoutes
    (show S.curve θ ∈ S.carrier from ⟨θ, hθ, rfl⟩)
    (show S.curve θ ∈ e.carrier from ⟨0, ⟨le_rfl, zero_le_one⟩, he0⟩)
  have hFt : S16CarrierRoutes E (Fa.curve '' Icc σ 1) (E.len Fa.curve σ 1) :=
    s16_curve_carrier_routes E ⟨hσ.2, Fa.isCurve.2.mono (Icc_subset_Icc hσ.1 le_rfl)⟩
  exact s16_union_carrier_routes E hSe hFt
    (show Fa.curve σ ∈ S.carrier ∪ e.carrier from Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, he1⟩)
    ⟨σ, ⟨le_rfl, hσ.2⟩, rfl⟩

/-- The initial leaf stub `K i` at the port: the retained access stub followed
by a short terminal piece `e i ([ς i, 1])` of the bridge, before every branch
and mark. -/
def S16LeafStub {X : Type*} {E : ExtMetric X} {I : Type*}
    (Fa e : I → S16JoiningArc E) (σ ς : I → ℝ) (i : I) : Set X :=
  (Fa i).curve '' Icc (σ i) 1 ∪ (e i).curve '' Icc (ς i) 1

/-- The compact central remainder after deleting the relative initial
portions of the leaf stubs. -/
def S16CentralRemainder {X : Type*} {E : ExtMetric X} {I : Type*}
    (S e : I → S16JoiningArc E) (ς : I → ℝ) (hub : X)
    (edges : List (S16JoiningArc E)) : Set X :=
  (⋃ i, ((S i).carrier ∪ (e i).curve '' Icc 0 (ς i))) ∪ ({hub} ∪ s16_arcListCarrier edges)

theorem s16_arcListCarrier_isCompact {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    (hEuclidean : Continuous E.val) (edges : List (S16JoiningArc E)) :
    IsCompact (s16_arcListCarrier edges) := by
  classical
  have h : s16_arcListCarrier edges = ⋃ e ∈ edges.toFinset, e.carrier := by
    ext x
    simp [s16_arcListCarrier]
  rw [h]
  exact edges.toFinset.isCompact_biUnion fun e _ => e.isCompact hEuclidean

/-- Membership in the complement of a `Fin 3 × I` obstacle family. -/
private theorem s16_mem_compl_three {X I : Type*} [Fintype I] (A₀ A₁ A₂ : I → Set X)
    (O' : Set X) (x : X) :
    x ∈ O' \ ⋃ k ∈ (Finset.univ : Finset (Fin 3 × I)), ![A₀ k.2, A₁ k.2, A₂ k.2] k.1 ↔
      x ∈ O' ∧ ∀ j, x ∉ A₀ j ∧ x ∉ A₁ j ∧ x ∉ A₂ j := by
  rw [Set.mem_sdiff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun j => ⟨fun hj => h ?_, fun hj => h ?_, fun hj => h ?_⟩⟩
    · exact mem_iUnion₂.mpr ⟨(0, j), Finset.mem_univ _, by simpa using hj⟩
    · exact mem_iUnion₂.mpr ⟨(1, j), Finset.mem_univ _, by simpa using hj⟩
    · exact mem_iUnion₂.mpr ⟨(2, j), Finset.mem_univ _, by simpa using hj⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun hmem => ?_⟩
    obtain ⟨⟨m, j⟩, -, hm⟩ := mem_iUnion₂.mp hmem
    fin_cases m
    · exact (h j).1 (by simpa using hm)
    · exact (h j).2.1 (by simpa using hm)
    · exact (h j).2.2 (by simpa using hm)

/-- Distinct leaf components are disjoint (from the SV-16.5 incidences). -/
theorem s16_leafComponent_disjoint {d : ℕ} {E : ExtMetric (Rd d)} {I : Type*}
    {O : Set (Rd d)} {S Fa : I → S16JoiningArc E} {α τ θ σ : I → ℝ}
    {e : I → S16JoiningArc E}
    (hprops : ∀ i, S16AttachmentProps O S Fa α τ θ σ e i)
    (hσ0 : ∀ i, 0 ≤ σ i)
    (hedisj : Pairwise (fun i j => Disjoint (e i).carrier (e j).carrier))
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier) {i j : I} (hij : i ≠ j) :
    Disjoint (S16LeafComponent S Fa e σ i) (S16LeafComponent S Fa e σ j) := by
  have hi := (hprops i).2.2.2.2.2.2.2.2.2 j (Ne.symm hij)
  have hj := (hprops j).2.2.2.2.2.2.2.2.2 i hij
  have hFi : (Fa i).curve '' Icc (σ i) 1 ⊆ (Fa i).carrier :=
    image_mono (Icc_subset_Icc (hσ0 i) le_rfl)
  have hFj : (Fa j).curve '' Icc (σ j) 1 ⊆ (Fa j).carrier :=
    image_mono (Icc_subset_Icc (hσ0 j) le_rfl)
  rw [Set.disjoint_left]
  rintro x ((hx | hx) | hx) ((hy | hy) | hy)
  · exact Set.disjoint_left.mp (hSS hij) hx hy
  · exact Set.disjoint_left.mp hj.1 hy hx
  · exact Set.disjoint_left.mp (hSF i j) hx (hFj hy)
  · exact Set.disjoint_left.mp hi.1 hx hy
  · exact Set.disjoint_left.mp (hedisj hij) hx hy
  · exact Set.disjoint_left.mp hi.2 hx (hFj hy)
  · exact Set.disjoint_left.mp (hSF j i) hy (hFi hx)
  · exact Set.disjoint_left.mp hj.2 hy (hFi hx)
  · exact Set.disjoint_left.mp (hFF hij) (hFi hx) (hFj hy)

/-- SV-16.6 (Lemma 13.17, text lines 3562–3597): the protected star. For
every stub budget `κ > 0` (chosen before the tree, as SV-16.8 requires) there
are the SV-16.5 attachments, a rational hub and a finite list of actual simple
finite `E` joining arcs such that `T = ⋃ leaf components ∪ {hub} ∪ arcs` is a
literal finite topological tree in `O`, with a finite actual route budget `LT`.
Protection: the hub and all joining arcs miss each leaf's private part
(bridge, retained access stub, and the protected-left portion `S i ([0, γ i])`
with `β i < γ i < 1`); together with the pairwise disjointness of SV-16.5 this
is the literal statement that every tree route from `p i` to the central part
traverses the middle `S i ([α i, β i])`. The initial leaf stubs have total
original length below `κ`, and the central remainder is compact and misses
every access arc. -/
theorem s16_protected_star {d : ℕ} (hd : 3 ≤ d)
    (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {O : Set (Rd d)} (hO : IsOpen O) (hOc : IsConnected O)
    {I : Type*} [Fintype I] [DecidableEq I]
    (S Fa : I → S16JoiningArc E) (α β : I → ℝ)
    (hαβ : ∀ i, 0 < α i ∧ α i < β i ∧ β i < 1)
    (p r : I → Fin d → ℚ) (hp : ∀ i, (Fa i).curve 1 = ratPt (p i))
    (hr : ∀ i, (S i).curve 1 = ratPt (r i))
    (hSO : ∀ i, (S i).carrier ⊆ O) (hpO : ∀ i, ratPt (p i) ∈ O)
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (τ θ σ γ ς : I → ℝ) (e : I → S16JoiningArc E) (hub : Rd d)
      (edges : List (S16JoiningArc E)) (T : Set (Rd d)) (LT : ℝ≥0∞),
      (∀ i, 0 < τ i ∧ τ i < 1 ∧ MapsTo (Fa i).curve (Icc (τ i) 1) O) ∧
      (∀ i, S16AttachmentProps O S Fa α τ θ σ e i) ∧
      Pairwise (fun i j => Disjoint (e i).carrier (e j).carrier) ∧
      (∀ i, β i < γ i ∧ γ i < 1) ∧
      T = (⋃ i, S16LeafComponent S Fa e σ i) ∪ ({hub} ∪ s16_arcListCarrier edges) ∧
      Appendix.IsFiniteTopologicalTree ↥T ∧ T ⊆ O ∧
      LT ≠ ∞ ∧ S16CarrierRoutes E T LT ∧
      (∀ i, Disjoint (S16LeafPrivate S Fa e σ γ i) ({hub} ∪ s16_arcListCarrier edges)) ∧
      (∀ i, 0 < ς i ∧ ς i < 1) ∧
      (∑ i, (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ς i) 1)) <
        ENNReal.ofReal κ ∧
      T = S16CentralRemainder S e ς hub edges ∪ ⋃ i, S16LeafStub Fa e σ ς i ∧
      IsCompact (S16CentralRemainder S e ς hub edges) ∧
      Disjoint (S16CentralRemainder S e ς hub edges) (⋃ i, (Fa i).carrier) := by
  classical
  obtain ⟨τ, θ, σ, e, hτ, hτsum, hprops, hedisj⟩ := s16_private_attachments hd E hEuclidean
    hbox hdense hO hOc S Fa α (fun i => ⟨(hαβ i).1, (hαβ i).2.1.trans (hαβ i).2.2⟩)
    p hp hSO hpO hSS hFF hSF hκ
  have hσmem (i : I) : σ i ∈ Icc (0 : ℝ) 1 :=
    ⟨((hτ i).1.trans (hprops i).2.2.1).le, (hprops i).2.2.2.1⟩
  have hθmem (i : I) : θ i ∈ Icc (0 : ℝ) 1 :=
    ⟨(hprops i).1.le, ((hprops i).2.1.trans ((hαβ i).2.1.trans (hαβ i).2.2)).le⟩
  let γ : I → ℝ := fun i => (β i + 1) / 2
  have hγ (i : I) : β i < γ i ∧ γ i < 1 := by
    constructor <;> (dsimp [γ]; linarith [(hαβ i).2.2])
  -- the fixed forbidden set for central wiring, and the full obstacle set for the hub
  let Acen : Fin 3 × I → Set (Rd d) := fun k =>
    ![(Fa k.2).carrier, (e k.2).carrier, (S k.2).curve '' Icc 0 (γ k.2)] k.1
  let Afull : Fin 3 × I → Set (Rd d) := fun k =>
    ![(Fa k.2).carrier, (e k.2).carrier, (S k.2).carrier] k.1
  have hAcen : ∀ k ∈ (Finset.univ : Finset (Fin 3 × I)),
      Appendix.IsEmbeddedIntervalSubset (Acen k) := by
    rintro ⟨m, j⟩ -
    fin_cases m
    · exact (Fa j).intervalObstacle hEuclidean le_rfl le_rfl
    · exact (e j).intervalObstacle hEuclidean le_rfl le_rfl
    · exact (S j).intervalObstacle hEuclidean le_rfl (hγ j).2.le
  have hAfull : ∀ k ∈ (Finset.univ : Finset (Fin 3 × I)),
      Appendix.IsEmbeddedIntervalSubset (Afull k) := by
    rintro ⟨m, j⟩ -
    fin_cases m
    · exact (Fa j).intervalObstacle hEuclidean le_rfl le_rfl
    · exact (e j).intervalObstacle hEuclidean le_rfl le_rfl
    · exact (S j).intervalObstacle hEuclidean le_rfl le_rfl
  obtain ⟨hGco, hGcc⟩ := finiteIntervalObstacle_complement_connected hd hO hOc
    Finset.univ Acen hAcen
  obtain ⟨hGfo, hGfc⟩ := finiteIntervalObstacle_complement_connected hd hO hOc
    Finset.univ Afull hAfull
  set Gc := O \ ⋃ k ∈ (Finset.univ : Finset (Fin 3 × I)), Acen k with hGcdef
  set Gf := O \ ⋃ k ∈ (Finset.univ : Finset (Fin 3 × I)), Afull k with hGfdef
  have hmemGc : ∀ x, x ∈ Gc ↔ x ∈ O ∧ ∀ j, x ∉ (Fa j).carrier ∧ x ∉ (e j).carrier ∧
      x ∉ (S j).curve '' Icc 0 (γ j) := fun x =>
    s16_mem_compl_three (fun j => (Fa j).carrier) (fun j => (e j).carrier)
      (fun j => (S j).curve '' Icc 0 (γ j)) O x
  have hmemGf : ∀ x, x ∈ Gf ↔ x ∈ O ∧ ∀ j, x ∉ (Fa j).carrier ∧ x ∉ (e j).carrier ∧
      x ∉ (S j).carrier := fun x =>
    s16_mem_compl_three (fun j => (Fa j).carrier) (fun j => (e j).carrier)
      (fun j => (S j).carrier) O x
  obtain ⟨_, ⟨h, rfl⟩, hhubGf⟩ := (dense_range_ratPt (d := d)).exists_mem_open hGfo hGfc.nonempty
  set hub : Rd d := ratPt h with hhubdef
  have hhubGf' := (hmemGf hub).mp hhubGf
  have hhubGc : hub ∈ Gc := (hmemGc hub).mpr ⟨hhubGf'.1, fun j =>
    ⟨(hhubGf'.2 j).1, (hhubGf'.2 j).2.1, fun hx =>
      (hhubGf'.2 j).2.2 (image_mono (Icc_subset_Icc le_rfl (hγ j).2.le) hx)⟩⟩
  -- right marked endpoints lie in the central complement
  have hS1Gc (i : I) : ratPt (r i) ∈ Gc := by
    rw [← hr i, hmemGc]
    have h1S : (S i).curve 1 ∈ (S i).carrier := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    refine ⟨hSO i h1S, fun j => ⟨Set.disjoint_left.mp (hSF i j) h1S, ?_, ?_⟩⟩
    · rintro ⟨t, ht, hte⟩
      by_cases hji : j = i
      · subst hji
        have ht0 := (hprops j).2.2.2.2.2.2.2.1 t ht (hte ▸ h1S)
        subst ht0
        have h := (S j).injective (hθmem j) ⟨zero_le_one, le_rfl⟩
          (((hprops j).2.2.2.2.1).symm.trans hte)
        linarith [(hprops j).2.1, (hαβ j).2.1, (hαβ j).2.2]
      · exact Set.disjoint_left.mp ((hprops j).2.2.2.2.2.2.2.2.2 i (Ne.symm hji)).1
          ⟨t, ht, hte⟩ h1S
    · rintro ⟨t, ht, hte⟩
      by_cases hji : j = i
      · subst hji
        have h := (S j).injective ⟨ht.1, ht.2.trans (hγ j).2.le⟩ ⟨zero_le_one, le_rfl⟩ hte
        linarith [ht.2, (hγ j).2]
      · exact Set.disjoint_left.mp (hSS hji) ⟨t, ⟨ht.1, ht.2.trans (hγ j).2.le⟩, hte⟩ h1S
  have hroutePath := fun i => s16_rational_rectifiable_connected E hbox hGco hGcc
    (hS1Gc i) hhubGc
  choose Pr hPrG hPrfin using hroutePath
  -- the forest
  let C : I → Set (Rd d) := S16LeafComponent S Fa e σ
  have hCtree (i : I) : Appendix.IsFiniteTopologicalTree ↥(C i) :=
    s16_leafComponent_isFiniteTree hEuclidean (S i) (e i) (Fa i) (hθmem i) (hσmem i)
      (hprops i).2.2.2.2.1 (hprops i).2.2.2.2.2.1 (hprops i).2.2.2.2.2.2.2.1
      (hprops i).2.2.2.2.2.2.2.2.1 (hSF i i)
  have hCdisj (i j : I) (hij : i ≠ j) : Disjoint (C i) (C j) :=
    s16_leafComponent_disjoint hprops (fun i => (hσmem i).1) hedisj hSS hFF hSF hij
  have hhubC (i : I) : hub ∉ C i := by
    rintro ((hx | hx) | hx)
    · exact (hhubGf'.2 i).2.2 hx
    · exact (hhubGf'.2 i).2.1 hx
    · exact (hhubGf'.2 i).1 (image_mono (Icc_subset_Icc (hσmem i).1 le_rfl) hx)
  let Fset : Finset (Set (Rd d)) := insert {hub} (Finset.univ.image C)
  have hFmem : ∀ A, A ∈ Fset ↔ A = {hub} ∨ ∃ i, C i = A := by
    intro A
    simp [Fset]
  have htree : ∀ A ∈ Fset, Appendix.IsFiniteTopologicalTree ↥A := by
    intro A hA
    rcases (hFmem A).mp hA with rfl | ⟨i, rfl⟩
    · exact s16_singleton_isFiniteTree hub
    · exact hCtree i
  have hpair : (Fset : Set (Set (Rd d))).Pairwise Disjoint := by
    intro A hA B hB hAB
    rcases (hFmem A).mp hA with rfl | ⟨i, rfl⟩ <;> rcases (hFmem B).mp hB with rfl | ⟨j, rfl⟩
    · exact (hAB rfl).elim
    · exact Set.disjoint_singleton_left.mpr (hhubC j)
    · exact Set.disjoint_singleton_right.mpr (hhubC i)
    · exact hCdisj i j (fun h => hAB (h ▸ rfl))
  have hHub : hub ∈ s16_forestCarrier Fset := ⟨{hub}, Finset.mem_insert_self _ _, rfl⟩
  have hroute : ∀ A ∈ Fset, ∃ P : ℝ → Rd d, E.IsCurve P 0 1 ∧ E.len P 0 1 ≠ ∞ ∧
      P 0 ∈ A ∧ P 1 = hub ∧ MapsTo P (Icc 0 1) Gc := by
    intro A hA
    rcases (hFmem A).mp hA with rfl | ⟨i, rfl⟩
    · refine ⟨fun t => E.val ((Path.refl (E.pt hub)).extend t),
        ⟨zero_le_one, (Path.refl (E.pt hub)).continuous_extend.continuousOn⟩, ?_,
        by simp, by simp, fun t _ => by simpa using hhubGc⟩
      change pathLength (Path.refl (E.pt hub)) ≠ ∞
      rw [pathLength_refl]
      exact ENNReal.zero_ne_top
    · refine ⟨fun t => E.val ((Pr i).extend t),
        ⟨zero_le_one, (Pr i).continuous_extend.continuousOn⟩, hPrfin i, ?_, by simp [hhubdef],
        fun t _ => hPrG i _⟩
      simp only [Path.extend_zero]
      exact Or.inl (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hr i⟩)
  let Lc : I → ℝ≥0∞ := fun i =>
    E.len (S i).curve 0 1 + E.len (e i).curve 0 1 + E.len (Fa i).curve (σ i) 1
  have hLc (i : I) : Lc i ≠ ∞ := by
    have hFσ : E.len (Fa i).curve (σ i) 1 ≠ ∞ := ne_top_of_le_ne_top (Fa i).finite
      (curveLength_mono _ (hσmem i).1 le_rfl)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨(S i).finite, (e i).finite⟩, hFσ⟩
  let Λ : ℝ≥0∞ := ∑ i, Lc i
  have hΛ : Λ ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => hLc i
  have hroutes : ∀ A ∈ Fset, S16CarrierRoutes E A Λ := by
    intro A hA
    rcases (hFmem A).mp hA with rfl | ⟨i, rfl⟩
    · exact s16_carrierRoutes_mono (s16_singleton_carrier_routes E hub) bot_le
    · exact s16_carrierRoutes_mono (s16_leafComponent_routes (S i) (e i) (Fa i) (hθmem i)
        (hσmem i) (hprops i).2.2.2.2.1 (hprops i).2.2.2.2.2.1)
        (Finset.single_le_sum (f := Lc) (fun _ _ => zero_le) (Finset.mem_univ i))
  obtain ⟨T, hTtree, edges, hTeq, hedgesGc, LT, hLT, hTroutes⟩ :=
    s16_connect_finite_forest_routes E hEuclidean Gc hub Fset htree hpair hHub hroute
      Λ hΛ hroutes
  have hforest : s16_forestCarrier Fset = (⋃ i, C i) ∪ {hub} := by
    ext x
    constructor
    · rintro ⟨A, hA, hxA⟩
      rcases (hFmem A).mp hA with rfl | ⟨i, rfl⟩
      · exact Or.inr hxA
      · exact Or.inl (mem_iUnion.mpr ⟨i, hxA⟩)
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact ⟨C i, (hFmem _).mpr (Or.inr ⟨i, rfl⟩), hi⟩
      · exact ⟨{hub}, Finset.mem_insert_self _ _, hx⟩
  have hTeq' : T = (⋃ i, S16LeafComponent S Fa e σ i) ∪ ({hub} ∪ s16_arcListCarrier edges) := by
    rw [hTeq, hforest, union_assoc]
  have hedgesGc' : s16_arcListCarrier edges ⊆ Gc := s16_arcListCarrier_subset edges hedgesGc
  have hCO (i : I) : C i ⊆ O := by
    rintro x ((hx | hx) | ⟨u, hu, rfl⟩)
    · exact hSO i hx
    · exact (hprops i).2.2.2.2.2.2.1 hx
    · exact (hτ i).2.2 ⟨((hprops i).2.2.1).le.trans hu.1, hu.2⟩
  have hTO : T ⊆ O := by
    rw [hTeq']
    rintro x (hx | hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hCO i hi
    · rw [mem_singleton_iff.mp hx]; exact hhubGf'.1
    · exact ((hmemGc x).mp (hedgesGc' hx)).1
  have hprivate (i : I) : Disjoint (S16LeafPrivate S Fa e σ γ i)
      ({hub} ∪ s16_arcListCarrier edges) := by
    rw [Set.disjoint_left]
    intro x hx hxo
    rcases hxo with hxh | hxe
    · rw [mem_singleton_iff.mp hxh] at hx
      rcases hx with (hx | hx) | hx
      · exact (hhubGf'.2 i).2.1 hx
      · exact (hhubGf'.2 i).1 (image_mono (Icc_subset_Icc (hσmem i).1 le_rfl) hx)
      · exact (hhubGf'.2 i).2.2 (image_mono (Icc_subset_Icc le_rfl (hγ i).2.le) hx)
    · have hxG := ((hmemGc x).mp (hedgesGc' hxe)).2 i
      rcases hx with (hx | hx) | hx
      · exact hxG.2.1 hx
      · exact hxG.1 (image_mono (Icc_subset_Icc (hσmem i).1 le_rfl) hx)
      · exact hxG.2.2 hx
  -- short terminal pieces of the bridges
  set η : ℝ := κ / (2 * ((Fintype.card I : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hstub := fun i => s16_exists_short_terminal_stub E (e i).curve (e i).isCurve
    (e i).finite hη
  choose ς hς0 hς1 hςlen using hstub
  have hsumF : (∑ i, E.len (Fa i).curve (σ i) 1) < ENNReal.ofReal (κ / 2) :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
      curveLength_mono _ ((hprops i).2.2.1).le le_rfl) hτsum
  have hsume : (∑ i, E.len (e i).curve (ς i) 1) < ENNReal.ofReal (κ / 2) := by
    calc (∑ i, E.len (e i).curve (ς i) 1) ≤ ∑ _i : I, ENNReal.ofReal η :=
          Finset.sum_le_sum fun i _ => (hςlen i).le
      _ = ENNReal.ofReal ((Fintype.card I : ℝ) * η) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal (κ / 2) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), hηdef]
          have hc : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hsum : (∑ i, (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ς i) 1)) <
      ENNReal.ofReal κ := by
    rw [Finset.sum_add_distrib]
    calc _ < ENNReal.ofReal (κ / 2) + ENNReal.ofReal (κ / 2) := ENNReal.add_lt_add hsumF hsume
      _ = ENNReal.ofReal κ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  have hsplit (i : I) : (e i).carrier =
      (e i).curve '' Icc 0 (ς i) ∪ (e i).curve '' Icc (ς i) 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc (hς0 i).le (hς1 i).le]
    rfl
  have hTcentral : T = S16CentralRemainder S e ς hub edges ∪ ⋃ i, S16LeafStub Fa e σ ς i := by
    rw [hTeq']
    ext x
    simp only [S16CentralRemainder, S16LeafStub, S16LeafComponent, mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, (hx | hx) | hx⟩ | hx)
      · exact Or.inl (Or.inl ⟨i, Or.inl hx⟩)
      · rw [hsplit i] at hx
        rcases hx with hx | hx
        · exact Or.inl (Or.inl ⟨i, Or.inr hx⟩)
        · exact Or.inr ⟨i, Or.inr hx⟩
      · exact Or.inr ⟨i, Or.inl hx⟩
      · exact Or.inl (Or.inr hx)
    · rintro ((⟨i, hx | hx⟩ | hx) | ⟨i, hx | hx⟩)
      · exact Or.inl ⟨i, Or.inl (Or.inl hx)⟩
      · exact Or.inl ⟨i, Or.inl (Or.inr (image_mono (Icc_subset_Icc le_rfl (hς1 i).le) hx))⟩
      · exact Or.inr hx
      · exact Or.inl ⟨i, Or.inr hx⟩
      · exact Or.inl ⟨i, Or.inl (Or.inr (image_mono (Icc_subset_Icc (hς0 i).le le_rfl) hx))⟩
  have hcentralCompact : IsCompact (S16CentralRemainder S e ς hub edges) := by
    refine (isCompact_iUnion fun i => ((S i).isCompact hEuclidean).union ?_).union
      (isCompact_singleton.union (s16_arcListCarrier_isCompact hEuclidean edges))
    exact isCompact_Icc.image_of_continuousOn
      ((hEuclidean.comp_continuousOn (e i).isCurve.2).mono (Icc_subset_Icc le_rfl (hς1 i).le))
  have hcentralF : Disjoint (S16CentralRemainder S e ς hub edges) (⋃ i, (Fa i).carrier) := by
    rw [Set.disjoint_left]
    intro x hx hxF
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxF
    rcases hx with hx | hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases hi with hi | ⟨t, ht, rfl⟩
      · exact Set.disjoint_left.mp (hSF i j) hi hj
      · by_cases hij : i = j
        · subst hij
          have ht1 := (hprops i).2.2.2.2.2.2.2.2.1 t ⟨ht.1, ht.2.trans (hς1 i).le⟩ hj
          linarith [ht.2, hς1 i]
        · exact Set.disjoint_left.mp ((hprops i).2.2.2.2.2.2.2.2.2 j (Ne.symm hij)).2
            ⟨t, ⟨ht.1, ht.2.trans (hς1 i).le⟩, rfl⟩ hj
    · rw [mem_singleton_iff.mp hx] at hj
      exact (hhubGf'.2 j).1 hj
    · exact ((hmemGc x).mp (hedgesGc' hx)).2 j |>.1 hj
  exact ⟨τ, θ, σ, γ, ς, e, hub, edges, T, LT, hτ, hprops, hedisj, hγ, hTeq', hTtree, hTO,
    hLT, hTroutes, hprivate, fun i => ⟨hς0 i, hς1 i⟩, hsum, hTcentral, hcentralCompact,
    hcentralF⟩

end PositiveQMetric
