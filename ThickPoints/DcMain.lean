import ThickPoints.DcDefs
import ThickPoints.DbDefs

/-!
# C5: proofs, from C3 and C4

The set is split by the number of rational coordinates. `ratSet x` is the set of the rational coordinates of `x`.
The points with exactly `i < k` rational coordinates form a countable union of relatively closed sets
`{x_I = q, the other coordinates irrational}` on which the rational boxes are clopen; the points with at least `k`
rational coordinates lie in the countably many slices. These are `k + 1` zero-dimensional pieces.
-/

open Set Topology TopologicalSpace

namespace ThickPoints.Dc

universe u

/-- The words of zero-dimensionality pass to subspaces. -/
theorem smallInd_of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsInducing f) (h : HasSmallInductiveDimensionLT Y 1) : HasSmallInductiveDimensionLT X 1 := by
  rw [hasSmallInductiveDimensionLT_one_iff] at h ⊢
  refine (hf.isTopologicalBasis h).of_isOpen_of_subset (fun _ hU => hU.isOpen) ?_
  rintro _ ⟨U, hU, rfl⟩
  exact IsClopen.preimage hU hf.continuous

theorem smallInd_of_compact {E : Type*} [TopologicalSpace E] [T2Space E] {K : Set E} (hK : IsCompact K)
    (ht : IsTotallyDisconnected K) : HasSmallInductiveDimensionLT K 1 := by
  have := isCompact_iff_compactSpace.1 hK
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 ht
  exact hasSmallInductiveDimensionLT_one_iff.2 isTopologicalBasis_isClopen

/-- C3 for a countable index type; the pieces are closed and have a basis of clopen sets. -/
theorem dim_zero_of_countable (h3 : Db.StC3.{u}) (hb : Db.StClopenBasis.{u}) {Y : Type u} [MetricSpace Y] [SecondCountableTopology Y] {ι : Type*}
    [Countable ι] {A : ι → Set Y} (hA : ∀ i, IsClosed (A i))
    (h0 : ∀ i, HasSmallInductiveDimensionLT (A i) 1) (hY : ⋃ i, A i = univ) : coveringDim Y ≤ 0 := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (Option ι)
  let B : Option ι → Set Y := fun o => o.elim ∅ A
  refine h3 Y (fun n => B (g n)) (fun n => ?_) (fun n => hb _ (hasSmallInductiveDimensionLT_one_iff.1 ?_)) ?_
  · cases h : g n with
    | none => exact isClosed_empty
    | some i => exact hA i
  · cases h : g n with
    | none => exact (inferInstance : HasSmallInductiveDimensionLT (∅ : Set Y) 1)
    | some i => exact h0 i
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hY ▸ mem_univ y)
    obtain ⟨n, hn⟩ := hg (some i)
    exact mem_iUnion.2 ⟨n, by rw [hn]; exact hi⟩

/-- A space which embeds in a countable union of compact totally disconnected sets. -/
theorem dim_zero_of_compacts (h3 : Db.StC3.{u}) (hb : Db.StClopenBasis.{u}) {Y : Type u} {E : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace E] [T2Space E] {f : Y → E} (hf : IsInducing f) {ι : Type*} [Countable ι] {K : ι → Set E}
    (hK : ∀ i, IsCompact (K i) ∧ IsTotallyDisconnected (K i)) (hY : ∀ y, ∃ i, f y ∈ K i) :
    coveringDim Y ≤ 0 := by
  refine dim_zero_of_countable h3 hb (A := fun i => f ⁻¹' K i) (fun i => (hK i).1.isClosed.preimage hf.continuous)
    (fun i => ?_) (eq_univ_of_forall fun y => mem_iUnion.2 (hY y))
  have h : IsInducing (fun y : f ⁻¹' K i => (⟨f y, y.2⟩ : K i)) :=
    (hf.comp IsInducing.subtypeVal).codRestrict fun y => y.2
  exact smallInd_of_isInducing h (smallInd_of_compact (hK i).1 (hK i).2)

section
variable {d : ℕ}

open Classical in
/-- The rational coordinates of a point. -/
noncomputable def ratSet (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter fun i => ∃ q : ℚ, x i = q

theorem mem_ratSet {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} : i ∈ ratSet x ↔ ∃ q : ℚ, x i = q := by
  simp [ratSet]

/-- The values of the rational coordinates. -/
theorem exists_rat_values (x : EuclideanSpace ℝ (Fin d)) : ∃ q : Fin d → ℚ, ∀ i ∈ ratSet x, x i = q i := by
  have : ∀ i, ∃ q : ℚ, i ∈ ratSet x → x i = q := fun i => by
    by_cases h : i ∈ ratSet x
    · obtain ⟨q, hq⟩ := mem_ratSet.1 h; exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using this
  exact ⟨q, hq⟩

/-- Where the coordinates in `I` are fixed and the others are irrational, the rational boxes are a clopen basis. -/
theorem smallInd_irrational {Z : Type*} [TopologicalSpace Z] {f : Z → EuclideanSpace ℝ (Fin d)}
    (hf : IsInducing f) {I : Finset (Fin d)} {q : Fin d → ℚ} (h1 : ∀ z, ∀ i ∈ I, f z i = q i)
    (h2 : ∀ z, ∀ i ∉ I, ∀ r : ℚ, f z i ≠ r) : HasSmallInductiveDimensionLT Z 1 := by
  have hc : ∀ i, Continuous fun z => f z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf.continuous
  refine hasSmallInductiveDimensionLT_one_iff.2
    (isTopologicalBasis_of_isOpen_of_nhds (fun U hU => hU.isOpen) fun z U hz hU => ?_)
  have hg : IsInducing fun z => (fun i => f z i) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isInducing.comp hf
  obtain ⟨W, hW, rfl⟩ := hg.isOpen_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hz
  have ha : ∀ i, ∃ a : ℚ, f z i - ε < a ∧ (a : ℝ) < f z i := fun i => exists_rat_btwn (by linarith)
  have hb : ∀ i, ∃ b : ℚ, f z i < b ∧ (b : ℝ) < f z i + ε := fun i => exists_rat_btwn (by linarith)
  choose a ha using ha
  choose b hb using hb
  have hIoo : ∀ i ∉ I, (fun z => f z i) ⁻¹' Icc (a i : ℝ) (b i) = (fun z => f z i) ⁻¹' Ioo (a i : ℝ) (b i) := by
    intro i hi
    ext w
    simp only [mem_preimage, mem_Icc, mem_Ioo]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (h2 w i hi _).symm, lt_of_le_of_ne h.2 (h2 w i hi _)⟩,
      fun h => ⟨h.1.le, h.2.le⟩⟩
  refine ⟨⋂ i ∈ Iᶜ, (fun z => f z i) ⁻¹' Ioo (a i : ℝ) (b i), ?_, ?_, ?_⟩
  · refine isClopen_biInter_finset fun i hi => ⟨?_, isOpen_Ioo.preimage (hc i)⟩
    rw [← hIoo i (Finset.mem_compl.1 hi)]
    exact isClosed_Icc.preimage (hc i)
  · exact mem_iInter₂.2 fun i _ => ⟨(ha i).2, (hb i).1⟩
  · intro w hw
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases hi : i ∈ I
    · change dist (f w i) (f z i) < ε
      rw [h1 w i hi, h1 z i hi, dist_self]; exact hε
    · have := mem_iInter₂.1 hw i (Finset.mem_compl.2 hi)
      simp only [mem_preimage, mem_Ioo] at this
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(ha i).1, (hb i).2]

/-- The points with a fixed number of rational coordinates. -/
theorem dim_zero_of_card_eq (h3 : Db.StC3.{u}) (hb : Db.StClopenBasis.{u}) {Y : Type u} [MetricSpace Y] [SecondCountableTopology Y]
    {f : Y → EuclideanSpace ℝ (Fin d)} (hf : IsInducing f) {k : ℕ} (hk : ∀ y, (ratSet (f y)).card = k) :
    coveringDim Y ≤ 0 := by
  let ι := {I : Finset (Fin d) // I.card = k} × (Fin d → ℚ)
  have hc : ∀ i, Continuous fun y => f y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf.continuous
  refine dim_zero_of_countable h3 hb (ι := ι) (A := fun p => {y | ∀ i ∈ p.1.1, f y i = p.2 i}) (fun p => ?_)
    (fun p => ?_) (eq_univ_of_forall fun y => ?_)
  · simp only [ofPred_forall]
    exact isClosed_biInter fun i _ => isClosed_eq (hc i) continuous_const
  · refine smallInd_irrational (I := p.1.1) (q := p.2) (hf.comp IsInducing.subtypeVal) (fun z => z.2) ?_
    intro z i hi r hr
    have hsub : p.1.1 ⊆ ratSet (f z) := fun i hi => mem_ratSet.2 ⟨_, z.2 i hi⟩
    have := Finset.eq_of_subset_of_card_le hsub (by rw [hk, p.1.2])
    exact hi (this ▸ mem_ratSet.2 ⟨r, hr⟩)
  · obtain ⟨q, hq⟩ := exists_rat_values (f y)
    exact mem_iUnion.2 ⟨(⟨ratSet (f y), hk y⟩, q), hq⟩

/-- The points with at least `k` rational coordinates. -/
theorem dim_zero_of_le_card (h3 : Db.StC3.{u}) (hb : Db.StClopenBasis.{u}) {Y : Type u} [MetricSpace Y] [SecondCountableTopology Y]
    {f : Y → EuclideanSpace ℝ (Fin d)} (hf : IsInducing f) {k : ℕ} (hk : ∀ y, k ≤ (ratSet (f y)).card)
    (hS : ∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = k → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ range f ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n) :
    coveringDim Y ≤ 0 := by
  choose K hK hKS using hS
  refine dim_zero_of_compacts h3 hb hf (ι := ({I : Finset (Fin d) // I.card = k} × (Fin d → ℚ)) × ℕ)
    (K := fun p => K p.1.1.1 p.1.2 p.1.1.2 p.2) (fun p => hK _ _ _ _) fun y => ?_
  obtain ⟨q, hq⟩ := exists_rat_values (f y)
  obtain ⟨I, hI, hIk⟩ := Finset.exists_subset_card_eq (hk y)
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hKS I q hIk ⟨mem_range_self y, fun i hi => hq i (hI hi)⟩)
  exact ⟨((⟨I, hIk⟩, q), n), hn⟩

/-- **C5 for a space embedded in `ℝ^d`**, with the codimension `k` of the slices; no relation of `k` and `d`. -/
theorem coveringDim_le_of_isInducing (h3 : Db.StC3.{u}) (hb : Db.StClopenBasis.{u}) (h4 : Db.StC4.{u}) {X : Type u} [MetricSpace X]
    {f : X → EuclideanSpace ℝ (Fin d)} (hf : IsInducing f) (k : ℕ)
    (hS : ∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = k → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ range f ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n) :
    coveringDim X ≤ k := by
  have : SecondCountableTopology X := hf.secondCountableTopology
  refine h4 X k (fun i : Fin (k + 1) => {x | min (ratSet (f x)).card k = i})
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨_, Nat.lt_succ_of_le (min_le_right _ _)⟩, rfl⟩) fun i => ?_
  have hi := hf.comp (IsInducing.subtypeVal (t := {x | min (ratSet (f x)).card k = i}))
  rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with h | h
  · refine dim_zero_of_card_eq h3 hb hi (k := i) fun y => ?_
    have := y.2
    simp only [mem_ofPred_eq] at this
    simp only [Function.comp]
    omega
  · refine dim_zero_of_le_card h3 hb hi (k := k) (fun y => ?_) fun I q hI => ?_
    · have := y.2
      simp only [mem_ofPred_eq] at this
      simp only [Function.comp]
      omega
    · obtain ⟨K, a, b⟩ := hS I q hI
      exact ⟨K, a, (inter_subset_inter_left _ (range_comp_subset_range _ _)).trans b⟩

end

/-! ### The statements, from C3 and C4 -/

section
variable (h3 : Db.StC3.{0}) (hb : Db.StClopenBasis.{0}) (h4 : Db.StC4.{0})
include h3 hb h4

/-- C5 for sets, with the codimension `k` of the slices. The hypothesis is only about `T` itself. -/
theorem slices_of (k : ℕ) {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : ∀ (I : Finset (Fin d)) (q : Fin d → ℚ), I.card = k → ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ IsTotallyDisconnected (K n)) ∧ T ∩ {x | ∀ i ∈ I, x i = q i} ⊆ ⋃ n, K n) :
    coveringDim T ≤ k :=
  coveringDim_le_of_isInducing h3 hb h4 (f := ((↑) : T → EuclideanSpace ℝ (Fin d))) IsInducing.subtypeVal k
    (by simpa only [Subtype.range_coe] using hT)

theorem stSlices_of : StSlices := by
  intro d j _ S hS T hTS
  refine slices_of h3 hb h4 (d - j) fun I q hI => ?_
  obtain ⟨K, a, b⟩ := hS I q hI
  exact ⟨K, a, (inter_subset_inter_left _ hTS).trans b⟩

theorem stSlicesTwo_of : StSlicesTwo := fun hd _ hS _ hT => stSlices_of h3 hb h4 hd hS hT

omit h4 in
theorem stCountableUnion_of : StCountableUnion := by
  intro d K hK T hT
  exact dim_zero_of_compacts h3 hb (f := ((↑) : T → EuclideanSpace ℝ (Fin d))) IsInducing.subtypeVal hK
    fun y => mem_iUnion.1 (hT y.2)

end

/-! ### Parametrized planes -/

section
variable {d j : ℕ} (e : Fin j ↪ Fin d) (q : Fin d → ℚ)

theorem planeMap_apply (u : EuclideanSpace ℝ (Fin j)) (k : Fin j) : planeMap e q u (e k) = u k :=
  e.injective.extend_apply (fun k => u k) (fun i => (q i : ℝ)) k

theorem planeMap_apply_of_notMem (u : EuclideanSpace ℝ (Fin j)) {i : Fin d} (hi : i ∉ range e) :
    planeMap e q u i = q i :=
  Function.extend_apply' (fun k => u k) (fun i => (q i : ℝ)) i hi

theorem planeMap_injective : Function.Injective (planeMap e q) := by
  intro u v h
  ext k
  rw [← planeMap_apply e q u k, h, planeMap_apply]

theorem continuous_planeMap : Continuous (planeMap e q) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases hi : i ∈ range e
  · obtain ⟨k, rfl⟩ := hi
    simp only [e.injective.extend_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  · simpa only [Function.extend_apply' _ _ _ hi] using continuous_const

/-- Injective continuous images of compact totally disconnected sets are again so. -/
theorem image_compact_td {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {g : X → Y}
    (hg : Continuous g) (hi : Function.Injective g) {K : Set X} (hK : IsCompact K)
    (ht : IsTotallyDisconnected K) : IsCompact (g '' K) ∧ IsTotallyDisconnected (g '' K) := by
  refine ⟨hK.image hg, ?_⟩
  have := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding fun x : K => g x :=
    (hg.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)
  have hr : g '' K = range fun x : K => g x := by rw [image_eq_range]
  rw [hr]
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 ht
  exact hemb.isEmbedding.isTotallyDisconnected_range.2 this

theorem stPlanes_of (h3 : Db.StC3.{0}) (hb : Db.StClopenBasis.{0}) (h4 : Db.StC4.{0}) : StPlanes := by
  intro d j hj S hS T hTS
  refine stSlices_of h3 hb h4 hj (fun I q hI => ?_) hTS
  have hcard : (Iᶜ).card = j := by rw [Finset.card_compl, Fintype.card_fin]; omega
  let e : Fin j ↪ Fin d := ((Iᶜ).orderEmbOfFin hcard).toEmbedding
  have he : range e = ((Iᶜ : Finset (Fin d)) : Set (Fin d)) := Finset.range_orderEmbOfFin _ hcard
  obtain ⟨K, hK, hKS⟩ := hS e q
  refine ⟨fun n => planeMap e q '' K n,
    fun n => image_compact_td (continuous_planeMap e q) (planeMap_injective e q) (hK n).1 (hK n).2, ?_⟩
  rintro x ⟨hxS, hx⟩
  let u : EuclideanSpace ℝ (Fin j) := WithLp.toLp 2 fun k => x (e k)
  have hu : planeMap e q u = x := by
    ext i
    by_cases hi : i ∈ range e
    · obtain ⟨k, rfl⟩ := hi
      exact planeMap_apply e q u k
    · rw [planeMap_apply_of_notMem e q u hi]
      rw [he, Finset.mem_coe, Finset.mem_compl, not_not] at hi
      exact (hx i hi).symm
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hKS (show u ∈ planeMap e q ⁻¹' S by rw [mem_preimage, hu]; exact hxS))
  exact mem_iUnion.2 ⟨n, u, hn, hu⟩

end

end ThickPoints.Dc
