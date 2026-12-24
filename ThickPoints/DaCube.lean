import ThickPoints.DaDefs

/-!
# C2: the closed `k`-cube has covering dimension at least `k` (Lebesgue)

Cover the cube by the `2^k` sets `{x : 0 < x_i if σ_i, x_i < 1 if not σ_i}`; none of them meets two opposite
faces. Let `𝒱` be an open refinement of order at most `k`, `φ_V` a subordinate partition of unity, and `p_V`
the point of `{0,1}^k` whose `i`-th coordinate is `1` iff `V` meets `{x_i = 1}`. The map `f = ∑ φ_V p_V`
satisfies the hypotheses of Poincaré–Miranda, so `f(cube)` contains the open cube. But `f(x)` lies in the affine
span of at most `k` of the points `p_V`, and finitely many proper affine subspaces have measure zero.
-/

open Set MeasureTheory
open ConformalDimension.Brouwer

namespace ThickPoints.Da

/-- At most `k` points do not span `ℝ^k` affinely. -/
theorem affineSpan_ne_top {k : ℕ} {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin k)) (s : Finset ι)
    (hs : s.card ≤ k) : affineSpan ℝ (p '' (s : Set ι)) ≠ ⊤ := by
  classical
  intro htop
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.coe_empty, image_empty, AffineSubspace.span_empty] at htop
    exact AffineSubspace.bot_ne_top ℝ _ _ htop
  · obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
    have h1 := finrank_vectorSpan_image_finset_le ℝ p s hm
    rw [Finset.coe_image, ← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin] at h1
    omega

/-- The core: no finite open cover of the cube of order at most `k` is subordinate to the cover by the sets which
miss, for every `i`, one of the two faces `{x_i = 0}`, `{x_i = 1}`. -/
theorem false_of_cover {k : ℕ} (𝒱 : Set (Set (unitCube (Fin k)))) (hfin : 𝒱.Finite)
    (ho : ∀ V ∈ 𝒱, IsOpen V) (hc : ⋃₀ 𝒱 = univ)
    (hf : ∀ V ∈ 𝒱, ∀ i, (∀ x ∈ V, (x : EuclideanSpace ℝ (Fin k)) i ≠ 0) ∨
      ∀ x ∈ V, (x : EuclideanSpace ℝ (Fin k)) i ≠ 1)
    (hord : ∀ x, {V ∈ 𝒱 | x ∈ V}.encard ≤ k) : False := by
  classical
  have : Fintype 𝒱 := hfin.fintype
  have : CompactSpace (unitCube (Fin k)) := isCompact_iff_compactSpace.1 isCompact_unitCube
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_univ (X := unitCube (Fin k)))
    (fun V : 𝒱 => (V : Set (unitCube (Fin k)))) (fun V => ho V V.2)
    (by rw [← sUnion_eq_iUnion, hc])
  have hmem : ∀ V x, φ V x ≠ 0 → x ∈ (V : Set (unitCube (Fin k))) := fun V x h =>
    hφ V (subset_tsupport _ h)
  have hsum : ∀ x, ∑ V, φ V x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact φ.sum_eq_one (mem_univ x)
  let p : 𝒱 → EuclideanSpace ℝ (Fin k) := fun V => WithLp.toLp 2 fun i =>
    if ∃ x ∈ (V : Set (unitCube (Fin k))), (x : EuclideanSpace ℝ (Fin k)) i = 1 then 1 else 0
  let g : unitCube (Fin k) → EuclideanSpace ℝ (Fin k) := fun x => ∑ V, φ V x • p V
  have hg : Continuous g := continuous_finsetSum _ fun V _ => (φ V).continuous.smul continuous_const
  have hgi : ∀ x i, g x i = ∑ V, φ V x * p V i := fun x i => by simp [g]
  let F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun x =>
    if h : x ∈ unitCube (Fin k) then g ⟨x, h⟩ else 0
  have hF : ∀ x : unitCube (Fin k), F x = g x := fun x => by simp only [F, x.2, dite_true]
  have hFc : ContinuousOn F (unitCube (Fin k)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr fun x => (hF x).symm
  have key := openUnitCube_subset_image hFc
    (fun x hx i hxi => by
      rw [hF ⟨x, hx⟩, hgi]
      refine Finset.sum_eq_zero fun V _ => ?_
      by_cases h : φ V ⟨x, hx⟩ = 0
      · rw [h, zero_mul]
      · have hV : ¬ ∃ y ∈ (V : Set (unitCube (Fin k))), (y : EuclideanSpace ℝ (Fin k)) i = 1 := by
          rintro ⟨y, hy, hy1⟩
          rcases hf V V.2 i with h' | h'
          · exact h' _ (hmem V _ h) hxi
          · exact h' y hy hy1
        simp only [p, hV, ite_false, mul_zero])
    (fun x hx i hxi => by
      rw [hF ⟨x, hx⟩, hgi, ← hsum ⟨x, hx⟩]
      refine Finset.sum_congr rfl fun V _ => ?_
      by_cases h : φ V ⟨x, hx⟩ = 0
      · rw [h, zero_mul]
      · have hV : ∃ y ∈ (V : Set (unitCube (Fin k))), (y : EuclideanSpace ℝ (Fin k)) i = 1 :=
          ⟨_, hmem V _ h, hxi⟩
        simp only [p, hV, ite_true, mul_one])
  -- the image lies in finitely many proper affine subspaces
  have hcover : openUnitCube (Fin k) ⊆ ⋃ s ∈ {s : Finset 𝒱 | s.card ≤ k},
      (affineSpan ℝ (p '' (s : Set 𝒱)) : Set (EuclideanSpace ℝ (Fin k))) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := key hy
    rw [hF ⟨x, hx⟩]
    set z : unitCube (Fin k) := ⟨x, hx⟩
    let s : Finset 𝒱 := Finset.univ.filter fun V => φ V z ≠ 0
    have hs : s.card ≤ k := by
      have h1 : ((s.image Subtype.val : Finset (Set (unitCube (Fin k)))) :
          Set (Set (unitCube (Fin k)))) ⊆ {V ∈ 𝒱 | z ∈ V} := by
        intro V hV
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hV)
        exact ⟨W.2, hmem W z (Finset.mem_filter.1 hW).2⟩
      have h2 := (encard_le_encard h1).trans (hord z)
      rw [encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ Subtype.val_injective] at h2
      exact_mod_cast h2
    refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
    have h1 : g z = ∑ V ∈ s, φ V z • p V :=
      (Finset.sum_filter_of_ne (p := fun V => φ V z ≠ 0) fun V _ h h0 => h (by
        rw [h0, zero_smul])).symm
    have h2 : ∑ V ∈ s, φ V z = 1 :=
      (Finset.sum_filter_of_ne (p := fun V => φ V z ≠ 0) fun V _ h => h).trans (hsum z)
    rw [h1]
    exact (AffineSubspace.convex _).sum_mem (fun V _ => φ.nonneg V z) h2
      fun V hV => subset_affineSpan ℝ _ (mem_image_of_mem p hV)
  have h0 : volume (openUnitCube (Fin k)) = 0 := by
    refine measure_mono_null hcover ((measure_biUnion_null_iff (toFinite _).countable).2 ?_)
    exact fun s hs => Measure.addHaar_affineSubspace _ _ (affineSpan_ne_top p s hs)
  exact (isOpen_openUnitCube.measure_pos volume openUnitCube_nonempty).ne' h0

/-- **C2, Lebesgue's covering theorem.** The closed `k`-cube has covering dimension at least `k`. -/
theorem le_coveringDim_unitCube (k : ℕ) : (k : WithBot ℕ∞) ≤ coveringDim (unitCube (Fin k)) := by
  classical
  rcases k with _ | n
  · exact coveringDim_nonneg_iff.2 ⟨⟨0, zero_mem_unitCube⟩⟩
  by_contra hlt
  have hle : coveringDim (unitCube (Fin (n + 1))) ≤ n := by
    rw [not_le, Nat.cast_add, Nat.cast_one] at hlt
    exact ENat.WithBot.lt_add_one_iff.1 hlt
  let U : (Fin (n + 1) → Bool) → Set (unitCube (Fin (n + 1))) := fun σ =>
    {x | ∀ i, if σ i then (x : EuclideanSpace ℝ (Fin (n + 1))) i ≠ 0
      else (x : EuclideanSpace ℝ (Fin (n + 1))) i ≠ 1}
  have hUo : ∀ σ, IsOpen (U σ) := fun σ => by
    have : U σ = ⋂ i, {x : unitCube (Fin (n + 1)) | if σ i then (x : EuclideanSpace ℝ (Fin (n + 1))) i ≠ 0
      else (x : EuclideanSpace ℝ (Fin (n + 1))) i ≠ 1} := by
      ext x; simp only [U, mem_iInter, mem_ofPred_eq]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    have hc : Continuous fun x : unitCube (Fin (n + 1)) =>
      (x : EuclideanSpace ℝ (Fin (n + 1))) i := (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    cases σ i
    · simpa using isOpen_ne_fun hc continuous_const
    · simpa using isOpen_ne_fun hc continuous_const
  obtain ⟨𝒱, h1, h2, h3, h4, h5⟩ := coveringDim_le_natCast_iff.1 hle (range U) (finite_range U)
    (by rintro _ ⟨σ, rfl⟩; exact hUo σ) (by
      refine eq_univ_of_forall fun x => ⟨U fun i => decide ((x : EuclideanSpace ℝ (Fin (n + 1))) i ≠ 0),
        ⟨_, rfl⟩, fun i => ?_⟩
      by_cases h : (x : EuclideanSpace ℝ (Fin (n + 1))) i = 0 <;> simp [h])
  refine false_of_cover 𝒱 h1 h2 h3 (fun V hV i => ?_) (fun x => by exact_mod_cast h5 x)
  obtain ⟨_, ⟨σ, rfl⟩, hVU⟩ := h4 V hV
  cases h : σ i
  · exact Or.inr fun x hx => by simpa [h] using hVU hx i
  · exact Or.inl fun x hx => by simpa [h] using hVU hx i

theorem stCube : StCube := le_coveringDim_unitCube

end ThickPoints.Da
