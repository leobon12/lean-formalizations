import NonposCharge.Proofs.S08OccSeg

/-!
# Proposition 8.2 (`prop:occupation`), part 2: the excision (Step 3)

`AnnGood ξ f z w ρ` is the property of the field `f` in the annulus `{w < |x - z|_∞ < 4w}` which Step 2 gives: a connected graph `G₀` in the annulus to which every path across
`{2w ≤ |x - z|_∞ ≤ 3w}` can be attached, all at cost at most `ρ` times the length of the path. `surgery`: the part of a graph in `C°_{2w}(z)` can be removed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (IsPcwC1Path)
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

/-! ### A segment without a convex open set -/

theorem segU_segment_diff {U : Set (Space d)} (hU : Convex ℝ U) (hUo : IsOpen U) (p q : Space d) : SegU (segment ℝ p q \ U) := by
  by_cases h0 : (segment ℝ p q ∩ U).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h0
    rw [h0.sdiff_eq_left]; exact segU_segment p q
  set lm : ℝ →ᵃ[ℝ] Space d := AffineMap.lineMap p q with hlm
  have hlmc : Continuous lm := AffineMap.lineMap_continuous
  have hseg : segment ℝ p q = lm '' Icc 0 1 := segment_eq_image_lineMap ℝ p q
  obtain ⟨u, hu, huU⟩ := h0
  rw [hseg] at hu
  obtain ⟨t₀, ht₀, rfl⟩ := hu
  have hbet : ∀ {r s t : ℝ}, lm r ∈ U → lm t ∈ U → s ∈ uIcc r t → lm s ∈ U := fun {r s t} hr ht hs => by
    have h1 : lm s ∈ segment ℝ (lm r) (lm t) := by
      rw [← image_segment, segment_eq_uIcc]; exact mem_image_of_mem _ hs
    exact hU.segment_subset hr ht h1
  have part : ∀ a b : ℝ, Icc a b ⊆ Icc 0 1 → (t₀ = a ∨ t₀ = b) → SegU (lm '' Icc a b \ U) := by
    intro a b hab hend
    rcases (lm '' Icc a b \ U).eq_empty_or_nonempty with h | h
    · rw [h]; exact SegU.empty
    have e1 : lm '' Icc a b \ U = lm '' (Icc a b ∩ {t | lm t ∉ U}) := by
      ext x
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ⟨ht, hx⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hx⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hx⟩
    have hconv : Convex ℝ (lm '' Icc a b \ U) := by
      rw [e1]
      refine Convex.affine_image lm (OrdConnected.convex ⟨?_⟩)
      rintro r ⟨hr, hrU⟩ t ⟨ht, htU⟩ s hs
      refine ⟨⟨hr.1.trans hs.1, hs.2.trans ht.2⟩, fun hsU => ?_⟩
      rcases hend with rfl | rfl
      · exact hrU (hbet huU hsU (by rw [uIcc_of_le (hr.1.trans hs.1)]; exact ⟨hr.1, hs.1⟩))
      · exact htU (hbet hsU huU (by rw [uIcc_of_le (hs.2.trans ht.2)]; exact ⟨hs.2, ht.2⟩))
    obtain ⟨v, v', hv⟩ := exists_eq_segment (a := p) (b := q) (s := lm '' Icc a b \ U) (by rw [hseg]; exact sdiff_subset.trans (image_mono hab)) h
      ((isCompact_Icc.image hlmc).diff hUo) hconv
    rw [hv]; exact segU_segment v v'
  rw [hseg, ← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2, image_union, union_sdiff_distrib]
  exact (part 0 t₀ (Icc_subset_Icc_right ht₀.2) (Or.inr rfl)).union (part t₀ 1 (Icc_subset_Icc_left ht₀.1) (Or.inl rfl))

theorem SegU.diff {A U : Set (Space d)} (hA : SegU A) (hU : Convex ℝ U) (hUo : IsOpen U) : SegU (A \ U) := by
  obtain ⟨F, rfl⟩ := hA
  have e1 : (⋃ e ∈ F, segment ℝ e.1 e.2) \ U = ⋃ e ∈ F, segment ℝ e.1 e.2 \ U := by ext x; simp only [Set.mem_sdiff, mem_iUnion, exists_prop]; tauto
  rw [e1]
  exact SegU.biUnion F fun e _ => segU_segment_diff hU hUo e.1 e.2

/-! ### Components -/

theorem segment_subset_comp {F : Finset (Space d × Space d)} {y x : Space d} {e : Space d × Space d} (he : e ∈ F)
    (hx : x ∈ connectedComponentIn (⋃ e ∈ F, segment ℝ e.1 e.2) y) (hxe : x ∈ segment ℝ e.1 e.2) :
    segment ℝ e.1 e.2 ⊆ connectedComponentIn (⋃ e ∈ F, segment ℝ e.1 e.2) y := by
  rw [connectedComponentIn_eq hx]
  exact (convex_segment _ _).isPreconnected.subset_connectedComponentIn hxe (subset_biUnion_of_mem (u := fun e : Space d × Space d => segment ℝ e.1 e.2) he)

theorem segU_comp {R : Set (Space d)} (hR : SegU R) (y : Space d) : SegU (connectedComponentIn R y) := by
  classical
  obtain ⟨F, rfl⟩ := hR
  refine ⟨F.filter fun e => e.1 ∈ connectedComponentIn (⋃ e ∈ F, segment ℝ e.1 e.2) y, Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun e he => ?_)⟩
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hx)
    exact mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, segment_subset_comp he hx hxe (left_mem_segment ℝ _ _)⟩, hxe⟩
  · rw [Finset.mem_filter] at he
    exact segment_subset_comp he.1 he.2 (left_mem_segment ℝ _ _)

/-- Every component of `G \ C°_r(z)` meets `C_r(z)`, if `G` is connected and meets `C°_r(z)`. -/
theorem comp_meets {G : Set (Space d)} (hG : IsPreconnected G) (hGs : SegU G) {z x₀ y : Space d} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ G) (hx₀' : supD z x₀ < r)
    (hy : y ∈ G \ obox z r) : ∃ p ∈ connectedComponentIn (G \ obox z r) y, supD z p ≤ r := by
  classical
  by_contra hcon
  push Not at hcon
  have hR : SegU (G \ obox z r) := hGs.diff (HigherDimLFPP.DGZ.convex_obox z r) (HigherDimLFPP.DGZ.isOpen_obox z r)
  have hKc := (segU_comp hR y).isClosed
  obtain ⟨F, hF⟩ := hR
  rw [hF] at hcon hKc hy
  set K := connectedComponentIn (⋃ e ∈ F, segment ℝ e.1 e.2) y with hK
  have hBc : IsClosed ({x | supD z x ≤ r} ∪ ⋃ e ∈ F.filter fun e => e.1 ∉ K, segment ℝ e.1 e.2) :=
    (isClosed_le (continuous_supD z) continuous_const).union ((F.filter _).isCompact_biUnion fun _ _ => isCompact_segment' _ _).isClosed
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hG _ _ hKc hBc (fun x hx => by
      by_cases h : supD z x ≤ r
      · exact Or.inr (Or.inl h)
      · have hxR : x ∈ G \ obox z r := ⟨hx, fun h' => h ((supD_lt_iff hr).2 h').le⟩
        rw [hF] at hxR
        obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hxR
        by_cases heK : e.1 ∈ K
        · exact Or.inl (segment_subset_comp he heK (left_mem_segment ℝ _ _) hxe)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, heK⟩, hxe⟩)))
    ⟨y, (hF ▸ hy : y ∈ G \ obox z r).1, mem_connectedComponentIn hy⟩ ⟨x₀, hx₀, Or.inl hx₀'.le⟩
  rcases hx2 with h | h
  · exact absurd h (not_le.2 (hcon x hx1))
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 h
    rw [Finset.mem_filter] at he
    exact he.2 (segment_subset_comp he.1 hx1 hxe (left_mem_segment ℝ _ _))

/-! ### Good annuli -/

/-- `{w < |x - z|_∞ < 4w}` -/
def ann (z : Space d) (w : ℝ) : Set (Space d) := {x | w < supD z x ∧ supD z x < 4 * w}

theorem measurableSet_ann (z : Space d) (w : ℝ) : MeasurableSet (ann z w) :=
  ((isOpen_lt continuous_const (continuous_supD z)).inter (isOpen_lt (continuous_supD z) continuous_const)).measurableSet

/-- The property of a good annulus which is used in Step 3. -/
def AnnGood (ξ : ℝ) (f : Space d → ℝ) (z : Space d) (w ρ : ℝ) : Prop :=
  ∃ G₀ : Set (Space d), IsConnected G₀ ∧ SegU G₀ ∧ G₀ ⊆ ann z w ∧ ∀ (Q : ℝ → Space d) (q q' : Space d), IsPcwC1Path Q q q' →
    MapsTo Q (Icc 0 1) (shl z (2 * w) (3 * w)) → supD z q = 2 * w → supD z q' = 3 * w →
      eLen ξ f G₀ ≤ ENNReal.ofReal ρ * weightedLength ξ f Q ∧
      ∃ A : Set (Space d), IsConnected A ∧ SegU A ∧ A ⊆ ann z w ∧ (A ∩ G₀).Nonempty ∧ (∃ t ∈ Icc (0 : ℝ) 1, Q t ∈ A) ∧
        eLen ξ f A ≤ ENNReal.ofReal ρ * weightedLength ξ f Q

/-- What Step 3 needs from one component: an attachment, with its cost. -/
theorem AnnGood.attach {ξ : ℝ} {f : Space d → ℝ} (hf : Continuous f) {z : Space d} {w ρ : ℝ} (hw : 0 < w) {G₀ : Set (Space d)}
    (h : ∀ (Q : ℝ → Space d) (q q' : Space d), IsPcwC1Path Q q q' →
      MapsTo Q (Icc 0 1) (shl z (2 * w) (3 * w)) → supD z q = 2 * w → supD z q' = 3 * w →
        eLen ξ f G₀ ≤ ENNReal.ofReal ρ * weightedLength ξ f Q ∧
        ∃ A : Set (Space d), IsConnected A ∧ SegU A ∧ A ⊆ ann z w ∧ (A ∩ G₀).Nonempty ∧ (∃ t ∈ Icc (0 : ℝ) 1, Q t ∈ A) ∧
          eLen ξ f A ≤ ENNReal.ofReal ρ * weightedLength ξ f Q)
    {K : Set (Space d)} (hK : SegU K) (hKc : IsPreconnected K) (hx : ∃ x ∈ K, supD z x ≤ 2 * w) (hy : ∃ y ∈ K, 3 * w ≤ supD z y) :
    eLen ξ f G₀ ≤ ENNReal.ofReal ρ * (2 * eLen ξ f (K ∩ ann z w)) ∧
      ∃ A : Set (Space d), IsConnected A ∧ SegU A ∧ A ⊆ ann z w ∧ (A ∩ G₀).Nonempty ∧ (K ∩ A).Nonempty ∧ eLen ξ f A ≤ ENNReal.ofReal ρ * (2 * eLen ξ f (K ∩ ann z w)) := by
  obtain ⟨x, hx, hx'⟩ := hx
  obtain ⟨y, hy, hy'⟩ := hy
  obtain ⟨Q, q, q', hQ, h1, h2, h3, h4⟩ := exists_crossing ξ hf hK hKc hx hy (by linarith : 2 * w < 3 * w) hx' hy'
  have hsub : K ∩ shl z (2 * w) (3 * w) ⊆ K ∩ ann z w := inter_subset_inter_right _ fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hle : weightedLength ξ f Q ≤ 2 * eLen ξ f (K ∩ ann z w) := h4.trans (mul_le_mul' le_rfl (eLen_mono ξ f hsub))
  obtain ⟨e1, A, hA, hAs, hAa, hA0, ⟨t, ht, htA⟩, e2⟩ := h Q q q' hQ (fun t ht => (h3 ht).2) h1 h2
  exact ⟨e1.trans (mul_le_mul' le_rfl hle), A, hA, hAs, hAa, hA0, ⟨Q t, (h3 ht).1, htA⟩, e2.trans (mul_le_mul' le_rfl hle)⟩

end NonposCharge.Proofs.Occ
