import NonposCharge.Proofs.S11BindBasic
import PositiveQMetric.Appendix.B8

/-!
# `prop:binding`, tools: finite unions of arcs, polygonal connections, a cube minus a cube
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox convex_obox)
open HigherDimLQGMetric.DGZ
open PositiveQMetric.Appendix (IsEmbeddedIntervalSubset theorem_B8 interior_biUnion_intervalSubsets)

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-- A finite union of embedded compact subsets of the line. -/
def Thin (T : Set (Space d)) : Prop := ∃ s : Finset (Set (Space d)), (∀ A ∈ s, IsEmbeddedIntervalSubset A) ∧ T = ⋃ A ∈ s, A

theorem Thin.union {T T' : Set (Space d)} (h : Thin T) (h' : Thin T') : Thin (T ∪ T') := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  refine ⟨s ∪ s', fun A hA => (Finset.mem_union.1 hA).elim (hs A) (hs' A), ?_⟩
  rw [Finset.set_biUnion_union]

theorem Thin.of_arc {J : ℝ → Space d} {a b : ℝ} (hc : ContinuousOn J (Icc a b)) (hi : InjOn J (Icc a b)) : Thin (J '' Icc a b) := by
  refine ⟨{J '' Icc a b}, fun A hA => ?_, by simp⟩
  rw [Finset.mem_singleton.1 hA]
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have h1 : Continuous ((Icc a b).domRestrict J) := continuousOn_iff_continuous_domRestrict.1 hc
  have h2 : Function.Injective ((Icc a b).domRestrict J) := injOn_iff_injective.1 hi
  have e := (h1.isClosedEmbedding h2).isEmbedding.toHomeomorph
  rw [range_domRestrict] at e
  exact ⟨Icc a b, isCompact_Icc, ⟨e⟩⟩

theorem Thin.segment (x y : Space d) : Thin (segment ℝ x y) := by
  by_cases h : x = y
  · subst h
    have h1 := Thin.of_arc (J := fun _ : ℝ => x) (a := 0) (b := 0) continuousOn_const (fun s hs t ht _ => by simp at hs ht; rw [hs, ht])
    simpa using h1
  · rw [segment_eq_image_lineMap]
    exact Thin.of_arc (AffineMap.lineMap_continuous).continuousOn ((AffineMap.lineMap_injective ℝ h).injOn)

theorem Thin.isCompact {T : Set (Space d)} (h : Thin T) : IsCompact T := by
  obtain ⟨s, hs, rfl⟩ := h
  exact s.isCompact_biUnion fun A hA => (hs A hA).isCompact

theorem Thin.sdiff (hd : 3 ≤ d) {T O : Set (Space d)} (h : Thin T) (hO : IsOpen O) (hOc : IsConnected O) : IsConnected (O \ T) ∧ IsOpen (O \ T) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact theorem_B8 hd hO hOc s (fun A => A) hs

theorem Thin.exists_notMem (hd : 3 ≤ d) {T O : Set (Space d)} (h : Thin T) (hO : IsOpen O) (hne : O.Nonempty) : ∃ x ∈ O, x ∉ T := by
  obtain ⟨s, hs, rfl⟩ := h
  by_contra h'
  push Not at h'
  have h1 := interior_maximal (s := ⋃ A ∈ s, A) h' hO
  rw [interior_biUnion_intervalSubsets (by omega) s (fun A => A) hs] at h1
  exact hne.not_subset_empty h1

/-- Two points of a connected open set are in a connected finite union of segments in the set. -/
theorem exists_thin_join {W : Set (Space d)} (hW : IsOpen W) (hWc : IsPreconnected W) {x y : Space d} (hx : x ∈ W) (hy : y ∈ W) :
    ∃ K : Set (Space d), Thin K ∧ IsConnected K ∧ K ⊆ W ∧ x ∈ K ∧ y ∈ K := by
  refine hWc.induction₂ (fun x y => ∃ K : Set (Space d), Thin K ∧ IsConnected K ∧ K ⊆ W ∧ x ∈ K ∧ y ∈ K) ?_ ?_ ?_ hx hy
  · intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hW x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)] with y hy
    exact ⟨_, Thin.segment x y, (convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩,
      ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy).trans hb, left_mem_segment ℝ x y, right_mem_segment ℝ x y⟩
  · rintro x y z _ _ _ ⟨K, h1, h2, h3, h4, h5⟩ ⟨K', g1, g2, g3, g4, g5⟩
    exact ⟨K ∪ K', h1.union g1, h2.union ⟨y, h5, g4⟩ g2, union_subset h3 g3, Or.inl h4, Or.inr g5⟩
  · rintro x y _ _ ⟨K, h1, h2, h3, h4, h5⟩
    exact ⟨K, h1, h2, h3, h5, h4⟩

/-! ### An open cube minus a closed cube -/

/-- the part of `obox z ϱ` on one side of `cbox w r` -/
def half (z w : Space d) (ϱ r : ℝ) (i : Fin d) (σ : ℝ) : Set (Space d) := {x | x ∈ obox z ϱ ∧ r < σ * (x i - w i)}

theorem half_preconn (z w : Space d) (ϱ r : ℝ) (i : Fin d) (σ : ℝ) : IsPreconnected (half z w ϱ r i σ) := by
  refine Convex.isPreconnected ?_
  have h : half z w ϱ r i σ = obox z ϱ ∩ {x | r < σ * (x i - w i)} := rfl
  rw [h]
  refine (convex_obox _ _).inter fun x hx y hy a b ha hb hab => ?_
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : σ * (a * x i + b * y i - w i) = a * (σ * (x i - w i)) + b * (σ * (y i - w i)) := by
    have : w i = (a + b) * w i := by rw [hab, one_mul]
    linear_combination (-σ) * this
  have e2 : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  rw [e]
  rcases ha.eq_or_lt with h0 | h0
  · have : b = 1 := by linarith
    subst this; rw [← h0]; linarith
  · linarith [mul_lt_mul_of_pos_left hx h0, mul_le_mul_of_nonneg_left hy.le hb]

theorem half_inter {z w : Space d} {ϱ r r' : ℝ} (hr0 : 0 ≤ r) (hr : r < r') (hw : cbox w r' ⊆ obox z ϱ) {i j : Fin d} (hij : i ≠ j) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) : (half z w ϱ r i σ ∩ half z w ϱ r j τ).Nonempty := by
  have h1 : ∀ s : ℝ, s = 1 ∨ s = -1 → s * (s * r') = r' := by rintro s (rfl | rfl) <;> ring
  have h2 : ∀ s : ℝ, s = 1 ∨ s = -1 → |s * r'| ≤ r' := by
    rintro s (rfl | rfl) <;> simp [abs_of_nonneg (hr0.trans hr.le)]
  set x : Space d := w + EuclideanSpace.single i (σ * r') + EuclideanSpace.single j (τ * r') with hx
  have hxi : x i - w i = σ * r' := by simp [hx, hij]
  have hxj : x j - w j = τ * r' := by simp [hx, hij.symm]
  have hxb : x ∈ obox z ϱ := hw fun k => by
    by_cases hk : k = i
    · subst hk; rw [hxi]; exact h2 σ hσ
    by_cases hk' : k = j
    · subst hk'; rw [hxj]; exact h2 τ hτ
    · simp [hx, hk, hk', hr0.trans hr.le]
  exact ⟨x, ⟨hxb, by rw [hxi, h1 σ hσ]; exact hr⟩, ⟨hxb, by rw [hxj, h1 τ hτ]; exact hr⟩⟩

theorem isConnected_obox_sdiff (hd : 3 ≤ d) {z w : Space d} {ϱ r r' : ℝ} (hr0 : 0 ≤ r) (hr : r < r') (hw : cbox w r' ⊆ obox z ϱ) :
    IsConnected (obox z ϱ \ cbox w r) := by
  have hsub : ∀ (i : Fin d) (σ : ℝ), σ = 1 ∨ σ = -1 → half z w ϱ r i σ ⊆ obox z ϱ \ cbox w r := by
    rintro i σ hσ x ⟨h1, h2⟩
    refine ⟨h1, fun h' => ?_⟩
    have h3 := abs_le.1 (h' i)
    rcases hσ with rfl | rfl <;> linarith [h3.1, h3.2]
  have hcov : ∀ x ∈ obox z ϱ \ cbox w r, ∃ (i : Fin d) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ x ∈ half z w ϱ r i σ := by
    rintro x ⟨h1, h2⟩
    obtain ⟨i, hi⟩ : ∃ i, r < |x i - w i| := by
      by_contra h'; push Not at h'; exact h2 h'
    rcases lt_abs.1 hi with h | h
    · exact ⟨i, 1, Or.inl rfl, h1, by linarith⟩
    · exact ⟨i, -1, Or.inr rfl, h1, by linarith⟩
  refine ⟨?_, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
  · obtain ⟨x, hx, _⟩ := half_inter (z := z) hr0 hr hw (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp) (Or.inl rfl) (Or.inl rfl)
    exact ⟨x, hsub _ _ (Or.inl rfl) hx⟩
  · obtain ⟨i, σ, hσ, hxi⟩ := hcov x hx
    obtain ⟨j, τ, hτ, hyj⟩ := hcov y hy
    obtain ⟨k, hk⟩ : ∃ k : Fin d, k ∉ ({i, j} : Finset (Fin d)) := by
      by_contra h'; push Not at h'
      have h1 : (Finset.univ : Finset (Fin d)) ⊆ {i, j} := fun k _ => h' k
      have h2 := Finset.card_le_card h1
      rw [Finset.card_univ, Fintype.card_fin] at h2
      have := Finset.card_le_two (a := i) (b := j)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    refine ⟨half z w ϱ r i σ ∪ (half z w ϱ r k 1 ∪ half z w ϱ r j τ), union_subset (hsub _ _ hσ) (union_subset (hsub _ _ (Or.inl rfl)) (hsub _ _ hτ)),
      Or.inl hxi, Or.inr (Or.inr hyj), ?_⟩
    have h1 := half_inter (z := z) hr0 hr hw (Ne.symm hk.1) hσ (Or.inl rfl)
    have h2 := half_inter (z := z) hr0 hr hw hk.2 (Or.inl rfl) hτ
    exact (half_preconn _ _ _ _ _ _).union' (h1.mono (inter_subset_inter_right _ subset_union_left))
      ((half_preconn _ _ _ _ _ _).union' h2 (half_preconn _ _ _ _ _ _))

end NonposCharge.Proofs.Bind
