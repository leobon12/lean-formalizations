import AlmostSureLFPP.OrtCurve
import NonposCharge.Proofs.S11CntN

/-!
# Step CUa, part 1: the length which a curve spends in a set

`lam F P a b B` is the supremum of `Σ len_F P [s_i,t_i]` over finite families of non-overlapping intervals in `[a,b]` with `P[s_i,t_i] ⊆ B`. For ANY set `B`: no measurability is needed.
It is superadditive in `B` and in time, subadditive in time, and `≤ len_F P`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cua
open Skel
variable {d : ℕ}

/-- a finite family of non-overlapping intervals in `[a,b]` on which `P` stays in `B` -/
structure Fam (P : ℝ → Space d) (a b : ℝ) (B : Set (Space d)) (I : Finset (ℝ × ℝ)) : Prop where
  bd : ∀ i ∈ I, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b
  sub : ∀ i ∈ I, MapsTo P (Icc i.1 i.2) B
  dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ioo i.1 i.2) (Ioo j.1 j.2)

/-- the length which `P` spends in `B` -/
def lam (F : ExtMetric (Space d)) (P : ℝ → Space d) (a b : ℝ) (B : Set (Space d)) : ℝ≥0∞ :=
  ⨆ (I : Finset (ℝ × ℝ)) (_ : Fam P a b B I), ∑ i ∈ I, F.len P i.1 i.2

variable {F G : ExtMetric (Space d)} {P P' : ℝ → Space d} {a b c s t : ℝ} {B B₁ B₂ : Set (Space d)}

theorem fam_empty : Fam P a b B ∅ := ⟨by simp, by simp, by simp⟩

theorem lam_le {x : ℝ≥0∞} (h : ∀ I, Fam P a b B I → ∑ i ∈ I, F.len P i.1 i.2 ≤ x) : lam F P a b B ≤ x := iSup₂_le h

/-- indexed families, degenerate intervals allowed -/
theorem le_lam {ι : Type*} (S : Finset ι) (s t : ι → ℝ) (h : ∀ i ∈ S, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b) (hB : ∀ i ∈ S, s i < t i → MapsTo P (Icc (s i) (t i)) B)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) : ∑ i ∈ S, F.len P (s i) (t i) ≤ lam F P a b B := by
  classical
  set S' := S.filter fun i => s i < t i with hS'
  have e1 : ∑ i ∈ S, F.len P (s i) (t i) = ∑ i ∈ S', F.len P (s i) (t i) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_).symm
    have : s i = t i := le_antisymm (h i hi).2.1 (not_lt.1 fun h' => hn (Finset.mem_filter.2 ⟨hi, h'⟩))
    rw [this, F.len_self]
  have hinj : Set.InjOn (fun i => (s i, t i)) (S' : Set ι) := fun i hi j hj hij => by
    by_contra hne
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    have h1 := hd i hi1 j (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1 hne
    have h2 := Prod.mk.inj hij
    rw [← h2.1, ← h2.2, disjoint_self] at h1
    exact (nonempty_Ioo.2 hi2).ne_empty h1
  have e2 : ∑ i ∈ S', F.len P (s i) (t i) = ∑ p ∈ S'.image fun i => (s i, t i), F.len P p.1 p.2 := (Finset.sum_image (f := fun p : ℝ × ℝ => F.len P p.1 p.2) hinj).symm
  rw [e1, e2]
  refine le_iSup₂_of_le _ ⟨?_, ?_, ?_⟩ le_rfl
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact ⟨(h i h1).1, h2, (h i h1).2.2⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    exact hB i h1 h2
  · intro p hp p' hp' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp'
    exact hd i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 fun e => hne (by rw [e])

/-- one interval -/
theorem len_le_lam (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) (h : MapsTo P (Icc s t) B) : F.len P s t ≤ lam F P a b B := by
  simpa using le_lam (F := F) (P := P) (a := a) (b := b) (B := B) (Finset.univ : Finset Unit) (fun _ => s) (fun _ => t) (fun _ _ => ⟨h1, h2, h3⟩) (fun _ _ _ => h) fun _ _ _ _ h => absurd rfl h

theorem lam_mono (h : B₁ ⊆ B₂) : lam F P a b B₁ ≤ lam F P a b B₂ :=
  lam_le fun I hI => le_iSup₂_of_le I ⟨hI.bd, fun i hi _ hx => h (hI.sub i hi hx), hI.dis⟩ le_rfl

/-- only the part of `B` on the trace counts -/
theorem lam_inter : lam F P a b B ≤ lam F P a b (B ∩ tr P a b) :=
  lam_le fun I hI => le_iSup₂_of_le I ⟨hI.bd, fun i hi _ hx => ⟨hI.sub i hi hx, mem_image_of_mem _ ⟨(hI.bd i hi).1.trans hx.1, hx.2.trans (hI.bd i hi).2.2⟩⟩, hI.dis⟩ le_rfl

theorem lam_congr (h : EqOn P P' (Icc a b)) : lam F P a b B ≤ lam F P' a b B := by
  refine lam_le fun I hI => le_iSup₂_of_le I ⟨hI.bd, fun i hi x hx => ?_, hI.dis⟩ (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  · rw [← h ⟨(hI.bd i hi).1.trans hx.1, hx.2.trans (hI.bd i hi).2.2⟩]; exact hI.sub i hi hx
  · exact Cnt.len_congr fun x hx => h ⟨(hI.bd i hi).1.trans hx.1, hx.2.trans (hI.bd i hi).2.2⟩

/-- the length in `B` is zero if the curve does not meet `B` -/
theorem lam_zero (h : Disjoint B (tr P a b)) : lam F P a b B = 0 := by
  refine le_antisymm (lam_le fun I hI => ?_) zero_le
  rw [Finset.sum_eq_zero]
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hI.bd i hi
  exact absurd (show P i.1 ∈ tr P a b from mem_image_of_mem P ⟨h1, h2.le.trans h3⟩) (disjoint_left.1 h (hI.sub i hi (left_mem_Icc.2 h2.le)))

theorem lam_le_len (hab : a ≤ b) : lam F P a b B ≤ F.len P a b := by
  classical
  refine lam_le fun I => ?_
  revert b
  induction I using Finset.induction_on_max_value (fun i : ℝ × ℝ => i.1) with
  | empty => intro b _ _; simp
  | insert i S hi hmax ih =>
    intro b hab hI
    obtain ⟨h1, h2, h3⟩ := hI.bd i (Finset.mem_insert_self _ _)
    have h4 : ∑ k ∈ S, F.len P k.1 k.2 ≤ F.len P a i.1 := by
      refine ih h1 ⟨fun k hk => ?_, fun k hk => hI.sub k (Finset.mem_insert_of_mem hk), fun k hk l hl => hI.dis k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl)⟩
      obtain ⟨g1, g2, -⟩ := hI.bd k (Finset.mem_insert_of_mem hk)
      refine ⟨g1, g2, le_of_not_gt fun hlt => ?_⟩
      obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min hlt h2)
      exact disjoint_left.1 (hI.dis k (Finset.mem_insert_of_mem hk) i (Finset.mem_insert_self _ _) fun e => hi (e ▸ hk)) ⟨(hmax k hk).trans_lt hu1, hu2.trans_le (min_le_left _ _)⟩ ⟨hu1, hu2.trans_le (min_le_right _ _)⟩
    rw [Finset.sum_insert hi, add_comm]
    exact (add_le_add_left h4 _).trans ((F.len_add P h1 h2.le).le.trans (Bind.len_mono F P le_rfl h3))

private theorem union_le {I J : Finset (ℝ × ℝ)} {a b a₁ b₁ a₂ b₂ : ℝ} (hI : Fam P a₁ b₁ B₁ I) (hJ : Fam P a₂ b₂ B₂ J) (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ b) (ha₂ : a ≤ a₂) (hb₂ : b₂ ≤ b)
    (h : ∀ i ∈ I, ∀ j ∈ J, Disjoint (Ioo i.1 i.2) (Ioo j.1 j.2)) : ∑ i ∈ I, F.len P i.1 i.2 + ∑ i ∈ J, F.len P i.1 i.2 ≤ lam F P a b (B₁ ∪ B₂) := by
  classical
  have hdis : Disjoint I J := Finset.disjoint_left.2 fun i hi hj => by
    have h1 := h i hi i hj
    rw [disjoint_self] at h1
    exact (nonempty_Ioo.2 (hI.bd i hi).2.1).ne_empty h1
  rw [← Finset.sum_union hdis]
  refine le_iSup₂_of_le (I ∪ J) ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_⟩ le_rfl
  · rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨h1, h2, h3⟩ := hI.bd i hi; exact ⟨ha₁.trans h1, h2, h3.trans hb₁⟩
    · obtain ⟨h1, h2, h3⟩ := hJ.bd i hi; exact ⟨ha₂.trans h1, h2, h3.trans hb₂⟩
  · rcases Finset.mem_union.1 hi with hi | hi
    · exact fun x hx => Or.inl (hI.sub i hi hx)
    · exact fun x hx => Or.inr (hJ.sub i hi hx)
  · rcases Finset.mem_union.1 hi with hi | hi <;> rcases Finset.mem_union.1 hj with hj | hj
    · exact hI.dis i hi j hj hij
    · exact h i hi j hj
    · exact (h j hj i hi).symm
    · exact hJ.dis i hi j hj hij

/-- superadditive in the set -/
theorem lam_add (h : Disjoint B₁ B₂) : lam F P a b B₁ + lam F P a b B₂ ≤ lam F P a b (B₁ ∪ B₂) := by
  refine ENNReal.biSup_add_biSup_le' ⟨∅, fam_empty⟩ ⟨∅, fam_empty⟩ fun I hI J hJ => ?_
  refine union_le hI hJ le_rfl le_rfl le_rfl le_rfl fun i hi j hj => disjoint_left.2 fun u hu hu' => ?_
  exact disjoint_left.1 h (hI.sub i hi (Ioo_subset_Icc_self hu)) (hJ.sub j hj (Ioo_subset_Icc_self hu'))

/-- superadditive in time -/
theorem lam_time (hst : s ≤ t) (hs : a ≤ s) (ht : t ≤ b) : lam F P a s B + lam F P t b B ≤ lam F P a b B := by
  have key : lam F P a s B + lam F P t b B ≤ lam F P a b (B ∪ B) := by
    refine ENNReal.biSup_add_biSup_le' ⟨∅, fam_empty⟩ ⟨∅, fam_empty⟩ fun I hI J hJ => ?_
    refine union_le hI hJ le_rfl (hst.trans ht) (hs.trans hst) le_rfl fun i hi j hj => disjoint_left.2 fun u hu hu' => ?_
    linarith [hu.2, hu'.1, (hI.bd i hi).2.2, (hJ.bd j hj).1]
  rwa [union_self] at key

/-- subadditive in time -/
theorem lam_split (h1 : a ≤ c) (h2 : c ≤ b) : lam F P a b B ≤ lam F P a c B + lam F P c b B := by
  refine lam_le fun I hI => ?_
  have e : ∀ i ∈ I, F.len P i.1 i.2 ≤ F.len P (min i.1 c) (min i.2 c) + F.len P (max i.1 c) (max i.2 c) := fun i hi => by
    obtain ⟨g1, g2, g3⟩ := hI.bd i hi
    rcases le_total i.2 c with h | h
    · rw [min_eq_left h, min_eq_left (g2.le.trans h)]; exact le_self_add
    · rcases le_total i.1 c with h' | h'
      · rw [min_eq_right h, min_eq_left h', max_eq_left h, max_eq_right h', F.len_add P h' h]
      · rw [max_eq_left h, max_eq_left h']; exact le_add_self
  refine (Finset.sum_le_sum e).trans (Finset.sum_add_distrib.le.trans (add_le_add ?_ ?_))
  · refine le_lam I (fun i => min i.1 c) (fun i => min i.2 c) (fun i hi => ?_) (fun i hi hlt => ?_) fun i hi j hj hij => (hI.dis i hi j hj hij).mono ?_ ?_
    · obtain ⟨g1, g2, g3⟩ := hI.bd i hi
      exact ⟨le_min g1 h1, min_le_min_right c g2.le, min_le_right _ _⟩
    · have h3 : i.1 < c := by by_contra h; rw [min_eq_right (not_lt.1 h)] at hlt; exact absurd (min_le_right i.2 c) (not_le.2 hlt)
      exact fun x hx => hI.sub i hi ⟨by simpa [min_eq_left h3.le] using hx.1, hx.2.trans (min_le_left _ _)⟩
    · exact fun u hu => ⟨by rcases min_lt_iff.1 hu.1 with h | h; exacts [h, absurd (hu.2.trans_le (min_le_right _ _)) (not_lt.2 h.le)], hu.2.trans_le (min_le_left _ _)⟩
    · exact fun u hu => ⟨by rcases min_lt_iff.1 hu.1 with h | h; exacts [h, absurd (hu.2.trans_le (min_le_right _ _)) (not_lt.2 h.le)], hu.2.trans_le (min_le_left _ _)⟩
  · refine le_lam I (fun i => max i.1 c) (fun i => max i.2 c) (fun i hi => ?_) (fun i hi hlt => ?_) fun i hi j hj hij => (hI.dis i hi j hj hij).mono ?_ ?_
    · obtain ⟨g1, g2, g3⟩ := hI.bd i hi
      exact ⟨le_max_right _ _, max_le_max_right c g2.le, max_le g3 h2⟩
    · have h3 : c < i.2 := by by_contra h; rw [max_eq_right (not_lt.1 h)] at hlt; exact absurd (le_max_right i.1 c) (not_le.2 hlt)
      exact fun x hx => hI.sub i hi ⟨(le_max_left _ _).trans hx.1, by simpa [max_eq_left h3.le] using hx.2⟩
    · exact fun u hu => ⟨(le_max_left _ _).trans_lt hu.1, by rcases lt_max_iff.1 hu.2 with h | h; exacts [h, absurd ((le_max_right _ _).trans_lt hu.1) (not_lt.2 h.le)]⟩
    · exact fun u hu => ⟨(le_max_left _ _).trans_lt hu.1, by rcases lt_max_iff.1 hu.2 with h | h; exacts [h, absurd ((le_max_right _ _).trans_lt hu.1) (not_lt.2 h.le)]⟩

/-- comparison of two metrics on the pieces in `B` -/
theorem lam_cmp {K : ℝ≥0∞} (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → MapsTo P (Icc s t) B → F.len P s t ≤ K * G.len P s t) : lam F P a b B ≤ K * lam G P a b B := by
  refine lam_le fun I hI => ?_
  refine (Finset.sum_le_sum fun i hi => h i.1 i.2 (hI.bd i hi).1 (hI.bd i hi).2.1.le (hI.bd i hi).2.2 (hI.sub i hi)).trans ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ i ∈ I, G.len P i.1 i.2 ≤ lam G P a b B := le_iSup₂ (f := fun (I : Finset (ℝ × ℝ)) (_ : Fam P a b B I) => ∑ i ∈ I, G.len P i.1 i.2) I hI
  gcongr

/-! ### The metrics of `φ` and `φ + U` on a curve on which `U ≤ 1` -/

theorem pathMet_add_le {ψ : ℝ} (hψ : 0 ≤ ψ) (φ U : C(Space d, ℝ)) (hU : ∀ x, U x ≤ 1) (p : Space d × Space d) : pathMet ψ (φ + U) p ≤ ((Real.toNNReal (Real.exp ψ) : ℝ≥0) : ℝ≥0∞) * pathMet ψ φ p := by
  have h := PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ φ.continuous 1 univ p.1 p.2
  rw [mul_one] at h
  have e1 := pathMet_apply ψ (φ + U) p.1 p.2
  have e2 := pathMet_apply ψ φ p.1 p.2
  change _ ≤ ENNReal.ofReal (Real.exp ψ) * _
  rw [show pathMet ψ (φ + U) p = _ from e1, show pathMet ψ φ p = _ from e2]
  refine le_trans ?_ h.le
  exact NonposCharge.Proofs.weightedDistanceIn_mono hψ (fun z => by simpa using hU z) univ p.1 p.2

theorem len_add_le {ψ : ℝ} (hψ : 0 ≤ ψ) (φ U : C(Space d, ℝ)) (hP : ContinuousOn P (Icc s t)) (hU : ∀ u ∈ Icc s t, U (P u) ≤ 1) :
    (pathMet ψ (φ + U)).len P s t ≤ ENNReal.ofReal (Real.exp ψ) * (pathMet ψ φ).len P s t := by
  set V : C(Space d, ℝ) := U ⊓ 1 with hV
  have e : (pathMet ψ (φ + U)).len P s t = (pathMet ψ (φ + V)).len P s t := by
    rw [pathMet_len ψ _ hP, pathMet_len ψ _ hP]
    refine HigherDimLQGMetric.weightedLength_congr_weight fun u hu => ?_
    have : V (P u) = U (P u) := by rw [hV]; exact min_eq_left (hU u hu)
    simp only [expW, ContinuousMap.add_apply, this]
  rw [e]
  have h1 : LipschitzOnWith (Real.toNNReal (Real.exp ψ)) (fun z : (pathMet ψ φ).Space => (pathMet ψ (φ + V)).pt ((pathMet ψ φ).val z)) univ := fun z _ z' _ => pathMet_add_le hψ φ V (fun x => (min_le_right (U x) 1 : (U ⊓ 1) x ≤ 1)) ((pathMet ψ φ).val z, (pathMet ψ φ).val z')
  exact h1.comp_eVariationOn_le (g := (pathMet ψ φ).pt ∘ P) (s := Icc s t) fun _ _ => mem_univ _

end AlmostSureLFPP.Cua
