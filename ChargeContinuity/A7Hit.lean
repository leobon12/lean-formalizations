import StrongConfluence.TktLocal
import PositiveQMetric.S15.Span

/-!
# `StA7`, part 2: first and last hits of closed sets, trimming, arms, disjoint pieces (every `d`)

* `IsFirstHit P a b A s`, `IsLastHit P a b A s`: `s` is the first (last) time in `[a,b]` at which `P` is in `A`. They exist for a continuous path which meets the closed set `A` (`exists_firstHit`, `exists_lastHit`), are unique, and are on the frontier of `A` unless
  they are the end of the interval.
* `exists_trim`: a path from `A` to `B` has a piece from the LAST visit of `A` before the FIRST visit of `B` to that visit; inside, it avoids both sets.
* `exists_arm`, `exists_arm'`: the same for the levels `p < q` of a continuous function (`|·−z|`, a coordinate): the arm of a band, in both directions.
* `tsum_len_le`: pieces over pairwise non-overlapping time intervals have total length at most the length of the path; so only finitely many of them cost `≥ m > 0` (`finite_pieces`, `finite_crossings`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge NonposCharge.Proofs LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg IsArc)
open scoped ENNReal

namespace ChargeContinuity.A7
section Hits
variable {X : Type*} {P : ℝ → X} {A B : Set X} {a b s t : ℝ}

/-- `s` is the first time in `[a,b]` at which `P` is in `A`. -/
structure IsFirstHit (P : ℝ → X) (a b : ℝ) (A : Set X) (s : ℝ) : Prop where
  mem : s ∈ Icc a b
  hit : P s ∈ A
  before : ∀ r ∈ Ico a s, P r ∉ A

/-- `s` is the last time in `[a,b]` at which `P` is in `A`. -/
structure IsLastHit (P : ℝ → X) (a b : ℝ) (A : Set X) (s : ℝ) : Prop where
  mem : s ∈ Icc a b
  hit : P s ∈ A
  after : ∀ r ∈ Ioc s b, P r ∉ A

theorem IsFirstHit.le (h : IsFirstHit P a b A s) (ht : t ∈ Icc a b) (hA : P t ∈ A) : s ≤ t := not_lt.1 fun hlt => h.before t ⟨ht.1, hlt⟩ hA
theorem IsLastHit.le (h : IsLastHit P a b A s) (ht : t ∈ Icc a b) (hA : P t ∈ A) : t ≤ s := not_lt.1 fun hlt => h.after t ⟨hlt, ht.2⟩ hA
theorem IsFirstHit.unique (h : IsFirstHit P a b A s) (h' : IsFirstHit P a b A t) : s = t := le_antisymm (h.le h'.mem h'.hit) (h'.le h.mem h.hit)
theorem IsLastHit.unique (h : IsLastHit P a b A s) (h' : IsLastHit P a b A t) : s = t := le_antisymm (h'.le h.mem h.hit) (h.le h'.mem h'.hit)
theorem IsFirstHit.le_last (h : IsFirstHit P a b A s) (h' : IsLastHit P a b A t) : s ≤ t := h.le h'.mem h'.hit

theorem IsFirstHit.eq_sInf (h : IsFirstHit P a b A s) : s = sInf (Icc a b ∩ P ⁻¹' A) :=
  (IsLeast.csInf_eq (s := Icc a b ∩ P ⁻¹' A) ⟨⟨h.mem, h.hit⟩, fun _ ht => h.le ht.1 ht.2⟩).symm
theorem IsLastHit.eq_sSup (h : IsLastHit P a b A s) : s = sSup (Icc a b ∩ P ⁻¹' A) :=
  (IsGreatest.csSup_eq (s := Icc a b ∩ P ⁻¹' A) ⟨⟨h.mem, h.hit⟩, fun _ ht => h.le ht.1 ht.2⟩).symm

/-- `T_i(P;x)` of the paper is `visitSpan` of the library: the time between the first and the last visit. -/
theorem visitSpan_eq {L : ℝ} (h : IsFirstHit P 0 L A s) (h' : IsLastHit P 0 L A t) : S15.visitSpan P L A = t - s := by
  have hne : (S15.visitTimes P L A).Nonempty := ⟨s, h.mem, h.hit⟩
  rw [S15.visitSpan, ite_eq_left hne, h.eq_sInf, h'.eq_sSup]; rfl

/-- Time reversal exchanges first and last hits. -/
theorem IsLastHit.reverse (h : IsLastHit P a b A s) : IsFirstHit (fun r => P (a + b - r)) a b A (a + b - s) :=
  ⟨⟨by linarith [h.mem.2], by linarith [h.mem.1]⟩, by simpa using h.hit, fun r hr => h.after _ ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
theorem IsFirstHit.reverse (h : IsFirstHit P a b A s) : IsLastHit (fun r => P (a + b - r)) a b A (a + b - s) :=
  ⟨⟨by linarith [h.mem.2], by linarith [h.mem.1]⟩, by simpa using h.hit, fun r hr => h.before _ ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩

variable [TopologicalSpace X]

theorem isCompact_hits (hP : ContinuousOn P (Icc a b)) (hA : IsClosed A) : IsCompact (Icc a b ∩ P ⁻¹' A) :=
  isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hA) inter_subset_left

theorem exists_firstHit (hP : ContinuousOn P (Icc a b)) (hA : IsClosed A) (h : ∃ t ∈ Icc a b, P t ∈ A) : ∃ s, IsFirstHit P a b A s := by
  obtain ⟨t, ht, hA'⟩ := h
  obtain ⟨s, hs, hmin⟩ := (isCompact_hits hP hA).exists_isLeast ⟨t, ht, hA'⟩
  exact ⟨s, hs.1, hs.2, fun r hr hrA => absurd (hmin ⟨⟨hr.1, hr.2.le.trans hs.1.2⟩, hrA⟩) (not_le.2 hr.2)⟩

theorem exists_lastHit (hP : ContinuousOn P (Icc a b)) (hA : IsClosed A) (h : ∃ t ∈ Icc a b, P t ∈ A) : ∃ s, IsLastHit P a b A s := by
  obtain ⟨t, ht, hA'⟩ := h
  obtain ⟨s, hs, hmax⟩ := (isCompact_hits hP hA).exists_isGreatest ⟨t, ht, hA'⟩
  exact ⟨s, hs.1, hs.2, fun r hr hrA => absurd (hmax ⟨⟨hs.1.1.trans hr.1.le, hr.2⟩, hrA⟩) (not_le.2 hr.1)⟩

theorem IsFirstHit.mem_closure_compl (h : IsFirstHit P a b A s) (hP : ContinuousOn P (Icc a b)) (hs : a < s) : P s ∈ closure Aᶜ := by
  have h1 : Tendsto P (𝓝[Ico a s] s) (𝓝 (P s)) := (hP s h.mem).mono fun r hr => ⟨hr.1, hr.2.le.trans h.mem.2⟩
  have : (𝓝[Ico a s] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hs.ne]; exact right_mem_Icc.2 hs.le)
  exact mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall h.before)

theorem IsLastHit.mem_closure_compl (h : IsLastHit P a b A s) (hP : ContinuousOn P (Icc a b)) (hs : s < b) : P s ∈ closure Aᶜ := by
  have h1 : Tendsto P (𝓝[Ioc s b] s) (𝓝 (P s)) := (hP s h.mem).mono fun r hr => ⟨h.mem.1.trans hr.1.le, hr.2⟩
  have : (𝓝[Ioc s b] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioc hs.ne]; exact left_mem_Icc.2 hs.le)
  exact mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall h.after)

/-- A first hit after the beginning is on the frontier. -/
theorem IsFirstHit.mem_frontier (h : IsFirstHit P a b A s) (hP : ContinuousOn P (Icc a b)) (hs : a < s) : P s ∈ frontier A := by
  rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure h.hit, h.mem_closure_compl hP hs⟩
theorem IsLastHit.mem_frontier (h : IsLastHit P a b A s) (hP : ContinuousOn P (Icc a b)) (hs : s < b) : P s ∈ frontier A := by
  rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure h.hit, h.mem_closure_compl hP hs⟩

/-- **Trimming.** `P` goes from `A` to `B`, closed and disjoint. Then `t` = first visit of `B`, `s` = last visit of `A` before `t`: the piece `[s,t]` meets `A` only at `s` and `B` only at `t`, and both ends are on the frontiers. -/
theorem exists_trim (hP : ContinuousOn P (Icc a b)) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hab : a ≤ b) (ha : P a ∈ A) (hb : P b ∈ B) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ IsFirstHit P a b B t ∧ IsLastHit P a t A s ∧ (∀ r ∈ Ioc s t, P r ∉ A) ∧ (∀ r ∈ Ico s t, P r ∉ B) ∧ P s ∈ frontier A ∧ P t ∈ frontier B := by
  obtain ⟨t, ht⟩ := exists_firstHit hP hB ⟨b, right_mem_Icc.2 hab, hb⟩
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.mem.2
  obtain ⟨s, hs⟩ := exists_lastHit (hP.mono hsub) hA ⟨a, left_mem_Icc.2 ht.mem.1, ha⟩
  have hst : s < t := hs.mem.2.lt_of_ne fun h => disjoint_left.1 hAB hs.hit (h ▸ ht.hit)
  exact ⟨s, t, hs.mem.1, hst, ht.mem.2, ht, hs, hs.after, fun r hr => ht.before r ⟨hs.mem.1.trans hr.1, hr.2⟩, hs.mem_frontier (hP.mono hsub) hst,
    ht.mem_frontier hP (hs.mem.1.trans_lt hst)⟩

/-- **The arm of a band**: a path from level `≤ p` to level `≥ q` of a continuous function `f`, `p < q`, has a piece from level `p` to level `q` with levels strictly between inside. -/
theorem exists_arm {f : X → ℝ} (hf : Continuous f) (hP : ContinuousOn P (Icc a b)) (hab : a ≤ b) {p q : ℝ} (hpq : p < q) (ha : f (P a) ≤ p) (hb : q ≤ f (P b)) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ f (P s) = p ∧ f (P t) = q ∧ (∀ r ∈ Ioo s t, p < f (P r) ∧ f (P r) < q) ∧ ∀ r ∈ Ico a t, f (P r) < q := by
  have hA : IsClosed {x | f x ≤ p} := isClosed_le hf continuous_const
  have hB : IsClosed {x | q ≤ f x} := isClosed_le continuous_const hf
  obtain ⟨s, t, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := exists_trim hP hA hB (disjoint_left.2 fun x hx hx' => absurd (hx'.trans hx) (not_le.2 hpq)) hab ha hb
  refine ⟨s, t, h1, h2, h3, ?_, ?_, fun r hr => ⟨not_le.1 (h6 r ⟨hr.1, hr.2.le⟩), not_le.1 (h7 r ⟨hr.1.le, hr.2⟩)⟩, fun r hr => not_le.1 (h4.before r hr)⟩
  · exact frontier_le_subset_eq hf continuous_const h8
  · exact (frontier_le_subset_eq continuous_const hf h9).symm

/-- The arm in the other direction: from level `≥ q` to level `≤ p`. -/
theorem exists_arm' {f : X → ℝ} (hf : Continuous f) (hP : ContinuousOn P (Icc a b)) (hab : a ≤ b) {p q : ℝ} (hpq : p < q) (ha : q ≤ f (P a)) (hb : f (P b) ≤ p) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ f (P s) = q ∧ f (P t) = p ∧ (∀ r ∈ Ioo s t, p < f (P r) ∧ f (P r) < q) ∧ ∀ r ∈ Ico a t, p < f (P r) := by
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6, h7⟩ := exists_arm (f := fun x => -f x) hf.neg hP hab (neg_lt_neg hpq) (neg_le_neg ha) (neg_le_neg hb)
  exact ⟨s, t, h1, h2, h3, neg_inj.1 h4, neg_inj.1 h5, fun r hr => ⟨neg_lt_neg_iff.1 (h6 r hr).2, neg_lt_neg_iff.1 (h6 r hr).1⟩, fun r hr => neg_lt_neg_iff.1 (h7 r hr)⟩

/-- **First exit**: a path which starts at level `≤ q` and reaches level `≥ q` reaches level exactly `q` for the first time, below `q` before. For `f = dist · z`: the exit of `B(z,q)`. -/
theorem exists_first_level {f : X → ℝ} (hf : Continuous f) (hP : ContinuousOn P (Icc a b)) {q : ℝ} (ha : f (P a) ≤ q) (hb : ∃ t ∈ Icc a b, q ≤ f (P t)) :
    ∃ t ∈ Icc a b, f (P t) = q ∧ ∀ r ∈ Ico a t, f (P r) < q := by
  obtain ⟨t, ht⟩ := exists_firstHit hP (isClosed_le (continuous_const (y := q)) hf) hb
  refine ⟨t, ht.mem, ?_, fun r hr => not_le.1 (ht.before r hr)⟩
  rcases ht.mem.1.eq_or_lt with he | hlt
  · exact le_antisymm (he ▸ ha) ht.hit
  · exact (frontier_le_subset_eq continuous_const hf (ht.mem_frontier hP hlt)).symm

end Hits

/-! ### Lengths of pieces -/

variable {d : ℕ} {D : ExtMetric (Space d)} {S A B : Set (Space d)} {P : ℝ → Space d} {a b L : ℝ}

/-- Additivity at two times. -/
theorem len_split {α : Type*} (D : ExtMetric α) (P : ℝ → α) {a b s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    D.len P a s + D.len P s t + D.len P t b = D.len P a b := by
  rw [D.len_add P hs hst, D.len_add P (hs.trans hst) ht]

/-- Half-open intervals are disjoint if the open ones are. -/
theorem disjoint_Ioc_of_Ioo {s t s' t' : ℝ} (h : Disjoint (Ioo s t) (Ioo s' t')) : Disjoint (Ioc s t) (Ioc s' t') := by
  refine disjoint_left.2 fun x h1 h2 => ?_
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h1.1 h2.1)
  exact disjoint_left.1 h ⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le h1.2⟩ ⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le h2.2⟩

/-- **Non-overlapping pieces**, any family: the sum of their lengths is at most the length of the path. -/
theorem tsum_len_le {α : Type*} {D : ExtMetric α} {P : ℝ → α} (hP : D.IsCurve P a b) {ι : Type*} {s t : ι → ℝ} (h : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b)
    (hd : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) : ∑' i, D.len P (s i) (t i) ≤ D.len P a b := by
  rcases eq_or_ne (D.len P a b) ∞ with hL | hL
  · rw [hL]; exact le_top
  have h1 : ∀ i, curveArclengthMeasure (D.pt ∘ P) hP.1 hP.2 hL (Ioc (s i) (t i)) = D.len P (s i) (t i) := fun i =>
    curveArclengthMeasure_Ioc _ _ _ _ ⟨(h i).1, (h i).2.1.trans (h i).2.2⟩ ⟨(h i).1.trans (h i).2.1, (h i).2.2⟩ (h i).2.1
  simp only [← h1]
  refine (tsum_meas_le_meas_iUnion_of_disjoint _ (fun i => measurableSet_Ioc) fun i j hij => disjoint_Ioc_of_Ioo (hd hij)).trans ((measure_mono (subset_univ _)).trans_eq ?_)
  exact curveArclengthMeasure_univ _ _ _ _

/-- The same for a finite set of indices. -/
theorem sum_len_le {α : Type*} {D : ExtMetric α} {P : ℝ → α} (hP : D.IsCurve P a b) {ι : Type*} (I : Finset ι) {s t : ι → ℝ} (h : ∀ i ∈ I, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b)
    (hd : (I : Set ι).Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) : ∑ i ∈ I, D.len P (s i) (t i) ≤ D.len P a b := by
  have h1 := tsum_len_le hP (ι := I) (s := fun i => s i) (t := fun i => t i) (fun i => h i i.2) fun i j hij => hd i.2 j.2 fun he => hij (Subtype.ext he)
  rwa [Finset.tsum_subtype I fun i => D.len P (s i) (t i)] at h1

/-- Only finitely many non-overlapping pieces of a path of finite length cost `≥ m > 0`. -/
theorem finite_pieces {α : Type*} {D : ExtMetric α} {P : ℝ → α} (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) {ι : Type*} {s t : ι → ℝ} (h : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b)
    (hd : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) {m : ℝ≥0∞} (hm : m ≠ 0) (hc : ∀ i, m ≤ D.len P (s i) (t i)) : Finite ι := by
  have h1 := ENNReal.finite_const_le_of_tsum_ne_top (ne_top_of_le_ne_top hL (tsum_len_le hP h hd)) hm
  exact Set.finite_univ_iff.1 (h1.subset fun i _ => hc i)

/-- `N` non-overlapping pieces of cost `≥ m` need length `≥ N m`. -/
theorem card_mul_le {α : Type*} {D : ExtMetric α} {P : ℝ → α} (hP : D.IsCurve P a b) {ι : Type*} (I : Finset ι) {s t : ι → ℝ} (h : ∀ i ∈ I, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b)
    (hd : (I : Set ι).Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) {m : ℝ≥0∞} (hc : ∀ i ∈ I, m ≤ D.len P (s i) (t i)) : I.card * m ≤ D.len P a b := by
  refine le_trans ?_ (sum_len_le hP I h hd)
  rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hc

/-- A path of finite length crosses only finitely often between a compact set and a closed set disjoint from it (in either direction): "finitely many components, by the positive crossing cost". -/
theorem finite_crossings (hD : Reg D) (hP : D.IsCurve P a b) (hL : D.len P a b ≠ ∞) (hA : IsCompact A) (hB : IsClosed B) (hAB : Disjoint A B) {ι : Type*} {s t : ι → ℝ}
    (h : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b) (hd : Pairwise fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j)))
    (hc : ∀ i, ∃ u ∈ Icc (s i) (t i), ∃ v ∈ Icc (s i) (t i), P u ∈ A ∧ P v ∈ B) : Finite ι := by
  refine finite_pieces hP hL h hd (Tkt.setDist_pos hD hA hB hAB).ne' fun i => ?_
  obtain ⟨u, hu, v, hv, hu', hv'⟩ := hc i
  refine ((iInf₂_le _ hu').trans (iInf₂_le _ hv')).trans ?_
  rcases le_total u v with huv | huv
  · exact (D.le_len P huv).trans (eVariationOn.mono _ (Icc_subset_Icc hu.1 hv.2))
  · rw [D.comm]; exact (D.le_len P huv).trans (eVariationOn.mono _ (Icc_subset_Icc hv.1 hu.2))

/-- **Trimming of an arc**: a path from `A` to `B` parametrized by length contains the arc `R = P(s + ·)` on `[0,t-s]` from `A` to `B` which meets `A` only at its start and `B` only at its end; `s` is the last visit of `A` before the first visit `t` of `B`. -/
theorem IsArc.trim (hD : Reg D) (hP : IsArc D S P L) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (h0 : P 0 ∈ A) (h1 : P L ∈ B) :
    ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ L ∧ IsFirstHit P 0 L B t ∧ IsLastHit P 0 t A s ∧ IsArc D S (fun r => P (s + r)) (t - s) ∧ P s ∈ frontier A ∧ P t ∈ frontier B ∧
      (∀ r ∈ Ioc s t, P r ∉ A) ∧ ∀ r ∈ Ico s t, P r ∉ B := by
  obtain ⟨s, t, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := exists_trim (hP.continuousOn hD) hA hB hAB hP.nonneg h0 h1
  exact ⟨s, t, h2, h3, h4, h5, h6, hP.sub h2 h3.le h4, h9, h10, h7, h8⟩

end ChargeContinuity.A7
