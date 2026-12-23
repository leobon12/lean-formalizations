import NonposCharge.Proofs.S07LipLen
import NonposCharge.Proofs.S06InsArm
import NonposCharge.Proofs.S11FinA
import HigherDimLQGMetric.DGZ.LengthIn

/-!
# Proposition 8.2 (`prop:occupation`), part 1: finite unions of segments and a path of bounded multiplicity

`exists_crossing`: a connected finite union of segments which meets `C_{r₁}(z)` and the complement of `C°_{r₂}(z)` contains a path in the closed shell from the inner to the outer
boundary whose length is at most twice the length of the part of the union in the shell. The path runs along a shortest chain of segments; segments of the chain which are not consecutive are disjoint.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (segPath concatPath IsPcwC1Path)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

/-- A finite union of closed segments. -/
def SegU (A : Set (Space d)) : Prop := ∃ F : Finset (Space d × Space d), A = ⋃ e ∈ F, segment ℝ e.1 e.2

theorem SegU.empty : SegU (∅ : Set (Space d)) := ⟨∅, by simp⟩

theorem segU_segment (p q : Space d) : SegU (segment ℝ p q) := ⟨{(p, q)}, by simp⟩

theorem SegU.union {A B : Set (Space d)} (hA : SegU A) (hB : SegU B) : SegU (A ∪ B) := by
  classical
  obtain ⟨F, rfl⟩ := hA
  obtain ⟨F', rfl⟩ := hB
  exact ⟨F ∪ F', by rw [Finset.set_biUnion_union]⟩

theorem SegU.biUnion {ι : Type*} (T : Finset ι) {A : ι → Set (Space d)} (h : ∀ i ∈ T, SegU (A i)) : SegU (⋃ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using SegU.empty
  | insert i T hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem SegU.isCompact {A : Set (Space d)} (h : SegU A) : IsCompact A := by
  obtain ⟨F, rfl⟩ := h
  exact F.isCompact_biUnion fun _ _ => isCompact_segment' _ _

theorem SegU.isClosed {A : Set (Space d)} (h : SegU A) : IsClosed A := h.isCompact.isClosed

theorem SegU.measurableSet {A : Set (Space d)} (h : SegU A) : MeasurableSet A := h.isClosed.measurableSet

/-! ### The length of a segment, and of paths in a set -/

/-- `∫_A e^{ξf} dℋ¹` -/
abbrev eLen (ξ : ℝ) (f : Space d → ℝ) (A : Set (Space d)) : ℝ≥0∞ := graphLen ξ 0 f A

theorem lintegral_segment (g : Space d → ℝ≥0∞) (p q : Space d) :
    ∫⁻ x in segment ℝ p q, g x ∂(Measure.hausdorffMeasure 1 : Measure (Space d)) =
      ∫⁻ t in Icc (0 : ℝ) 1, g (AffineMap.lineMap p q t) * ENNReal.ofReal (dist p q) := by
  rcases eq_or_ne p q with rfl | hpq
  · have := Measure.nullSingletonClass_hausdorff (Space d) one_pos
    rw [segment_same, Measure.restrict_singleton, measure_singleton]
    simp
  have hemb : MeasurableEmbedding (AffineMap.lineMap p q : ℝ → Space d) :=
    AffineMap.lineMap_continuous.measurableEmbedding (AffineMap.lineMap_injective ℝ hpq)
  have hcomap : (Measure.hausdorffMeasure 1 : Measure (Space d)).comap (AffineMap.lineMap p q : ℝ → Space d) = nndist p q • volume := by
    ext s hs
    rw [hemb.comap_apply, hausdorffMeasure_lineMap_image, hausdorffMeasure_real, Measure.smul_apply]
  have hsub : segment ℝ p q ⊆ range (AffineMap.lineMap p q : ℝ → Space d) := by
    rw [segment_eq_image_lineMap]; exact image_subset_range _ _
  have hrestr : (Measure.hausdorffMeasure 1 : Measure (Space d)).restrict (segment ℝ p q) =
      ((nndist p q • volume : Measure ℝ).map (AffineMap.lineMap p q : ℝ → Space d)).restrict (segment ℝ p q) := by
    rw [← hcomap, hemb.map_comap, Measure.restrict_restrict_of_subset hsub]
  have hpre : (AffineMap.lineMap p q : ℝ → Space d) ⁻¹' segment ℝ p q = Icc 0 1 := by
    rw [segment_eq_image_lineMap]; exact preimage_image_eq _ (AffineMap.lineMap_injective ℝ hpq)
  rw [hrestr, hemb.restrict_map, hemb.lintegral_map, hpre, Measure.restrict_smul, lintegral_smul_measure]
  change ((nndist p q : ℝ≥0) : ℝ≥0∞) * _ = _
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun t => ?_
  rw [mul_comm, ← coe_nndist, ENNReal.ofReal_coe_nnreal]

/-- The length of the part of the path `Q` in `E`. -/
def pLen (ξ : ℝ) (f : Space d → ℝ) (Q : ℝ → Space d) (E : Set (Space d)) : ℝ≥0∞ := ∫⁻ s in Icc (0 : ℝ) 1 ∩ Q ⁻¹' E, lenDensity ξ f Q s

theorem pLen_eq (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {Q : ℝ → Space d} {x y : Space d} (hQ : IsPcwC1Path Q x y) (E : Set (Space d)) :
    pLen ξ f Q E = ENNReal.ofReal (lfppLengthIn ξ f Q E) := by
  rw [lfppLengthIn_eq_setIntegral, ofReal_integral_eq_lintegral_ofReal ((integrableOn_lfppIntegrand hQ hf ξ).mono_set inter_subset_left)
    (ae_of_all _ fun t => HigherDimLFPP.lfppIntegrand_nonneg ξ f Q t)]
  rfl

theorem pLen_concat (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {Q Q' : ℝ → Space d} {x y z : Space d} (hQ : IsPcwC1Path Q x y) (hQ' : IsPcwC1Path Q' y z)
    {E : Set (Space d)} (hE : MeasurableSet E) : pLen ξ f (concatPath Q Q') E = pLen ξ f Q E + pLen ξ f Q' E := by
  rw [pLen_eq ξ hf (hQ.concat hQ'), pLen_eq ξ hf hQ, pLen_eq ξ hf hQ', lfppLengthIn_concatPath hf hQ hQ' hE,
    ENNReal.ofReal_add (lfppLengthIn_nonneg _ _ _ _) (lfppLengthIn_nonneg _ _ _ _)]

theorem dens_zero (ξ : ℝ) (f : Space d → ℝ) (x : Space d) : phiW 0 x * Real.exp (ξ * f x) = Real.exp (ξ * f x) := by simp [phiW]

theorem pLen_segPath (ξ : ℝ) (f : Space d → ℝ) (x y : Space d) {E : Set (Space d)} (hE : MeasurableSet E) :
    pLen ξ f (segPath x y) E = eLen ξ f (segment ℝ x y ∩ E) := by
  have h1 : ∀ t, segPath x y t = AffineMap.lineMap x y t := fun t => by
    rw [AffineMap.lineMap_apply_module', HigherDimLFPP.segPath, add_comm]
  rw [eLen, graphLen, inter_comm, ← setLIntegral_indicator hE, lintegral_segment, pLen, inter_comm,
    ← setLIntegral_indicator ((HigherDimLFPP.continuous_segPath x y).measurable hE)]
  refine lintegral_congr fun t => ?_
  by_cases ht : segPath x y t ∈ E
  · rw [indicator_of_mem (show t ∈ segPath x y ⁻¹' E from ht), indicator_of_mem (h1 t ▸ ht), dens_zero, lenDensity, HigherDimLFPP.deriv_segPath,
      ENNReal.ofReal_mul (Real.exp_pos _).le, h1, dist_comm, dist_eq_norm]
  · rw [indicator_of_notMem (show t ∉ segPath x y ⁻¹' E from ht), indicator_of_notMem (h1 t ▸ ht), zero_mul]

theorem eLen_mono (ξ : ℝ) (f : Space d → ℝ) {A B : Set (Space d)} (h : A ⊆ B) : eLen ξ f A ≤ eLen ξ f B := lintegral_mono_set h

/-! ### Chains of segments -/

/-- A path along a chain of segments, which uses each of them once. -/
theorem exists_path_of_chain (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) (s : ℕ → Space d × Space d) (n : ℕ)
    (hs : ∀ i < n, (segment ℝ (s i).1 (s i).2 ∩ segment ℝ (s (i + 1)).1 (s (i + 1)).2).Nonempty) {x y : Space d}
    (hx : x ∈ segment ℝ (s 0).1 (s 0).2) (hy : y ∈ segment ℝ (s n).1 (s n).2) :
    ∃ Q : ℝ → Space d, IsPcwC1Path Q x y ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∃ i ≤ n, Q t ∈ segment ℝ (s i).1 (s i).2) ∧
      ∀ E, MeasurableSet E → pLen ξ f Q E ≤ ∑ i ∈ Finset.range (n + 1), eLen ξ f (segment ℝ (s i).1 (s i).2 ∩ E) := by
  induction n generalizing y with
  | zero =>
    refine ⟨segPath x y, HigherDimLFPP.isPcwC1Path_segPath x y, fun t ht => ⟨0, le_rfl, HigherDimLFPP.segPath_mem_of_convex (convex_segment _ _) hx hy ht⟩, fun E hE => ?_⟩
    rw [pLen_segPath ξ f x y hE, zero_add, Finset.sum_range_one]
    exact eLen_mono ξ f (inter_subset_inter_left _ ((convex_segment _ _).segment_subset hx hy))
  | succ n ih =>
    obtain ⟨p, hp, hp'⟩ := hs n (Nat.lt_succ_self n)
    obtain ⟨Q, hQ, h1, h2⟩ := ih (fun i hi => hs i (hi.trans (Nat.lt_succ_self n))) hp
    refine ⟨concatPath Q (segPath p y), hQ.concat (HigherDimLFPP.isPcwC1Path_segPath p y), ?_, fun E hE => ?_⟩
    · exact HigherDimLFPP.mapsTo_concatPath (V := {w | ∃ i ≤ n + 1, w ∈ segment ℝ (s i).1 (s i).2})
        (fun t ht => by obtain ⟨i, hi, h⟩ := h1 t ht; exact ⟨i, hi.trans (Nat.le_succ n), h⟩)
        (fun t ht => ⟨n + 1, le_rfl, HigherDimLFPP.segPath_mem_of_convex (convex_segment _ _) hp' hy ht⟩)
    · rw [pLen_concat ξ hf hQ (HigherDimLFPP.isPcwC1Path_segPath p y) hE, Finset.sum_range_succ, pLen_segPath ξ f p y hE]
      exact add_le_add (h2 E hE) (eLen_mono ξ f (inter_subset_inter_left _ ((convex_segment _ _).segment_subset hp' hy)))

/-- Two points of a connected finite union of segments are joined by a chain of its segments. -/
theorem exists_chain {F : Finset (Space d × Space d)} (hG : IsPreconnected (⋃ e ∈ F, segment ℝ e.1 e.2)) {e e' : Space d × Space d}
    (he : e ∈ F) (he' : e' ∈ F) : ∃ (n : ℕ) (s : ℕ → Space d × Space d), s 0 = e ∧ s n = e' ∧ (∀ i ≤ n, s i ∈ F) ∧
      ∀ i < n, (segment ℝ (s i).1 (s i).2 ∩ segment ℝ (s (i + 1)).1 (s (i + 1)).2).Nonempty := by
  classical
  set R : Space d × Space d → Prop := fun e' => ∃ (n : ℕ) (s : ℕ → Space d × Space d), s 0 = e ∧ s n = e' ∧ (∀ i ≤ n, s i ∈ F) ∧
      ∀ i < n, (segment ℝ (s i).1 (s i).2 ∩ segment ℝ (s (i + 1)).1 (s (i + 1)).2).Nonempty with hR
  have hR0 : R e := ⟨0, fun _ => e, rfl, rfl, fun _ _ => he, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hstep : ∀ a b, R a → b ∈ F → (segment ℝ a.1 a.2 ∩ segment ℝ b.1 b.2).Nonempty → R b := by
    rintro a b ⟨n, s, h0, hn, hF, hc⟩ hb hab
    refine ⟨n + 1, fun i => if i ≤ n then s i else b, by simp [h0], by simp, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h : i ≤ n
      · simp only [h, ite_true]; exact hF i h
      · simp only [h, ite_false]; exact hb
    · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | h
      · simp only [le_refl, ite_true, Nat.succ_le_iff, lt_irrefl, ite_false, hn]; exact hab
      · simp only [h.le, ite_true, Nat.succ_le_iff.2 h]; exact hc i h
  by_contra hnot
  change ¬ R e' at hnot
  have hcl : ∀ D' : Finset (Space d × Space d), IsClosed (⋃ e ∈ D', segment ℝ e.1 e.2) := fun D' =>
    (D'.isCompact_biUnion fun _ _ => isCompact_segment' _ _).isClosed
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hG _ _ (hcl (F.filter R)) (hcl (F.filter fun e => ¬ R e))
    (fun x hx => by
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
      by_cases h : R a
      · exact Or.inl (mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩, hxa⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩, hxa⟩))
    ⟨e.1, mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩, mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, hR0⟩, left_mem_segment ℝ _ _⟩⟩
    ⟨e'.1, mem_iUnion₂.2 ⟨e', he', left_mem_segment ℝ _ _⟩, mem_iUnion₂.2 ⟨e', Finset.mem_filter.2 ⟨he', hnot⟩, left_mem_segment ℝ _ _⟩⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx1
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx2
  rw [Finset.mem_filter] at ha hb
  exact hb.2 (hstep a b ha.2 hb.1 ⟨x, hxa, hxb⟩)

/-- `s` is a chain of `n + 1` segments of `F` from `e` to `e'`. -/
def IsChain (F : Finset (Space d × Space d)) (e e' : Space d × Space d) (n : ℕ) (s : ℕ → Space d × Space d) : Prop :=
  s 0 = e ∧ s n = e' ∧ (∀ i ≤ n, s i ∈ F) ∧ ∀ i < n, (segment ℝ (s i).1 (s i).2 ∩ segment ℝ (s (i + 1)).1 (s (i + 1)).2).Nonempty

theorem IsChain.shortcut {F : Finset (Space d × Space d)} {e e' : Space d × Space d} {i m : ℕ} {s : ℕ → Space d × Space d} {l : ℕ}
    (h : IsChain F e e' (i + 1 + l + m) s) (hij : (segment ℝ (s i).1 (s i).2 ∩ segment ℝ (s (i + 1 + l)).1 (s (i + 1 + l)).2).Nonempty) :
    IsChain F e e' (i + 1 + m) (fun k => if k ≤ i then s k else s (k + l)) := by
  obtain ⟨h0, hn, hF, hc⟩ := h
  refine ⟨by simp [h0], ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have h1 : ¬ i + 1 + m ≤ i := by omega
    simp only [h1, ite_false]
    rw [show i + 1 + m + l = i + 1 + l + m by omega, hn]
  · by_cases h : k ≤ i
    · simp only [h, ite_true]; exact hF k (by omega)
    · simp only [h, ite_false]; exact hF _ (by omega)
  · rcases lt_trichotomy k i with h | h | h
    · have h1 : k ≤ i := h.le
      have h2 : k + 1 ≤ i := h
      simp only [h1, h2, ite_true]; exact hc k (by omega)
    · subst h
      have h2 : ¬ k + 1 ≤ k := by omega
      simp only [le_refl, ite_true, h2, ite_false]; exact hij
    · have h1 : ¬ k ≤ i := by omega
      have h2 : ¬ k + 1 ≤ i := by omega
      simp only [h1, h2, ite_false]
      rw [show k + 1 + l = k + l + 1 by omega]
      exact hc _ (by omega)

theorem exists_short_chain {F : Finset (Space d × Space d)} (hG : IsPreconnected (⋃ e ∈ F, segment ℝ e.1 e.2)) {e e' : Space d × Space d}
    (he : e ∈ F) (he' : e' ∈ F) : ∃ (n : ℕ) (s : ℕ → Space d × Space d), IsChain F e e' n s ∧
      ∀ i j, i + 2 ≤ j → j ≤ n → Disjoint (segment ℝ (s i).1 (s i).2) (segment ℝ (s j).1 (s j).2) := by
  classical
  have hC : ∃ n, ∃ s, IsChain F e e' n s := exists_chain hG he he'
  obtain ⟨s, hs⟩ := Nat.find_spec hC
  have hmin : ∀ m, m < Nat.find hC → ¬ ∃ s, IsChain F e e' m s := fun m hm => Nat.find_min hC hm
  revert hs hmin
  generalize Nat.find hC = n
  intro hs hmin
  refine ⟨n, s, hs, fun i j hij hj => ?_⟩
  by_contra hnot
  rw [Set.not_disjoint_iff_nonempty_inter] at hnot
  obtain ⟨l, rfl⟩ : ∃ l, j = i + 1 + l := ⟨j - (i + 1), by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + l + m := ⟨n - (i + 1 + l), by omega⟩
  exact hmin (i + 1 + m) (by omega) ⟨_, hs.shortcut hnot⟩

theorem sum_filter_le (ξ : ℝ) (f : Space d → ℝ) {F : Finset (Space d × Space d)} {n : ℕ} {s : ℕ → Space d × Space d} (hF : ∀ i ≤ n, s i ∈ F)
    (hdis : ∀ i j, i + 2 ≤ j → j ≤ n → Disjoint (segment ℝ (s i).1 (s i).2) (segment ℝ (s j).1 (s j).2)) {E : Set (Space d)} (hE : MeasurableSet E)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ i j, p i → p j → i < j → i + 2 ≤ j) :
    ∑ i ∈ (Finset.range (n + 1)).filter p, eLen ξ f (segment ℝ (s i).1 (s i).2 ∩ E) ≤ eLen ξ f ((⋃ e ∈ F, segment ℝ e.1 e.2) ∩ E) := by
  have hd : ((Finset.range (n + 1)).filter p : Set ℕ).PairwiseDisjoint fun i => segment ℝ (s i).1 (s i).2 ∩ E := by
    intro i hi j hj hij
    have hi' := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    have hi'' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'.1)
    have hj'' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj'.1)
    refine Disjoint.mono inter_subset_left inter_subset_left ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis i j (hp i j hi'.2 hj'.2 h) hj''
    · exact (hdis j i (hp j i hj'.2 hi'.2 h) hi'').symm
  simp only [eLen, graphLen]
  rw [← lintegral_biUnion_finset hd fun i _ => (isCompact_segment' _ _).isClosed.measurableSet.inter hE]
  refine lintegral_mono_set (iUnion₂_subset fun i hi => inter_subset_inter_left _ ?_)
  exact subset_biUnion_of_mem (u := fun e : Space d × Space d => segment ℝ e.1 e.2) (hF i (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)))

/-- In a shortest chain the segments which are not consecutive are disjoint, so the sum of the lengths is at most twice the length of the union. -/
theorem exists_path_twice (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {A : Set (Space d)} (hA : SegU A) (hAc : IsPreconnected A) {x y : Space d}
    (hx : x ∈ A) (hy : y ∈ A) : ∃ Q : ℝ → Space d, IsPcwC1Path Q x y ∧ MapsTo Q (Icc 0 1) A ∧
      ∀ E, MeasurableSet E → pLen ξ f Q E ≤ 2 * eLen ξ f (A ∩ E) := by
  obtain ⟨F, rfl⟩ := hA
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  obtain ⟨e', he', hye⟩ := mem_iUnion₂.1 hy
  obtain ⟨n, s, ⟨h0, hn, hF, hc⟩, hdis⟩ := exists_short_chain hAc he he'
  subst h0 hn
  obtain ⟨Q, hQ, h1, h2⟩ := exists_path_of_chain ξ hf s n hc hxe hye
  refine ⟨Q, hQ, fun t ht => ?_, fun E hE => (h2 E hE).trans ?_⟩
  · obtain ⟨i, hi, h⟩ := h1 t ht
    exact mem_iUnion₂.2 ⟨s i, hF i hi, h⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => Even i), two_mul]
  refine add_le_add (sum_filter_le ξ f hF hdis hE _ fun i j hi hj hij => ?_) (sum_filter_le ξ f hF hdis hE _ fun i j hi hj hij => ?_)
  · obtain ⟨a, rfl⟩ := hi; obtain ⟨b, rfl⟩ := hj; omega
  · obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.1 hi; obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.1 hj; omega

/-! ### The crossing of a shell -/

/-- The last time at the lower level before the first time at the upper level. -/
theorem exists_slab {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {p q : ℝ} (h0 : g 0 ≤ p) (hpq : p < q) (h1 : q ≤ g 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ g a = p ∧ g b = q ∧ ∀ t ∈ Icc a b, g t ∈ Icc p q := by
  set B : Set ℝ := Icc 0 1 ∩ g ⁻¹' {q} with hB
  have hBc : IsClosed B := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨b₀, hb₀, hb₀'⟩ := intermediate_value_Icc zero_le_one hg (show q ∈ Icc (g 0) (g 1) from ⟨by linarith, h1⟩)
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  have hb : sInf B ∈ B := hBc.csInf_mem ⟨b₀, hb₀, hb₀'⟩ hBb
  set b := sInf B
  have hgb : g b = q := hb.2
  have hlt : ∀ t ∈ Icc 0 b, g t ≤ q := fun t ht => by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1 (hg.mono (Icc_subset_Icc_right (ht.2.trans hb.1.2))) (show q ∈ Icc (g 0) (g t) from ⟨by linarith, hcon.le⟩)
    have h2 : b ≤ s := csInf_le hBb ⟨⟨hs.1, hs.2.trans (ht.2.trans hb.1.2)⟩, hs'⟩
    rw [le_antisymm hs.2 (ht.2.trans h2)] at hs'
    linarith
  set A : Set ℝ := Icc 0 b ∩ g ⁻¹' {p} with hA
  have hgb' : ContinuousOn g (Icc 0 b) := hg.mono (Icc_subset_Icc_right hb.1.2)
  have hAc : IsClosed A := hgb'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨a₀, ha₀, ha₀'⟩ := intermediate_value_Icc hb.1.1 hgb' (show p ∈ Icc (g 0) (g b) from ⟨h0, by linarith⟩)
  have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  have ha : sSup A ∈ A := hAc.csSup_mem ⟨a₀, ha₀, ha₀'⟩ hAb
  set a := sSup A
  have hga : g a = p := ha.2
  have hab : a < b := lt_of_le_of_ne ha.1.2 fun h => by rw [h] at hga; linarith
  refine ⟨a, b, ha.1.1, hab, hb.1.2, hga, hgb, fun t ht => ⟨?_, hlt t ⟨ha.1.1.trans ht.1, ht.2⟩⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.2 (hgb'.mono (Icc_subset_Icc_left (ha.1.1.trans ht.1))) (show p ∈ Icc (g t) (g b) from ⟨hcon.le, by linarith⟩)
  have h2 : s ≤ a := le_csSup hAb ⟨⟨(ha.1.1.trans ht.1).trans hs.1, hs.2⟩, hs'⟩
  rw [le_antisymm (h2.trans ht.1) hs.1] at hs'
  linarith

theorem continuous_supD (z : Space d) : Continuous (supD z) := by unfold supD; fun_prop

/-- The closed shell `{r₁ ≤ |x - z|_∞ ≤ r₂}`. -/
def shl (z : Space d) (r₁ r₂ : ℝ) : Set (Space d) := {x | r₁ ≤ supD z x ∧ supD z x ≤ r₂}

theorem measurableSet_shl (z : Space d) (r₁ r₂ : ℝ) : MeasurableSet (shl z r₁ r₂) :=
  ((isClosed_le continuous_const (continuous_supD z)).inter (isClosed_le (continuous_supD z) continuous_const)).measurableSet

theorem exists_crossing (ξ : ℝ) {f : Space d → ℝ} (hf : Continuous f) {A : Set (Space d)} (hA : SegU A) (hAc : IsPreconnected A) {x y z : Space d}
    (hx : x ∈ A) (hy : y ∈ A) {r₁ r₂ : ℝ} (hr : r₁ < r₂) (hx' : supD z x ≤ r₁) (hy' : r₂ ≤ supD z y) :
    ∃ (Q : ℝ → Space d) (q q' : Space d), IsPcwC1Path Q q q' ∧ supD z q = r₁ ∧ supD z q' = r₂ ∧ MapsTo Q (Icc 0 1) (A ∩ shl z r₁ r₂) ∧
      weightedLength ξ f Q ≤ 2 * eLen ξ f (A ∩ shl z r₁ r₂) := by
  obtain ⟨Q, hQ, h1, h2⟩ := exists_path_twice ξ hf hA hAc hx hy
  obtain ⟨a, b, ha, hab, hb, hga, hgb, hm⟩ := exists_slab ((continuous_supD z).comp_continuousOn hQ.continuousOn) (p := r₁) (q := r₂)
    (by simpa [hQ.source] using hx') hr (by simpa [hQ.target] using hy')
  refine ⟨HigherDimLFPP.subPath Q a b, Q a, Q b, hQ.subPath ha hab.le hb, hga, hgb, fun t ht => ?_, ?_⟩
  · have ht' := HigherDimLFPP.affine_mem_Icc hab.le ht
    exact ⟨h1 ⟨ha.trans ht'.1, ht'.2.trans hb⟩, hm _ ht'⟩
  · refine (weightedLength_subPath_le ξ f Q hab).trans ((lintegral_mono_set fun t ht => ?_).trans (h2 _ (measurableSet_shl z r₁ r₂)))
    exact ⟨⟨ha.trans ht.1, ht.2.trans hb⟩, hm t ht⟩

end NonposCharge.Proofs.Occ
