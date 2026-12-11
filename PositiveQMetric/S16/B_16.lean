import PositiveQMetric.S16.B_Inputs
import PositiveQMetric.Metric.Internal
import PositiveQMetric.S16.GateIntervals
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Order

/-!
# Original labels and general restoration (SV-16.16)

Proposition 13.19, source lines 3679–3685. All labels below belong to the
ORIGINAL path. Earlier inserted paths are finite actual `E` curves, and the
only use of their geometry is that their images miss the target region.
No length bound is applied to an earlier inserted canonical path.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal BigOperators Topology

namespace PositiveQMetric
namespace S16BOriginalLedger

variable {X : Type*} {E : ExtMetric X} {P : ℝ → X} {a b : ℝ}

/-- The empty ledger, used when a target has already been swallowed. -/
def empty (E : ExtMetric X) (P : ℝ → X) (a b : ℝ) : S16BOriginalLedger E P a b where
  count := 0
  left := fun i => Fin.elim0 i
  right := fun i => Fin.elim0 i
  curve := fun i => Fin.elim0 i
  start := fun i => Fin.elim0 i
  finish := fun i => Fin.elim0 i
  left_mem := fun i => Fin.elim0 i
  right_mem := fun i => Fin.elim0 i
  ordered := fun i => Fin.elim0 i
  interval := fun i => Fin.elim0 i
  isCurve := fun i => Fin.elim0 i
  finite_length := fun i => Fin.elim0 i
  source := fun i => Fin.elim0 i
  target := fun i => Fin.elim0 i

@[simp] theorem insertedCost_empty : (empty E P a b).insertedCost = 0 := by
  simp [insertedCost, empty]

@[simp] theorem paidTimes_empty : (empty E P a b).paidTimes = ∅ := by
  simp [paidTimes, empty]

/-- One actual replacement, retaining its two original time labels. -/
def single (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (Q : ℝ → X) (q₀ q₁ : ℝ) (hQ : E.IsCurve Q q₀ q₁)
    (hfinite : E.len Q q₀ q₁ ≠ ∞) (hsource : Q q₀ = P s) (htarget : Q q₁ = P t) :
    S16BOriginalLedger E P a b where
  count := 1
  left := fun _ => s
  right := fun _ => t
  curve := fun _ => Q
  start := fun _ => q₀
  finish := fun _ => q₁
  left_mem := fun _ => hs
  right_mem := fun _ => ht
  ordered := fun i j hij => (not_lt_of_ge (Subsingleton.elim j i).le hij).elim
  interval := fun _ => hst
  isCurve := fun _ => hQ
  finite_length := fun _ => hfinite
  source := fun _ => hsource
  target := fun _ => htarget

/-- If both new deletion labels are retained original labels, each old
insertion is retained whole or swallowed whole. This is the chronological
argument behind the finite-family induction in SV-16.16. -/
theorem keepsOrSwallows_of_originalEndpoints
    (L old : S16BOriginalLedger E P a b) (h : L.OriginalEndpoints old) :
    L.KeepsOrSwallows old := by
  classical
  intro j
  by_cases hswallow : ∃ i, L.left i ≤ old.left j ∧ old.right j ≤ L.right i
  · exact Or.inr hswallow
  · left
    intro i
    have hl := (h i j).1
    have hr := (h i j).2
    by_cases hbefore : old.right j ≤ L.left i
    · exact Or.inl hbefore
    · right
      by_contra hafter
      have hls : L.left i ≤ old.left j := by
        by_contra hn
        exact hl ⟨lt_of_not_ge hn, lt_of_not_ge hbefore⟩
      have hre : old.right j ≤ L.right i := by
        by_contra hn
        exact hr ⟨lt_of_not_ge hafter, lt_of_not_ge hn⟩
      exact hswallow ⟨i, hls, hre⟩

/-- Earlier paths outside `W` have both original endpoint labels outside
`W`. Their intermediate ORIGINAL pieces can have visited `W`; no contrary
assumption is made. -/
theorem original_endpoints_outside {W : Set X}
    (old : S16BOriginalLedger E P a b) (h : old.InRegion Wᶜ) (i : Fin old.count) :
    P (old.left i) ∉ W ∧ P (old.right i) ∉ W := by
  constructor
  · rw [← old.source i]
    exact h i (left_mem_Icc.mpr (old.isCurve i).1)
  · rw [← old.target i]
    exact h i (right_mem_Icc.mpr (old.isCurve i).1)

/-- Retained original labels form a closed set. -/
def retainedTimes (old : S16BOriginalLedger E P a b) : Set ℝ :=
  {t | ∀ i, t ∉ Ioo (old.left i) (old.right i)}

theorem isClosed_retainedTimes (old : S16BOriginalLedger E P a b) :
    IsClosed old.retainedTimes := by
  convert (isClosed_iInter fun i : Fin old.count =>
    (isOpen_Ioo : IsOpen (Ioo (old.left i) (old.right i))).isClosed_compl) using 1
  ext t
  simp [retainedTimes]

/-- A finite sum of perturbations supported in regions disjoint from the
target working region vanishes there. No measurability/choice is involved. -/
theorem sum_profiles_eq_zero_on_disjoint {ι : Type*} [Fintype ι]
    [TopologicalSpace X] (W : Set X) (working : ι → Set X) (g : ι → X → ℝ)
    (hsupport : ∀ i, tsupport (g i) ⊆ working i)
    (hdisjoint : ∀ i, Disjoint W (working i)) :
    ∀ x ∈ W, (∑ i, g i x) = 0 := by
  intro x hx
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact Set.disjoint_left.mp (hdisjoint i) hx (hsupport i hs)

/-- The same original local arm has identical cost under profiles agreeing
on `W`. This statement says nothing about the total first-to-last span
outside `W` or about lengths of previously inserted paths. -/
theorem local_arm_weight_unchanged (D : ExtMetric X) (f g : X → ℝ) (ξ : ℝ)
    {W : Set X} (hg : ∀ x ∈ W, g x = 0) {s t : ℝ}
    (hP : MapsTo P (Icc s t) W) :
    D.weightedLen (fun x => Real.exp (-ξ * (f x + g x))) P s t =
      D.weightedLen (fun x => Real.exp (-ξ * f x)) P s t := by
  apply D.weightedLen_congr_weight
  intro u hu
  rw [hg _ (hP hu), add_zero]

/-- Refresh a past contact after a finite family of previous insertions.
The reading is applied after the LAST old right label before the surviving
visit. Its arm is an original subarm. -/
theorem exists_retained_past_contact
    (old : S16BOriginalLedger E P a b) {W : Set X} (hold : old.InRegion Wᶜ)
    (C : Set ℝ) {e t : ℝ} (het : e ≤ t) (ht : t ∉ old.paidTimes)
    (hread : ∀ r ∈ Icc e t, r = e ∨ P r ∉ W → ∃ s ∈ C, r ≤ s ∧ s ≤ t) :
    ∃ s ∈ C ∩ old.retainedTimes, e ≤ s ∧ s ≤ t := by
  classical
  let S : Finset ℝ := (insert e (Finset.univ.image old.right)).filter (fun r => r ≤ t)
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, het⟩
  let q := S.max' ⟨e, heS⟩
  have hqS : q ∈ S := Finset.max'_mem _ _
  have heq : e ≤ q := Finset.le_max' _ _ heS
  have hqt : q ≤ t := (Finset.mem_filter.mp hqS).2
  have hqread : q = e ∨ P q ∉ W := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hqS).1 with hq | hq
    · exact Or.inl hq
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
      exact Or.inr (hi ▸ (old.original_endpoints_outside hold i).2)
  obtain ⟨s, hs, hqs, hst⟩ := hread q ⟨heq, hqt⟩ hqread
  refine ⟨s, ⟨hs, ?_⟩, heq.trans hqs, hst⟩
  intro j hsj
  have hnot : t ∉ Icc (old.left j) (old.right j) :=
    fun hmem => ht (mem_iUnion.mpr ⟨j, hmem⟩)
  have hrjt : old.right j < t := by
    by_contra hn
    exact hnot ⟨hsj.1.le.trans hst, le_of_not_gt hn⟩
  have hrS : old.right j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), hrjt.le⟩
  have hrq : old.right j ≤ q := Finset.le_max' _ _ hrS
  exact (not_lt_of_ge (hrq.trans hqs)) hsj.2

/-- The outgoing analogue, using the FIRST old left label after the surviving
visit. Earlier inserted curves are never treated as original arms. -/
theorem exists_retained_future_contact
    (old : S16BOriginalLedger E P a b) {W : Set X} (hold : old.InRegion Wᶜ)
    (C : Set ℝ) {t e : ℝ} (hte : t ≤ e) (ht : t ∉ old.paidTimes)
    (hread : ∀ r ∈ Icc t e, r = e ∨ P r ∉ W → ∃ s ∈ C, t ≤ s ∧ s ≤ r) :
    ∃ s ∈ C ∩ old.retainedTimes, t ≤ s ∧ s ≤ e := by
  classical
  let S : Finset ℝ := (insert e (Finset.univ.image old.left)).filter (fun r => t ≤ r)
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hte⟩
  let q := S.min' ⟨e, heS⟩
  have hqS : q ∈ S := Finset.min'_mem _ _
  have hqe : q ≤ e := Finset.min'_le _ _ heS
  have htq : t ≤ q := (Finset.mem_filter.mp hqS).2
  have hqread : q = e ∨ P q ∉ W := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hqS).1 with hq | hq
    · exact Or.inl hq
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
      exact Or.inr (hi ▸ (old.original_endpoints_outside hold i).1)
  obtain ⟨s, hs, hts, hsq⟩ := hread q ⟨htq, hqe⟩ hqread
  refine ⟨s, ⟨hs, ?_⟩, hts, hsq.trans hqe⟩
  intro j hsj
  have hnot : t ∉ Icc (old.left j) (old.right j) :=
    fun hmem => ht (mem_iUnion.mpr ⟨j, hmem⟩)
  have htlj : t < old.left j := by
    by_contra hn
    exact hnot ⟨le_of_not_gt hn, hts.trans hsj.2.le⟩
  have hlS : old.left j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), htlj.le⟩
  have hql : q ≤ old.left j := Finset.min'_le _ _ hlS
  exact (not_lt_of_ge (hsq.trans hql)) hsj.1

/-- SV-16.16's general restoration, including finite previous insertions.
The contact hypotheses are precisely local original-time reads and a local
contact-to-tree-to-contact distance bound; no restoration ledger is a premise.
The compact contact set is furnished by the closed reserves of SV-16.10.
-/
theorem general_restoration_of_original_contacts
    (old : S16BOriginalLedger E P a b) {W K : Set X} (hold : old.InRegion Wᶜ)
    (ha : P a ∉ W) (hb : P b ∉ W)
    (C : Set ℝ) (hCc : IsCompact C) (hCab : C ⊆ Icc a b)
    (hCW : ∀ t ∈ C, P t ∈ W)
    (hpast : ∀ t ∈ Icc a b, P t ∈ K →
      ∀ r ∈ Icc a t, P r ∉ W → ∃ s ∈ C, r ≤ s ∧ s ≤ t)
    (hfuture : ∀ t ∈ Icc a b, P t ∈ K →
      ∀ r ∈ Icc t b, P r ∉ W → ∃ s ∈ C, t ≤ s ∧ s ≤ r)
    {routeBound reserve : ℝ} (hreserve : 0 < reserve) (hslack : routeBound < reserve)
    (hroute : ∀ s (hs : s ∈ C) t (ht : t ∈ C),
      E.internal W (⟨P s, hCW s hs⟩, ⟨P t, hCW t ht⟩) ≤ ENNReal.ofReal routeBound) :
    ∃ L : S16BOriginalLedger E P a b,
      L.count ≤ 1 ∧ L.CoversRemaining old K ∧ L.InRegion W ∧
      L.OriginalEndpoints old ∧ L.KeepsOrSwallows old ∧ L.insertedCost ≤ reserve := by
  classical
  let B : Set ℝ := {t | t ∈ Icc a b ∧ P t ∈ K ∧ t ∉ old.paidTimes}
  by_cases hB : B.Nonempty
  swap
  · let L := empty E P a b
    have he : L.OriginalEndpoints old := by intro i; exact Fin.elim0 i
    refine ⟨L, by simp [L, empty], ?_, ?_, he,
      L.keepsOrSwallows_of_originalEndpoints old he, ?_⟩
    · intro t ht hK hpaid
      exact (hB ⟨t, ht, hK, hpaid⟩).elim
    · intro i
      exact Fin.elim0 i
    · simpa [L] using hreserve.le
  have hpast' (t : ℝ) (ht : t ∈ B) :
      ∃ s ∈ C ∩ old.retainedTimes, a ≤ s ∧ s ≤ t := by
    apply old.exists_retained_past_contact hold C ht.1.1 ht.2.2
    intro r hr hread
    apply hpast t ht.1 ht.2.1 r hr
    rcases hread with rfl | hout
    · exact ha
    · exact hout
  have hfuture' (t : ℝ) (ht : t ∈ B) :
      ∃ s ∈ C ∩ old.retainedTimes, t ≤ s ∧ s ≤ b := by
    apply old.exists_retained_future_contact hold C ht.1.2 ht.2.2
    intro r hr hread
    apply hfuture t ht.1 ht.2.1 r hr
    rcases hread with rfl | hout
    · exact hb
    · exact hout
  have hretC : IsCompact (C ∩ old.retainedTimes) :=
    hCc.inter_right old.isClosed_retainedTimes
  obtain ⟨v, hv⟩ := hB
  obtain ⟨s₀, hs₀, _⟩ := hpast' v hv
  obtain ⟨s, hs, hmin⟩ := hretC.exists_isMinOn ⟨s₀, hs₀⟩ continuousOn_id
  obtain ⟨t, ht, hmax⟩ := hretC.exists_isMaxOn ⟨s₀, hs₀⟩ continuousOn_id
  have hst : s ≤ t := hmin ht
  have hint : E.internal W (⟨P s, hCW s hs.1⟩, ⟨P t, hCW t ht.1⟩) <
      ENNReal.ofReal reserve := (hroute s hs.1 t ht.1).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hreserve).mpr hslack)
  rw [E.internal_eq_iInf_len] at hint
  simp only [iInf_lt_iff] at hint
  obtain ⟨Q, q₀, q₁, hQ, hQW, hQs, hQt, hlen⟩ := hint
  have hfinite : E.len Q q₀ q₁ ≠ ∞ := ne_top_of_lt (hlen.trans ENNReal.ofReal_lt_top)
  let L := single s t (hCab hs.1) (hCab ht.1) hst Q q₀ q₁ hQ hfinite hQs hQt
  have hends : L.OriginalEndpoints old := by
    intro i j
    exact ⟨hs.2 j, ht.2 j⟩
  refine ⟨L, le_rfl, ?_, ?_, hends,
    L.keepsOrSwallows_of_originalEndpoints old hends, ?_⟩
  · intro r hr hK hpaid
    obtain ⟨u, hu, _, hur⟩ := hpast' r ⟨hr, hK, hpaid⟩
    obtain ⟨v, hv, hrv, _⟩ := hfuture' r ⟨hr, hK, hpaid⟩
    exact mem_iUnion.mpr ⟨⟨0, by change 0 < 1; omega⟩,
      (hmin hu).trans hur, hrv.trans (hmax hv)⟩
  · intro i
    exact hQW
  · change (∑ _i : Fin 1, (E.len Q q₀ q₁).toReal) ≤ reserve
    simpa only [Fin.sum_univ_one] using
      ENNReal.toReal_le_of_le_ofReal hreserve.le hlen.le

/-- Inactive restoration on retained original pieces, using the existing
one-interval-per-gate selection, with the gate charged for each replacement
recorded. For that selection the ambient space is ORIGINAL TIME, so its
auxiliary gate sets are compact contact-time sets. Actual replacement paths
still live in the original metric space. Distinct replacements are charged to
distinct gates (`leaf` is injective), each replacement lies in the buffer of
its own gate, and its original `E` length is below that gate's connector cost.
-/
theorem inactive_hybrid_restoration_labelled
    {I : Type*} [Fintype I]
    (old : S16BOriginalLedger E P a b) {W K : Set X} (hold : old.InRegion Wᶜ)
    (hab : a ≤ b) (ha : P a ∉ W) (hb : P b ∉ W)
    (C : I → Set ℝ) (hCc : ∀ i, IsCompact (C i)) (hCab : ∀ i, C i ⊆ Icc a b)
    (hCdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCW : ∀ i t, t ∈ C i → P t ∈ W)
    (label : {t | t ∈ Icc a b ∧ P t ∈ K} → I)
    (hread : S16BInactiveContactReadingInput P a b W K C label)
    (gate : I → Set X) (cost : I → ℝ)
    (hconnect : ∀ i s, s ∈ C i → ∀ t, t ∈ C i → s ≤ t →
      ∃ Q : Path (E.pt (P s)) (E.pt (P t)),
        (∀ u, E.val (Q u) ∈ gate i) ∧
        LQGMetric.MetricGeometry.pathLength Q < ENNReal.ofReal (cost i)) :
    ∃ L : S16BOriginalLedger E P a b,
      L.count ≤ Fintype.card I ∧ L.CoversRemaining old K ∧
      L.OriginalEndpoints old ∧ L.KeepsOrSwallows old ∧
      ∃ leaf : Fin L.count → I, Function.Injective leaf ∧
        (∀ j, MapsTo (L.curve j) (Icc (L.start j) (L.finish j)) (gate (leaf j))) ∧
        (∀ j, E.len (L.curve j) (L.start j) (L.finish j) <
          ENNReal.ofReal (cost (leaf j))) := by
  classical
  let B : Set ℝ := {t | t ∈ Icc a b ∧ P t ∈ K ∧ t ∉ old.paidTimes}
  let Cr : I → Set ℝ := fun i => C i ∩ old.retainedTimes
  let lab : B → I := fun t => label ⟨t, t.2.1, t.2.2.1⟩
  have hCr (i : I) : IsCompact (Cr i) := (hCc i).inter_right old.isClosed_retainedTimes
  have hCrab (i : I) : Cr i ⊆ Icc a b := inter_subset_left.trans (hCab i)
  have hCrdisj : Pairwise (fun i j => Disjoint (Cr i) (Cr j)) :=
    fun i j hij => (hCdisj hij).mono inter_subset_left inter_subset_left
  have hstart (i : I) : a ∉ Cr i := fun hin => ha (hCW i a hin.1)
  have hpast (t : B) (r : ℝ) (hr : r ∈ Icc a (t : ℝ))
      (hqual : r = a ∨ ∃ j, j ≠ lab t ∧ r ∈ Cr j) :
      ∃ s ∈ Cr (lab t), r ≤ s ∧ s ≤ (t : ℝ) := by
    apply old.exists_retained_past_contact hold (C (lab t)) hr.2 t.2.2.2
    intro q hq hqqual
    apply hread.1 ⟨t, t.2.1, t.2.2.1⟩ q ⟨hr.1.trans hq.1, hq.2⟩
    rcases hqqual with rfl | hout
    · rcases hqual with rfl | ⟨j, hj, hjr⟩
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, hjr.1⟩
    · exact Or.inl hout
  have hfuture (t : B) : ∃ s ∈ Cr (lab t), (t : ℝ) ≤ s := by
    obtain ⟨s, hs, hts, _⟩ := old.exists_retained_future_contact hold (C (lab t))
      t.2.1.2 t.2.2.2 (by
        intro q hq hqual
        apply hread.2 ⟨t, t.2.1, t.2.2.1⟩ q hq
        rcases hqual with rfl | hout
        · exact hb
        · exact hout)
    exact ⟨s, hs, hts⟩
  obtain ⟨intervals, horder, hnodup, hcount, hdata, hcover⟩ :=
    s16_exists_one_interval_per_gate (fun t : ℝ => t) Cr Cr B lab hab
      (fun _ ht => ht.1) hCr hCrab (fun _ _ ht => ht) hCrdisj hstart hpast hfuture
  have hpaths (j : Fin intervals.length) := hconnect (intervals.get j).gate
    (intervals.get j).start (hdata _ (List.get_mem _ _)).2.1.1
    (intervals.get j).stop (hdata _ (List.get_mem _ _)).2.2.1
    (hdata _ (List.get_mem _ _)).1
  choose Q hQregion hQcost using hpaths
  have hQfinite (j : Fin intervals.length) :
      LQGMetric.MetricGeometry.pathLength (Q j) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQcost j).le
  let L : S16BOriginalLedger E P a b := {
    count := intervals.length
    left := fun j => (intervals.get j).start
    right := fun j => (intervals.get j).stop
    curve := fun j => E.val ∘ (Q j).extend
    start := fun _ => 0
    finish := fun _ => 1
    left_mem := fun j => hCab _ (hdata _ (List.get_mem _ _)).2.1.1
    right_mem := fun j => hCab _ (hdata _ (List.get_mem _ _)).2.2.1
    ordered := fun i j hij => horder.rel_get_of_lt hij
    interval := fun j => (hdata _ (List.get_mem _ _)).1
    isCurve := fun j => ⟨zero_le_one, (Q j).continuous_extend.continuousOn⟩
    finite_length := hQfinite
    source := fun j => congrArg E.val (Q j).extend_zero
    target := fun j => congrArg E.val (Q j).extend_one }
  have hends : L.OriginalEndpoints old := by
    intro i j
    exact ⟨(hdata _ (List.get_mem _ _)).2.1.2 j,
      (hdata _ (List.get_mem _ _)).2.2.2 j⟩
  let leaf : Fin intervals.length → I := fun j => (intervals.get j).gate
  have hinj : Function.Injective leaf := by
    intro j k hjk
    let j' : Fin (intervals.map S16GateInterval.gate).length := ⟨j, by simpa using j.2⟩
    let k' : Fin (intervals.map S16GateInterval.gate).length := ⟨k, by simpa using k.2⟩
    change (intervals.get j).gate = (intervals.get k).gate at hjk
    have hm : (intervals.map S16GateInterval.gate).get j' =
        (intervals.map S16GateInterval.gate).get k' := by
      simpa only [j', k', List.get_eq_getElem, List.getElem_map] using hjk
    have hidx := congrArg (fun q : Fin (intervals.map S16GateInterval.gate).length => q.val)
      (hnodup.injective_get hm)
    exact Fin.ext hidx
  refine ⟨L, hcount, ?_, hends, L.keepsOrSwallows_of_originalEndpoints old hends,
    leaf, hinj, ?_, fun j => hQcost j⟩
  · intro t ht hK hpaid
    obtain ⟨R, hR, htR⟩ := hcover t ⟨ht, hK, hpaid⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hR
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change t ∈ Icc (intervals.get j).start (intervals.get j).stop
    simpa only [hj] using htR
  · intro j t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    change E.val ((Q j).extend t) ∈ gate (intervals.get j).gate
    rw [Path.extend_apply (Q j) ht]
    exact hQregion j ⟨t, ht⟩

/-- Gate-labelled replacements cost at most the full finite sum of the gate
costs: each gate is charged at most once. -/
theorem insertedCost_le_sum_of_labels {I : Type*} [Fintype I]
    (L : S16BOriginalLedger E P a b) (leaf : Fin L.count → I)
    (hinj : Function.Injective leaf) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hlen : ∀ j, E.len (L.curve j) (L.start j) (L.finish j) <
      ENNReal.ofReal (c (leaf j))) :
    L.insertedCost ≤ ∑ i, c i := by
  classical
  calc L.insertedCost
      = ∑ j, (E.len (L.curve j) (L.start j) (L.finish j)).toReal := rfl
    _ ≤ ∑ j, c (leaf j) :=
        Finset.sum_le_sum fun j _ => (ENNReal.toReal_lt_of_lt_ofReal (hlen j)).le
    _ = ∑ i ∈ Finset.univ.image leaf, c i :=
        (Finset.sum_image (fun j _ k _ h => hinj h)).symm
    _ ≤ ∑ i, c i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hc i)

/-- The strict form: for a nonempty gate set with positive gate costs, the
inserted original length is strictly below the full finite sum. This is the
bound `< ∑ᵢ (2δ + ℓ_E Kᵢ)` of SV-16.15, including the case of no replacement. -/
theorem insertedCost_lt_sum_of_labels {I : Type*} [Fintype I] [Nonempty I]
    (L : S16BOriginalLedger E P a b) (leaf : Fin L.count → I)
    (hinj : Function.Injective leaf) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (hlen : ∀ j, E.len (L.curve j) (L.start j) (L.finish j) <
      ENNReal.ofReal (c (leaf j))) :
    L.insertedCost < ∑ i, c i := by
  classical
  rcases isEmpty_or_nonempty (Fin L.count) with hempty | hne
  · have hzero : L.insertedCost = 0 := by
      simp [insertedCost, Finset.univ_eq_empty]
    rw [hzero]
    exact Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  · calc L.insertedCost
        = ∑ j, (E.len (L.curve j) (L.start j) (L.finish j)).toReal := rfl
      _ < ∑ j, c (leaf j) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun j _ => ENNReal.toReal_lt_of_lt_ofReal (hlen j)
      _ = ∑ i ∈ Finset.univ.image leaf, c i :=
          (Finset.sum_image (fun j _ k _ h => hinj h)).symm
      _ ≤ ∑ i, c i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => (hc i).le)

/-- Inactive restoration on retained original pieces (unlabelled form, with
an arbitrary budget above the full gate sum), as used for hybrids. -/
theorem inactive_hybrid_restoration_of_original_contacts
    {I : Type*} [Fintype I]
    (old : S16BOriginalLedger E P a b) {W K : Set X} (hold : old.InRegion Wᶜ)
    (hab : a ≤ b) (ha : P a ∉ W) (hb : P b ∉ W)
    (C : I → Set ℝ) (hCc : ∀ i, IsCompact (C i)) (hCab : ∀ i, C i ⊆ Icc a b)
    (hCdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hCW : ∀ i t, t ∈ C i → P t ∈ W)
    (label : {t | t ∈ Icc a b ∧ P t ∈ K} → I)
    (hread : S16BInactiveContactReadingInput P a b W K C label)
    (gate : I → Set X) (hgate : ∀ i, gate i ⊆ W)
    {δ ε : ℝ} (stub : I → ℝ) (hδ : 0 < δ) (hstub : ∀ i, 0 ≤ stub i)
    (hsum : (∑ i, (2 * δ + stub i)) < ε)
    (hconnect : ∀ i s, s ∈ C i → ∀ t, t ∈ C i → s ≤ t →
      ∃ Q : Path (E.pt (P s)) (E.pt (P t)),
        (∀ u, E.val (Q u) ∈ gate i) ∧
        LQGMetric.MetricGeometry.pathLength Q < ENNReal.ofReal (2 * δ + stub i)) :
    ∃ L : S16BOriginalLedger E P a b,
      L.count ≤ Fintype.card I ∧ L.CoversRemaining old K ∧ L.InRegion W ∧
      L.OriginalEndpoints old ∧ L.KeepsOrSwallows old ∧ L.insertedCost < ε := by
  obtain ⟨L, hcount, hcover, hends, hwhole, leaf, hinj, hgateL, hlen⟩ :=
    old.inactive_hybrid_restoration_labelled hold hab ha hb C hCc hCab hCdisj hCW
      label hread gate (fun i => 2 * δ + stub i) hconnect
  refine ⟨L, hcount, hcover, fun j => (hgateL j).mono_right (hgate (leaf j)),
    hends, hwhole, ?_⟩
  exact (L.insertedCost_le_sum_of_labels leaf hinj (fun i => 2 * δ + stub i)
    (fun i => by linarith [hstub i]) hlen).trans_lt hsum

end S16BOriginalLedger

/-- SV-16.16's general restoration input follows from the earlier LOCAL
contact data. The fixed reserve is `2δ + L_T + 1`; no path-dependent constant
is chosen. This supplies the general-restoration premise of `B_17`. -/
theorem s16B_general_restoration_of_local_contact_data
    {X I : Type*} [Fintype I] (D E : ExtMetric X) (w : X → ℝ)
    (W U K : Set X) (gate : I → Set X)
    (A threshold c₁ δ L_T : ℝ) (stub : I → ℝ)
    (hδ : 0 < δ) (hL_T : 0 ≤ L_T)
    (hdata : S16BLocalContactDataInput D E w W U K gate A threshold c₁ δ L_T stub) :
    S16BGeneralRestorationInput D E w W K A δ L_T := by
  intro P a b hP
  obtain ⟨C, hCc, hCab, hdisj, hCW, hread, hroute, hinactive, hconnect⟩ := hdata P a b hP
  have hCW' : ∀ t ∈ ⋃ i, C i, P t ∈ W := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact hCW i t hi
  have hCab' : (⋃ i, C i) ⊆ Icc a b := iUnion_subset hCab
  let old := S16BOriginalLedger.empty E P a b
  have hold : old.InRegion Wᶜ := by intro i; exact Fin.elim0 i
  obtain ⟨L, hcount, hcover, hlocal, _, _, hcost⟩ :=
    old.general_restoration_of_original_contacts hold hP.2.2.1 hP.2.2.2.1
      (⋃ i, C i) (isCompact_iUnion hCc) hCab' hCW' hread.1 hread.2
      (by positivity : 0 < 2 * δ + L_T + 1) (by linarith : 2 * δ + L_T < 2 * δ + L_T + 1)
      (fun s hs t ht => hroute s hs t ht (hCW' s hs) (hCW' t ht))
  refine ⟨L, hcount, ?_, hlocal, hcost⟩
  intro t ht hK
  exact hcover t ht hK (by simp [old])

/-- SV-16.15's inactive restoration input follows from the earlier LOCAL
contact data, with the sharp budget `∑ᵢ (2δ + stubᵢ)` fixed in SV-16.9: at most
one replacement per gate, each inside its own gate buffer, covering every
original carrier visit. The leaf set is nonempty, as in the blueprint's
substantive case (an empty eligible class is handled before this point). -/
theorem s16B_inactive_restoration_of_local_contact_data
    {X I : Type*} [Fintype I] [Nonempty I] (D E : ExtMetric X) (w : X → ℝ)
    (W U K : Set X) (gate : I → Set X)
    (A threshold c₁ δ L_T : ℝ) (stub : I → ℝ)
    (hδ : 0 < δ) (hstub : ∀ i, 0 ≤ stub i)
    (hdata : S16BLocalContactDataInput D E w W U K gate A threshold c₁ δ L_T stub) :
    S16BInactiveRestorationInput D E w W U K gate A threshold c₁
      (∑ i, (2 * δ + stub i)) := by
  intro P a b hP hnot
  obtain ⟨C, hCc, hCab, hdisj, hCW, -, -, hinactive, hconnect⟩ := hdata P a b hP
  obtain ⟨label, hlabel⟩ := hinactive hnot
  let old := S16BOriginalLedger.empty E P a b
  have hold : old.InRegion Wᶜ := by intro i; exact Fin.elim0 i
  obtain ⟨L, hcount, hcover, -, -, leaf, hinj, hgateL, hlen⟩ :=
    old.inactive_hybrid_restoration_labelled hold hP.1.1 hP.2.2.1 hP.2.2.2.1
      C hCc hCab hdisj hCW label hlabel gate (fun i => 2 * δ + stub i) hconnect
  refine ⟨L, hcount, ?_, ⟨leaf, hinj, hgateL⟩, ?_⟩
  · intro t ht hK
    exact hcover t ht hK (by simp [old])
  · exact L.insertedCost_lt_sum_of_labels leaf hinj (fun i => 2 * δ + stub i)
      (fun i => by linarith [hstub i]) hlen

/-- SV-16.16, including all finite prior insertions and disjoint additional
profiles. The only pending hypothesis is the earlier contact-data input,
whose definition contains no restoration statement. All selected contacts
and length caps belong to the original `P`. -/
theorem s16B_disjoint_hybrid_of_local_contact_data
    {X I : Type*} [Fintype I] (D E : ExtMetric X) (f : X → ℝ)
    (W U K : Set X) (gate : I → Set X)
    (ξ A threshold c₁ ε₀ δ L_T : ℝ) (stub : I → ℝ)
    (hδ : 0 < δ) (hL_T : 0 ≤ L_T) (hstub : ∀ i, 0 ≤ stub i)
    (hsum : (∑ i, (2 * δ + stub i)) < ε₀) (hgateW : ∀ i, gate i ⊆ W)
    (hdata : ∀ g : X → ℝ, (∀ x ∈ W, g x = 0) →
      S16BLocalContactDataInput D E (fun x => Real.exp (-ξ * (f x + g x)))
        W U K gate A threshold c₁ δ L_T stub) :
    S16BDisjointHybridInput D E f W U K ξ A threshold c₁ ε₀ δ L_T := by
  classical
  intro g hg P a b hP old hold
  obtain ⟨C, hCc, hCab, hdisj, hCW, hread, hroute, hinactive, hconnect⟩ :=
    hdata g hg P a b hP
  have hCW' : ∀ t ∈ ⋃ i, C i, P t ∈ W := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact hCW i t hi
  have hCab' : (⋃ i, C i) ⊆ Icc a b := iUnion_subset hCab
  have hgeneral := old.general_restoration_of_original_contacts hold hP.2.2.1 hP.2.2.2.1
    (⋃ i, C i) (isCompact_iUnion hCc) hCab' hCW' hread.1 hread.2
    (by positivity : 0 < 2 * δ + L_T + 1) (by linarith : 2 * δ + L_T < 2 * δ + L_T + 1)
    (fun s hs t ht => hroute s hs t ht (hCW' s hs) (hCW' t ht))
  constructor
  · by_cases hactive : S16BActiveWitness D E (fun x => Real.exp (-ξ * (f x + g x)))
        U threshold c₁ P a b
    · exact Or.inl hactive
    · obtain ⟨label, hlabel⟩ := hinactive hactive
      obtain ⟨L, _, hcover, hlocal, hends, hwhole, hcost⟩ :=
        old.inactive_hybrid_restoration_of_original_contacts hold hP.1.1
          hP.2.2.1 hP.2.2.2.1 C hCc hCab hdisj hCW label hlabel
          gate hgateW stub hδ hstub hsum hconnect
      exact Or.inr ⟨L, hcover, hlocal, hends, hwhole, hcost⟩
  · obtain ⟨L, _, hcover, hlocal, hends, hwhole, hcost⟩ := hgeneral
    exact ⟨L, hcover, hlocal, hends, hwhole, hcost⟩

#print axioms S16BOriginalLedger.exists_retained_past_contact
#print axioms S16BOriginalLedger.exists_retained_future_contact
#print axioms S16BOriginalLedger.general_restoration_of_original_contacts
#print axioms S16BOriginalLedger.inactive_hybrid_restoration_labelled
#print axioms S16BOriginalLedger.insertedCost_lt_sum_of_labels
#print axioms S16BOriginalLedger.inactive_hybrid_restoration_of_original_contacts
#print axioms s16B_inactive_restoration_of_local_contact_data
#print axioms s16B_general_restoration_of_local_contact_data
#print axioms s16B_disjoint_hybrid_of_local_contact_data

end PositiveQMetric
