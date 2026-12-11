import PositiveQMetric.Metric.Weighted
import Mathlib.Topology.Order.Monotone

/-!
# Literal weighted first-to-last visit spans (SV-16.12)

Proposition 13.19, source lines 3609–3622 and 3662–3685, assumes a bound on
the weighted first-to-last `W` span of an original path. This module gives
that literal quantity using the shared extended-metric weighted arclength.
Its local-arm consequence also allows the combined weight of perturbations
in disjoint working regions. The arclength-parameter difference in
`PositiveQMetric.S15.visitSpan` is a different, parametrized representation.
-/

open Set
open HigherDimLQGMetric
open scoped ENNReal Topology

namespace PositiveQMetric
namespace ExtMetric

variable {X : Type*}

/-- Weighted length between the infimum and supremum of original visit times
in the finite parameter interval. With no visit its value is zero. This is
the literal first-to-last `W` span in SV-16.12 and Proposition 13.19. -/
noncomputable def weightedVisitSpan (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) (a b : ℝ) (W : Set X) : ℝ≥0∞ := by
  classical
  let S := Icc a b ∩ P ⁻¹' W
  exact if S.Nonempty then D.weightedLen w P (sInf S) (sSup S) else 0

/-- The literal weighted span is no larger than the full weighted path. -/
theorem weightedVisitSpan_le_weightedLen (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) (a b : ℝ) (W : Set X) :
    D.weightedVisitSpan w P a b W ≤ D.weightedLen w P a b := by
  classical
  unfold weightedVisitSpan
  dsimp only
  split_ifs with hS
  · have hlo : a ≤ sInf (Icc a b ∩ P ⁻¹' W) :=
      le_csInf hS fun _ ht => ht.1.1
    have hhi : sSup (Icc a b ∩ P ⁻¹' W) ≤ b :=
      csSup_le hS fun _ ht => ht.1.2
    have hst := csInf_le_csSup hS
      (show BddBelow (Icc a b ∩ P ⁻¹' W) from ⟨a, fun _ ht => ht.1.1⟩)
      (show BddAbove (Icc a b ∩ P ⁻¹' W) from ⟨b, fun _ ht => ht.1.2⟩)
    exact weightedLength_mono_interval hlo hst hhi
  · exact bot_le

/-- Every original local arm contained in `W` has cost bounded by the
weighted first-to-last `W` span. This does not assert anything about
subsequently inserted paths. -/
theorem weightedLen_le_weightedVisitSpan (D : ExtMetric X) (w : X → ℝ)
    {P : ℝ → X} {a b s t : ℝ} {W : Set X}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hPW : MapsTo P (Icc s t) W) :
    D.weightedLen w P s t ≤ D.weightedVisitSpan w P a b W := by
  classical
  let S := Icc a b ∩ P ⁻¹' W
  have hsS : s ∈ S := ⟨⟨has, hst.trans htb⟩, hPW (left_mem_Icc.mpr hst)⟩
  have htS : t ∈ S := ⟨⟨has.trans hst, htb⟩, hPW (right_mem_Icc.mpr hst)⟩
  have hlo : sInf S ≤ s := csInf_le ⟨a, fun _ ht => ht.1.1⟩ hsS
  have hhi : t ≤ sSup S := le_csSup ⟨b, fun _ ht => ht.1.2⟩ htS
  have hS : S.Nonempty := ⟨s, hsS⟩
  change D.weightedLen w P s t ≤ if S.Nonempty then _ else _
  rw [ite_eq_left hS]
  exact weightedLength_mono_interval hlo hst hhi

/-- A combined perturbation may be used for the span cap: agreement on the
target working region transfers the cap to every original arm in that region. -/
theorem weightedLen_le_span_of_agrees (D : ExtMetric X) {w v : X → ℝ}
    {P : ℝ → X} {a b s t : ℝ} {W : Set X}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hPW : MapsTo P (Icc s t) W) (hagrees : ∀ x ∈ W, w x = v x) :
    D.weightedLen w P s t ≤ D.weightedVisitSpan v P a b W := by
  rw [D.weightedLen_congr_weight (fun u hu => hagrees (P u) (hPW hu))]
  exact D.weightedLen_le_weightedVisitSpan v has hst htb hPW

/-- The literal first-to-last span decreases when the original parameter
window shrinks (SV-16.12: readings on original sub-windows keep the cap). -/
theorem weightedVisitSpan_mono_interval (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) {a b a' b' : ℝ} (W : Set X) (ha : a ≤ a') (hb : b' ≤ b) :
    D.weightedVisitSpan w P a' b' W ≤ D.weightedVisitSpan w P a b W := by
  classical
  unfold weightedVisitSpan
  dsimp only
  split_ifs with hS' hS
  · have hsub : Icc a' b' ∩ P ⁻¹' W ⊆ Icc a b ∩ P ⁻¹' W :=
      inter_subset_inter_left _ (Icc_subset_Icc ha hb)
    have hbS : BddBelow (Icc a b ∩ P ⁻¹' W) := ⟨a, fun _ ht => ht.1.1⟩
    have haS : BddAbove (Icc a b ∩ P ⁻¹' W) := ⟨b, fun _ ht => ht.1.2⟩
    have hlo := csInf_le_csInf hbS hS' hsub
    have hhi := csSup_le_csSup haS hS' hsub
    have hst := csInf_le_csSup hS' (show BddBelow (Icc a' b' ∩ P ⁻¹' W) from
      ⟨a', fun _ ht => ht.1.1⟩) (show BddAbove (Icc a' b' ∩ P ⁻¹' W) from
      ⟨b', fun _ ht => ht.1.2⟩)
    exact weightedLength_mono_interval hlo hst hhi
  · exact (hS (hS'.mono (inter_subset_inter_left _ (Icc_subset_Icc ha hb)))).elim
  · exact bot_le
  · exact le_rfl

end ExtMetric

/-- First and last visits to an open region, interpreted as infimum and
supremum, lie on its boundary when the original endpoints are outside.
The path continuity here is explicitly for the ambient topology. -/
theorem s16_open_visit_extrema_frontier {X : Type*} [TopologicalSpace X]
    {P : ℝ → X} {a b : ℝ} {W : Set X}
    (hP : ContinuousOn P (Icc a b)) (hW : IsOpen W)
    (ha : P a ∉ W) (hb : P b ∉ W)
    (hne : (Icc a b ∩ P ⁻¹' W).Nonempty) :
    let S := Icc a b ∩ P ⁻¹' W
    sInf S ∈ Icc a b ∧ sSup S ∈ Icc a b ∧
      P (sInf S) ∈ closure W \ W ∧ P (sSup S) ∈ closure W \ W := by
  let S := Icc a b ∩ P ⁻¹' W
  have hbelow : BddBelow S := ⟨a, fun _ ht => ht.1.1⟩
  have habove : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
  have hSclosure : closure S ⊆ Icc a b := closure_minimal inter_subset_left isClosed_Icc
  have hi : sInf S ∈ closure S := csInf_mem_closure hne hbelow
  have hs : sSup S ∈ closure S := csSup_mem_closure hne habove
  have hmaps : MapsTo P S W := fun _ ht => ht.2
  have hPc := hP.mono hSclosure
  have himage : P (sInf S) ∈ closure W := hmaps.closure_of_continuousOn hPc hi
  have hsimage : P (sSup S) ∈ closure W := hmaps.closure_of_continuousOn hPc hs
  have hSeq : S = Ioo a b ∩ P ⁻¹' W := by
    ext r
    constructor
    · intro hr
      refine ⟨⟨lt_of_le_of_ne hr.1.1 ?_, lt_of_le_of_ne hr.1.2 ?_⟩, hr.2⟩
      · intro heq
        exact ha (heq ▸ hr.2)
      · intro heq
        exact hb (heq ▸ hr.2)
    · intro hr
      exact ⟨⟨hr.1.1.le, hr.1.2.le⟩, hr.2⟩
  have hSopen : IsOpen S := by
    rw [hSeq]
    exact (hP.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hW
  have hInfNot : sInf S ∉ S := by
    intro hin
    obtain ⟨l, u, hlu, hsubset⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hSopen.mem_nhds hin)
    obtain ⟨r, hlr, hri⟩ := exists_between hlu.1
    have hrS : r ∈ S := hsubset ⟨hlr, hri.trans hlu.2⟩
    exact (not_lt_of_ge (csInf_le hbelow hrS)) hri
  have hSupNot : sSup S ∉ S := by
    intro hin
    obtain ⟨l, u, hlu, hsubset⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hSopen.mem_nhds hin)
    obtain ⟨r, hsr, hru⟩ := exists_between hlu.2
    have hrS : r ∈ S := hsubset ⟨hlu.1.trans hsr, hru⟩
    exact (not_lt_of_ge (le_csSup habove hrS)) hsr
  exact ⟨hSclosure hi, hSclosure hs,
    ⟨himage, fun hmem => hInfNot ⟨hSclosure hi, hmem⟩⟩,
    ⟨hsimage, fun hmem => hSupNot ⟨hSclosure hs, hmem⟩⟩⟩

end PositiveQMetric
