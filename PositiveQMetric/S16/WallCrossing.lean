import PositiveQMetric.Metric.Weighted
import LQGMetric.Metric.InternalOps
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete slab traversals must hit a trigger (SV-16.12.1)

Proposition 13.19, source lines 3638–3671, uses a high-weight wall to force a
complete traversal into one of the germ holes. We first extract the last
lower-level hit before the first upper-level hit, so that the actual
intervening original path stays in the closed slab. The cost argument uses
`ExtMetric.weightedLen`, with the extended-metric topology kept distinct
from the ambient scalar-coordinate continuity.
-/

open Set
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-- The exact last-lower/first-upper extraction used in SV-16.12.1. The
original path may leave the scalar slab arbitrarily often before these hits.
The final two clauses record the last and first properties themselves. -/
theorem s16_exists_last_lower_first_upper {q : ℝ → ℝ} {a b lo hi : ℝ}
    (hab : a ≤ b) (hq : ContinuousOn q (Icc a b))
    (hlohi : lo < hi) (hstart : q a ≤ lo) (hend : hi ≤ q b) :
    ∃ s t, s ∈ Icc a b ∧ t ∈ Icc a b ∧ s < t ∧
      q s = lo ∧ q t = hi ∧ MapsTo q (Icc s t) (Icc lo hi) ∧
      (∀ r ∈ Ioc s t, lo < q r) ∧ (∀ r ∈ Ico a t, q r < hi) := by
  obtain ⟨t, ht, hthi, hbefore⟩ :=
    exists_first_hit hq isClosed_Ici ⟨b, right_mem_Icc.mpr hab, hend⟩
  have htcont : ContinuousOn q (Icc a t) :=
    hq.mono (Icc_subset_Icc le_rfl ht.2)
  have hfirst (r : ℝ) (hr : r ∈ Ico a t) : q r < hi :=
    lt_of_not_ge (hbefore r hr)
  have hqt : q t = hi := by
    by_contra hne
    have hgt : hi < q t := lt_of_le_of_ne hthi (Ne.symm hne)
    obtain ⟨r, hr, hqr⟩ :=
      intermediate_value_Icc ht.1 htcont ⟨hstart.trans hlohi.le, hgt.le⟩
    have hrt : r < t := lt_of_le_of_ne hr.2 (by
      intro heq
      exact hne (heq ▸ hqr))
    exact (not_lt_of_ge hqr.ge) (hfirst r ⟨hr.1, hrt⟩)
  let L : Set ℝ := Icc a t ∩ {r | q r ≤ lo}
  have hLc : IsClosed L :=
    htcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hLcompact : IsCompact L :=
    isCompact_Icc.of_isClosed_subset hLc inter_subset_left
  have hLne : L.Nonempty := ⟨a, ⟨⟨le_rfl, ht.1⟩, hstart⟩⟩
  obtain ⟨s, hsL, hsmax⟩ := hLcompact.exists_isMaxOn hLne continuousOn_id
  have hs : s ∈ Icc a t := hsL.1
  have hqs : q s = lo := by
    by_contra hne
    have hlt : q s < lo := lt_of_le_of_ne hsL.2 hne
    obtain ⟨r, hr, hqr⟩ := intermediate_value_Icc hs.2
      (htcont.mono (Icc_subset_Icc hs.1 le_rfl)) ⟨hlt.le, by rw [hqt]; exact hlohi.le⟩
    have hsr : s < r := lt_of_le_of_ne hr.1 (by
      intro heq
      exact hne (heq ▸ hqr))
    exact (not_lt_of_ge (hsmax ⟨⟨hs.1.trans hr.1, hr.2⟩, hqr.le⟩)) hsr
  have hlast (r : ℝ) (hr : r ∈ Ioc s t) : lo < q r := by
    by_contra hn
    have hrl : r ∈ L := ⟨⟨hs.1.trans hr.1.le, hr.2⟩, le_of_not_gt hn⟩
    exact (not_lt_of_ge (hsmax hrl)) hr.1
  have hst : s < t := lt_of_le_of_ne hs.2 (by
    intro heq
    have : lo = hi := by rw [← hqs, heq, hqt]
    exact hlohi.ne this)
  refine ⟨s, t, ⟨hs.1, hs.2.trans ht.2⟩, ht, hst, hqs, hqt, ?_, hlast, hfirst⟩
  intro r hr
  constructor
  · rcases eq_or_lt_of_le hr.1 with heq | hlt
    · simpa [← heq] using hqs.ge
    · exact (hlast r ⟨hlt, hr.2⟩).le
  · rcases lt_or_eq_of_le hr.2 with hlt | heq
    · exact (hfirst r ⟨hs.1.trans hr.1, hlt⟩).le
    · simpa [heq] using hqt.le

/-- SV-16.12.1: a complete slab traversal inside a span of weighted length
at most `A` hits a hole whenever the surcharge times the opposite-level
separation exceeds `A`. `L` is the fixed region containing this local original
arm. Its opposite coordinate levels obey the already constructed wall lower
test. No confinement of the whole crossing to the slab is assumed. -/
theorem s16_complete_slab_traversal_hits_trigger {X : Type*}
    (D : ExtMetric X) {P : ℝ → X} {w q : X → ℝ} {L H : Set X}
    {a b lo hi B aWall A : ℝ}
    (hP : D.IsCurve P a b)
    (hq : ContinuousOn (q ∘ P) (Icc a b))
    (hPL : MapsTo P (Icc a b) L)
    (hlohi : lo < hi) (hstart : q (P a) ≤ lo) (hend : hi ≤ q (P b))
    (hsep : ∀ x ∈ L, q x = lo → ∀ y ∈ L, q y = hi →
      ENNReal.ofReal aWall ≤ D (x, y))
    (hwall : ∀ x ∈ L, q x ∈ Icc lo hi → x ∉ H → B ≤ w x)
    (hB : 0 < B) (haWall : 0 < aWall) (hbarrier : A < B * aWall)
    (hspan : D.weightedLen w P a b ≤ ENNReal.ofReal A) :
    ∃ r ∈ Icc a b, P r ∈ H := by
  by_contra hno
  push Not at hno
  obtain ⟨s, t, hs, ht, hst, hqs, hqt, hslab, _, _⟩ :=
    s16_exists_last_lower_first_upper hP.1 hq hlohi hstart hend
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hwallpath : ∀ r ∈ Icc s t, B ≤ w (P r) := by
    intro r hr
    exact hwall (P r) (hPL (hsub hr)) (hslab hr) (hno r (hsub hr))
  have hdist : ENNReal.ofReal aWall ≤ D (P s, P t) :=
    hsep (P s) (hPL hs) hqs (P t) (hPL ht) hqt
  have hcost : ENNReal.ofReal B * ENNReal.ofReal aWall ≤
      D.weightedLen w P a b := calc
    ENNReal.ofReal B * ENNReal.ofReal aWall
        ≤ ENNReal.ofReal B * D (P s, P t) := mul_le_mul' le_rfl hdist
    _ ≤ ENNReal.ofReal B * D.len P s t :=
      mul_le_mul' le_rfl (D.le_len P hst.le)
    _ ≤ D.weightedLen w P s t :=
      ofReal_mul_curveLength_le_weightedLength hst.le hwallpath
    _ ≤ D.weightedLen w P a b := weightedLength_mono_interval hs.1 hst.le ht.2
  have hstrict : ENNReal.ofReal A < ENNReal.ofReal B * ENNReal.ofReal aWall := by
    rw [← ENNReal.ofReal_mul hB.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hB haWall)).mpr hbarrier
  exact (not_le_of_gt hstrict) (hcost.trans hspan)

end PositiveQMetric
