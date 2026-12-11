import PositiveQMetric.S16.Connectivity

/-!
# Last marked contact before the first access contact

SV-16.5–6, Lemma 13.17, paper p. 67, text lines 3571–3591.
This isolates the actual first/last-contact operation used when adding an
edge to a finite forest. The selected open interval misses both closed
sets, even when the original path meets either set infinitely often.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set
open LQGMetric.MetricGeometry
open scoped ENNReal

/-- First hit of `B`, preceded by the last hit of `A`, produces a bridge
with no further contacts in its open interior (SV-16.5–6). -/
theorem s16_exists_bridge_interval {X : Type*} [TopologicalSpace X]
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hstart : P a ∈ A) (hend : P b ∈ B) :
    ∃ s t, s ∈ Icc a b ∧ t ∈ Icc a b ∧ s < t ∧ P s ∈ A ∧ P t ∈ B ∧
      ∀ r ∈ Ioo s t, P r ∉ A ∧ P r ∉ B := by
  obtain ⟨t, ht, htB, hfirst⟩ :=
    exists_first_hit hP hB ⟨b, right_mem_Icc.mpr hab, hend⟩
  have hPt : ContinuousOn P (Icc a t) := hP.mono (Icc_subset_Icc le_rfl ht.2)
  let S : Set ℝ := Icc a t ∩ P ⁻¹' A
  have hSclosed : IsClosed S := hPt.preimage_isClosed_of_isClosed isClosed_Icc hA
  have hScompact : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
  have hSne : S.Nonempty := ⟨a, ⟨⟨le_rfl, ht.1⟩, hstart⟩⟩
  obtain ⟨s, hs, hmax⟩ := hScompact.exists_isMaxOn hSne continuousOn_id
  have hst : s < t := lt_of_le_of_ne hs.1.2 fun h =>
    Set.disjoint_left.mp hAB (h ▸ hs.2) htB
  refine ⟨s, t, ⟨hs.1.1, hs.1.2.trans ht.2⟩, ht, hst, hs.2, htB, ?_⟩
  intro r hr
  constructor
  · intro hrA
    have hrS : r ∈ S := ⟨⟨hs.1.1.trans hr.1.le, hr.2.le⟩, hrA⟩
    exact (not_lt_of_ge (hmax hrS)) hr.1
  · exact hfirst r ⟨hs.1.1.trans hr.1.le, hr.2⟩

/-- On a finite actual `E` path the bridge interval contains an injective
rectifiable connector of no greater length than the full original path.
The original image, forbidden-set avoidance and contact endpoints are retained. -/
theorem s16_exists_simple_bridge {X : Type*} [TopologicalSpace X]
    (E : ExtMetric X) {P : ℝ → X} {a b : ℝ} (hP : E.IsCurve P a b)
    (hPe : ContinuousOn P (Icc a b)) (hfinite : E.len P a b ≠ ∞)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hstart : P a ∈ A) (hend : P b ∈ B) :
    ∃ (s t L : ℝ) (Q : ℝ → X), s ∈ Icc a b ∧ t ∈ Icc a b ∧ s < t ∧
      0 < L ∧ E.IsCurve Q 0 L ∧ InjOn Q (Icc 0 L) ∧
      Q 0 = P s ∧ Q L = P t ∧ P s ∈ A ∧ P t ∈ B ∧
      MapsTo Q (Icc 0 L) (P '' Icc s t) ∧ E.len Q 0 L ≤ E.len P a b ∧
      ∀ r ∈ Ioo 0 L, Q r ∉ A ∧ Q r ∉ B := by
  obtain ⟨s, t, hs, ht, hst, hsA, htB, hmiss⟩ :=
    s16_exists_bridge_interval hP.1 hPe hA hB hAB hstart hend
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hPs : ContinuousOn (E.pt ∘ P) (Icc s t) := hP.2.mono hsub
  obtain ⟨γ, hγlen, hγrange⟩ := exists_path_of_curve hst.le hPs
  have hlength : pathLength γ ≤ E.len P a b :=
    hγlen.le.trans (curveLength_mono (E.pt ∘ P) hs.1 ht.2)
  have hγfinite : pathLength γ ≠ ∞ := ne_top_of_le_ne_top hfinite hlength
  have hneq : P s ≠ P t := fun h => Set.disjoint_left.mp hAB (h ▸ hsA) htB
  obtain ⟨L, Q, hL, hQ, hQrange, hQ0, hQL, hQinj, hQlen⟩ :=
    E.s16_exists_simple_connector hneq γ hγfinite
  have hQr : MapsTo Q (Icc 0 L) (P '' Icc s t) := by
    intro r hr
    obtain ⟨z, hz, heq⟩ := hQrange hr
    obtain ⟨v, hv, hvz⟩ := hγrange hz
    exact ⟨v, hv, (congrArg E.val hvz).trans heq⟩
  refine ⟨s, t, L, Q, hs, ht, hst, hL, hQ, hQinj, hQ0, hQL, hsA, htB,
    hQr, hQlen.trans hlength, ?_⟩
  intro r hr
  obtain ⟨v, hv, hvQ⟩ := hQr ⟨hr.1.le, hr.2.le⟩
  have hvs : s < v := lt_of_le_of_ne hv.1 fun h => by
    have hQeq : Q r = Q 0 := hvQ.symm.trans (h.symm ▸ hQ0.symm)
    have heq := hQinj ⟨hr.1.le, hr.2.le⟩ ⟨le_rfl, hL.le⟩ hQeq
    exact hr.1.ne' heq
  have hvt : v < t := lt_of_le_of_ne hv.2 fun h => by
    have hQeq : Q r = Q L := hvQ.symm.trans (h ▸ hQL.symm)
    have heq := hQinj ⟨hr.1.le, hr.2.le⟩ ⟨hL.le, le_rfl⟩ hQeq
    exact hr.2.ne heq
  simpa only [hvQ] using hmiss v ⟨hvs, hvt⟩

end PositiveQMetric
