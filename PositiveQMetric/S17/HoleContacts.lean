import PositiveQMetric.S17.GateReadings
import PositiveQMetric.S17.OriginalRestoration

/-!
# SV-17.15 (F1 resolved): contacts outside the gate hole, carrier-free endpoints for free

Lemma 13.25, paper pp. 74–75, text lines 3954–3982; Definition 13.24(2) and ruling Q7 C1
("leaf version, whose disjointness is proved from the nested trigger/outer-buffer geometry").

Finding F1 of this packet: Prop. 13.19's construction puts weight `λ < 1` on the whole tree, so an
original arm can follow the tree into a leaf hole inside the positive carrier `Z`; contact sets
cannot avoid `Z`. This file shows that they need not:

* the strictness of bracketing (`contact < visit < contact`) follows from the contact sets missing
  the gate *hole* (annular charts put their contacts in bands outside the inner cubes), not from
  missing `Z` (`fresh_contacts_of_body_witnesses_hole`);
* the one-charge ledger needs no disjointness from the carrier times at all
  (`exists_finite_deletion_ledger_free`);
* every deletion endpoint is automatically outside the carrier time set: the deletions are ordered
  and every carrier visit lies strictly inside one of them (`endpoints_not_mem_of_cover`), so the
  endpoints have open neighbourhoods with `f ≤ 0` and the shared strict restoration event
  `B_21.StrictRestoration` (open intervals, safe endpoints) applies unchanged
  (`strictRestoration_of_fresh_contacts_hole`).

No definition or event changes; Prop. 13.19's literal construction supplies the hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- SV-17.15's one-charge ledger, with no disjointness between contact times and carrier
visits: the bracketing hypotheses alone force it. -/
theorem exists_finite_deletion_ledger_free {I : Type*} [DecidableEq I]
    (contacts : I → Set ℝ) (label : ℝ → I)
    (hcompact : ∀ i, IsCompact (contacts i))
    (C : Set ℝ) (hC : IsCompact C)
    (allowed : Finset I) (hlabel : ∀ u ∈ C, label u ∈ allowed)
    (a : ℝ) (hstart : ∀ u ∈ C, a ≤ u)
    (hbefore : ∀ u ∈ C, ∃ s ∈ contacts (label u), a ≤ s ∧ s < u)
    (hafter : ∀ u ∈ C, ∃ t ∈ contacts (label u), u < t)
    (hfresh : ∀ u ∈ C, ∀ j, j ≠ label u →
      ∀ t ∈ contacts j, t ≤ u →
        ∃ s ∈ contacts (label u), t ≤ s ∧ s < u) :
    ∃ L : List (DeletionInterval I),
      CoversCarrier C L ∧
      (∀ e ∈ L, e.leaf ∈ allowed ∧ e.start ∈ contacts e.leaf ∧
        e.stop ∈ contacts e.leaf ∧ a ≤ e.start ∧ e.start < e.stop) ∧
      L.Pairwise (fun e f => e.stop ≤ f.start) ∧
      (L.map DeletionInterval.leaf).Nodup := by
  classical
  induction allowed using Finset.strongInductionOn generalizing C a
  rename_i allowed ih
  by_cases hne : C.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hC.exists_isMinOn hne continuousOn_id
    let i := label u
    have hi : i ∈ allowed := hlabel u hu
    obtain ⟨s, hs, has, hsu⟩ := hbefore u hu
    obtain ⟨t0, ht0, hut0⟩ := hafter u hu
    obtain ⟨t, ht, hmax⟩ := (hcompact i).exists_isMaxOn ⟨t0, ht0⟩ continuousOn_id
    have hut : u < t := hut0.trans_le (hmax ht0)
    let C' := C ∩ Ici t
    have hC' : IsCompact C' := hC.inter_right isClosed_Ici
    have hlabel' : ∀ v ∈ C', label v ∈ allowed.erase i := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, hlabel v hv.1⟩
      intro heq
      obtain ⟨r, hr, hvr⟩ := hafter v hv.1
      have hr' : r ∈ contacts i := by simpa only [heq] using hr
      exact (not_lt_of_ge (hmax hr')) (hv.2.trans_lt hvr)
    have hbefore' : ∀ v ∈ C', ∃ r ∈ contacts (label v), t ≤ r ∧ r < v := by
      intro v hv
      apply hfresh v hv.1 i
      · exact Ne.symm (Finset.mem_erase.mp (hlabel' v hv)).1
      · exact ht
      · exact hv.2
    obtain ⟨L, hcov, hL, hordered, hnodup⟩ := ih (allowed.erase i)
      (Finset.erase_ssubset hi) C' hC'
      hlabel' t
      (fun _ hv => hv.2) hbefore'
      (fun v hv => hafter v hv.1)
      (fun v hv => hfresh v hv.1)
    let e : DeletionInterval I := ⟨i, s, t⟩
    refine ⟨e :: L, ?_, ?_, ?_, ?_⟩
    · intro v hv
      by_cases hvt : v < t
      · refine ⟨e, List.mem_cons_self, ?_, hvt⟩
        exact hsu.trans_le (hmin hv)
      · obtain ⟨f, hf, hfs, hft⟩ := hcov v ⟨hv, le_of_not_gt hvt⟩
        exact ⟨f, List.mem_cons_of_mem e hf, hfs, hft⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨hi, hs, ht, has, hsu.trans hut⟩
      · obtain ⟨hfi, hfs, hft, htf, hfsft⟩ := hL f hf
        exact ⟨Finset.mem_of_mem_erase hfi, hfs, hft,
          (hstart u hu).trans (hut.le.trans htf), hfsft⟩
    · exact List.pairwise_cons.mpr ⟨fun f hf => (hL f hf).2.2.2.1, hordered⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnodup⟩
      intro hmem
      obtain ⟨f, hf, hfi⟩ := List.mem_map.mp hmem
      exact (Finset.mem_erase.mp (hL f hf).1).1 hfi
  · refine ⟨[], ?_, by simp, by simp, by simp⟩
    intro u hu
    exact (hne ⟨u, hu⟩).elim

/-- The fresh-contact implication with contacts outside the gate holes (instead of outside the
carrier): strictness comes from the hole visit of the body witness. -/
theorem fresh_contacts_of_body_witnesses_hole {X I : Type*} [Nonempty I]
    (P : ℝ → X) (trigger outer : I → Set X) (body : Set X)
    (htrigger : ∀ i, trigger i ⊆ outer i)
    (contacts : I → Set ℝ) (C : Set ℝ)
    (hcontact : ∀ i t, t ∈ contacts i → P t ∈ outer i)
    (hcontact_trigger : ∀ i t, t ∈ contacts i → P t ∉ trigger i)
    (houter : Pairwise (fun i j => Disjoint (outer i) (outer j)))
    (hstart : ∀ i, P 0 ∉ outer i) (hend : ∀ i, P 1 ∉ outer i)
    (hpast : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      P a ∉ outer i → P b ∈ trigger i →
      ∃ s ∈ contacts i, a ≤ s ∧ s ≤ b)
    (hfuture : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      P a ∈ trigger i → P b ∉ outer i →
      ∃ s ∈ contacts i, a ≤ s ∧ s ≤ b)
    (Active : Prop) (hinactive : ¬ Active)
    (hcross : ∀ i j, i ≠ j → ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      P a ∈ outer i → P b ∈ outer j → MapsTo P (Icc a b) body → Active)
    (witness : ∀ u ∈ C, BodyVisitWitness P trigger body u) :
    ∃ label : ℝ → I,
      (∀ u ∈ C, ∃ s ∈ contacts (label u), 0 ≤ s ∧ s < u) ∧
      (∀ u ∈ C, ∃ t ∈ contacts (label u), u < t) ∧
      (∀ u ∈ C, ∀ j, j ≠ label u → ∀ t ∈ contacts j, t ≤ u →
        ∃ s ∈ contacts (label u), t ≤ s ∧ s < u) := by
  classical
  by_cases hC : C.Nonempty
  · obtain ⟨u0, hu0⟩ := hC
    let fallback : I := (witness u0 hu0).pastLeaf
    let label : ℝ → I := fun u => if hu : u ∈ C then (witness u hu).pastLeaf else fallback
    have hlabel (u : ℝ) (hu : u ∈ C) : label u = (witness u hu).pastLeaf := by
      simp only [label, dif_pos hu]
    have hstrictp (u : ℝ) (hu : u ∈ C) (s : ℝ) (hs : s ∈ contacts (witness u hu).pastLeaf)
        (hsp : s ≤ (witness u hu).past) : s < u :=
      (lt_of_le_of_ne hsp (fun heq => hcontact_trigger _ s hs
        (heq ▸ (witness u hu).past_trigger))).trans_le (witness u hu).past_le
    refine ⟨label, ?_, ?_, ?_⟩
    · intro u hu
      let w := witness u hu
      obtain ⟨s, hs, hs0, hsp⟩ := hpast w.pastLeaf 0 w.past le_rfl
        w.past_nonneg (w.past_le.trans (w.le_future.trans w.future_le_one))
        (hstart _) w.past_trigger
      have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
      exact ⟨s, hs', hs0, hstrictp u hu s hs hsp⟩
    · intro u hu
      let w := witness u hu
      have hleaves : w.pastLeaf = w.futureLeaf := by
        by_contra hn
        exact hinactive (hcross _ _ hn _ _ w.past_nonneg
          (w.past_le.trans w.le_future) w.future_le_one
          (htrigger _ w.past_trigger) (htrigger _ w.future_trigger) w.confined)
      obtain ⟨t, ht, hft, ht1⟩ := hfuture w.futureLeaf w.future 1
        (w.past_nonneg.trans (w.past_le.trans w.le_future)) w.future_le_one le_rfl
        w.future_trigger (hend _)
      have ht' : t ∈ contacts (label u) := by rw [hlabel u hu, hleaves]; exact ht
      exact ⟨t, ht', w.le_future.trans_lt (lt_of_le_of_ne hft
        (fun heq => hcontact_trigger _ t ht (heq ▸ w.future_trigger)))⟩
    · intro u hu j hji t ht htu
      let w := witness u hu
      have htp : t < w.past := by
        by_contra hn
        have hpt : w.past ≤ t := le_of_not_gt hn
        exact hinactive (hcross _ _ (by simpa only [hlabel u hu] using hji.symm)
          w.past t w.past_nonneg hpt (htu.trans (w.le_future.trans w.future_le_one))
          (htrigger _ w.past_trigger) (hcontact j t ht)
          (w.confined.mono_left (Icc_subset_Icc le_rfl (htu.trans w.le_future))))
      have htout : P t ∉ outer w.pastLeaf := fun hmem =>
        Set.disjoint_left.mp (houter (by simpa only [hlabel u hu] using hji))
          (hcontact j t ht) hmem
      by_cases ht0 : 0 ≤ t
      · obtain ⟨s, hs, hts, hsp⟩ := hpast w.pastLeaf t w.past ht0 htp.le
          (w.past_le.trans (w.le_future.trans w.future_le_one)) htout w.past_trigger
        have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
        exact ⟨s, hs', hts, hstrictp u hu s hs hsp⟩
      · obtain ⟨s, hs, hs0, hsp⟩ := hpast w.pastLeaf 0 w.past le_rfl
          w.past_nonneg (w.past_le.trans (w.le_future.trans w.future_le_one))
          (hstart _) w.past_trigger
        have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
        exact ⟨s, hs', (le_of_not_ge ht0).trans hs0, hstrictp u hu s hs hsp⟩
  · -- No carrier visit: every clause is vacuous; any label works.
    have hfalse (u : ℝ) (hu : u ∈ C) : False := hC ⟨u, hu⟩
    exact ⟨fun _ => Classical.arbitrary I, fun u hu => (hfalse u hu).elim,
      fun u hu => (hfalse u hu).elim, fun u hu => (hfalse u hu).elim⟩


/-- The fresh-contact implication from *strict* gate readings (`StrictGateAccess`): the past
reading gives a contact strictly before the hole visit, the future reading one strictly after.
No condition on where the contacts lie relative to the carrier or the holes. -/
theorem fresh_contacts_of_body_witnesses_strict {X I : Type*} [Nonempty I]
    (P : ℝ → X) (trigger outer : I → Set X) (body : Set X)
    (htrigger : ∀ i, trigger i ⊆ outer i)
    (contacts : I → Set ℝ) (C : Set ℝ)
    (hcontact : ∀ i t, t ∈ contacts i → P t ∈ outer i)
    (houter : Pairwise (fun i j => Disjoint (outer i) (outer j)))
    (hstart : ∀ i, P 0 ∉ outer i) (hend : ∀ i, P 1 ∉ outer i)
    (hpast : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      P a ∉ outer i → P b ∈ trigger i →
      ∃ s ∈ contacts i, a ≤ s ∧ s < b)
    (hfuture : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      P a ∈ trigger i → P b ∉ outer i →
      ∃ s ∈ contacts i, a < s ∧ s ≤ b)
    (Active : Prop) (hinactive : ¬ Active)
    (hcross : ∀ i j, i ≠ j → ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      P a ∈ outer i → P b ∈ outer j → MapsTo P (Icc a b) body → Active)
    (witness : ∀ u ∈ C, BodyVisitWitness P trigger body u) :
    ∃ label : ℝ → I,
      (∀ u ∈ C, ∃ s ∈ contacts (label u), 0 ≤ s ∧ s < u) ∧
      (∀ u ∈ C, ∃ t ∈ contacts (label u), u < t) ∧
      (∀ u ∈ C, ∀ j, j ≠ label u → ∀ t ∈ contacts j, t ≤ u →
        ∃ s ∈ contacts (label u), t ≤ s ∧ s < u) := by
  classical
  by_cases hC : C.Nonempty
  · obtain ⟨u0, hu0⟩ := hC
    let fallback : I := (witness u0 hu0).pastLeaf
    let label : ℝ → I := fun u => if hu : u ∈ C then (witness u hu).pastLeaf else fallback
    have hlabel (u : ℝ) (hu : u ∈ C) : label u = (witness u hu).pastLeaf := by
      simp only [label, dif_pos hu]
    refine ⟨label, ?_, ?_, ?_⟩
    · intro u hu
      let w := witness u hu
      obtain ⟨s, hs, hs0, hsp⟩ := hpast w.pastLeaf 0 w.past le_rfl
        w.past_nonneg (w.past_le.trans (w.le_future.trans w.future_le_one))
        (hstart _) w.past_trigger
      have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
      exact ⟨s, hs', hs0, hsp.trans_le w.past_le⟩
    · intro u hu
      let w := witness u hu
      have hleaves : w.pastLeaf = w.futureLeaf := by
        by_contra hn
        exact hinactive (hcross _ _ hn _ _ w.past_nonneg
          (w.past_le.trans w.le_future) w.future_le_one
          (htrigger _ w.past_trigger) (htrigger _ w.future_trigger) w.confined)
      obtain ⟨t, ht, hft, ht1⟩ := hfuture w.futureLeaf w.future 1
        (w.past_nonneg.trans (w.past_le.trans w.le_future)) w.future_le_one le_rfl
        w.future_trigger (hend _)
      have ht' : t ∈ contacts (label u) := by rw [hlabel u hu, hleaves]; exact ht
      exact ⟨t, ht', w.le_future.trans_lt hft⟩
    · intro u hu j hji t ht htu
      let w := witness u hu
      have htp : t < w.past := by
        by_contra hn
        have hpt : w.past ≤ t := le_of_not_gt hn
        exact hinactive (hcross _ _ (by simpa only [hlabel u hu] using hji.symm)
          w.past t w.past_nonneg hpt (htu.trans (w.le_future.trans w.future_le_one))
          (htrigger _ w.past_trigger) (hcontact j t ht)
          (w.confined.mono_left (Icc_subset_Icc le_rfl (htu.trans w.le_future))))
      have htout : P t ∉ outer w.pastLeaf := fun hmem =>
        Set.disjoint_left.mp (houter (by simpa only [hlabel u hu] using hji))
          (hcontact j t ht) hmem
      by_cases ht0 : 0 ≤ t
      · obtain ⟨s, hs, hts, hsp⟩ := hpast w.pastLeaf t w.past ht0 htp.le
          (w.past_le.trans (w.le_future.trans w.future_le_one)) htout w.past_trigger
        have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
        exact ⟨s, hs', hts, hsp.trans_le w.past_le⟩
      · obtain ⟨s, hs, hs0, hsp⟩ := hpast w.pastLeaf 0 w.past le_rfl
          w.past_nonneg (w.past_le.trans (w.le_future.trans w.future_le_one))
          (hstart _) w.past_trigger
        have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
        exact ⟨s, hs', (le_of_not_ge ht0).trans hs0, hsp.trans_le w.past_le⟩
  · have hfalse (u : ℝ) (hu : u ∈ C) : False := hC ⟨u, hu⟩
    exact ⟨fun _ => Classical.arbitrary I, fun u hu => (hfalse u hu).elim,
      fun u hu => (hfalse u hu).elim, fun u hu => (hfalse u hu).elim⟩

/-- Endpoints of an ordered deletion list covering `C` are not in `C`: a carrier visit at an
endpoint would lie strictly inside another, disjointly ordered, deletion. -/
theorem endpoints_not_mem_of_cover {I : Type*} {C : Set ℝ} {L : List (DeletionInterval I)}
    (hcov : CoversCarrier C L) (horder : L.Pairwise (fun e f => e.stop ≤ f.start))
    (hlt : ∀ e ∈ L, e.start < e.stop) :
    ∀ e ∈ L, e.start ∉ C ∧ e.stop ∉ C := by
  have hpair := List.pairwise_iff_getElem.mp horder
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hlti := hlt _ he
  have key : ∀ x, (x = L[i].start ∨ x = L[i].stop) → x ∈ C → False := by
    intro x hx hxC
    have hx1 : L[i].start ≤ x := by rcases hx with rfl | rfl <;> linarith
    have hx2 : x ≤ L[i].stop := by rcases hx with rfl | rfl <;> linarith
    obtain ⟨e', he', h1, h2⟩ := hcov x hxC
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hpair i j hi hj hij
      linarith
    · rcases hx with rfl | rfl <;> linarith
    · have := hpair j i hj hi hji
      linarith
  exact ⟨fun h => key _ (Or.inl rfl) h, fun h => key _ (Or.inr rfl) h⟩

/-- **Repair D, restoration step.** The strict restoration event from fresh contacts whose
contact sets need only lie in open gate sets `O i ⊆ buffers (gateIndex i)`; no disjointness
from the carrier visit set `C` is assumed. Deletion endpoints are automatically not carrier
visits (`endpoints_not_mem_of_cover`), hence avoid the closed carrier `Z`, and the open set
`O i \ Z` is a nonpositive neighbourhood inside the buffer: the endpoints are safe. -/
theorem strictRestoration_of_fresh_contacts_hole {X : Type*} [MetricSpace X]
    (E : ExtMetric X) (f : X → ℝ) (buffers : ℕ → Set X)
    (P : C(unitInterval, X)) {m : ℕ} (gateIndex : Fin m → ℕ)
    (contacts : Fin m → Set ℝ) (label : ℝ → Fin m)
    (hcompact : ∀ i, IsCompact (contacts i))
    (Z : Set X) (hZ : IsClosed Z) (hfZ : ∀ x, 0 < f x → x ∈ Z)
    (C : Set ℝ) (hC : IsCompact C)
    (hZC : ∀ u : unitInterval, P u ∈ Z → (u : ℝ) ∈ C)
    (hstart : ∀ u ∈ C, 0 ≤ u)
    (hbefore : ∀ u ∈ C, ∃ s ∈ contacts (label u), 0 ≤ s ∧ s < u)
    (hafter : ∀ u ∈ C, ∃ t ∈ contacts (label u), u < t)
    (hfresh : ∀ u ∈ C, ∀ j, j ≠ label u →
      ∀ t ∈ contacts j, t ≤ u → ∃ s ∈ contacts (label u), t ≤ s ∧ s < u)
    (O : Fin m → Set X) (hO : ∀ i, IsOpen (O i))
    (hOU : ∀ i, O i ⊆ buffers (gateIndex i))
    (hgate : ∀ i s, s ∈ contacts i → 0 < s ∧ s < 1 ∧ IccExtend zero_le_one P s ∈ O i)
    (stub : Fin m → ℝ) {δ eps : ℝ} (hδ : 0 ≤ δ) (hstub : ∀ i, 0 ≤ stub i)
    (hreserve : (∑ i, (2 * δ + stub i)) < eps)
    (hconnect : ∀ i s, s ∈ contacts i → ∀ t, t ∈ contacts i → s < t →
      ∃ Q : Path (E.pt (IccExtend zero_le_one P s)) (E.pt (IccExtend zero_le_one P t)),
        (∀ u, Q u ∈ E.pt '' (buffers (gateIndex i))) ∧
        pathLength Q ≤ ENNReal.ofReal (2 * δ + stub i)) :
    StrictRestoration E f buffers (ENNReal.ofReal eps) P ∧
      ∃ L : List (DeletionInterval (Fin m)),
        L.length ≤ m ∧ CoversCarrier C L ∧
        L.Pairwise (fun e g => e.stop ≤ g.start) ∧
        (L.map DeletionInterval.leaf).Nodup ∧
        ∃ Q : ∀ k : Fin L.length,
          Path (E.pt (IccExtend zero_le_one P (L[k.val]).start))
            (E.pt (IccExtend zero_le_one P (L[k.val]).stop)),
          (∀ k u, Q k u ∈ E.pt '' (buffers (gateIndex (L[k.val]).leaf))) ∧
          (∑ k, pathLength (Q k)) < ENNReal.ofReal eps := by
  classical
  have hpositive : ∀ u : unitInterval, 0 < f (P u) → (u : ℝ) ∈ C :=
    fun u hu => hZC u (hfZ _ hu)
  have hsafe : ∀ i s, s ∈ contacts i → s ∉ C →
      IccExtend zero_le_one P s ∈ restorationSafe f (buffers (gateIndex i)) := by
    intro i s hs hsC
    obtain ⟨h0, h1, hsO⟩ := hgate i s hs
    have hnZ : IccExtend zero_le_one P s ∉ Z := by
      intro hz
      apply hsC
      have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
      have := hZC ⟨s, hmem⟩ (by rwa [Set.IccExtend_of_mem zero_le_one P hmem] at hz)
      simpa using this
    refine mem_restorationSafe_iff.mpr ⟨O i ∩ Zᶜ, (hO i).inter hZ.isOpen_compl,
      ⟨hsO, hnZ⟩, fun y hy => hOU i hy.1, fun y hy => ?_⟩
    exact not_lt.mp (fun hpos => hy.2 (hfZ y hpos))
  obtain ⟨L, hcov, hL, horder, hnodup⟩ := exists_finite_deletion_ledger_free
    contacts label hcompact C hC Finset.univ (fun _ _ => Finset.mem_univ _)
    0 hstart hbefore hafter hfresh
  have hends := endpoints_not_mem_of_cover hcov horder (fun e he => (hL e he).2.2.2.2)
  have hentry (k : Fin L.length) := hL (L[k.val]) (List.getElem_mem k.isLt)
  have hendk (k : Fin L.length) := hends (L[k.val]) (List.getElem_mem k.isLt)
  have hpaths (k : Fin L.length) := hconnect (L[k.val]).leaf (L[k.val]).start
    (hentry k).2.1 (L[k.val]).stop (hentry k).2.2.1 (hentry k).2.2.2.2
  choose Q hQU hQcost using hpaths
  have hcost := inactive_deletion_cost_lt hnodup (fun k => pathLength (Q k))
    stub hδ hstub hQcost hreserve
  have hlength : L.length ≤ m := by
    simpa only [Fintype.card_fin] using deletion_length_le_card hnodup
  have hstrict : StrictRestoration E f buffers (ENNReal.ofReal eps) P := by
    refine ⟨L.length, fun k => (L[k.val]).start, fun k => (L[k.val]).stop,
      fun k => gateIndex (L[k.val]).leaf, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro k
        exact ⟨(hgate _ _ (hentry k).2.1).1, (hentry k).2.2.2.2,
          (hgate _ _ (hentry k).2.2.1).2.1⟩
      · intro i j hij
        exact horder.rel_get_of_lt hij
    · intro u hu
      by_contra hn
      obtain ⟨e, he, hsu, hut⟩ := hcov u (hpositive u (lt_of_not_ge hn))
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem he
      exact hu ⟨k, hk⟩ (by simpa only [heq] using And.intro hsu hut)
    · intro k
      exact ⟨hsafe _ _ (hentry k).2.1 (hendk k).1, hsafe _ _ (hentry k).2.2.1 (hendk k).2⟩
    · apply lt_of_le_of_lt _ hcost
      apply Finset.sum_le_sum
      intro k _
      exact internalEDist_le_pathLength (Q k) (hQU k)
  exact ⟨hstrict, L, hlength, hcov, horder, hnodup, Q, hQU, hcost⟩

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.exists_finite_deletion_ledger_free
#print axioms PositiveQMetric.S17.fresh_contacts_of_body_witnesses_hole
#print axioms PositiveQMetric.S17.endpoints_not_mem_of_cover
#print axioms PositiveQMetric.S17.strictRestoration_of_fresh_contacts_hole
#print axioms PositiveQMetric.S17.fresh_contacts_of_body_witnesses_strict
