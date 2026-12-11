import PositiveQMetric.S17.DeletionLedger

/-!
# SV-17.15: fresh original contacts from body-excursion witnesses

Lemma 13.25, paper pp. 74–75, text lines 3954–3982. This chronological lemma
explains the fresh-contact invariant used by the one-charge-per-leaf ledger.
It uses actual gate readings, and the active-shortcut consequence for two
different leaves in one confined body excursion. Neither a restoration ledger
nor a competitor-length estimate on inserted routes is a premise.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace PositiveQMetric.S17

/-- Two actual trigger visits bracketing one original carrier visit, with the
intervening original path confined to the body. The two leaf labels are not
assumed equal: inactivity proves their equality. -/
structure BodyVisitWitness {X I : Type*} (P : ℝ → X) (trigger : I → Set X)
    (body : Set X) (u : ℝ) where
  pastLeaf : I
  futureLeaf : I
  past : ℝ
  future : ℝ
  past_nonneg : 0 ≤ past
  past_le : past ≤ u
  le_future : u ≤ future
  future_le_one : future ≤ 1
  past_trigger : P past ∈ trigger pastLeaf
  future_trigger : P future ∈ trigger futureLeaf
  confined : MapsTo P (Icc past future) body

/-- The precise fresh-contact implication. `hcross` is supplied by the
ordered-cut shortcut theorem, and `hpast`/`hfuture` are the two orientations
of the finite gate chart applied to original subarms. -/
theorem fresh_contacts_of_body_witnesses {X I : Type*} [Nonempty I]
    (P : ℝ → X) (trigger outer : I → Set X) (body : Set X)
    (htrigger : ∀ i, trigger i ⊆ outer i)
    (contacts : I → Set ℝ) (C : Set ℝ)
    (hcontact : ∀ i t, t ∈ contacts i → P t ∈ outer i)
    (hdisjoint : ∀ i, Disjoint (contacts i) C)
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
    have hstrict (u : ℝ) (hu : u ∈ C) (s : ℝ) (hs : s ∈ contacts (label u))
        (hsu : s ≤ u) : s < u := lt_of_le_of_ne hsu (fun heq =>
      Set.disjoint_left.mp (hdisjoint (label u)) hs (heq ▸ hu))
    refine ⟨label, ?_, ?_, ?_⟩
    · intro u hu
      let w := witness u hu
      obtain ⟨s, hs, hs0, hsp⟩ := hpast w.pastLeaf 0 w.past le_rfl
        w.past_nonneg (w.past_le.trans (w.le_future.trans w.future_le_one))
        (hstart _) w.past_trigger
      have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
      exact ⟨s, hs', hs0, hstrict u hu s hs' (hsp.trans w.past_le)⟩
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
      refine ⟨t, ht', lt_of_le_of_ne (w.le_future.trans hft) ?_⟩
      intro heq
      exact Set.disjoint_left.mp (hdisjoint (label u)) ht' (heq ▸ hu)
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
        exact ⟨s, hs', hts, hstrict u hu s hs' (hsp.trans w.past_le)⟩
      · obtain ⟨s, hs, hs0, hsp⟩ := hpast w.pastLeaf 0 w.past le_rfl
          w.past_nonneg (w.past_le.trans (w.le_future.trans w.future_le_one))
          (hstart _) w.past_trigger
        have hs' : s ∈ contacts (label u) := by rw [hlabel u hu]; exact hs
        exact ⟨s, hs', (le_of_not_ge ht0).trans hs0,
          hstrict u hu s hs' (hsp.trans w.past_le)⟩
  · -- No carrier visit: every clause is vacuous; any label works.
    have hfalse (u : ℝ) (hu : u ∈ C) : False := hC ⟨u, hu⟩
    exact ⟨fun _ => Classical.arbitrary I, fun u hu => (hfalse u hu).elim,
      fun u hu => (hfalse u hu).elim, fun u hu => (hfalse u hu).elim⟩

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.fresh_contacts_of_body_witnesses
