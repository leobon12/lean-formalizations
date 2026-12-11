import PositiveQMetric.S17.DeletionLedger
import PositiveQMetric.S17.B_21

/-!
# SV-17.15–16: actual routes and the strict restoration event

Lemma 13.25, paper p. 75, text lines 3960–3982; Lemma 13.26, text lines
4023–4053. This is the finite chronological-to-path interface. Fresh contacts
are individual original-time statements; the geometric proof that inactive
wall excursions supply them is separate. Actual path witnesses bound actual
internal endpoint costs, with no attainment assumption.
-/

set_option autoImplicit false
noncomputable section
open Set LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

/-- Compact closed contacts and fresh original bracketing produce a finite
strict restoration with actual paid paths, at most one charge per gate.
The hypotheses concern original contact times and individual local paths;
no restoration ledger, coverage conclusion or contract is assumed. -/
theorem strictRestoration_of_fresh_contacts {X : Type*} [MetricSpace X]
    (E : ExtMetric X) (f : X → ℝ) (buffers : ℕ → Set X)
    (P : C(unitInterval, X)) {m : ℕ} (gateIndex : Fin m → ℕ)
    (contacts : Fin m → Set ℝ) (label : ℝ → Fin m)
    (hcompact : ∀ i, IsCompact (contacts i))
    (C : Set ℝ) (hC : IsCompact C)
    (hpositive : ∀ u : unitInterval, 0 < f (P u) → (u : ℝ) ∈ C)
    (hdisjoint : ∀ i, Disjoint (contacts i) C)
    (hstart : ∀ u ∈ C, 0 ≤ u)
    (hbefore : ∀ u ∈ C, ∃ s ∈ contacts (label u), 0 ≤ s ∧ s < u)
    (hafter : ∀ u ∈ C, ∃ t ∈ contacts (label u), u < t)
    (hfresh : ∀ u ∈ C, ∀ j, j ≠ label u →
      ∀ t ∈ contacts j, t ≤ u → ∃ s ∈ contacts (label u), t ≤ s ∧ s < u)
    (hsafe : ∀ i s, s ∈ contacts i → 0 < s ∧ s < 1 ∧
      IccExtend zero_le_one P s ∈ restorationSafe f (buffers (gateIndex i)))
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
  obtain ⟨L, hcov, hL, horder, hnodup⟩ := exists_finite_deletion_ledger
    contacts label hcompact C hC hdisjoint Finset.univ (fun _ _ => Finset.mem_univ _)
    0 hstart hbefore hafter hfresh
  have hentry (k : Fin L.length) := hL (L[k.val]) (List.getElem_mem k.isLt)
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
        exact ⟨(hsafe _ _ (hentry k).2.1).1, (hentry k).2.2.2.2,
          (hsafe _ _ (hentry k).2.2.1).2.1⟩
      · intro i j hij
        exact horder.rel_get_of_lt hij
    · intro u hu
      by_contra hn
      obtain ⟨e, he, hsu, hut⟩ := hcov u (hpositive u (lt_of_not_ge hn))
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem he
      exact hu ⟨k, hk⟩ (by simpa only [heq] using And.intro hsu hut)
    · intro k
      exact ⟨(hsafe _ _ (hentry k).2.1).2.2, (hsafe _ _ (hentry k).2.2.1).2.2⟩
    · apply lt_of_le_of_lt _ hcost
      apply Finset.sum_le_sum
      intro k _
      exact internalEDist_le_pathLength (Q k) (hQU k)
  exact ⟨hstrict, L, hlength, hcov, horder, hnodup, Q, hQU, hcost⟩

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.strictRestoration_of_fresh_contacts
