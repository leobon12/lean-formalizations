import PositiveQMetric.S16.B_16

/-!
# SV-16.15 and SV-16.16 from the local contact data

Proposition 13.19(2)–(3) and its final paragraph, paper p. 69, text lines
3672–3685. The local contact data (`S16BLocalContactDataInput`) are *proved* for
the constructed frame in `LocalContacts` (SV-16.10/12/14). From them:

* SV-16.15: an admissible original path without an active interval has a finite
  ledger of at most `n = card I` ordered original intervals (one charge per gate)
  whose actual replacement paths have total original `E` length below the fixed
  sum `∑ᵢ (2δ + ℓ_E Kᵢ)`, covering every carrier visit;
* SV-16.16: general restoration by one replacement of cost `≤ 2δ + L_T + 1`, and
  the disjoint-profile / prior-insertion hybrid stability.

The ledger theorems on original time labels are those of the backward prover
(`PositiveQMetric/S16/B_16.lean`, packet PR-SV-16-B), reused here; this file only
specializes them to the empty prior ledger and records the step statements.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- SV-16.15 (paper lines 3672–3681): inactive restoration, one charge per gate.
An admissible original path without an active interval has a finite ledger of
at most `n = card I` ordered original intervals; injective gate labels place each
actual replacement path inside its own gate buffer with original length below
`2δ + stubᵢ`; every carrier visit is covered; and the total inserted original `E`
length is below the fixed finite sum chosen in SV-16.9, before the tested path.
The bound concerns the paid replacement paths, not the whole restored path. -/
theorem s16_inactive_restoration {X I : Type*} [Fintype I] (D E : ExtMetric X)
    (w : X → ℝ) (W U K : Set X) (gate : I → Set X)
    (A threshold c₁ δ L_T : ℝ) (stub : I → ℝ) (hδ : 0 < δ) (hstub : ∀ i, 0 ≤ stub i)
    (hgateW : ∀ i, gate i ⊆ W) {ε : ℝ} (hsum : (∑ i, (2 * δ + stub i)) < ε)
    (hdata : S16BLocalContactDataInput D E w W U K gate A threshold c₁ δ L_T stub) :
    ∀ (P : ℝ → X) (a b : ℝ), S16BAdmissibleOriginalPath D w W A P a b →
      ¬ S16BActiveWitness D E w U threshold c₁ P a b →
      ∃ L : S16BOriginalLedger E P a b, L.count ≤ Fintype.card I ∧ L.Covers K ∧
        (∃ leaf : Fin L.count → I, Function.Injective leaf ∧
          (∀ j, MapsTo (L.curve j) (Icc (L.start j) (L.finish j)) (gate (leaf j))) ∧
          (∀ j, E.len (L.curve j) (L.start j) (L.finish j) <
            ENNReal.ofReal (2 * δ + stub (leaf j)))) ∧
        L.InRegion W ∧ L.insertedCost < ε := by
  intro P a b hP hna
  obtain ⟨C, hCc, hCab, hCdisj, hCW, -, -, hinact, hconn⟩ := hdata P a b hP
  obtain ⟨label, hread⟩ := hinact hna
  obtain ⟨L, hcount, hcov, -, -, leaf, hinj, hgate, hlen⟩ :=
    S16BOriginalLedger.inactive_hybrid_restoration_labelled
      (S16BOriginalLedger.empty E P a b) (fun i => Fin.elim0 i) hP.1.1 hP.2.2.1 hP.2.2.2.1
      C hCc hCab hCdisj hCW label hread gate (fun i => 2 * δ + stub i) hconn
  refine ⟨L, hcount, fun t ht hK => hcov t ht hK (by simp), ⟨leaf, hinj, hgate, hlen⟩,
    fun j => (hgate j).mono_right (hgateW (leaf j)), ?_⟩
  exact (L.insertedCost_le_sum_of_labels leaf hinj (fun i => 2 * δ + stub i)
    (fun i => by linarith [hstub i]) hlen).trans_lt hsum

/-- SV-16.16 (paper lines 3681–3685): general restoration with the finite reserve
`2δ + L_T + 1`, and stability under other profiles supported off `W` and under
finitely many prior insertions in other regions, using retained original
contacts. Both are the backward prover's ledger theorems, applied to the proved
local contact data. -/
theorem s16_general_and_hybrid_restoration {X I : Type*} [Fintype I] (D E : ExtMetric X)
    (f : X → ℝ) (ξ : ℝ) (W U K : Set X) (gate : I → Set X)
    (A threshold c₁ ε₀ δ L_T : ℝ) (stub : I → ℝ)
    (hδ : 0 < δ) (hL_T : 0 ≤ L_T) (hstub : ∀ i, 0 ≤ stub i)
    (hsum : (∑ i, (2 * δ + stub i)) < ε₀) (hgateW : ∀ i, gate i ⊆ W)
    (hdata : ∀ g : X → ℝ, (∀ x ∈ W, g x = 0) →
      S16BLocalContactDataInput D E (fun x => Real.exp (-ξ * (f x + g x)))
        W U K gate A threshold c₁ δ L_T stub) :
    S16BGeneralRestorationInput D E (fun x => Real.exp (-ξ * f x)) W K A δ L_T ∧
      S16BDisjointHybridInput D E f W U K ξ A threshold c₁ ε₀ δ L_T := by
  refine ⟨?_, s16B_disjoint_hybrid_of_local_contact_data D E f W U K gate ξ A threshold c₁
    ε₀ δ L_T stub hδ hL_T hstub hsum hgateW hdata⟩
  have h0 := hdata (fun _ => 0) (fun _ _ => rfl)
  simp only [add_zero] at h0
  exact s16B_general_restoration_of_local_contact_data D E _ W U K gate A threshold c₁ δ L_T
    stub hδ hL_T h0

end PositiveQMetric
