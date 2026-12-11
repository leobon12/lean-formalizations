import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.ENNReal.BigOperators

/-!
# SV-17.15: the finite original-time deletion algorithm

Lemma 13.25, paper p. 75, text lines 3960–3982. The input to the algorithm is
the actual compact contact-time data supplied by the gate analysis. Endpoints
are original times outside the compact carrier. The algorithm pays each leaf
at most once; inserted routes may themselves pass through the carrier.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal

namespace PositiveQMetric.S17

/-- A labelled original interval; the replacement path is attached separately. -/
structure DeletionInterval (I : Type*) where
  leaf : I
  start : ℝ
  stop : ℝ

/-- The literal coverage condition for original carrier visits. -/
def CoversCarrier {I : Type*} (C : Set ℝ) (L : List (DeletionInterval I)) : Prop :=
  ∀ u ∈ C, ∃ e ∈ L, e.start < u ∧ u < e.stop

/-- Abstract original-time ledger lemma. A contact after the previous gate's
endpoint is required explicitly: bare pointwise bracketing would not suffice
to produce disjoint intervals. This is precisely the fresh-contact invariant
used for the hybrid argument in SV-17.16. -/
theorem exists_finite_deletion_ledger {I : Type*} [DecidableEq I]
    (contacts : I → Set ℝ) (label : ℝ → I)
    (hcompact : ∀ i, IsCompact (contacts i))
    (C : Set ℝ) (hC : IsCompact C)
    (hdisjoint : ∀ i, Disjoint (contacts i) C)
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
    have htC : t ∉ C := fun htC => Set.disjoint_left.mp (hdisjoint i) ht htC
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
      (fun j => (hdisjoint j).mono_right inter_subset_left) hlabel' t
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

/-- A gate is charged at most once in the original-time ledger. -/
theorem deletion_leaf_injective {I : Type*} {L : List (DeletionInterval I)}
    (hL : (L.map DeletionInterval.leaf).Nodup) :
    Function.Injective (fun k : Fin L.length => (L[k.val]).leaf) := by
  have h := List.nodup_iff_injective_getElem.mp hL
  intro k l hkl
  let k' : Fin (L.map DeletionInterval.leaf).length := ⟨k.val, by simp⟩
  let l' : Fin (L.map DeletionInterval.leaf).length := ⟨l.val, by simp⟩
  have heq : (L.map DeletionInterval.leaf)[k'.val] =
      (L.map DeletionInterval.leaf)[l'.val] := by
    simpa only [List.getElem_map] using hkl
  exact Fin.ext (congrArg (fun j : Fin (L.map DeletionInterval.leaf).length => j.val) (h heq))

/-- The number of deletions is at most the number of leaf gates. -/
theorem deletion_length_le_card {I : Type*} [Fintype I] {L : List (DeletionInterval I)}
    (hL : (L.map DeletionInterval.leaf).Nodup) : L.length ≤ Fintype.card I := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
    (deletion_leaf_injective hL)

/-- Summing actual replacement costs bounded by their gate budgets pays at
most the full finite gate ledger. The costs may be extended values; finiteness
follows whenever the given real gate budgets are finite. -/
theorem deletion_cost_le_sum {I : Type*} [Fintype I] {L : List (DeletionInterval I)}
    (hL : (L.map DeletionInterval.leaf).Nodup)
    (cost : Fin L.length → ℝ≥0∞) (budget : I → ℝ≥0∞)
    (hcost : ∀ k, cost k ≤ budget (L[k.val]).leaf) :
    ∑ k, cost k ≤ ∑ i, budget i := by
  calc
    ∑ k, cost k ≤ ∑ k : Fin L.length, budget (L[k.val]).leaf :=
      Finset.sum_le_sum (fun k _ => hcost k)
    _ ≤ ∑ i, budget i := by
      simpa only [tsum_fintype] using
        ENNReal.tsum_comp_le_tsum_of_injective (deletion_leaf_injective hL) budget

/-- The literal inactive reserve (13.21) bounds the sum of paid original
restoration costs. This concerns replacements, not the length of the restored
path and not avoidance of the carrier by the paid routes. -/
theorem inactive_deletion_cost_lt {I : Type*} [Fintype I] {L : List (DeletionInterval I)}
    (hL : (L.map DeletionInterval.leaf).Nodup)
    (cost : Fin L.length → ℝ≥0∞) (stub : I → ℝ) {δ eps : ℝ}
    (hδ : 0 ≤ δ) (hstub : ∀ i, 0 ≤ stub i)
    (hcost : ∀ k, cost k ≤ ENNReal.ofReal (2 * δ + stub (L[k.val]).leaf))
    (hreserve : (∑ i, (2 * δ + stub i)) < eps) :
    ∑ k, cost k < ENNReal.ofReal eps := by
  have hnonneg : ∀ i : I, 0 ≤ 2 * δ + stub i := fun i => by linarith [hstub i]
  have heps : 0 < eps := (Finset.sum_nonneg (fun i _ => hnonneg i)).trans_lt hreserve
  calc
    ∑ k, cost k ≤ ∑ i, ENNReal.ofReal (2 * δ + stub i) :=
      deletion_cost_le_sum hL cost _ hcost
    _ = ENNReal.ofReal (∑ i, (2 * δ + stub i)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)).symm
    _ < ENNReal.ofReal eps := (ENNReal.ofReal_lt_ofReal_iff heps).mpr hreserve

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.exists_finite_deletion_ledger
#print axioms PositiveQMetric.S17.deletion_length_le_card
#print axioms PositiveQMetric.S17.deletion_cost_le_sum
#print axioms PositiveQMetric.S17.inactive_deletion_cost_lt
