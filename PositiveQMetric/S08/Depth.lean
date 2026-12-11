import PositiveQMetric.S04.RandomCore
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!+# Simultaneous records and the least successful depth

SV-08.4, paper (8.3), text lines 1692–1701. A starting depth succeeds
when every record from that depth through the cutoff holds. Selection is a
finite Borel operation; it makes no stopping-time or independence assertion.
The final quantitative tail requires the per-level records constructed from
§§2, 3, 5 and 7. The lemmas here give the exact deterministic and union-bound
part of that argument.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- All records from the proposed starting depth through the cutoff. -/
def simultaneousArmRecords {Ω : Type*} (N : ℕ) (E : ℕ → Set Ω) (m : ℕ) : Set Ω :=
  {ω | ∀ ℓ ∈ Finset.Icc m N, ω ∈ E ℓ}

theorem measurableSet_simultaneousArmRecords {Ω : Type*} [MeasurableSpace Ω]
    (N : ℕ) {E : ℕ → Set Ω} (hE : ∀ ℓ, MeasurableSet (E ℓ)) (m : ℕ) :
    MeasurableSet (simultaneousArmRecords N E m) := by
  have heq : simultaneousArmRecords N E m = ⋂ ℓ ∈ Finset.Icc m N, E ℓ := by
    ext ω
    simp [simultaneousArmRecords]
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) (fun ℓ _ => hE ℓ)

/-- The shared first-good-depth function specialized to simultaneous §8 records. -/
def armFirstGoodDepth {Ω : Type*} (N L : ℕ) (E : ℕ → Set Ω) : Ω → ℕ :=
  firstGoodDepth L N (simultaneousArmRecords N E)

/-- XR-1 glossary name for the §8 first good depth (`M_{N,L}` of (8.3)); distinct from §4's
`firstChainingDepth` and §9's `sectionTailStartDepth`. -/
abbrev commonCoreStartDepth {Ω : Type*} (N L : ℕ) (E : ℕ → Set Ω) : Ω → ℕ :=
  armFirstGoodDepth N L E

theorem measurable_armFirstGoodDepth {Ω : Type*} [MeasurableSpace Ω]
    (N L : ℕ) {E : ℕ → Set Ω} (hE : ∀ ℓ, MeasurableSet (E ℓ)) :
    Measurable (armFirstGoodDepth N L E) :=
  measurable_firstGoodDepth L N (measurableSet_simultaneousArmRecords N hE)

theorem armFirstGoodDepth_le_succ {Ω : Type*} (N L : ℕ) (E : ℕ → Set Ω) (ω : Ω) :
    armFirstGoodDepth N L E ω ≤ N + 1 := firstGoodDepth_le_succ _ _ _ _

theorem le_armFirstGoodDepth {Ω : Type*} {N L : ℕ} (hLN : L ≤ N)
    (E : ℕ → Set Ω) (ω : Ω) : L ≤ armFirstGoodDepth N L E ω := by
  by_cases h : armFirstGoodDepth N L E ω ≤ N
  · exact (firstGoodDepth_good h).1
  · have hb := armFirstGoodDepth_le_succ N L E ω
    omega

/-- On a successful outcome, every record used by the local chain is present. -/
theorem armFirstGoodDepth_records {Ω : Type*} {N L : ℕ} {E : ℕ → Set Ω} {ω : Ω}
    (h : armFirstGoodDepth N L E ω ≤ N) :
    ∀ ℓ ∈ Finset.Icc (armFirstGoodDepth N L E ω) N, ω ∈ E ℓ :=
  (firstGoodDepth_good h).2

/-- The exact tail event. The `m=N` case is terminal failure. -/
theorem armFirstGoodDepth_tail_iff {Ω : Type*} {N L m : ℕ}
    {E : ℕ → Set Ω} {ω : Ω} (hLm : L ≤ m) (hmN : m ≤ N) :
    m < armFirstGoodDepth N L E ω ↔ ∃ ℓ ∈ Finset.Icc m N, ω ∉ E ℓ := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact (not_lt_of_ge (firstGoodDepth_le_of_good
      (E := simultaneousArmRecords N E) hLm hmN hn)) h
  · rintro ⟨ℓ, hℓ, hfail⟩
    by_contra hn
    have hm : armFirstGoodDepth N L E ω ≤ m := Nat.le_of_not_gt hn
    have hs := armFirstGoodDepth_records (hm.trans hmN)
    exact hfail (hs ℓ (Finset.mem_Icc.mpr
      ⟨hm.trans (Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2⟩))

/-- Summing failures needs no independence between levels. -/
theorem armFirstGoodDepth_tail_union_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N L m : ℕ} {E : ℕ → Set Ω}
    (hLm : L ≤ m) (hmN : m ≤ N) :
    μ {ω | m < armFirstGoodDepth N L E ω} ≤ ∑ ℓ ∈ Finset.Icc m N, μ (E ℓ)ᶜ := by
  have heq : {ω | m < armFirstGoodDepth N L E ω} =
      ⋃ ℓ ∈ Finset.Icc m N, (E ℓ)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, exists_prop]
    exact armFirstGoodDepth_tail_iff (E := E) (ω := ω) hLm hmN
  rw [heq]
  exact measure_biUnion_finset_le _ _

/-- Beyond the cutoff the tail is empty, including when every record fails. -/
theorem armFirstGoodDepth_tail_empty {Ω : Type*} {N L m : ℕ}
    (E : ℕ → Set Ω) (hNm : N < m) :
    {ω | m < armFirstGoodDepth N L E ω} = ∅ :=
  firstGoodDepth_tail_eq_empty (by omega)

/-- For the random-depth moment calculation, use the tail at `m-1` only
when `L<m`. The first term `m=L` is kept separately. -/
theorem armFirstGoodDepth_eq_subset_previous_tail {Ω : Type*} {N L m : ℕ}
    (E : ℕ → Set Ω) (hm : L < m) :
    {ω | armFirstGoodDepth N L E ω = m} ⊆
      {ω | m - 1 < armFirstGoodDepth N L E ω} := by
  intro ω hω
  change m - 1 < armFirstGoodDepth N L E ω
  change armFirstGoodDepth N L E ω = m at hω
  omega

end PositiveQMetric

#print axioms PositiveQMetric.measurable_armFirstGoodDepth
#print axioms PositiveQMetric.armFirstGoodDepth_tail_union_le
#print axioms PositiveQMetric.armFirstGoodDepth_records
