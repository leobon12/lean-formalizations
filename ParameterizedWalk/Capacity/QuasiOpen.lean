import ParameterizedWalk.Capacity.Basic

/-!
# Quasi-open sets, quasi-supports, full quasi-support (packet PW2-C1)

Definition 1.3(b) of the revised paper (PDF p. 4): "`µ` has full quasi-support in `D`. Equivalently, for all quasi-open
sets `A ⊆ D`, `Cap(A) > 0` implies `µ(A) > 0`, where `Cap` is Brownian 1-capacity in `D`."

Definitions (state space `D`, the capacity `brownianCapacity D` of `Capacity/Basic.lean`):

* `IsQuasiOpen D A`: `A ⊆ D` and for every `ε > 0` there is an open `G ⊆ D` with `Cap(G) < ε` and `A ∪ G` open. This is the
  standard definition (e.g. [FOT11] §4.6 in the form "complement of a quasi-closed set", Heinonen–Kilpeläinen–Martio §4,
  Kilpeläinen–Malý 1992); [FOT11] phrases it with nests (`A ∩ F_k` relatively open in `F_k` for a nest `{F_k}`), which is
  equivalent by countable subadditivity (`Capacity/Subadditive.lean`, `isQuasiOpen_iff_exists_nest`).
* `IsQuasiClosed D F`: `F ⊆ D` and `D \ F` is quasi-open.
* `IsQuasiSupport D µ F` ([FOT11] §4.6, the quasi-support of a measure): `F` is quasi-closed, `µ(D \ F) = 0`, and
  `Cap(F \ F') = 0` for every quasi-closed `F'` with `µ(D \ F') = 0` (`F ⊆ F'` quasi-everywhere).
* `HasFullQuasiSupport D µ`: `D` itself is a quasi-support of `µ`.

Measures of arbitrary sets are outer measures (Mathlib's convention), so `µ(A)` makes sense for every quasi-open `A`.

Main results here: `hasFullQuasiSupport_iff` (the printed "Equivalently"), basic closure properties of quasi-open sets
(open sets, sets of capacity zero, intersections with open sets).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `A ⊆ D` is **quasi-open** (for the Brownian 1-capacity in `D`): for every `ε > 0` there is an open `G ⊆ D` with
`Cap(G) < ε` such that `A ∪ G` is open. -/
def IsQuasiOpen (D A : Set (Euc d)) : Prop :=
  A ⊆ D ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set (Euc d), IsOpen G ∧ G ⊆ D ∧ brownianCapacity D G < ε ∧ IsOpen (A ∪ G)

/-- `F ⊆ D` is **quasi-closed** (relative to `D`): its complement `D \ F` is quasi-open. -/
def IsQuasiClosed (D F : Set (Euc d)) : Prop :=
  F ⊆ D ∧ IsQuasiOpen D (D \ F)

/-- `F` is a **quasi-support** of `µ` ([FOT11] §4.6): `F` is quasi-closed, `µ` does not charge `D \ F`, and `F` is
contained, up to a set of zero capacity, in every quasi-closed set whose complement `µ` does not charge. -/
def IsQuasiSupport (D : Set (Euc d)) (μ : Measure (Euc d)) (F : Set (Euc d)) : Prop :=
  IsQuasiClosed D F ∧ μ (D \ F) = 0 ∧
    ∀ F' : Set (Euc d), IsQuasiClosed D F' → μ (D \ F') = 0 → brownianCapacity D (F \ F') = 0

/-- **`µ` has full quasi-support in `D`**: `D` itself is a quasi-support of `µ`, i.e. the quasi-support of `µ` is all of
`D` up to a set of zero capacity (`HasFullQuasiSupport.brownianCapacity_diff_eq_zero`). -/
def HasFullQuasiSupport (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  IsQuasiSupport D μ D

section QuasiOpen

variable {D A B O : Set (Euc d)}

theorem IsQuasiOpen.subset (h : IsQuasiOpen D A) : A ⊆ D := h.1

theorem isQuasiOpen_empty : IsQuasiOpen D (∅ : Set (Euc d)) :=
  ⟨empty_subset D, fun _ hε => ⟨∅, isOpen_empty, empty_subset D, by simpa using hε, by simp⟩⟩

/-- Open subsets of `D` are quasi-open. -/
theorem isQuasiOpen_of_isOpen (hA : IsOpen A) (hAD : A ⊆ D) : IsQuasiOpen D A :=
  ⟨hAD, fun _ hε => ⟨∅, isOpen_empty, empty_subset D, by simpa using hε, by simpa using hA⟩⟩

/-- Subsets of `D` of zero capacity are quasi-open. -/
theorem isQuasiOpen_of_brownianCapacity_eq_zero (hAD : A ⊆ D) (h : brownianCapacity D A = 0) :
    IsQuasiOpen D A := by
  refine ⟨hAD, fun ε hε => ?_⟩
  obtain ⟨G, hG, hAG, hGD, hlt⟩ := exists_isOpen_lt_of_lt (h.trans_lt hε)
  exact ⟨G, hG, hGD, hlt, by rwa [union_eq_right.2 hAG]⟩

/-- The intersection of a quasi-open set with an open set is quasi-open. -/
theorem IsQuasiOpen.inter_isOpen (hA : IsQuasiOpen D A) (hO : IsOpen O) : IsQuasiOpen D (A ∩ O) := by
  refine ⟨inter_subset_left.trans hA.1, fun ε hε => ?_⟩
  obtain ⟨G, hG, hGD, hlt, hAG⟩ := hA.2 ε hε
  refine ⟨G, hG, hGD, hlt, ?_⟩
  rw [union_comm, union_inter_distrib_left, union_comm G A, union_comm G O]
  exact hAG.inter (hO.union hG)

theorem IsQuasiOpen.isOpen_inter (hA : IsQuasiOpen D A) (hO : IsOpen O) : IsQuasiOpen D (O ∩ A) := by
  rw [inter_comm]
  exact hA.inter_isOpen hO

end QuasiOpen

section QuasiClosed

variable {D A F : Set (Euc d)}

/-- `D` is quasi-closed in itself. -/
theorem isQuasiClosed_self : IsQuasiClosed D D :=
  ⟨subset_rfl, by simpa using (isQuasiOpen_empty : IsQuasiOpen D (∅ : Set (Euc d)))⟩

/-- The complement in `D` of a quasi-open set is quasi-closed. -/
theorem IsQuasiOpen.isQuasiClosed_diff (h : IsQuasiOpen D A) : IsQuasiClosed D (D \ A) :=
  ⟨sdiff_subset, by rwa [sdiff_sdiff_cancel_left h.1]⟩

theorem IsQuasiClosed.isQuasiOpen_diff (h : IsQuasiClosed D F) : IsQuasiOpen D (D \ F) := h.2

theorem isQuasiClosed_diff_iff (hAD : A ⊆ D) : IsQuasiClosed D (D \ A) ↔ IsQuasiOpen D A := by
  refine ⟨fun h => ?_, IsQuasiOpen.isQuasiClosed_diff⟩
  have := h.2
  rwa [sdiff_sdiff_cancel_left hAD] at this

/-- Relatively closed subsets of `D` are quasi-closed. -/
theorem isQuasiClosed_of_isClosed_inter {C : Set (Euc d)} (hD : IsOpen D) (hC : IsClosed C) :
    IsQuasiClosed D (D ∩ C) := by
  refine ⟨inter_subset_left, ?_⟩
  have : D \ (D ∩ C) = D ∩ Cᶜ := by ext x; simp
  rw [this]
  exact isQuasiOpen_of_isOpen (hD.inter hC.isOpen_compl) inter_subset_left

end QuasiClosed

section FullQuasiSupport

variable {D A F : Set (Euc d)} {μ : Measure (Euc d)}

/-- **The printed "Equivalently" of Definition 1.3(b)**: `µ` has full quasi-support in `D` if and only if every
quasi-open `A ⊆ D` of positive capacity has positive `µ`-measure. -/
theorem hasFullQuasiSupport_iff :
    HasFullQuasiSupport D μ ↔
      ∀ A : Set (Euc d), A ⊆ D → IsQuasiOpen D A → 0 < brownianCapacity D A → 0 < μ A := by
  constructor
  · intro h A hAD hA hcap
    by_contra hμ
    have hμ0 : μ A = 0 := le_antisymm (not_lt.1 hμ) zero_le
    have hF : IsQuasiClosed D (D \ A) := hA.isQuasiClosed_diff
    have hzero := h.2.2 (D \ A) hF (by rwa [sdiff_sdiff_cancel_left hAD])
    rw [sdiff_sdiff_cancel_left hAD] at hzero
    exact hcap.ne' hzero
  · intro h
    refine ⟨isQuasiClosed_self, by simp, fun F' hF' hμF' => ?_⟩
    by_contra hcap
    exact (h (D \ F') sdiff_subset hF'.2 (pos_iff_ne_zero.2 hcap)).ne' hμF'

/-- Under full quasi-support, every quasi-support of `µ` is all of `D` up to a set of zero capacity. -/
theorem HasFullQuasiSupport.brownianCapacity_diff_eq_zero (h : HasFullQuasiSupport D μ)
    (hF : IsQuasiSupport D μ F) : brownianCapacity D (D \ F) = 0 :=
  h.2.2 F hF.1 hF.2.1

/-- Under full quasi-support, `µ` charges every nonempty open subset of `D` (full topological support). -/
theorem HasFullQuasiSupport.measure_pos_of_isOpen (h : HasFullQuasiSupport D μ) {G : Set (Euc d)} (hG : IsOpen G)
    (hGD : G ⊆ D) (hne : G.Nonempty) : 0 < μ G :=
  hasFullQuasiSupport_iff.1 h G hGD (isQuasiOpen_of_isOpen hG hGD) (brownianCapacity_pos_of_isOpen hG hne)

end FullQuasiSupport

end ParameterizedWalk
