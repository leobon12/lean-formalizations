import Mathlib.Order.Interval.Set.Basic
import Mathlib.Basic.Real.Basic

/-!
# Original time labels and whole prior insertions

SV-16.16, Proposition 13.19, paper p. 69, text lines 3681–3685.
If new deletion endpoints belong to retained original pieces, they are
outside the open original interval of every previous insertion. Thus that
insertion is retained whole or swallowed whole. The argument concerns
original time labels and uses no length cap on an inserted path.
-/

namespace PositiveQMetric

open Set

/-- The exact original-time trichotomy behind hybrid deletion: a previous
insertion is wholly before, wholly after, or wholly within the new deletion. -/
theorem s16_original_interval_kept_or_swallowed {a b c d : ℝ}
    (hc : c ∉ Ioo a b) (hd : d ∉ Ioo a b) :
    d ≤ a ∨ b ≤ c ∨ (c ≤ a ∧ b ≤ d) := by
  by_cases hleft : d ≤ a
  · exact Or.inl hleft
  by_cases hright : b ≤ c
  · exact Or.inr (Or.inl hright)
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · by_contra h
    exact hc ⟨lt_of_not_ge h, lt_of_not_ge hright⟩
  · by_contra h
    exact hd ⟨lt_of_not_ge hleft, lt_of_not_ge h⟩

/-- A new original-time deletion never takes a proper part of an earlier
inserted open interval when its endpoints are retained original labels. -/
theorem s16_prior_inserted_interval_intersection {a b c d : ℝ}
    (hc : c ∉ Ioo a b) (hd : d ∉ Ioo a b) :
    Ioo a b ∩ Icc c d = ∅ ∨ Ioo a b ∩ Icc c d = Ioo a b := by
  rcases s16_original_interval_kept_or_swallowed hc hd with h | h | ⟨hca, hbd⟩
  · left
    apply eq_empty_iff_forall_notMem.mpr
    rintro r ⟨hr, hr'⟩
    exact (not_lt_of_ge (hr'.2.trans h)) hr.1
  · left
    apply eq_empty_iff_forall_notMem.mpr
    rintro r ⟨hr, hr'⟩
    exact (not_lt_of_ge (h.trans hr'.1)) hr.2
  · right
    apply inter_eq_left.mpr
    intro r hr
    exact ⟨hca.trans hr.1.le, hr.2.le.trans hbd⟩

end PositiveQMetric
