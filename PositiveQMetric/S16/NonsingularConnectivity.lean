import PositiveQMetric.S16.Connectivity

/-!
# Starting attachments in an open marked stub

SV-16.5, Lemma 13.17, paper pp. 66–67, text lines 3564–3580.
The written last-contact argument alone only gives a parameter in `[0,α)`.
To retain the stated strict `(0,α)` conclusion, start at a nonsingular
interior point of that stub and add the parameter-zero singleton to the
forbidden obstacle. The local rational density of Proposition 12.7 and
SV-16.2 give the needed connector in that open complement. This module
proves this connectivity repair, without asserting the full attachment
construction.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Proposition 12.7 gives an actual finite local rational access, without
assuming that the infimum defining the internal metric is attained. -/
theorem s16_local_rational_path {d : ℕ} (E : ExtMetric (HigherDimLFPP.Rd d))
    (hdense : S16LocalRationalDensityInput E)
    {G : Set (HigherDimLFPP.Rd d)} (hG : IsOpen G) (x : G)
    (hx : E.Nonsingular x) :
    ∃ q : Fin d → ℚ, ∃ _hq : HigherDimLFPP.ratPt q ∈ G,
      ∃ P : Path (E.pt x) (E.pt (HigherDimLFPP.ratPt q)),
        (∀ t, E.val (P t) ∈ G) ∧ pathLength P < 1 := by
  obtain ⟨q, hq, hcost⟩ := hdense G hG x hx 1 zero_lt_one
  rw [ENNReal.ofReal_one] at hcost
  unfold ExtMetric.internal internalEDist at hcost
  obtain ⟨⟨P, hPG⟩, hPcost⟩ := iInf_lt_iff.mp hcost
  refine ⟨q, hq, P, ?_, hPcost⟩
  intro t
  obtain ⟨z, hz, heq⟩ := hPG t
  have hv : z = E.val (P t) := congrArg E.val heq
  exact hv ▸ hz

/-- SV-16.2 with a nonsingular initial point and rational terminal point.
This is the local helper needed to keep the strict left-stub parameter in
SV-16.5; its extra input is exactly the preceding Proposition 12.7. -/
theorem s16_nonsingular_to_rational_connected {d : ℕ}
    (E : ExtMetric (HigherDimLFPP.Rd d))
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {G : Set (HigherDimLFPP.Rd d)} (hG : IsOpen G) (hGc : IsConnected G)
    (x : G) (hx : E.Nonsingular x) (p : Fin d → ℚ)
    (hp : HigherDimLFPP.ratPt p ∈ G) :
    ∃ P : Path (E.pt x) (E.pt (HigherDimLFPP.ratPt p)),
      (∀ t, E.val (P t) ∈ G) ∧ pathLength P ≠ ∞ := by
  obtain ⟨q, hq, P, hPG, hPcost⟩ := s16_local_rational_path E hdense hG x hx
  obtain ⟨Q, hQG, hQcost⟩ := s16_rational_rectifiable_connected E hbox hG hGc hq hp
  refine ⟨P.trans Q, ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hPG _
    · exact hQG _
  · rw [pathLength_trans]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top hPcost.le, hQcost⟩

/-- Two nonsingular endpoints in a connected open complement can be joined
by an actual finite path, with no rationality requirement on those endpoints. -/
theorem s16_nonsingular_rectifiable_connected {d : ℕ}
    (E : ExtMetric (HigherDimLFPP.Rd d))
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {G : Set (HigherDimLFPP.Rd d)} (hG : IsOpen G) (hGc : IsConnected G)
    (x y : G) (hx : E.Nonsingular x) (hy : E.Nonsingular y) :
    ∃ P : Path (E.pt x) (E.pt y),
      (∀ t, E.val (P t) ∈ G) ∧ pathLength P ≠ ∞ := by
  obtain ⟨q, hq, Q, hQG, hQcost⟩ := s16_local_rational_path E hdense hG y hy
  obtain ⟨P, hPG, hPcost⟩ :=
    s16_nonsingular_to_rational_connected E hbox hdense hG hGc x hx q hq
  refine ⟨P.trans Q.symm, ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hPG _
    · exact hQG _
  · rw [pathLength_trans, pathLength_symm]
    exact ENNReal.add_ne_top.mpr ⟨hPcost, ne_top_of_le_ne_top ENNReal.one_ne_top hQcost.le⟩

end PositiveQMetric
