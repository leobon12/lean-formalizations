import PositiveQMetric.S16.Inputs
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Positivity

/-!
# Finite actual-contact germ charts and thin tubes

This file proves the finite-cover and thin-tube parts of blueprint SV-16.10,
paper Proposition 13.19, text lines 3645–3648. The access input is exactly the
upstream bounded-path germ-access conclusion of SV-15.10 / Lemma 13.12 (text
lines 3372–3383). The compact cover reserves one quarter of the later contact
budget and returns actual connector paths to actual original path times.

The finite-cover result alone does not assert the chronology or the compact
closed-contact constraints needed in SV-16.12. No ordered-contact or restoration
contract is assumed or proved by the tube construction below.
-/

namespace PositiveQMetric

open Set Metric
open scoped ENNReal

/-- SV-16.10, finite-cover part: a compact set of nonsingular anchors has
finitely many inner triggers, whose outer balls and actual connector paths
remain in the prescribed open buffer. The reserve is `δ / 4`. -/
theorem s16_exists_finite_germ_charts
    {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (haccess : S16BoundedPathGermAccessInput E)
    (K O : Set X) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hnonsingular : ∀ x ∈ K, E.Nonsingular x)
    (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) :
    ∃ (F : Finset K) (ρ R : K → ℝ),
      K ⊆ (⋃ x ∈ F, ball (x : X) (ρ x)) ∧
      ∀ x ∈ F, 0 < ρ x ∧ ρ x < R x ∧ closure (ball (x : X) (R x)) ⊆ O ∧
        ∀ (P : ℝ → X) (s t : ℝ),
          E.IsCurve P s t → ContinuousOn P (Icc s t) → E.len P s t ≠ ∞ →
          E.len P s t ≤ ENNReal.ofReal T →
          (∃ u ∈ Icc s t, P u ∈ ball (x : X) (ρ x)) →
          (∃ u ∈ Icc s t, P u ∉ ball (x : X) (R x)) →
          ∃ u ∈ Icc s t, ∃ (Q : ℝ → X) (a b : ℝ),
            E.IsCurve Q a b ∧ ContinuousOn Q (Icc a b) ∧ MapsTo Q (Icc a b) O ∧
            Q a = (x : X) ∧ Q b = P u ∧ E.len Q a b < ENNReal.ofReal (δ / 4) := by
  classical
  have hlocal := fun x : K => haccess (x : X) (hnonsingular x x.2)
    O hO (hKO x.2) T hT (δ / 4) (by positivity)
  choose ρ R hρ hρR hclosure hcontact using hlocal
  have hcover : K ⊆ ⋃ x : K, ball (x : X) (ρ x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ ⟨x, hx⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun x : K => ball (x : X) (ρ x)) (fun _ => isOpen_ball) hcover
  refine ⟨F, ρ, R, hF, ?_⟩
  intro x _
  exact ⟨hρ x, hρR x, hclosure x, hcontact x⟩

/-- SV-16.10, thin-tube part: after open holes cover all intersections of the
compact tree with each fixed closed wall, a tube with compact closure can be
chosen inside the data region without acquiring any unwanted wall intersection.
The walls and holes are fixed before the tube is chosen. -/
theorem s16_exists_thin_tube_for_finite_walls
    {X J : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X]
    [Finite J] (K O : Set X) (wall hole : J → Set X)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hwall : ∀ j, IsClosed (wall j)) (hhole : ∀ j, IsOpen (hole j))
    (hcovered : ∀ j, K ∩ wall j ⊆ hole j) :
    ∃ N : Set X, IsOpen N ∧ K ⊆ N ∧ closure N ⊆ O ∧ IsCompact (closure N) ∧
      ∀ j, closure N ∩ wall j ⊆ hole j := by
  let G : Set X := O ∩ ⋂ j, ((wall j)ᶜ ∪ hole j)
  have hG : IsOpen G := hO.inter
    (isOpen_iInter_of_finite fun j => (hwall j).isOpen_compl.union (hhole j))
  have hKG : K ⊆ G := by
    intro x hx
    refine ⟨hKO hx, mem_iInter.mpr fun j => ?_⟩
    by_cases hxwall : x ∈ wall j
    · exact Or.inr (hcovered j ⟨hx, hxwall⟩)
    · exact Or.inl hxwall
  obtain ⟨N, hN, hKN, hNG, hcompact⟩ :=
    exists_open_between_and_isCompact_closure hK hG hKG
  refine ⟨N, hN, hKN, fun x hx => (hNG hx).1, hcompact, ?_⟩
  intro j x hx
  exact (mem_iInter.mp (hNG hx.1).2 j).resolve_left (not_not.mpr hx.2)

end PositiveQMetric
