import PositiveQMetric.Metric.Internal
import Mathlib.Tactic

/-!
# SV-19.3: extend the countable endpoint event

Lemma 13.32, paper p. 85, text lines 4522–4530. The proof uses intrinsic
access, not Euclidean density. It permits singular diagonal points and infinite
distances. The open and closed constraints are represented by `U ⊆ V`.
-/

noncomputable section
open Set
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- SV-19.3: intrinsic access from each nonsingular endpoint extends an
internal-distance equality from a specified menu to every endpoint pair.
This deterministic lemma applies to the actual V-0 internal metrics. -/
theorem s19_internal_eq_of_menu_access {X A : Type*}
    (D : ExtMetric X) {U V : Set X} (hUV : U ⊆ V) (point : A → X)
    (haccess : ∀ x : U, D.Nonsingular x → ∀ η : ℝ≥0, 0 < η →
      ∃ p : A, ∃ hp : point p ∈ U,
        D.internal U (x, ⟨point p, hp⟩) < (η : ℝ≥0∞))
    (hmenu : ∀ p q : A, ∀ (hp : point p ∈ U) (hq : point q ∈ U),
      D.internal U (⟨point p, hp⟩, ⟨point q, hq⟩) =
        D.internal V (⟨point p, hUV hp⟩, ⟨point q, hUV hq⟩))
    (x y : U) :
    D.internal U (x, y) = D.internal V (⟨x, hUV x.2⟩, ⟨y, hUV y.2⟩) := by
  apply le_antisymm ?_ (D.internal_anti hUV x y)
  by_cases hxy : x = y
  · subst y
    simp
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη hfin
  have hxy' : (x : X) ≠ (y : X) := fun h => hxy (Subtype.ext h)
  have hd : D (x, y) < ∞ := (D.le_internal V _).trans_lt hfin
  have hnx : D.Nonsingular x := ⟨y, Ne.symm hxy', hd⟩
  have hny : D.Nonsingular y := ⟨x, hxy', by
    change D (y, x) < ∞
    simpa only [D.comm y x] using hd⟩
  let δ : ℝ≥0 := η / 4
  have hδ : 0 < δ := div_pos hη (by norm_num)
  obtain ⟨p, hp, hxp⟩ := haccess x hnx δ hδ
  obtain ⟨q, hq, hyq⟩ := haccess y hny δ hδ
  let pU : U := ⟨point p, hp⟩
  let qU : U := ⟨point q, hq⟩
  let xV : V := ⟨x, hUV x.2⟩
  let yV : V := ⟨y, hUV y.2⟩
  let pV : V := ⟨point p, hUV hp⟩
  let qV : V := ⟨point q, hUV hq⟩
  have hpx : D.internal V (pV, xV) ≤ D.internal U (x, pU) := by
    rw [D.internal_comm U x pU]
    exact D.internal_anti hUV pU x
  have hyq' : D.internal V (yV, qV) ≤ D.internal U (y, qU) :=
    D.internal_anti hUV y qU
  have hqy : D.internal U (qU, y) ≤ (δ : ℝ≥0∞) := by
    rw [D.internal_comm]
    exact hyq.le
  have hpq : D.internal U (pU, qU) ≤
      (δ : ℝ≥0∞) + D.internal V (xV, yV) + δ := by
    rw [hmenu p q hp hq]
    calc
      D.internal V (pV, qV) ≤ D.internal V (pV, xV) + D.internal V (xV, qV) :=
        D.internal_triangle V pV xV qV
      _ ≤ D.internal V (pV, xV) +
          (D.internal V (xV, yV) + D.internal V (yV, qV)) :=
        add_le_add le_rfl (D.internal_triangle V xV yV qV)
      _ ≤ (δ : ℝ≥0∞) + (D.internal V (xV, yV) + δ) :=
        add_le_add (hpx.trans hxp.le) (add_le_add le_rfl (hyq'.trans hyq.le))
      _ = _ := by ac_rfl
  have hδsum : (δ : ℝ≥0∞) + δ + δ + δ = (η : ℝ≥0∞) := by
    exact_mod_cast (show δ + δ + δ + δ = η by dsimp [δ]; ring)
  calc
    D.internal U (x, y) ≤ D.internal U (x, pU) + D.internal U (pU, y) :=
      D.internal_triangle U x pU y
    _ ≤ D.internal U (x, pU) + (D.internal U (pU, qU) + D.internal U (qU, y)) :=
      add_le_add le_rfl (D.internal_triangle U pU qU y)
    _ ≤ (δ : ℝ≥0∞) + (((δ : ℝ≥0∞) + D.internal V (xV, yV) + δ) + δ) :=
      add_le_add hxp.le (add_le_add hpq hqy)
    _ = D.internal V (xV, yV) + ((δ : ℝ≥0∞) + δ + δ + δ) := by ac_rfl
    _ = D.internal V (xV, yV) + η := by rw [hδsum]

#print axioms s19_internal_eq_of_menu_access

end PositiveQMetric
