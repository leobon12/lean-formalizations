import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# The finite counting step of SV-18.21

Proposition 13.31, display (13.31), paper text lines 4474–4482. A size-`m`
output contains `r` labels from the common active universe and all its other
labels from the common visited universe. This file proves only this finite
counting assertion; the geometric bounds on those two universes are separate.
-/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric

/-- The injective active-subset/remainder encoding used in SV-18.21. No
independence or probability assertion about a field-selected set is involved. -/
theorem shifted_family_card_le {α : Type*} [DecidableEq α]
    (active visited : Finset α) (family : Finset (Finset α)) (m r : ℕ)
    (hvisited : ∀ Z ∈ family, Z ⊆ visited)
    (hsize : ∀ Z ∈ family, Z.card = m)
    (hactive : ∀ Z ∈ family, r ≤ (Z ∩ active).card) :
    family.card ≤ 2 ^ active.card * visited.card ^ (m - r) := by
  classical
  have hchoose (Z : family) : ∃ R : Finset α, R ⊆ (Z.val ∩ active) ∧ R.card = r :=
    Finset.exists_subset_card_eq (hactive Z.val Z.property)
  choose R hR hRcard using hchoose
  have hRZ (Z : family) : R Z ⊆ Z.val := (hR Z).trans Finset.inter_subset_left
  have hRA (Z : family) : R Z ⊆ active := (hR Z).trans Finset.inter_subset_right
  have hrem (Z : family) : (Z.val \ R Z) ∈ visited.powersetCard (m - r) := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans (hvisited Z.val Z.property), ?_⟩
    rw [Finset.card_sdiff_of_subset (hRZ Z), hsize Z.val Z.property, hRcard Z]
  let code : family → active.powerset × visited.powersetCard (m - r) :=
    fun Z => (⟨R Z, Finset.mem_powerset.mpr (hRA Z)⟩, ⟨Z.val \ R Z, hrem Z⟩)
  have hinj : Function.Injective code := by
    intro Z W hZW
    have hRZW : R Z = R W := congrArg (fun p => p.1.val) hZW
    have hremZW : Z.val \ R Z = W.val \ R W := congrArg (fun p => p.2.val) hZW
    apply Subtype.ext
    calc
      Z.val = R Z ∪ (Z.val \ R Z) := (Finset.union_sdiff_of_subset (hRZ Z)).symm
      _ = R W ∪ (W.val \ R W) :=
        congrArg₂ (fun a b : Finset α => a ∪ b) hRZW hremZW
      _ = W.val := Finset.union_sdiff_of_subset (hRZ W)
  have hcard := Fintype.card_le_of_injective code hinj
  have hchooseCard : family.card ≤ 2 ^ active.card * visited.card.choose (m - r) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Finset.card_powerset,
      Finset.card_powersetCard] using hcard
  exact hchooseCard.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

end PositiveQMetric

#print axioms PositiveQMetric.shifted_family_card_le
