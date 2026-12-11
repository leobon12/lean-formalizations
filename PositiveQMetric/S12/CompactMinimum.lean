import Mathlib
import LQGMetric.Meas.CR

/-!
# Compact minima of increasing continuous envelopes

SV-12.19, Proposition 12.18, paper text lines 2705–2711. The closed-sublevel
intersection proof below is the compactness argument in the paper, without a
choice of subsequence. All values remain extended nonnegative reals.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace PositiveQMetric

/-- Increasing continuous functions commute with taking a compact minimum.
The empty compact set is included: both sides are infinity. -/
theorem iInf_compact_iSup_monotone_continuous
    {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) (f : ℕ → X → ℝ≥0∞)
    (hf : ∀ n, Continuous (f n)) (hmono : ∀ x, Monotone (fun n => f n x)) :
    (⨅ x ∈ K, ⨆ n, f n x) = ⨆ n, ⨅ x ∈ K, f n x := by
  rcases K.eq_empty_or_nonempty with hKe | hne
  · simp [hKe]
  apply le_antisymm
  · let b : ℝ≥0∞ := ⨆ n, ⨅ x ∈ K, f n x
    let C : ℕ → Set X := fun n => K ∩ {x | f n x ≤ b}
    have hCn : ∀ n, (C n).Nonempty := by
      intro n
      obtain ⟨x, hx, hmin⟩ := (hf n).lowerSemicontinuous.lowerSemicontinuousOn K
        |>.exists_isMinOn hne hK
      refine ⟨x, hx, ?_⟩
      exact (le_iInf₂ fun y hy => hmin hy).trans (le_iSup (fun n => ⨅ x ∈ K, f n x) n)
    have hCc : ∀ n, IsClosed (C n) := fun n =>
      hK.isClosed.inter (isClosed_le (hf n) continuous_const)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n x hx => ⟨hx.1, (hmono x (Nat.le_succ n)).trans hx.2⟩) hCn
      (hK.inter_right (isClosed_le (hf 0) continuous_const)) hCc
    have hxC : ∀ n, x ∈ C n := fun n => mem_iInter.mp hx n
    exact (iInf_le_of_le x (iInf_le_of_le (hxC 0).1 (iSup_le fun n => (hxC n).2)))
  · exact iSup_le fun n => le_iInf₂ fun x hx =>
      (iInf_le_of_le x (iInf_le_of_le hx (le_iSup (fun n => f n x) n)))

/-- The compact minimum of a pointwise measurable increasing continuous family
is measurable. The fixed dense set used by CR1 lies in the particular compact. -/
theorem measurable_compact_iInf_iSup
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] {K : Set X} (hK : IsCompact K)
    (f : Ω → ℕ → X → ℝ≥0∞)
    (hc : ∀ ω n, Continuous (f ω n))
    (hm : ∀ n x, Measurable (fun ω => f ω n x))
    (hmono : ∀ ω x, Monotone (fun n => f ω n x)) :
    Measurable (fun ω => ⨅ x ∈ K, ⨆ n, f ω n x) := by
  have heq : (fun ω => ⨅ x ∈ K, ⨆ n, f ω n x) =
      (fun ω => ⨆ n, ⨅ x ∈ K, f ω n x) := by
    funext ω
    exact iInf_compact_iSup_monotone_continuous hK (f ω) (hc ω) (hmono ω)
  rw [heq]
  exact Measurable.iSup fun n =>
    LQGMetric.measurable_biInf_of_continuous (fun ω => hc ω n) (hm n) K

end PositiveQMetric

#print axioms PositiveQMetric.iInf_compact_iSup_monotone_continuous
#print axioms PositiveQMetric.measurable_compact_iInf_iSup
