import PositiveQMetric.Appendix.B8

/-!
# SV-16.1: interval obstacles and relatively closed subobstacles

Lemma 13.15, paper pp. 65, text lines 3481–3490. This is exactly the
Appendix B.8 specialization: obstacles may cross the boundary of the domain,
and the deleted subobstacle is only relatively closed.
-/

namespace PositiveQMetric

open Set HigherDimLFPP

/-- SV-16.1, including the relatively closed subset clause of Lemma 13.15. -/
theorem intervalObstacle_complement_connected {d : ℕ} (hd : 3 ≤ d)
    {O : Set (Rd d)} (hO : IsOpen O) (hOc : IsConnected O)
    {ι : Type*} (s : Finset ι) (A : ι → Set (Rd d))
    (hA : ∀ i ∈ s, Appendix.IsEmbeddedIntervalSubset (A i)) {K : Set (Rd d)}
    (hKA : K ⊆ (⋃ i ∈ s, A i) ∩ O)
    (hKclosed : IsClosed ((↑) ⁻¹' K : Set ↥(O ∩ ⋃ i ∈ s, A i))) :
    IsOpen (O \ K) ∧ IsConnected (O \ K) := by
  have hK : K ⊆ O ∩ ⋃ i ∈ s, A i := fun x hx => ⟨(hKA hx).2, (hKA hx).1⟩
  exact (Appendix.theorem_B8_relativelyClosed hd hO hOc s A hA hK hKclosed).symm

/-- SV-16.1 for the whole obstacle, without containment or intersection restrictions. -/
theorem finiteIntervalObstacle_complement_connected {d : ℕ} (hd : 3 ≤ d)
    {O : Set (Rd d)} (hO : IsOpen O) (hOc : IsConnected O)
    {ι : Type*} (s : Finset ι) (A : ι → Set (Rd d))
    (hA : ∀ i ∈ s, Appendix.IsEmbeddedIntervalSubset (A i)) :
    IsOpen (O \ ⋃ i ∈ s, A i) ∧ IsConnected (O \ ⋃ i ∈ s, A i) :=
  (Appendix.theorem_B8 hd hO hOc s A hA).symm

end PositiveQMetric
