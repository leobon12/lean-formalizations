import ThickPoints.LbGeo
import ThickPoints.LbIns

/-! # L2a and L2 together (`main_L2a` is in `LbGeo`, `main_L2` in `LbIns`) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Lb

/-- L2a and L2 together: in every connected open `U` one bounded open connected `V ⊆ U` serves all rational strengths on one event. -/
theorem inserted_atMost_open {d : ℕ} [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {U : Set (Space d)}
    (hU : IsOpen U) (hc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧ IsConnected V ∧ x ∈ V ∧ y ∈ V ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ b : ℚ, -charge K ξ < b →
        AtMost (fun n => weightedDistanceIn ξ (S.insertedB b (n : ℝ≥0) x y ω) V x y) (-1 + ξ * charge K ξ) := by
  obtain ⟨G, h1, h2, h3⟩ := exists_geometry_two hU hc hx hy
  exact ⟨G.dom, h3, G.isOpen_dom, G.isBounded_dom, G.isConnected_dom, G.core_subset h1, G.core_subset h2,
    fun S => inserted_atMost_rat hd K hξ hq G S h1 h2⟩

end ThickPoints.Lb
