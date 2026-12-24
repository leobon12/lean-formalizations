import ThickPoints.SkelRT8
import ThickPoints.QhMain

/-! # M7, the statement of `SkelRT8.lean` -/

set_option autoImplicit false

namespace ThickPoints.Qh

theorem frame_iff {m : ℕ} (Ψ : PositiveQMetric.Space (m + 1) → PositiveQMetric.Space (m + 1)) (H e e' b : ℝ) : RT8.Frame Ψ H e e' b ↔ Frame Ψ H e e' b :=
  ⟨fun h => ⟨h.smooth, h.bij, h.inv, h.d2, h.d3, h.dtt, h.met, h.dmet⟩, fun h => ⟨h.smooth, h.bij, h.inv, h.d2, h.d3, h.dtt, h.met, h.dmet⟩⟩

/-- **M7**, `RT8.StM7`. -/
theorem main_M7_skel : RT8.StM7 := by
  intro m W hm hW
  obtain ⟨C, hC, h⟩ := main_M7 m W hm hW
  refine ⟨C, hC, fun ω S lam H e e' b w τ γ κ Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => ?_⟩
  obtain ⟨a1, a2, ⟨e₁, a3⟩, a4⟩ := h ω S lam H e e' b w τ γ κ Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ((frame_iff _ _ _ _ _).1 h11)
  exact ⟨a1, a2, ⟨e₁, (frame_iff _ _ _ _ _).2 a3⟩, a4⟩

end ThickPoints.Qh
