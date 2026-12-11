import Mathlib.Tactic

/-!
# SV-18.14: capped upper witnesses give near-maximal menu endpoint problems

Proposition 13.31, display (13.25), paper text lines 4396–4404 (PDF p. 83),
blueprint SV-18.14. All quantities are real numbers: the constrained
distances involved are finite (the capped parent has finite `D[K]` length
`L₀`, and `E ≤ C D` on lengths).

A capped upper witness has `E[K](p₁,p₂) > u L₀`, `L₀ = D[K](p₁,p₂)`. Attach
menu points `q₁,q₂` with `D[K]`-access `≤ ηS` and hence `E[K]`-access
`≤ CηS`. By the triangle inequalities in `D[K]` and `E[K]` (both on the same
compact `K`):

* `L = D[K](q₁,q₂) ≤ L₀ + 2ηS`;
* `E[K](q₁,q₂) ≥ C L - [(C-u)L₀/S + 4Cη] S` (`menu_endpoint_bounds`);
* with `(C-u)L₀/S ≤ δ/2` and `4Cη ≤ δ/2` (the choice `η ≤ δ/(8C)` and `u`
  close to `C` against the uniform bound on `L₀/S`), (13.25):
  `E[K](q₁,q₂) ≥ C L - δ S` (`menu_nearmax`).
-/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric

/-- SV-18.14: the two bounds after attaching menu accesses. -/
theorem menu_endpoint_bounds {C u L₀ L Eq EL₀ dD₁ dD₂ dE₁ dE₂ η S : ℝ}
    (hC : 0 < C) (hS : 0 < S)
    (hL : L ≤ dD₁ + L₀ + dD₂) (hdD₁ : dD₁ ≤ η * S) (hdD₂ : dD₂ ≤ η * S)
    (hE : EL₀ ≤ dE₁ + Eq + dE₂) (hdE₁ : dE₁ ≤ C * η * S) (hdE₂ : dE₂ ≤ C * η * S)
    (hwit : u * L₀ < EL₀) :
    L ≤ L₀ + 2 * η * S ∧ C * L - ((C - u) * L₀ / S + 4 * C * η) * S ≤ Eq := by
  have hL' : L ≤ L₀ + 2 * η * S := by linarith
  refine ⟨hL', ?_⟩
  have h1 : C * L ≤ C * L₀ + 2 * C * η * S := by nlinarith
  have h2 : ((C - u) * L₀ / S + 4 * C * η) * S = (C - u) * L₀ + 4 * C * η * S := by
    field_simp
  rw [h2]
  linarith

/-- SV-18.14, (13.25): near-maximality once the deficit and the access
error are each at most `δ/2`. -/
theorem menu_nearmax {C u L₀ L Eq EL₀ dD₁ dD₂ dE₁ dE₂ η S δ : ℝ}
    (hC : 0 < C) (hS : 0 < S)
    (hL : L ≤ dD₁ + L₀ + dD₂) (hdD₁ : dD₁ ≤ η * S) (hdD₂ : dD₂ ≤ η * S)
    (hE : EL₀ ≤ dE₁ + Eq + dE₂) (hdE₁ : dE₁ ≤ C * η * S) (hdE₂ : dE₂ ≤ C * η * S)
    (hwit : u * L₀ < EL₀)
    (hdeficit : (C - u) * (L₀ / S) ≤ δ / 2) (haccess : 4 * C * η ≤ δ / 2) :
    L ≤ L₀ + 2 * η * S ∧ C * L - δ * S ≤ Eq := by
  obtain ⟨h1, h2⟩ := menu_endpoint_bounds hC hS hL hdD₁ hdD₂ hE hdE₁ hdE₂ hwit
  refine ⟨h1, le_trans ?_ h2⟩
  have : (C - u) * L₀ / S + 4 * C * η ≤ δ := by
    have : (C - u) * L₀ / S = (C - u) * (L₀ / S) := by ring
    linarith
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.menu_endpoint_bounds
#print axioms PositiveQMetric.menu_nearmax
