import PositiveQMetric.S18.MenuTransfer
import PositiveQMetric.S18.B_Inputs

/-!
# SV-18.14 → PR-SV-18-B's `S18UpperCappedMenuTransferInput`

Proposition 13.31, (13.25), blueprint SV-18.14: "Take `u` so close to `C` that
`(C-u)` times the uniform bound on `L₀/S` is `≤ δ/2` … It then implies (13.25):
`ℓ₀S ≤ L ≤ MS` and `E[K](q₁,q₂) ≥ CL − δS` … All common geometric/unit/crossing
failures are allocated once, outside a union bound over the endpoint events."

`upper_capped_menu_transfer` produces PR-SV-18-B's input for the explicit
near-maximal menu event `menuNearMaxEvent` (some menu pair with the cap
`D[K] ≤ (A_H+2η)s` and `C·D[K] ≤ E[K] + δs`) and any failure family `bad`
outside which the comparison `E ≤ C D` holds and both collars have their
menu accesses of cost `≤ ηs` (SV-18.3's success event; the access failure and
the comparison null set are the common failures). The threshold is
`u = C - δ/(2A_H)`, fixed after `ε` and before the radius; the menus are
radius-independent index sets read at radius `R` by `pt₁ R`, `pt₂ R`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The near-maximal menu event of SV-18.14 at accuracy `δ` and access `η`. -/
def menuNearMaxEvent {d : ℕ} {Ω G₁ G₂ : Type*} (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (C AH : ℝ) (V₁ : ℝ → Finset G₁) (V₂ : ℝ → Finset G₂)
    (pt₁ : ℝ → G₁ → Space d) (pt₂ : ℝ → G₂ → Space d) (δ η : ℝ → ℝ)
    (ε R : ℝ) : Set Ω :=
  {ω | ∃ q₁ ∈ V₁ ε, ∃ q₂ ∈ V₂ ε, ∃ (h₁ : pt₁ R q₁ ∈ cappedConstraint (0 : Space d) R)
    (h₂ : pt₂ R q₂ ∈ cappedConstraint (0 : Space d) R),
    (D ω).internal (cappedConstraint 0 R) (⟨_, h₁⟩, ⟨_, h₂⟩) ≤
      ENNReal.ofReal ((AH + 2 * η ε) * s R ω) ∧
    ENNReal.ofReal C * (D ω).internal (cappedConstraint 0 R) (⟨_, h₁⟩, ⟨_, h₂⟩) ≤
      (E ω).internal (cappedConstraint 0 R) (⟨_, h₁⟩, ⟨_, h₂⟩) +
        ENNReal.ofReal (δ ε * s R ω)}

/-- SV-18.14, event level: PR-SV-18-B's `S18UpperCappedMenuTransferInput`. -/
theorem upper_capped_menu_transfer {d : ℕ} {Ω G₁ G₂ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Ω → ℝ) {C AH εMax : ℝ}
    (hC : 0 < C) (hAH : 0 < AH) (hs : ∀ R ω, 0 ≤ s R ω)
    (V₁ : ℝ → Finset G₁) (V₂ : ℝ → Finset G₂) (pt₁ : ℝ → G₁ → Space d)
    (pt₂ : ℝ → G₂ → Space d) (U₁ U₂ : ℝ → Set (Space d))
    (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space d) R)
    (δ η : ℝ → ℝ) (hδ : ∀ ε ∈ Ioo 0 εMax, 0 < δ ε ∧ δ ε ≤ C * AH ∧ 4 * C * η ε ≤ δ ε / 2)
    (hη : ∀ ε, 0 ≤ η ε) (bad : ℝ → ℝ → Set Ω)
    (hgood : ∀ ε ∈ Ioo 0 εMax, ∀ R : ℝ, 0 < R → ∀ ω, ω ∉ bad ε R →
      (∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
      (∀ x, cubicalRadius (x - 0) = R → (D ω).Nonsingular x →
        ∃ q ∈ V₁ ε, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω)) ∧
      (∀ x, cubicalRadius (x - 0) = 2 * R → (D ω).Nonsingular x →
        ∃ q ∈ V₂ ε, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤ ENNReal.ofReal (η ε * s R ω))) :
    S18UpperCappedMenuTransferInput P D E s C AH εMax
      (fun ε R => menuNearMaxEvent D E s C AH V₁ V₂ pt₁ pt₂ δ η ε R) bad := by
  intro ε hε
  obtain ⟨hδ0, hδC, hηδ⟩ := hδ ε hε
  refine ⟨C - δ ε / (2 * AH), ?_, ?_, ?_⟩
  · have : δ ε / (2 * AH) ≤ C / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 0 < δ ε / (2 * AH) := by positivity
    linarith
  intro R hR ω hω
  by_cases hb : ω ∈ bad ε R
  · exact Or.inl hb
  right
  obtain ⟨hcomp, hacc₁, hacc₂⟩ := hgood ε hε R hR ω hb
  have hu0 : 0 ≤ C - δ ε / (2 * AH) := by
    have : δ ε / (2 * AH) ≤ C / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hcap, hnear⟩ := capped_to_menu_nearmax (D ω) (E ω) hR hC
    hu0 (by linarith [show 0 < δ ε / (2 * AH) by positivity]) (hs R ω) (hη ε) hcomp
    (U₁ R) (U₂ R) (hU₁ R) (hU₂ R) (V₁ ε) (V₂ ε) (pt₁ R) (pt₂ R) hacc₁ hacc₂ hω
  refine ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hcap, hnear.trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal ?_))⟩
  have hsR := hs R ω
  have h1 : (C - (C - δ ε / (2 * AH))) * AH = δ ε / 2 := by field_simp; ring
  have h2 : ((C - (C - δ ε / (2 * AH))) * AH + 4 * C * η ε) ≤ δ ε := by linarith
  exact mul_le_mul_of_nonneg_right h2 hsR

end PositiveQMetric

#print axioms PositiveQMetric.upper_capped_menu_transfer
