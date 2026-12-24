import ThickPoints.QkMain
import ThickPoints.QlMain
import ThickPoints.QmMain

/-!
# Step M15: the noise of one step

`main_M15 : RT8.StM15`, from `main_M13_eps` (M13 with the error `ε η`) and M14. The isometry is `T = O⁻¹ U`: `U` is the pull-back by `Ψ` (M12), `O` the rotation of M14, for `w_u = a_u` at reveals and for `w_u = a_u + e^t(u) g_u` at the other steps, where `a` is the odd first-order part of M13.

Extreme cases. `lam = S`: `p^S_u = p_u`. `Ψ = id`: `a = 0` and `T = O⁻¹`. `Small A η e` with `A η ≤ 1` keeps `(u,0) + e` in the slab `|t| ≤ 4` where `Frame` speaks about `Ψ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qk
open RT8

/-- `η (1 + δ/η + D) ≤ 2δ` if `η (1 + D) ≤ δ`. -/
theorem absorb {η δ x y : ℝ} (hη : 0 < η) (h : η * (1 + x + y) ≤ δ) : η * (1 + δ / η + x + y) ≤ 2 * δ := by
  have h1 : η * (δ / η) = δ := mul_div_cancel₀ δ hη.ne'
  have h2 : η * (1 + δ / η + x + y) = η * (1 + x + y) + η * (δ / η) := by ring
  rw [h2, h1]; linarith

/-- **M15** from M14. -/
theorem main_M15_of (h14 : StM14) : StM15 := by
  intro m S A ε hm hS hA hε
  obtain ⟨c₃, hc₃, H3⟩ := main_M13_eps m S A hm hS hA
  obtain ⟨η₃, hη₃, H3⟩ := H3 (ε / 4) (by positivity)
  have hS0 : 0 < S := by linarith
  obtain ⟨σ, C₁, hσ, hg, hp⟩ := Qm.m11.2 m S hm (by linarith)
  set c₁ := |C₁|
  have hc₁ : 0 ≤ c₁ := abs_nonneg _
  have hA0 : 0 < A := by linarith
  have hAσ : 0 ≤ A * σ := mul_nonneg hA0.le hσ.le
  have hAc : 0 ≤ A * c₁ := mul_nonneg hA0.le hc₁
  obtain ⟨C₄, hC₄, H4⟩ := h14 m S (1 + c₃ + A * σ + A * c₁) (ε / 2) hm hS (by linarith) (half_pos hε)
  have hD0 : 0 < 1 + C₄ * (A * σ) + c₁ * A := by positivity
  refine ⟨c₃ + C₄ * σ, min η₃ (min (1 / C₄) (min (1 / A) (ε / 4 / (1 + C₄ * (A * σ) + c₁ * A)))), by positivity, ?_⟩
  intro η lam R Ψ hη hle hSl hlam hR hF
  simp only [le_min_iff] at hle
  obtain ⟨e3, e4, eA, eD⟩ := hle
  rw [le_div_iff₀ hC₄, mul_comm] at e4
  rw [le_div_iff₀ hA0] at eA
  rw [le_div_iff₀ hD0] at eD
  have eD' : η * (1 + ε / 4 / η + C₄ * (A * σ) + c₁ * A) ≤ ε / 2 := (absorb hη eD).trans_eq (by ring)
  have hη1 : η ≤ 1 := (le_mul_of_one_le_right hη.le hA).trans eA
  have hAη : A * η ^ 2 ≤ 1 := by
    calc A * η ^ 2 = η * A * η := by ring
      _ ≤ 1 * 1 := mul_le_mul eA hη1 hη.le one_pos.le
      _ = 1 := one_mul 1
  have hl : lam ≤ 2 * S := by linarith [mul_le_mul_of_nonneg_left hAη hS0.le]
  obtain ⟨U, hU⟩ := Qm.m12 (m + 1) Ψ (hF.smooth.of_le (by norm_num)) hF.bij hF.inv
  obtain ⟨a, ha, hV⟩ := H3 η Ψ U hη e3 hF hU
  have flat : ∀ u : Space m, ‖pVec S lam u - kVec S (pt u 0)‖ ≤ c₁ * A * η ^ 2 := fun u => Qm.flat_le hS0 hSl hlam (hp lam hSl hl u u).1
  have g1 : ∀ u : Space m, ‖gVec S u‖ = σ := fun u => (hg u u).2.1
  have g2 : ∀ u v : Space m, ‖gVec S u - gVec S v‖ ≤ c₁ * ‖u - v‖ := fun u v => (hg u v).2.2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have gk : ∀ u v : Space m, ⟪gVec S u, kVec S (pt v 0)⟫ = 0 := fun u v => (real_inner_comm _ _).trans (hg v u).1
  have e0 : ε / 4 * η = ε / 4 / η * η ^ 2 := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hη.ne']
  have v1 : ∀ u e, Small A η e → ‖U (kVec S (Ψ (pt u 0 + e))) - kVec S (pt u 0) - a u - ver m e • gVec S u‖ ≤ ε / 4 / η * η ^ 2 := fun u e he => (hV u e e he he).1.trans_eq e0
  constructor
  · obtain ⟨O, hO, hOp⟩ := H4 η R a hη e4 hR
      (fun u => (ha u u).1.trans (mul_le_mul_of_nonneg_right (by linarith) hη.le))
      (fun u v huv => (ha u v).2.1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hη.le)
        (Real.le_sqrt_of_sq_le (pow_le_of_le_one (norm_nonneg _) huv two_ne_zero)) (norm_nonneg _) (mul_nonneg (by linarith) hη.le)))
      (fun u v huv => ((ha u v).2.2.2 huv).1) (fun u v => (ha u v).2.2.1)
    exact ⟨O.symm.toLinearIsometry.comp U, fun u hu e e' he he' =>
      ⟨Qm.reveal_one O hC₄.le hσ.le hη.le hO (hOp u hu) (g1 u) he.1 (v1 u e he) (flat u) eD',
       Qm.reveal_two O hC₄.le hσ.le (norm_nonneg _) hO (g1 u) (hV u e e' he he').2⟩⟩
  · intro e he hel
    obtain ⟨w1, w2, w3, w4⟩ := Qm.displaced (a := a) (g := gVec S) (k := fun v => kVec S (pt v 0)) (t := fun u => ver m (e u)) hc₃ hc₁ hσ.le hA0.le hη.le (fun u => (ha u u).1) (fun u v => (ha u v).2.1) g1 g2
      (fun u => (he u).1) (fun u v => by rw [← map_sub]; exact (Qm.abs_ver_le _).trans (hel u v)) (fun u v => (ha u v).2.2.1) gk (fun u v => (ha u v).2.2.2) (fun u v => (hg u v).2.2.2)
    obtain ⟨O, -, hOp⟩ := H4 η R (fun u => a u + ver m (e u) • gVec S u) hη e4 hR w1 w2 w3 w4
    exact ⟨O.symm.toLinearIsometry.comp U, fun u hu => Qm.other_one O hC₄.le hσ.le hA0.le hη.le (hOp u hu) (v1 u _ (he u)) (flat u) eD'⟩

/-- **M15**, `RT8.StM15`, without hypotheses. -/
theorem main_M15 : StM15 := main_M15_of Ql.main_M14

end ThickPoints.Qk
