import ThickPoints.QkVec

/-!
# Step M13: the first-order part of the evaluation vector is odd

`main_M13w : StM13w` (error `C η √η`, see `QkDefs.lean` for the reason). `main_M13_eps`: the same with the error `ε η` for `η ≤ η₀(ε)`, the form in which M15 uses it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qk
open RT8

/-- **M13** with the error `C η √η`. -/
theorem main_M13w : StM13w := by
  intro m S A _ hS hA
  have hS1 : 1 < S := by linarith
  have hA0 : 0 < A := by linarith
  obtain ⟨C₁, δ, hC₁, hδ, hδ1, H⟩ := exists_dv_bound m hS1
  obtain ⟨C₂, hC₂, F⟩ := exists_flat m hS1
  set K := C₁ * A + 2 * A * C₂ + C₂ with hK
  have hK0 : 0 ≤ K := by positivity
  have c1 : 0 ≤ C₁ * A := by positivity
  have c2 : 0 ≤ C₁ * A ^ 2 := by positivity
  have c3 : 0 ≤ 2 * K * A := by positivity
  refine ⟨K + 2 * K * A + C₁ * A ^ 2 + C₁ * A, min (δ / A) (1 / (2 * A)), by positivity, fun η Ψ U hη hle hF hU => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨e1, e2⟩ := hle
  rw [le_div_iff₀ hA0, mul_comm] at e1
  rw [le_div_iff₀ (by positivity)] at e2
  have hη1 : η ≤ 1 := by nlinarith
  have h := near_of_frame hA hF
  have hβ : 0 < A * η := by positivity
  obtain ⟨H1, H2⟩ := H Ψ U (A * η) hβ e1 h hU
  have h1 : A * η ≤ 1 / 100 := e1.trans hδ1
  have v0 : ∀ u : Space m, |ver m (pt u 0)| ≤ 1 := fun u => by simp
  -- the difference of two evaluation vectors
  have key : ∀ u e e', Small A η e → Small A η e' →
      ‖U (kVec S (Ψ (pt u 0 + e))) - U (kVec S (Ψ (pt u 0 + e'))) - ver m (e - e') • gVec S u‖ ≤ K * (η * |ver m (e - e')| + ‖hor m (e - e')‖) := fun u e e' he he' => by
    have hn : ∀ e : Space (m + 1), Small A η e → ‖e‖ ≤ 2 * (A * η) ∧ |ver m (pt u 0 + e)| ≤ 1 := fun e he => by
      have h2 : A * η ^ 2 ≤ A * η := mul_le_mul_of_nonneg_left (by nlinarith) hA0.le
      refine ⟨(norm_le_split e).trans (by linarith [he.1, he.2]), ?_⟩
      rw [map_add, ver_pt, zero_add]; linarith [he.1]
    have f1 := (H1 _ (hn e he).2).2 _ (hn e' he').2
    have f2 := F u e e' _ (hn e he).1 (hn e' he').1 (by linarith)
    have e3 : U (kVec S (Ψ (pt u 0 + e))) - U (kVec S (Ψ (pt u 0 + e'))) - ver m (e - e') • gVec S u =
        (dv S Ψ U (pt u 0 + e) - dv S Ψ U (pt u 0 + e')) + (kVec S (pt u 0 + e) - kVec S (pt u 0 + e') - ver m (e - e') • gVec S u) := by rw [dv, dv]; abel
    rw [add_sub_add_left_eq_sub] at f1
    rw [e3]
    refine (norm_add_le _ _).trans ((add_le_add f1 f2).trans ?_)
    have f3 := norm_le_split (e - e')
    set t := |ver m (e - e')|
    have ht : 0 ≤ t := abs_nonneg _
    set x := ‖hor m (e - e')‖
    have hx : 0 ≤ x := norm_nonneg _
    have f4 : C₁ * (A * η) * ‖e - e'‖ ≤ C₁ * (A * η) * (x + t) := mul_le_mul_of_nonneg_left f3 (by positivity)
    have f5 : C₁ * A * (η * x) ≤ C₁ * A * (1 * x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη1 hx) c1
    have f6 : 0 ≤ C₂ * (η * t) := by positivity
    have f7 : 0 ≤ 2 * A * C₂ * x := by positivity
    rw [hK]; linarith
  refine ⟨aV S Ψ U, fun u v => ⟨?_, ?_, inner_aV_kVec hS1 u v, fun huv => inner_aV_far hS1 h hβ.le h1 hU (by linarith)⟩, fun u e e' he he' => ⟨?_, ?_⟩⟩
  · refine (norm_aV_le u).trans ((H1 _ (v0 u)).1.trans ?_)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hη.le
  · have h3 := (H1 _ (v0 u)).2 _ (v0 v)
    rw [pt_sub_pt, sub_zero, norm_pt_zero] at h3
    refine (norm_aV_sub_le u v).trans (h3.trans ?_)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hη.le) (norm_nonneg _)
  · have k1 := key u e 0 he ⟨by simp; positivity, by simp; positivity⟩
    have k2 := H2 u
    rw [sub_zero, add_zero] at k1
    have e3 : U (kVec S (Ψ (pt u 0 + e))) - kVec S (pt u 0) - aV S Ψ U u - ver m e • gVec S u =
        (U (kVec S (Ψ (pt u 0 + e))) - U (kVec S (Ψ (pt u 0))) - ver m e • gVec S u) + (dv S Ψ U (pt u 0) - aV S Ψ U u) := by rw [dv]; abel
    rw [e3]
    refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
    have s0 := Real.sqrt_nonneg η
    have s1 : η ^ 2 ≤ η * √η := by rw [sq]; exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) hη.le
    have s2 : √(A * η) ≤ A * √η := by
      rw [Real.sqrt_mul hA0.le]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left hA0.le).2 (by nlinarith)) s0
    have s3 : K * (η * |ver m e| + ‖hor m e‖) ≤ K * (2 * A * (η * √η)) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      have := mul_le_mul_of_nonneg_left he.1 hη.le
      have := mul_le_mul_of_nonneg_left s1 hA0.le
      linarith [he.2]
    have s4 : C₁ * (A * η * √(A * η)) ≤ C₁ * (A * η * (A * √η)) := by gcongr
    have s5 : 0 ≤ K * (η * √η) := by positivity
    have s6 : 0 ≤ C₁ * A * (η * √η) := by positivity
    linarith
  · refine (key u e e' he he').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- M13 with the error `ε η`, for `η ≤ η₀(ε)`; the constant `C` does not depend on `ε`. -/
theorem main_M13_eps (m : ℕ) (S A : ℝ) (hm : 1 ≤ m) (hS : 8 ≤ S) (hA : 1 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∃ η₀ > 0, ∀ (η : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (U : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)),
    0 < η → η ≤ η₀ → Frame Ψ (A * η) (A * η ^ 2) (A * η ^ 2) (A * η ^ 2) → IsPull Ψ U → ∃ a : Space m → WhiteNoiseIndex (m + 1),
      (∀ u v, ‖a u‖ ≤ C * η ∧ ‖a u - a v‖ ≤ C * η * ‖u - v‖ ∧ ⟪a u, kVec S (pt v 0)⟫ = 0 ∧ (8 < ‖u - v‖ → ⟪a u, a v⟫ = 0 ∧ ⟪a u, gVec S v⟫ = 0)) ∧
      ∀ u e e', Small A η e → Small A η e' →
        ‖U (kVec S (Ψ (pt u 0 + e))) - kVec S (pt u 0) - a u - ver m e • gVec S u‖ ≤ ε * η ∧
        ‖U (kVec S (Ψ (pt u 0 + e))) - U (kVec S (Ψ (pt u 0 + e'))) - ver m (e - e') • gVec S u‖ ≤ C * (η * |ver m (e - e')| + ‖hor m (e - e')‖) := by
  obtain ⟨C, η₀, hη₀, H⟩ := main_M13w m S A hm hS hA
  have hc : ∀ {x : ℝ}, 0 ≤ x → C * x ≤ |C| * x := fun hx => mul_le_mul_of_nonneg_right (le_abs_self _) hx
  have hC : 0 < |C| + 1 := by positivity
  refine ⟨|C|, abs_nonneg _, fun ε hε => ⟨min η₀ ((ε / (|C| + 1)) ^ 2), by positivity, fun η Ψ U hη hle hF hU => ?_⟩⟩
  obtain ⟨a, h1, h2⟩ := H η Ψ U hη (hle.trans (min_le_left _ _)) hF hU
  refine ⟨a, fun u v => ⟨(h1 u v).1.trans (hc hη.le), (h1 u v).2.1.trans (mul_le_mul_of_nonneg_right (hc hη.le) (norm_nonneg _)), (h1 u v).2.2⟩, fun u e e' he he' => ⟨((h2 u e e' he he').1).trans ?_, ((h2 u e e' he he').2).trans (hc (by positivity))⟩⟩
  have h3 : √η ≤ ε / (|C| + 1) := (Real.sqrt_le_left (by positivity)).2 (hle.trans (min_le_right _ _))
  rw [le_div_iff₀ hC] at h3
  have h4 := hc (show 0 ≤ η * √η by positivity)
  have h5 : η * (√η * (|C| + 1)) ≤ η * ε := mul_le_mul_of_nonneg_left h3 hη.le
  have h6 : 0 ≤ η * √η := by positivity
  linarith

end ThickPoints.Qk
