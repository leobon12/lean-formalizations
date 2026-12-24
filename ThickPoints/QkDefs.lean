import ThickPoints.SkelRT8

/-!
# Step M13: the statement, and the frame in one small number

M13: the evaluation vector `U k_(Ψ((u,0)+e))` is `k_(u,0) + a_u + e^t g_u` up to the error `C η √η`, and its first-order part `a_u` is orthogonal to all flat vectors. The step M15 needs an error `o(η)` only.

Why the error is not `C η²`: this is not reached with an `a_u` which is odd in `t`. `Frame` bounds `∂_t²Ψ` by `A η²`, but its derivative in `v` only by `A η` (third derivatives). Example: `Ψ(v,t) = (v,t) + η² φ(v₁/η^{1/3}) t² e₁` (cut off for large `t`).
It satisfies `Frame Ψ (A η) (A η²) (A η²) (A η²)`, its metric on `t = 0` is `1`, but `|det DΨ(v,t)|^{1/2} = 1 + ½ η^{5/3} φ'(v₁/η^{1/3}) t² + O(η²)`, and this is even in `t`.

`Near Ψ β` collects what is used of `Frame Ψ (A η) (A η²) (A η²) (A η²)`, with `β = A η`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qk
open RT8

variable {m : ℕ}

/-- **M13**: the first-order part of the evaluation vector is orthogonal to the flat vectors, with the error `C η √η`. -/
def StM13w : Prop :=
  ∀ (m : ℕ) (S A : ℝ), 1 ≤ m → 8 ≤ S → 1 ≤ A → ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (U : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)),
    0 < η → η ≤ η₀ → Frame Ψ (A * η) (A * η ^ 2) (A * η ^ 2) (A * η ^ 2) → IsPull Ψ U → ∃ a : Space m → WhiteNoiseIndex (m + 1),
      (∀ u v, ‖a u‖ ≤ C * η ∧ ‖a u - a v‖ ≤ C * η * ‖u - v‖ ∧ ⟪a u, kVec S (pt v 0)⟫ = 0 ∧ (8 < ‖u - v‖ → ⟪a u, a v⟫ = 0 ∧ ⟪a u, gVec S v⟫ = 0)) ∧
      ∀ u e e', Small A η e → Small A η e' →
        ‖U (kVec S (Ψ (pt u 0 + e))) - kVec S (pt u 0) - a u - ver m e • gVec S u‖ ≤ C * (η * √η) ∧
        ‖U (kVec S (Ψ (pt u 0 + e))) - U (kVec S (Ψ (pt u 0 + e'))) - ver m (e - e') • gVec S u‖ ≤ C * (η * |ver m (e - e')| + ‖hor m (e - e')‖)

/-! ### Points -/

@[simp] theorem ver_pt (u : Space m) (t : ℝ) : ver m (pt u t) = t := by simp [ver, pt, incl, eT]

@[simp] theorem hor_pt (u : Space m) (t : ℝ) : hor m (pt u t) = u := by
  ext i; simp [hor, pt, incl, eT]

theorem pt_hor_ver (y : Space (m + 1)) : pt (hor m y) (ver m y) = y := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [hor, incl, ver, eT, pt]
  · simp [hor, incl, ver, eT, pt, (Fin.castSucc_lt_last j).ne]

theorem norm_sq_split (y : Space (m + 1)) : ‖y‖ ^ 2 = ‖hor m y‖ ^ 2 + ver m y ^ 2 := by
  simp [hor, ver, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]

theorem norm_pt_sq (u : Space m) (t : ℝ) : ‖pt u t‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by rw [norm_sq_split, hor_pt, ver_pt]

theorem abs_ver_le (y : Space (m + 1)) : |ver m y| ≤ ‖y‖ :=
  abs_le_of_sq_le_sq (by rw [norm_sq_split y]; nlinarith [sq_nonneg ‖hor m y‖]) (norm_nonneg _)

theorem norm_hor_le (y : Space (m + 1)) : ‖hor m y‖ ≤ ‖y‖ :=
  abs_le_of_sq_le_sq' (by rw [norm_sq_split y]; nlinarith [sq_nonneg (ver m y)]) (norm_nonneg _) |>.2

theorem norm_le_split (y : Space (m + 1)) : ‖y‖ ≤ ‖hor m y‖ + |ver m y| := by
  have h : 0 ≤ ‖hor m y‖ + |ver m y| := by positivity
  refine (abs_le_of_sq_le_sq' ?_ h).2
  rw [norm_sq_split y, ← sq_abs (ver m y)]
  nlinarith [mul_nonneg (norm_nonneg (hor m y)) (abs_nonneg (ver m y))]

theorem norm_eT : ‖eT m‖ = 1 := by simp [eT]

theorem ver_eT : ver m (eT m) = 1 := by simp [ver, eT]

theorem pt_sub_pt (u v : Space m) (t s : ℝ) : pt u t - pt v s = pt (u - v) (t - s) := by simp only [pt, map_sub, sub_smul]; abel

theorem pt_add_smul (u : Space m) (t s : ℝ) : pt u t + s • eT m = pt u (t + s) := by simp only [pt, add_smul]; abel

theorem pt_line (u v : Space m) (x : ℝ) : pt u 0 + x • pt v 0 = pt (u + x • v) 0 := by simp only [pt, map_add, map_smul, zero_smul, add_zero]

theorem norm_pt_zero (u : Space m) : ‖pt u 0‖ = ‖u‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rw [norm_pt_sq]; ring)

theorem eq_add_ver (y : Space (m + 1)) : y - pt (hor m y) 0 = ver m y • eT m := by
  conv_lhs => rw [← pt_hor_ver y]
  rw [hor_pt, pt_sub_pt]; simp [pt]

/-! ### The frame -/

/-- `Ψ` is a diffeomorphism; for `|t| ≤ 4` its derivative is `β`-Lipschitz and its second `t`-derivative at most `β²`; the metric on `t = 0` is `β²`-close to `1`. -/
structure Near (Ψ : Space (m + 1) → Space (m + 1)) (β : ℝ) : Prop where
  smooth : ContDiff ℝ 3 Ψ
  bij : Function.Bijective Ψ
  inv : ∀ y, (fderiv ℝ Ψ y).det ≠ 0
  lip : ∀ y y', |ver m y| ≤ 4 → |ver m y'| ≤ 4 → ‖fderiv ℝ Ψ y - fderiv ℝ Ψ y'‖ ≤ β * ‖y - y'‖
  dtt : ∀ y, |ver m y| ≤ 4 → ‖fderiv ℝ (fderiv ℝ Ψ) y (eT m) (eT m)‖ ≤ β ^ 2
  met : ∀ u, ‖metric Ψ u - 1‖ ≤ β ^ 2

theorem convex_strip (r : ℝ) : Convex ℝ {y : Space (m + 1) | |ver m y| ≤ r} := by
  have h : {y : Space (m + 1) | |ver m y| ≤ r} = ver m ⁻¹' Icc (-r) r := by ext y; simp [abs_le]
  rw [h]; exact (convex_Icc _ _).linear_preimage (ver m).toLinearMap

theorem near_of_frame {Ψ : Space (m + 1) → Space (m + 1)} {A η : ℝ} (hA : 1 ≤ A) (h : Frame Ψ (A * η) (A * η ^ 2) (A * η ^ 2) (A * η ^ 2)) : Near Ψ (A * η) := by
  have h1 : A * η ^ 2 ≤ (A * η) ^ 2 := by nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ A - 1 by linarith)) (sq_nonneg η)]
  have hd : Differentiable ℝ (fderiv ℝ Ψ) := (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine ⟨h.smooth, h.bij, h.inv, fun y y' hy hy' => ?_, fun y hy => ?_, fun u => (h.met u).trans h1⟩
  · refine (convex_strip 4).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x hx => ?_) hy' hy
    have h2 := h.d2 x hx
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
  · have h2 := h.dtt y hy
    rw [iteratedFDeriv_two_apply] at h2
    exact h2.trans h1

end ThickPoints.Qk
