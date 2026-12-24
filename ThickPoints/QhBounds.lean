import ThickPoints.QhDefs

/-! # M7, part 1: calculus with uniform bounds; the chain rule up to the third order -/

set_option autoImplicit false
noncomputable section
open Set

namespace ThickPoints.Qh

variable {E F G D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem le_sm (j : ℕ) : (j : WithTop ℕ∞) ≤ sm := by unfold sm; exact_mod_cast le_top

theorem CkBound.nonneg {k : ℕ} {f : E → F} {B : ℝ} (h : CkBound k f B) : 0 ≤ B := (norm_nonneg _).trans (h.2 0 (Nat.zero_le _) 0)

theorem CkBound.mono {k j : ℕ} {f : E → F} {B B' : ℝ} (h : CkBound k f B) (hj : j ≤ k) (hB : B ≤ B') : CkBound j f B' :=
  ⟨h.1, fun i hi x => (h.2 i (hi.trans hj) x).trans hB⟩

theorem CkBound.add {k : ℕ} {f g : E → F} {A B : ℝ} (hf : CkBound k f A) (hg : CkBound k g B) : CkBound k (fun x => f x + g x) (A + B) := by
  refine ⟨hf.1.add hg.1, fun j hj x => ?_⟩
  have h : iteratedFDeriv ℝ j (fun x => f x + g x) x = iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x :=
    iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (le_sm _)) (hg.1.contDiffAt.of_le (le_sm _))
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj x) (hg.2 j hj x))

theorem CkBound.clm {k : ℕ} {f : E → F} {A : ℝ} (hf : CkBound k f A) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) : CkBound k (fun x => L (f x)) A := by
  refine ⟨L.contDiff.comp hf.1, fun j hj x => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (f := f) (x := x) hf.1.contDiffAt (le_sm _)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf.2 j hj x)

theorem CkBound.comp_clm {k : ℕ} {f : E → F} {A : ℝ} (hf : CkBound k f A) (L : D →L[ℝ] E) (hL : ‖L‖ ≤ 1) : CkBound k (fun x => f (L x)) A := by
  refine ⟨hf.1.comp L.contDiff, fun j hj x => ?_⟩
  have h : iteratedFDeriv ℝ j (fun x => f (L x)) x = _ := L.iteratedFDeriv_comp_right (f := f) hf.1 x (i := j) (le_sm _)
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _i : Fin j, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hf.2 j hj _)

theorem CkBound.smul {k : ℕ} {f : E → ℝ} {g : E → F} {A B : ℝ} (hf : CkBound k f A) (hg : CkBound k g B) :
    CkBound k (fun x => f x • g x) (2 ^ k * (A * B)) := by
  refine ⟨hf.1.smul hg.1, fun j hj x => ?_⟩
  refine (norm_iteratedFDeriv_smul_le hf.1 hg.1 x (n := j) (le_sm _)).trans ?_
  have hA := hf.nonneg
  have hB := hg.nonneg
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 i (hi'.trans hj) x) (hg.2 _ ((Nat.sub_le _ _).trans hj) x) (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = 2 ^ j * (A * B) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2 ^ k * (A * B) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (mul_nonneg hA hB)

theorem CkBound.fderiv {k : ℕ} {f : E → F} {A : ℝ} (hf : CkBound (k + 1) f A) : CkBound k (fderiv ℝ f) A :=
  ⟨hf.1.fderiv_right (by simp), fun j hj x => by rw [norm_iteratedFDeriv_fderiv]; exact hf.2 (j + 1) (by omega) x⟩

theorem CkBound.gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {f : E → ℝ} {A : ℝ}
    (hf : CkBound (k + 1) f A) : CkBound k (gradient f) A := by
  refine ⟨((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hf.fderiv.1 :), fun j hj x => ?_⟩
  have h : ‖iteratedFDeriv ℝ j ((InnerProductSpace.toDual ℝ E).symm ∘ _root_.fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ j (_root_.fderiv ℝ f) x‖ :=
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (InnerProductSpace.toDual ℝ E).symm (_root_.fderiv ℝ f) x j
  exact h.le.trans (hf.fderiv.2 j hj x)

theorem CkBound.zero' {k : ℕ} {f : E → F} {A : ℝ} (hf : CkBound k f A) (x : E) : ‖f x‖ ≤ A := by simpa using hf.2 0 (Nat.zero_le _) x

theorem CkBound.one' {k : ℕ} {f : E → F} {A : ℝ} (hf : CkBound k f A) (hk : 1 ≤ k) (x : E) : ‖_root_.fderiv ℝ f x‖ ≤ A := by
  simpa using hf.2 1 hk x

/-- A smooth function with compact support has bounded derivatives. -/
theorem exists_ckBound {f : ℝ → ℝ} (hf : ContDiff ℝ sm f) (hs : HasCompactSupport f) (k : ℕ) : ∃ c, CkBound k f c := by
  have h : ∀ j : ℕ, ∃ c, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ c := fun j =>
    (hs.iteratedFDeriv j).exists_bound_of_continuous (hf.continuous_iteratedFDeriv (le_sm _))
  choose c hc using h
  refine ⟨∑ j ∈ Finset.range (k + 1), c j, hf, fun j hj x => (hc j x).trans ?_⟩
  exact Finset.single_le_sum (f := c) (fun i _ => (norm_nonneg _).trans (hc i 0)) (Finset.mem_range.2 (by omega))

/-! ### Products -/

/-- The derivative of a bilinear expression. -/
theorem norm_fderiv_bil_le (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1) {f : D → E} {g : D → F} {x : D} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => B (f y) (g y)) x‖ ≤ ‖fderiv ℝ f x‖ * ‖g x‖ + ‖f x‖ * ‖fderiv ℝ g x‖ := by
  have hb : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖ := fun a b => (B.le_opNorm₂ a b).trans (by
    rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hB)
  rw [(B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : (B.precompR D (f x) (fderiv ℝ g x) + B.precompL D (fderiv ℝ f x) (g x)) v = B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x) := by simp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := (hb (f x) (fderiv ℝ g x v)).trans (mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm v) (norm_nonneg _))
  have h2 := (hb (fderiv ℝ f x v) (g x)).trans (mul_le_mul_of_nonneg_right ((fderiv ℝ f x).le_opNorm v) (norm_nonneg _))
  nlinarith

end ThickPoints.Qh
