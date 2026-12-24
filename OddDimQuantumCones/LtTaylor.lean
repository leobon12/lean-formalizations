import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Chains of derivatives: growth at `0` and iterated forward differences

A chain is a sequence `g : ℕ → ℝ → ℝ` with `(g i)' = g (i+1)`. If `g i 0 = 0` for `i < p`, bounds for `g p` on `[0, δ]` give
bounds for `g 0` of order `t^p`; and `|Δ_r^j (g 0) x| ≤ r^j sup |g j|`.
-/

set_option autoImplicit false

open Set

namespace OddDimQuantumCones.Lt

/-- A sequence of functions in which each one is the derivative of the one before. -/
def IsChain (g : ℕ → ℝ → ℝ) : Prop := ∀ i t, HasDerivAt (g i) (g (i + 1) t) t

lemma IsChain.shift {g : ℕ → ℝ → ℝ} (hg : IsChain g) : IsChain fun i => g (i + 1) := fun i t => hg (i + 1) t

lemma IsChain.neg {g : ℕ → ℝ → ℝ} (hg : IsChain g) : IsChain fun i t => -g i t := fun i t => (hg i t).neg

lemma IsChain.const_mul {g : ℕ → ℝ → ℝ} (hg : IsChain g) (a : ℝ) : IsChain fun i t => a * g i t :=
  fun i t => (hg i t).const_mul a

lemma IsChain.continuous {g : ℕ → ℝ → ℝ} (hg : IsChain g) (i : ℕ) : Continuous (g i) :=
  continuous_iff_continuousAt.2 fun t => (hg i t).continuousAt

lemma IsChain.lower {p : ℕ} {C δ : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsChain g) (h0 : ∀ i < p, g i 0 = 0)
    (hC : ∀ t ∈ Icc 0 δ, C ≤ g p t) : ∀ t ∈ Icc 0 δ, C * (t ^ p / p.factorial) ≤ g 0 t := by
  induction p generalizing g with
  | zero => intro t ht; simpa using hC t ht
  | succ p IH =>
    have h1 := IH hg.shift (fun i hi => h0 (i + 1) (by omega)) hC
    have hd : ∀ t, HasDerivAt (fun t => g 0 t - C * (t ^ (p + 1) / (p + 1).factorial))
        (g 1 t - C * (t ^ p / p.factorial)) t := by
      intro t
      have h := (hg 0 t).sub (((hasDerivAt_pow (p + 1) t).div_const ((p + 1).factorial : ℝ)).const_mul C)
      refine HasDerivAt.congr_deriv h ?_
      have : ((p + 1).factorial : ℝ) = (p + 1) * p.factorial := by push_cast [Nat.factorial_succ]; ring
      have h2 : (p.factorial : ℝ) ≠ 0 := by positivity
      rw [this]
      push_cast
      field_simp
    have hmono : MonotoneOn (fun t => g 0 t - C * (t ^ (p + 1) / (p + 1).factorial)) (Icc 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(hd t).deriv]
      exact sub_nonneg.2 (h1 t (interior_subset ht))
    intro t ht
    have h := hmono (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
    simp only [h0 0 (Nat.succ_pos p)] at h
    simp at h
    linarith

lemma IsChain.upper {p : ℕ} {M δ : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsChain g) (h0 : ∀ i < p, g i 0 = 0)
    (hM : ∀ t ∈ Icc 0 δ, |g p t| ≤ M) : ∀ t ∈ Icc 0 δ, |g 0 t| ≤ M * (t ^ p / p.factorial) := by
  intro t ht
  have h1 := hg.lower (C := -M) h0 (fun s hs => (abs_le.1 (hM s hs)).1) t ht
  have h2 := hg.neg.lower (C := -M) (fun i hi => by simp [h0 i hi])
    (fun s hs => by linarith [(abs_le.1 (hM s hs)).2]) t ht
  rw [abs_le]
  constructor <;> linarith

/-- `|Δ_r^j (g 0) x| ≤ r^j sup_{[x, x+jr]} |g j|`. -/
lemma IsChain.abs_fwdDiff_le {j : ℕ} {r : ℝ} (hr : 0 ≤ r) {M x : ℝ} {g : ℕ → ℝ → ℝ} (hg : IsChain g)
    (hM : ∀ y ∈ Icc x (x + j * r), |g j y| ≤ M) : |(fwdDiff r)^[j] (g 0) x| ≤ r ^ j * M := by
  induction j generalizing g M with
  | zero => simpa using hM x (by simp)
  | succ j IH =>
    have hg' : IsChain fun i => fwdDiff r (g i) := fun i t =>
      (HasDerivAt.comp_add_const t r (hg i (t + r))).sub (hg i t)
    rw [Function.iterate_succ_apply]
    have h := IH (M := r * M) hg' fun y hy => ?_
    · calc _ ≤ _ := h
        _ = _ := by ring
    · have hsub : Icc y (y + r) ⊆ Icc x (x + (j + 1 : ℕ) * r) := by
        refine Icc_subset_Icc hy.1 ?_
        have := hy.2
        push_cast
        linarith
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g j) (f' := g (j + 1)) (C := M) (fun z _ => (hg j z).hasDerivWithinAt)
        (fun z hz => hM z (hsub hz)) (convex_Icc y (y + r)) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hr] at h
      calc _ ≤ _ := h
        _ = _ := by ring

end OddDimQuantumCones.Lt
