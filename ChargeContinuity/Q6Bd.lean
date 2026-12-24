import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bounds for all derivatives up to order `n`

`Bd n M f`: `f : V → ℝ` is smooth and `‖∂^j f‖ ≤ M` everywhere for `j ≤ n`. Rules for sums and products, composition with a function of one variable (`comp_bound`), and `Bd.log`: if `m ≥ lam > 0`, then `log m` has bounds polynomial in `M` and `1/lam`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Function
open scoped ContDiff Nat

namespace ChargeContinuity.Q6

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `f` is smooth and `‖∂^j f‖ ≤ M` for `j ≤ n` -/
def Bd (n : ℕ) (M : ℝ) (f : V → ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M

variable {n : ℕ} {M M' : ℝ} {f g : V → ℝ}

theorem Bd.nonneg (h : Bd n M f) : 0 ≤ M := (norm_nonneg _).trans (h.2 0 (Nat.zero_le _) 0)
theorem Bd.mono (h : Bd n M f) (hM : M ≤ M') : Bd n M' f := ⟨h.1, fun j hj x => (h.2 j hj x).trans hM⟩
theorem Bd.abs_le (h : Bd n M f) (x : V) : |f x| ≤ M := by simpa using h.2 0 (Nat.zero_le _) x

theorem Bd.const (n : ℕ) (c : ℝ) : Bd n |c| fun _ : V => c := by
  refine ⟨contDiff_const, fun j _ x => ?_⟩
  rcases j with _ | j
  · simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem Bd.add (hf : Bd n M f) (hg : Bd n M' g) : Bd n (M + M') fun x => f x + g x := by
  refine ⟨hf.1.add hg.1, fun j hj x => ?_⟩
  have hle : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := x) (hf.1.of_le hle).contDiffAt (hg.1.of_le hle).contDiffAt
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj x) (hg.2 j hj x))

theorem choose_sum_le {j n : ℕ} (hj : j ≤ n) {a b : ℕ → ℝ} {M M' : ℝ} (ha : ∀ i ≤ n, a i ≤ M) (hb : ∀ i ≤ n, b i ≤ M') (hb0 : ∀ i, 0 ≤ b i) (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i * b (j - i) ≤ 2 ^ n * M * M' := by
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (M * M') := Finset.sum_le_sum fun i hi => by
        have hi' : i ≤ j := by have := Finset.mem_range.1 hi; omega
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i (hi'.trans hj)) (hb _ (by omega)) (hb0 _) hM) (by positivity)
    _ = 2 ^ j * (M * M') := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2 ^ n * (M * M') := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hM hM')
    _ = _ := by ring

theorem Bd.mul (hf : Bd n M f) (hg : Bd n M' g) : Bd n (2 ^ n * M * M') fun x => f x * g x := by
  refine ⟨hf.1.mul hg.1, fun j hj x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (n := j) (by exact_mod_cast le_top)).trans ?_
  exact choose_sum_le hj (fun i hi => hf.2 i hi x) (fun i hi => hg.2 i hi x) (fun _ => norm_nonneg _) hf.nonneg hg.nonneg

/-- composition with a function of one variable, on open sets -/
theorem comp_bound {g : ℝ → ℝ} {f : V → ℝ} {S : Set V} {T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T) (hg : ContDiffOn ℝ ∞ g T) (hf : ContDiffOn ℝ ∞ f S) (hst : MapsTo f S T)
    {x : V} (hx : x ∈ S) {n : ℕ} {C D : ℝ} (hD1 : 1 ≤ D) (hC : ∀ i ≤ n, |iteratedDeriv i g (f x)| ≤ C) (hD : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  rw [← iteratedFDerivWithin_of_isOpen n hS hx]
  refine norm_iteratedFDerivWithin_comp_le hg hf (N := ∞) (by exact_mod_cast le_top) hT.uniqueDiffOn hS.uniqueDiffOn hst hx (fun i hi => ?_) fun i h1 hi => ?_
  · rw [iteratedFDerivWithin_of_isOpen i hT (hst hx), norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC i hi
  · rw [iteratedFDerivWithin_of_isOpen i hS hx]; exact (hD i hi).trans (le_self_pow₀ hD1 (by omega))

theorem abs_iteratedDeriv_log_le {y Y : ℝ} (hy : 0 < y) (h1 : 1 ≤ Y) (hy1 : 1 / y ≤ Y) (hy2 : y ≤ Y) {i n : ℕ} (hi : i ≤ n) : |iteratedDeriv i Real.log y| ≤ n ! * (2 * Y) ^ (n + 1) := by
  have hn : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2Y : 1 ≤ 2 * Y := by linarith
  rcases i with _ | i
  · rw [iteratedDeriv_zero]
    have h2 : |Real.log y| ≤ 2 * Y := by
      rw [abs_le]
      have h3 := Real.log_le_sub_one_of_pos hy
      have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
      rw [Real.log_inv, ← one_div] at h4
      constructor <;> linarith
    calc _ ≤ 2 * Y := h2
      _ ≤ (2 * Y) ^ (n + 1) := le_self_pow₀ h2Y (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hn
  · rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    refine mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_pos (zpow_pos hy _), show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    calc (1 / y) ^ (i + 1) ≤ (2 * Y) ^ (i + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ h2Y (by omega)

/-- **the logarithm of a multiplier** -/
theorem Bd.log {Y : ℝ} (hf : Bd n Y f) (h1 : 1 ≤ Y) (hpos : ∀ x, 0 < f x) (hlow : ∀ x, 1 / f x ≤ Y) : Bd n ((n ! : ℝ) ^ 2 * (2 * Y) ^ (2 * n + 1)) fun x => Real.log (f x) := by
  refine ⟨hf.1.log fun x => (hpos x).ne', fun j hj x => ?_⟩
  have h := comp_bound (g := Real.log) (f := f) (S := univ) (T := Ioi 0) isOpen_univ isOpen_Ioi (fun y hy => (Real.contDiffAt_log.2 (ne_of_gt hy)).contDiffWithinAt) hf.1.contDiffOn
    (fun x _ => hpos x) (mem_univ x) (n := j) h1 (fun i hi => abs_iteratedDeriv_log_le (hpos x) h1 (hlow x) ((le_abs_self _).trans (hf.abs_le x)) (hi.trans hj)) fun i hi => hf.2 i (hi.trans hj) x
  refine h.trans ?_
  have h2 : (j ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hj
  have h3 : Y ^ j ≤ (2 * Y) ^ n := (pow_le_pow_left₀ (by linarith) (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  calc _ ≤ (n ! : ℝ) * (n ! * (2 * Y) ^ (n + 1)) * (2 * Y) ^ n := by gcongr
    _ = _ := by ring

/-- bounds on a compact subset of an open set -/
theorem exists_compact_bound {f : V → ℝ} {S K : Set V} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hK : IsCompact K) (hKS : K ⊆ S) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  have h : ∀ j : ℕ, ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ B := fun j => by
    refine hK.exists_bound_of_continuousOn (ContinuousOn.congr ((hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hS.uniqueDiffOn).mono hKS) fun x hx => ?_)
    exact (iteratedFDerivWithin_of_isOpen j hS (hKS hx)).symm
  choose B hB using h
  refine ⟨1 + ∑ k ∈ Finset.range (n + 1), |B k|, by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (n + 1)) => abs_nonneg (B k)], fun k hk x hx => ?_⟩
  have := Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega : k < n + 1))
  linarith [hB k x hx, le_abs_self (B k)]

end ChargeContinuity.Q6
