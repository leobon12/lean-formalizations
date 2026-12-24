import ThickPoints.SkelRT8

/-!
# Step M17, part 1: a smooth partition of unity on the integer lattice, and the function of the signs

* `exists_isPart`: `IsPart χ` has an example, in every dimension.
* `nb x k`, `k ∈ {0,1,2}^m`: the lattice points which can matter at `x`.
* `ySign_eq`, `abs_ySign_le`: `Y^s_l(u)` is `ε` if all signs near `u/δ` are `ε`; always `|Y^s_l(u)| ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric
open ThickPoints.RT8

namespace ThickPoints.Qo

/-- One coordinate: `σ(t+1) - σ(t)`, `σ` a smooth step from `0` to `1`. -/
def tent (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := by
  unfold tent
  rcases le_or_gt t 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h, sub_zero]; exact Real.smoothTransition.nonneg _
  · rw [Real.smoothTransition.one_of_one_le (by linarith), sub_nonneg]; exact Real.smoothTransition.le_one _

theorem tent_supp {t : ℝ} (h : tent t ≠ 0) : |t| ≤ 1 := by
  by_contra hc
  refine h ?_
  unfold tent
  rcases lt_abs.1 (not_le.1 hc) with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le h1.le, sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem tent_pair (t : ℝ) : tent (t - ⌊t⌋) + tent (t - (⌊t⌋ + 1 : ℤ)) = 1 := by
  have h0 := Int.floor_le t
  have h1 := Int.lt_floor_add_one t
  unfold tent
  push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - ⌊t⌋ + 1), Real.smoothTransition.zero_of_nonpos (by linarith : t - (⌊t⌋ + 1) ≤ 0),
    show t - (⌊t⌋ + 1) + 1 = t - ⌊t⌋ by ring]
  ring

variable {m : ℕ}

/-- The two neighbours in one coordinate. -/
def two (t : ℝ) : Finset ℤ := {⌊t⌋, ⌊t⌋ + 1}

theorem mem_two {t : ℝ} {j : ℤ} (h : tent (t - j) ≠ 0) : j ∈ two t := by
  by_contra hc
  simp only [two, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have h0 := Int.floor_le t
  have h1 := Int.lt_floor_add_one t
  refine h ?_
  unfold tent
  rcases lt_or_gt_of_ne hc.1 with h2 | h2
  · have h3 : (j : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h2
    rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · have h3 : ((⌊t⌋ : ℤ) : ℝ) + 2 ≤ j := by
      have : ⌊t⌋ + 2 ≤ j := by omega
      exact_mod_cast this
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem sum_two (t : ℝ) : ∑ j ∈ two t, tent (t - j) = 1 := by
  rw [two, Finset.sum_pair (by omega), tent_pair]

theorem exists_isPart (m : ℕ) : ∃ χ : Space m → ℝ, IsPart χ := by
  refine ⟨fun x => ∏ i, tent (x i), ⟨?_, fun x => Finset.prod_nonneg fun i _ => tent_nonneg _, fun x hx i => tent_supp fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h), fun x => ?_⟩⟩
  · refine contDiff_prod fun i _ => ?_
    have h : ContDiff ℝ sm fun x : Space m => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (Real.smoothTransition.contDiff.comp (h.add contDiff_const)).sub (Real.smoothTransition.contDiff.comp h)
  · rw [finsum_eq_sum_of_support_subset (s := Fintype.piFinset fun i => two (x i)) _ ?_]
    · have := Finset.prod_univ_sum (fun i => two (x i)) fun i (j : ℤ) => tent (x i - j)
      simp only [sum_two, Finset.prod_const_one] at this
      rw [this]; rfl
    · intro j hj
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      refine mem_two fun h => hj ?_
      exact Finset.prod_eq_zero (Finset.mem_univ i) h

/-! ### The neighbours of a point -/

/-- The lattice points which can matter at `x`. -/
def nb (x : Space m) (k : Fin m → Fin 3) : Fin m → ℤ := fun i => ⌊x i⌋ + (k i : ℕ) - 1

variable {χ : Space m → ℝ}

theorem exists_nb (hχ : IsPart χ) {x : Space m} {j : Fin m → ℤ} (h : χ (x - intPt j) ≠ 0) : ∃ k, j = nb x k := by
  have h1 : ∀ i, |x i - j i| ≤ 1 := fun i => hχ.supp _ h i
  have h2 : ∀ i, 0 ≤ j i - ⌊x i⌋ + 1 ∧ j i - ⌊x i⌋ + 1 < 3 := by
    intro i
    have h0 := Int.floor_le (x i)
    have h3 := Int.lt_floor_add_one (x i)
    have h4 := abs_le.1 (h1 i)
    constructor
    · have : ((⌊x i⌋ : ℤ) : ℝ) < (j i + 1 + 1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
    · have : ((j i : ℤ) : ℝ) < (⌊x i⌋ + 1 + 1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
  refine ⟨fun i => ⟨(j i - ⌊x i⌋ + 1).toNat, by have := h2 i; omega⟩, funext fun i => ?_⟩
  have := h2 i
  simp only [nb]
  omega

theorem abs_sub_nb (x : Space m) (k : Fin m → Fin 3) (i : Fin m) : |x i - nb x k i| ≤ 2 := by
  have h0 := Int.floor_le (x i)
  have h1 := Int.lt_floor_add_one (x i)
  have h2 : ((k i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 (k i).2
  have h3 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [nb]
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem norm_le_of_abs_le {x : Space m} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |x i| ≤ b) : ‖x‖ ≤ b * √m := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin m, b ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The distance of `u` from the lattice points `δ·nb(u/δ)`. -/
theorem norm_sub_nb {δ : ℝ} (hδ : 0 < δ) (u : Space m) (k : Fin m → Fin 3) : ‖u - δ • intPt (nb (δ⁻¹ • u) k)‖ ≤ 2 * √m * δ := by
  have e : u - δ • intPt (nb (δ⁻¹ • u) k) = δ • (δ⁻¹ • u - intPt (nb (δ⁻¹ • u) k)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_le_of_abs_le (by norm_num) fun i => abs_sub_nb (δ⁻¹ • u) k i) hδ.le

/-! ### The function of the signs -/

theorem finite_support (hχ : IsPart χ) (x : Space m) : (Function.support fun j : Fin m → ℤ => χ (x - intPt j)).Finite :=
  (Set.finite_range (nb x)).subset fun _ hj => let ⟨k, hk⟩ := exists_nb hχ hj; ⟨k, hk.symm⟩

/-- If all signs at the neighbours are `ε`, then `Y = ε`. -/
theorem ySign_eq (hχ : IsPart χ) {δ ε : ℝ} {s : Signs m} {l : ℕ} {u : Space m} (h : ∀ k, s.1 l (nb (δ⁻¹ • u) k) = ε) : ySign χ δ s l u = ε := by
  have e : ∀ j, χ (δ⁻¹ • u - intPt j) * s.1 l j = χ (δ⁻¹ • u - intPt j) * ε := by
    intro j
    by_cases hj : χ (δ⁻¹ • u - intPt j) = 0
    · rw [hj, zero_mul, zero_mul]
    · obtain ⟨k, rfl⟩ := exists_nb hχ hj
      rw [h]
  rw [ySign, finsum_congr e, ← finsum_mul, hχ.sum, one_mul]

theorem abs_ySign_le (hχ : IsPart χ) (δ : ℝ) (s : Signs m) (l : ℕ) (u : Space m) : |ySign χ δ s l u| ≤ 1 := by
  have hs := finite_support hχ (δ⁻¹ • u)
  have h1 : ySign χ δ s l u = ∑ j ∈ hs.toFinset, χ (δ⁻¹ • u - intPt j) * s.1 l j := by
    refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
    rw [Set.Finite.coe_toFinset]
    exact fun h => hj (by simp only [h, zero_mul])
  have h2 : ∑ j ∈ hs.toFinset, χ (δ⁻¹ • u - intPt j) = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ (by rw [Set.Finite.coe_toFinset])]; exact hχ.sum _
  rw [h1]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans_eq h2
  rw [abs_mul, abs_of_nonneg (hχ.nonneg _)]
  rcases s.2 l j with h | h <;> rw [h] <;> simp

end ThickPoints.Qo
