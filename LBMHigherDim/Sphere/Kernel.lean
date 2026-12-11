import LBMHigherDim.Prototype.Sphere
import Mathlib

/-!
# The companion matrix `A_d` and the kernel `q_d` for even `d ≥ 4` (blueprint L4, Lemmas L4.9, L4.14)

Notation: `c = 𝔠_d = (d − 2)/2`, `λ_i = 2(i + 1)` (`i < c`), so that `𝔭_d(λ) = ∏_{i<c}(λ + λ_i)`.

* `expSum d a k u = ∑_i a_i (−λ_i)^k e^{−λ_i u}` (the `k`-th derivative of `∑_i a_i e^{−λ_i u}`);
* `vanD d` (`V_{ji} = (−λ_i)^j`, the eigenvector matrix of Lemma L4.9(b)): `A_d V = V diag(−λ)`, `V` invertible, and
  `e^{uA} = V diag(e^{−λu}) V⁻¹` (`exp_smul_matA`); so `e^{uA} y = (expSum (V⁻¹y) j u)_j` (`exp_smul_matA_mulVec`);
* `kapD d` (the binomial coefficients of `q_d = ∑_i κ_i e^{−λ_i u}`, Lemma L4.14(a)), `V κ = 𝐛_d` (Lemma L4.14(b)), hence
  `e^{uA} 𝐛 = (G(u), …, G^{(c−1)}(u))` and `A e^{uA} 𝐛 = (G′(u), …, G^{(c)}(u))` (Lemma L4.14(c)).
No calculus is used here: the exponential formula is `Matrix.exp_conj` and `Matrix.exp_diagonal`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

/-- `λ_i = 2(i + 1)`. -/
noncomputable def lamD (i : ℕ) : ℝ := 2 * ((i : ℝ) + 1)

theorem lamD_pos (i : ℕ) : 0 < lamD i := by unfold lamD; positivity

theorem two_le_lamD (i : ℕ) : 2 ≤ lamD i := by
  unfold lamD; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith

/-- The exponential sum `∑_i a_i (−λ_i)^k e^{−λ_i u}`. -/
noncomputable def expSum (d : ℕ) (a : Fin (cD d) → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∑ i, a i * (-lamD i) ^ k * Real.exp (-lamD i * u)

/-- The eigenvector matrix `V_{ji} = (−λ_i)^j`. -/
noncomputable def vanD (d : ℕ) : Matrix (Fin (cD d)) (Fin (cD d)) ℝ := fun j i => (-lamD i) ^ (j : ℕ)

/-- The coefficients `κ_i = (d − 2) C(c − 1, i) (−1)^i` of `q_d = ∑_i κ_i e^{−λ_i u}`. -/
noncomputable def kapD (d : ℕ) (i : Fin (cD d)) : ℝ := ((d : ℝ) - 2) * ((cD d - 1).choose i : ℝ) * (-1) ^ (i : ℕ)

/-- `G^{(k)}(u)`: the `k`-th derivative of `q_d` for even `d ≥ 4` (Lemma L4.14). -/
noncomputable def gK (d k : ℕ) (u : ℝ) : ℝ := expSum d (kapD d) k u

/-! ### Arithmetic of `d` -/

section Arith

variable {d : ℕ}

theorem cD_spec (hd : Even d) (hd4 : 4 ≤ d) : d = 2 * cD d + 2 ∧ 1 ≤ cD d := by
  obtain ⟨k, rfl⟩ := hd
  unfold cD; omega

theorem cast_d_eq (hd : Even d) (hd4 : 4 ≤ d) : (d : ℝ) = 2 * (cD d : ℝ) + 2 := by
  have h := (cD_spec hd hd4).1
  exact_mod_cast h

end Arith

/-! ### The characteristic polynomial -/

section Poly

variable {d : ℕ}

theorem monic_charPolyD (d : ℕ) : (charPolyD d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

theorem natDegree_charPolyD (d : ℕ) : (charPolyD d).natDegree = cD d := by
  unfold charPolyD
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

theorem eval_charPolyD (hd : Even d) (hd4 : 4 ≤ d) (i : Fin (cD d)) : (charPolyD d).eval (-lamD i) = 0 := by
  unfold charPolyD
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := cD d - i) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rw [Nat.cast_sub i.2.le, cast_d_eq hd hd4, lamD]
  ring

/-- The root relation: `∑_{j<c} a_j x^j + x^c = 0` at `x = −λ_i` (`a_j` the coefficients of `𝔭_d`). -/
theorem charPolyD_root (hd : Even d) (hd4 : 4 ≤ d) (i : Fin (cD d)) :
    ∑ j : Fin (cD d), (charPolyD d).coeff j * (-lamD i) ^ (j : ℕ) + (-lamD i) ^ cD d = 0 := by
  have h := eval_charPolyD hd hd4 i
  have hc := (monic_charPolyD d).coeff_natDegree
  rw [natDegree_charPolyD] at hc
  rw [Polynomial.eval_eq_sum_range, natDegree_charPolyD, Finset.sum_range_succ, hc, one_mul] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (charPolyD d).coeff j * (-lamD i) ^ j)]
  exact h

/-- The root relation for exponential sums: `∑_{j<c} a_j f^{(j+k)} + f^{(c+k)} = 0`. -/
theorem charPolyD_root_sum (hd : Even d) (hd4 : 4 ≤ d) (a f : Fin (cD d) → ℝ) (k : ℕ) :
    ∑ j : Fin (cD d), (charPolyD d).coeff j * (∑ i, a i * (-lamD i) ^ ((j : ℕ) + k) * f i) +
      ∑ i, a i * (-lamD i) ^ (cD d + k) * f i = 0 := by
  have e : ∀ j : Fin (cD d), (charPolyD d).coeff j * (∑ i, a i * (-lamD i) ^ ((j : ℕ) + k) * f i) =
      ∑ i, a i * (-lamD i) ^ k * f i * ((charPolyD d).coeff j * (-lamD i) ^ (j : ℕ)) := fun j => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
  simp_rw [e]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, pow_add]
  have := charPolyD_root hd hd4 i
  linear_combination (a i * (-lamD i) ^ k * f i) * this

end Poly

/-! ### The companion matrix -/

section Companion

variable {d : ℕ}

theorem matA_mulVec_apply (y : Fin (cD d) → ℝ) (j : Fin (cD d)) :
    (matA d *ᵥ y) j = if (j : ℕ) + 1 = cD d then -∑ k : Fin (cD d), (charPolyD d).coeff k * y k
      else ∑ k : Fin (cD d), if (k : ℕ) = (j : ℕ) + 1 then y k else 0 := by
  simp only [matA, companion, mulVec, dotProduct]
  split_ifs with h
  · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

theorem matA_mulVec_of_lt (y : Fin (cD d) → ℝ) (j : Fin (cD d)) (hj : (j : ℕ) + 1 < cD d) :
    (matA d *ᵥ y) j = y ⟨j + 1, hj⟩ := by
  rw [matA_mulVec_apply, ite_eq_right_iff.2 (fun h => absurd h hj.ne)]
  rw [Finset.sum_eq_single ⟨j + 1, hj⟩ (fun k _ hk => if_neg fun h => hk (Fin.ext h)) (by simp)]
  simp

theorem matA_mulVec_of_eq (y : Fin (cD d) → ℝ) (j : Fin (cD d)) (hj : (j : ℕ) + 1 = cD d) :
    (matA d *ᵥ y) j = -∑ k : Fin (cD d), (charPolyD d).coeff k * y k := by
  rw [matA_mulVec_apply, if_pos hj]

/-- `A` maps the derivative vector of an exponential sum to the shifted one (Lemma L4.9(c)). -/
theorem matA_mulVec_expSum (hd : Even d) (hd4 : 4 ≤ d) (a : Fin (cD d) → ℝ) (u : ℝ) :
    matA d *ᵥ (fun j : Fin (cD d) => expSum d a j u) = fun j : Fin (cD d) => expSum d a ((j : ℕ) + 1) u := by
  funext j
  by_cases hj : (j : ℕ) + 1 < cD d
  · rw [matA_mulVec_of_lt _ _ hj]
  · have hj' : (j : ℕ) + 1 = cD d := by omega
    rw [matA_mulVec_of_eq _ _ hj', hj']
    have := charPolyD_root_sum hd hd4 a (fun i => Real.exp (-lamD i * u)) 0
    simp only [add_zero] at this
    unfold expSum
    linarith

/-- Lemma L4.9(b): `A V = V diag(−λ)`. -/
theorem matA_mul_vanD (hd : Even d) (hd4 : 4 ≤ d) :
    matA d * vanD d = vanD d * diagonal fun i : Fin (cD d) => -lamD i := by
  ext j i
  rw [mul_diagonal]
  have hcol : (matA d * vanD d) j i = (matA d *ᵥ fun k => vanD d k i) j := by
    simp [mul_apply, mulVec, dotProduct]
  rw [hcol]
  by_cases hj : (j : ℕ) + 1 < cD d
  · rw [matA_mulVec_of_lt _ _ hj]; simp only [vanD]; ring
  · have hj' : (j : ℕ) + 1 = cD d := by omega
    rw [matA_mulVec_of_eq _ _ hj']
    have := charPolyD_root hd hd4 i
    have e2 : (-lamD i) ^ (j : ℕ) * -lamD i = (-lamD i) ^ cD d := by rw [← pow_succ, hj']
    simp only [vanD]
    rw [e2]
    linarith

theorem vanD_eq_transpose_vandermonde (d : ℕ) : vanD d = (vandermonde fun i : Fin (cD d) => -lamD i)ᵀ := by
  ext j i; simp [vanD, vandermonde_apply]

theorem det_vanD_ne_zero (d : ℕ) : (vanD d).det ≠ 0 := by
  rw [vanD_eq_transpose_vandermonde, det_transpose, det_vandermonde_ne_zero_iff]
  intro i j h
  simp only [neg_inj, lamD, mul_eq_mul_left_iff, add_left_inj, Nat.cast_inj] at h
  rcases h with h | h
  · exact Fin.ext h
  · norm_num at h

theorem isUnit_vanD (d : ℕ) : IsUnit (vanD d) :=
  (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_vanD_ne_zero d))

theorem vanD_mul_inv (d : ℕ) : vanD d * (vanD d)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isUnit_vanD d))

theorem inv_mul_vanD (d : ℕ) : (vanD d)⁻¹ * vanD d = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_vanD d))

theorem matA_eq_conj (hd : Even d) (hd4 : 4 ≤ d) :
    matA d = vanD d * diagonal (fun i : Fin (cD d) => -lamD i) * (vanD d)⁻¹ := by
  rw [← matA_mul_vanD hd hd4, Matrix.mul_assoc, vanD_mul_inv, Matrix.mul_one]

/-- **`e^{uA} = V diag(e^{−λ u}) V⁻¹`** (Lemma L4.9(b)). -/
theorem exp_smul_matA (hd : Even d) (hd4 : 4 ≤ d) (u : ℝ) :
    NormedSpace.exp (u • matA d) =
      vanD d * diagonal (fun i : Fin (cD d) => Real.exp (-lamD i * u)) * (vanD d)⁻¹ := by
  have e : u • matA d = vanD d * diagonal (fun i : Fin (cD d) => -lamD i * u) * (vanD d)⁻¹ := by
    rw [matA_eq_conj hd hd4, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3; funext i; simp [smul_eq_mul, mul_comm]
  rw [e, Matrix.exp_conj _ _ (isUnit_vanD d), Matrix.exp_diagonal]
  congr 2
  funext i
  rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]

/-- `e^{uA} y = (expSum (V⁻¹ y) j u)_j`. -/
theorem exp_smul_matA_mulVec (hd : Even d) (hd4 : 4 ≤ d) (u : ℝ) (y : Fin (cD d) → ℝ) :
    NormedSpace.exp (u • matA d) *ᵥ y = fun j : Fin (cD d) => expSum d ((vanD d)⁻¹ *ᵥ y) j u := by
  rw [exp_smul_matA hd hd4, ← mulVec_mulVec, ← mulVec_mulVec]
  funext j
  simp only [mulVec, dotProduct, diagonal_apply, vanD, expSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp only [ite_true]
  ring

end Companion

/-! ### The kernel `q_d` as an exponential sum (Lemma L4.14) -/

section KernelG

variable {d : ℕ}

/-- Finite differences: `∑_{i ≤ n} (−1)^i C(n,i) (i+1)^j` is `0` for `j < n` and `(−1)^n n!` for `j = n`. -/
theorem sum_choose_pow_eq (n j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((i : ℝ) + 1) ^ j =
      if j = n then (-1) ^ n * (n.factorial : ℝ) else 0 := by
  have hfd := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun r : ℝ => r ^ j) n 1
  have e : ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((i : ℝ) + 1) ^ j =
      (-1) ^ n * ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • (1 + k • (1 : ℝ)) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hpow : (-1 : ℝ) ^ i = (-1) ^ n * (-1) ^ (n - i) := by
      rw [← pow_add]
      have : n + (n - i) = i + 2 * (n - i) := by omega
      rw [this, pow_add, pow_mul]; norm_num
    rw [hpow, zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [e, ← hfd]
  split_ifs with h
  · subst h
    rw [fwdDiff_iter_eq_factorial]; simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne hj h)]; simp

theorem bD_eq (hd : Even d) (hd4 : 4 ≤ d) : bD d = 2 ^ cD d * ((cD d).factorial : ℝ) := by
  have hdc := cast_d_eq hd hd4
  unfold bD
  have e1 : (d : ℝ) / 2 - 1 = (cD d : ℕ) := by rw [hdc]; ring
  have e2 : (d : ℝ) / 2 = (cD d : ℝ) + 1 := by rw [hdc]; ring
  rw [e1, Real.rpow_natCast, e2, Real.Gamma_nat_eq_factorial]

/-- **Lemma L4.14(b)**: `V κ = 𝐛_d`, i.e. `G^{(j)}(0) = 0` for `j < c − 1` and `G^{(c−1)}(0) = b_d`. -/
theorem vanD_mulVec_kapD (hd : Even d) (hd4 : 4 ≤ d) : vanD d *ᵥ kapD d = vecB d := by
  obtain ⟨hdc, hc1⟩ := cD_spec hd hd4
  have hdr := cast_d_eq hd hd4
  funext j
  set n := cD d - 1 with hn
  have hcn : cD d = n + 1 := by omega
  have hj : (j : ℕ) ≤ n := by omega
  have e : (vanD d *ᵥ kapD d) j = ((d : ℝ) - 2) * (-2) ^ (j : ℕ) *
      ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((i : ℝ) + 1) ^ (j : ℕ) := by
    simp only [mulVec, dotProduct, vanD, kapD, lamD]
    have := Fin.sum_univ_eq_sum_range (fun i : ℕ => ((d : ℝ) - 2) * (-2) ^ (j : ℕ) *
      ((-1 : ℝ) ^ i * (n.choose i : ℝ) * ((i : ℝ) + 1) ^ (j : ℕ))) (cD d)
    rw [Finset.mul_sum, ← hcn, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, show -(2 * ((i : ℝ) + 1)) = (-2) * ((i : ℝ) + 1) by ring, mul_pow]
    ring
  rw [e, sum_choose_pow_eq n j hj, vecB]
  by_cases h : (j : ℕ) = n
  · rw [if_pos h, if_pos (by omega), bD_eq hd hd4, h, hcn, Nat.factorial_succ, hdr, hcn]
    push_cast
    have h2 : (-2 : ℝ) ^ n * (-1) ^ n = 2 ^ n := by rw [← mul_pow]; norm_num
    calc _ = (2 * ((n : ℝ) + 1)) * n.factorial * ((-2 : ℝ) ^ n * (-1) ^ n) := by ring
      _ = _ := by rw [h2]; ring
  · rw [if_neg h, if_neg (by omega), mul_zero]

/-- **Lemma L4.14(a)**: `q_d(u) = ∑_i κ_i e^{−λ_i u}` (every `u`; even `d ≥ 4`). -/
theorem qd_eq_gK (hd : Even d) (hd4 : 4 ≤ d) (u : ℝ) : Copy.qd d u = gK d 0 u := by
  obtain ⟨hdc, hc1⟩ := cD_spec hd hd4
  have hdr := cast_d_eq hd hd4
  set n := cD d - 1 with hn
  have hcn : cD d = n + 1 := by omega
  have hexp : ((d : ℝ) - 4) / 2 = (n : ℝ) := by
    rw [hdr, hn, Nat.cast_sub hc1]; push_cast; ring
  unfold Copy.qd gK expSum
  rw [hexp, Real.rpow_natCast]
  have hbin : (1 - Real.exp (-2 * u)) ^ n =
      ∑ i ∈ Finset.range (n + 1), (-Real.exp (-2 * u)) ^ i * (n.choose i : ℝ) := by
    rw [show (1 - Real.exp (-2 * u)) = -Real.exp (-2 * u) + 1 by ring, add_pow]
    simp
  rw [hbin, Finset.mul_sum, ← hcn]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((d : ℝ) - 2) * Real.exp (-2 * u) *
    ((-Real.exp (-2 * u)) ^ i * (n.choose i : ℝ)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kapD, lamD, pow_zero, mul_one, ← hn]
  rw [neg_pow, ← Real.exp_nat_mul, mul_assoc ((d : ℝ) - 2), ← mul_assoc (Real.exp _), ← mul_assoc (Real.exp _),
    mul_comm (Real.exp _) ((-1) ^ (i : ℕ)), mul_assoc ((-1) ^ (i : ℕ)), ← Real.exp_add]
  rw [show -2 * u + (i : ℝ) * (-2 * u) = -(2 * ((i : ℝ) + 1)) * u by ring]
  ring

/-- `(V⁻¹) 𝐛 = κ`. -/
theorem inv_vanD_mulVec_vecB (hd : Even d) (hd4 : 4 ≤ d) : (vanD d)⁻¹ *ᵥ vecB d = kapD d := by
  rw [← vanD_mulVec_kapD hd hd4, mulVec_mulVec, inv_mul_vanD, one_mulVec]

/-- **Lemma L4.14(c)**: `e^{uA} 𝐛 = (G(u), G′(u), …, G^{(c−1)}(u))`. -/
theorem exp_smul_matA_mulVec_vecB (hd : Even d) (hd4 : 4 ≤ d) (u : ℝ) :
    NormedSpace.exp (u • matA d) *ᵥ vecB d = fun j : Fin (cD d) => gK d j u := by
  rw [exp_smul_matA_mulVec hd hd4, inv_vanD_mulVec_vecB hd hd4]; rfl

/-- **Lemma L4.14(c)**: `A e^{uA} 𝐛 = (G′(u), …, G^{(c)}(u))`. -/
theorem matA_mul_exp_mulVec_vecB (hd : Even d) (hd4 : 4 ≤ d) (u : ℝ) :
    (matA d * NormedSpace.exp (u • matA d)) *ᵥ vecB d = fun j : Fin (cD d) => gK d ((j : ℕ) + 1) u := by
  rw [← mulVec_mulVec, exp_smul_matA_mulVec_vecB hd hd4]
  exact matA_mulVec_expSum hd hd4 (kapD d) u

end KernelG

/-! ### Calculus of exponential sums -/

section Calc

variable {d : ℕ}

theorem hasDerivAt_expSum (a : Fin (cD d) → ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (expSum d a k) (expSum d a (k + 1) u) u := by
  unfold expSum
  have : ∀ i : Fin (cD d), HasDerivAt (fun u => a i * (-lamD i) ^ k * Real.exp (-lamD i * u))
      (a i * (-lamD i) ^ (k + 1) * Real.exp (-lamD i * u)) u := fun i => by
    have h := ((hasDerivAt_id u).const_mul (-lamD i)).exp.const_mul (a i * (-lamD i) ^ k)
    simp only [id, mul_one] at h
    exact h.congr_deriv (by rw [pow_succ]; ring)
  convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ => this i using 1

theorem continuous_expSum (a : Fin (cD d) → ℝ) (k : ℕ) : Continuous (expSum d a k) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_expSum a k u).continuousAt

/-- `|f^{(k)}(u)| ≤ C e^{−2u}` for `u ≥ 0`. -/
theorem abs_expSum_le (a : Fin (cD d) → ℝ) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |expSum d a k u| ≤ (∑ i, |a i| * lamD i ^ k) * Real.exp (-2 * u) := by
  unfold expSum
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (lamD_pos i), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (mul_nonneg (abs_nonneg _) (pow_nonneg (lamD_pos i).le _))
  nlinarith [two_le_lamD i]

theorem expSum_tendsto_zero (a : Fin (cD d) → ℝ) (k : ℕ) : Tendsto (expSum d a k) atTop (𝓝 0) := by
  unfold expSum
  rw [show (0 : ℝ) = ∑ i : Fin (cD d), a i * (-lamD i) ^ k * 0 by simp]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [lamD_pos i]))

/-- `|(e^{uA} y)_j| ≤ C_y e^{−2u}` for `u ≥ 0`: the exponential decay of `e^{uA}` (Lemma L4.9(b)). -/
theorem abs_exp_smul_matA_mulVec_le (hd : Even d) (hd4 : 4 ≤ d) (y : Fin (cD d) → ℝ) (j : Fin (cD d))
    {u : ℝ} (hu : 0 ≤ u) :
    |(NormedSpace.exp (u • matA d) *ᵥ y) j| ≤
      (∑ i, |((vanD d)⁻¹ *ᵥ y) i| * lamD i ^ (j : ℕ)) * Real.exp (-2 * u) := by
  rw [exp_smul_matA_mulVec hd hd4]
  exact abs_expSum_le _ _ hu

end Calc

end LBMHigherDim
