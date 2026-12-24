import ThickPoints.SkelRT7

/-! Step H9, part 2: the union bound over the grid, Borel–Cantelli, and the numbers of step H9. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace NNReal ENNReal

namespace ThickPoints.Mc
open RT7

/-! ### The grid -/

/-- The points of the grid by their indices. -/
def gridPt (k n : ℕ) (f : Fin k → Fin (n + 1)) : Space k := WithLp.toLp 2 fun i => -1 + 2 * ((f i : ℕ) : ℝ) / n

lemma exists_gridPt {k n : ℕ} {v : Space k} (hv : v ∈ grid k n) : ∃ f, gridPt k n f = v := by
  choose f hf hf' using hv
  exact ⟨fun i => ⟨f i, Nat.lt_succ_of_le (hf i)⟩, by ext i; simp [gridPt, hf' i]⟩

lemma grid_subset_box {k n : ℕ} (hn : 1 ≤ n) : grid k n ⊆ box k := by
  intro v hv i
  obtain ⟨l, hl, e⟩ := hv i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (l : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hl)
  have h0 : (0 : ℝ) ≤ (l : ℝ) / n := by positivity
  rw [e, mul_div_assoc, abs_le]
  constructor <;> linarith

lemma grid_union {k n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Space k → Set Ω) (ε : ℝ)
    (h : ∀ v, P (S v) ≤ ENNReal.ofReal ε) : P {ω | ∃ v ∈ grid k n, ω ∈ S v} ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ k * ε) := by
  have hsub : {ω | ∃ v ∈ grid k n, ω ∈ S v} ⊆ ⋃ f : Fin k → Fin (n + 1), S (gridPt k n f) := by
    rintro ω ⟨v, hv, hω⟩
    obtain ⟨f, rfl⟩ := exists_gridPt hv
    exact mem_iUnion.2 ⟨f, hω⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun f _ => h _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  push_cast
  exact le_rfl

/-! ### Borel–Cantelli -/

lemma borel_cantelli {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : ℕ → Set Ω) (C r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, P (S n) ≤ ENNReal.ofReal (C * r ^ n)) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ S n :=
  ae_eventually_notMem (ne_top_of_le_ne_top ((summable_geometric_of_lt_one hr hr').mul_left C).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum h))

/-! ### Numbers -/

/-- The union bound over the grid with `Q^{2n}` cells. -/
lemma number_grid {k m : ℕ} {Q b : ℝ} (hQ : 1 ≤ Q) (h : (k : ℝ) * Real.log (Q ^ 2) ≤ b * m / 2) (n : ℕ) :
    ((Q ^ 2) ^ n + 1) ^ k * Real.exp (-(b * m * n)) ≤ 2 ^ k * Real.exp (-(b * m / 2)) ^ n := by
  have hQ0 : 0 < Q := by linarith
  have h1 : (1 : ℝ) ≤ (Q ^ 2) ^ n := one_le_pow₀ (one_le_pow₀ hQ)
  have h2 : ((Q ^ 2) ^ n + 1) ^ k ≤ (2 * (Q ^ 2) ^ n) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : ((Q ^ 2) ^ n) ^ k = Real.exp (n * (k * Real.log (Q ^ 2))) := by
    rw [← mul_assoc, mul_comm, Real.exp_mul, Real.exp_log (by positivity), ← Nat.cast_mul, Real.rpow_natCast, ← pow_mul]
  calc _ ≤ (2 * (Q ^ 2) ^ n) ^ k * Real.exp (-(b * m * n)) := by gcongr
    _ = 2 ^ k * Real.exp (n * (k * Real.log (Q ^ 2)) + -(b * m * n)) := by rw [mul_pow, h3, Real.exp_add, mul_assoc]
    _ ≤ 2 ^ k * Real.exp (n * (-(b * m / 2))) := by
        gcongr
        have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
        linarith
    _ = _ := by rw [Real.exp_nat_mul]

/-- The bound of H6 with `q = m`, `Q^{2n}` cells, `B` from H8, `s = ℓ_n`. -/
lemma number_net {k m J : ℕ} {Q Λ ℓ₀ C : ℝ} (hC : 0 ≤ C) (hℓ : 0 < ℓ₀) (hm : 1 ≤ m) (hk : 2 * k ≤ m) (hQ : 2 * (Real.exp Λ * 2 ^ J) ≤ Q) (hQ1 : 1 ≤ Q) (n : ℕ) :
    C * ((Q ^ 2) ^ n) ^ ((k : ℝ) - m) * (Real.exp (Λ * m * n) * ℓ₀ ^ m) / ell J ℓ₀ n ^ m ≤ C * (1 / 2) ^ n := by
  have hQ0 : 0 < Q := by linarith
  have hE : 0 < Real.exp Λ * 2 ^ J := by positivity
  have h1 : ((Q ^ 2) ^ n) ^ ((k : ℝ) - m) ≤ ((Q⁻¹) ^ m) ^ n := by
    have e : (((Q⁻¹) ^ m) ^ n : ℝ) = (Q ^ n) ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    have e' : ((Q ^ 2) ^ n) ^ ((k : ℝ) - m) = (Q ^ n) ^ (2 * ((k : ℝ) - m)) := by
      rw [Real.rpow_mul (by positivity), ← pow_mul, mul_comm 2 n, pow_mul]
      norm_num
    rw [e, e']
    refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hQ1) ?_
    have : (2 : ℝ) * k ≤ m := by exact_mod_cast hk
    linarith
  have h2 : ell J ℓ₀ n ^ m = ℓ₀ ^ m * (((2 ^ J : ℝ) ^ m) ^ n)⁻¹ := by
    rw [ell, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 3; ring
  have h3 : Real.exp (Λ * m * n) = (Real.exp Λ ^ m) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  have h4 : Q⁻¹ * (Real.exp Λ * 2 ^ J) ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hQ0]; linarith
  calc _ = C * (((Q ^ 2) ^ n) ^ ((k : ℝ) - m) * ((Real.exp Λ ^ m) ^ n * ((2 ^ J : ℝ) ^ m) ^ n)) := by
        rw [h2, h3]; field_simp
    _ ≤ C * (((Q⁻¹) ^ m) ^ n * ((Real.exp Λ ^ m) ^ n * ((2 ^ J : ℝ) ^ m) ^ n)) := by gcongr
    _ = C * ((Q⁻¹ * (Real.exp Λ * 2 ^ J)) ^ m) ^ n := by simp only [mul_pow]
    _ ≤ C * (1 / 2) ^ n := by
        gcongr
        refine (pow_le_pow_left₀ (by positivity) h4 m).trans ?_
        calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          _ = 1 / 2 := pow_one _

/-- The conditions on the dimension which `k ≤ c₀ d` gives. -/
lemma number_dim {k d m₀ : ℕ} {c₀ b L : ℝ} (hk : 1 ≤ k) (hb : 0 ≤ b) (hL : 0 < L) (hm₀ : 1 ≤ m₀) (hc : c₀ ≤ 1 / 4) (hc1 : c₀ ≤ 3 / (4 * m₀)) (hc2 : c₀ ≤ 3 * b / (8 * L))
    (h : (k : ℝ) ≤ c₀ * d) : 3 * k ≤ d - k ∧ m₀ ≤ d - k ∧ (k : ℝ) * L ≤ b * (d - k : ℕ) / 2 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have h4 : (4 : ℝ) * k ≤ d := by nlinarith
  have h4' : 4 * k ≤ d := by exact_mod_cast h4
  have hle : k ≤ d := by omega
  have hc1' : c₀ * (4 * m₀) ≤ 3 := (le_div_iff₀ (by positivity)).1 hc1
  have hc2' : c₀ * (8 * L) ≤ 3 * b := (le_div_iff₀ (by positivity)).1 hc2
  have h5 : (m₀ : ℝ) ≤ d - k := by
    have h6 : (4 * m₀ : ℝ) ≤ 3 * d := by
      calc (4 * m₀ : ℝ) ≤ k * (4 * m₀) := le_mul_of_one_le_left (by positivity) hk'
        _ ≤ c₀ * d * (4 * m₀) := by gcongr
        _ = c₀ * (4 * m₀) * d := by ring
        _ ≤ 3 * d := by gcongr
    linarith
  refine ⟨by omega, ?_, ?_⟩
  · have : (m₀ : ℝ) ≤ ((d - k : ℕ) : ℝ) := by rw [Nat.cast_sub hle]; exact h5
    exact_mod_cast this
  · rw [Nat.cast_sub hle]
    have h7 : (k : ℝ) * (8 * L) ≤ 3 * b * d := by
      calc (k : ℝ) * (8 * L) ≤ c₀ * d * (8 * L) := by gcongr
        _ = c₀ * (8 * L) * d := by ring
        _ ≤ 3 * b * d := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left h4 hb]

end ThickPoints.Mc
