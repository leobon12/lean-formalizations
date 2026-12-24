import ThickPoints.SkelRT1
import ThickPoints.StatementCheckKernel
import HigherDimLFPP.Field.OscBlock

/-!
# Step F8, part 1: a grid on a cube, a Gaussian tail, a union bound

* `exists_grid`: a cube `Q_M` is covered by at most `(2m+1)^d` cubes of half side `b`, if `M ≤ m b`;
* `tail`: `P(a < |X|) ≤ 2 exp(-a²/(2v))` for a centered Gaussian `X` with `E X² ≤ v`, `v > 0`;
* `union_exp`: a union bound with exponential weights.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped ENNReal NNReal

namespace ThickPoints.Nc
open RT1

variable {d : ℕ}

/-- A cube is covered by small cubes. -/
theorem exists_grid (d : ℕ) {M b : ℝ} (hb : 0 < b) (m : ℕ) (hm : M ≤ m * b) :
    ∃ G : Finset (Space d), G.card ≤ (2 * m + 1) ^ d ∧ ∀ x ∈ cube M, ∃ z ∈ G, x ∈ cubeAt z b := by
  classical
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m
  let f : (Fin d → ℤ) → Space d := fun k => WithLp.toLp 2 fun i => b * (k i : ℝ)
  refine ⟨S.image f, Finset.card_image_le.trans (le_of_eq ?_), fun x hx => ?_⟩
  · simp only [S, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; omega
  · have h1 : ∀ i, |x i / b| ≤ m := fun i => by
      rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact (hx i).trans hm
    refine ⟨f fun i => ⌊x i / b⌋, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩), fun i => ?_⟩
    · refine Int.le_floor.2 ?_
      push_cast; exact (abs_le.1 (h1 i)).1
    · have := (Int.floor_le (x i / b)).trans (abs_le.1 (h1 i)).2
      rw [← Int.cast_natCast (R := ℝ) m, Int.cast_le] at this
      exact this
    · change |x i - b * (⌊x i / b⌋ : ℝ)| ≤ b
      have h2 := Int.floor_le (x i / b)
      have h3 := (Int.lt_floor_add_one (x i / b)).le
      have h4 : x i = b * (x i / b) := by field_simp
      rw [abs_le]
      constructor <;> nlinarith

/-- The Euclidean norm is at most `√d` times the maximum of the coordinates. -/
theorem norm_le_of_coord {x : Space d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ (d + 1) * r := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * r ^ 2 := by simp
    _ ≤ ((d + 1) * r) ^ 2 := by
        have : (0 : ℝ) ≤ d := d.cast_nonneg
        have h2 : 0 ≤ r ^ 2 := sq_nonneg r
        nlinarith [mul_nonneg this h2, mul_nonneg (mul_nonneg this this) h2]

section Tail
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Gaussian tail, with a bound for the variance. -/
theorem tail [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) {v a : ℝ}
    (hv : 0 < v) (hvar : ∫ ω, X ω ^ 2 ∂P ≤ v) (ha : 0 ≤ a) :
    P {ω | a < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * v))) := by
  have hVar : Var[X; P] ≤ v := by rwa [variance_of_integral_eq_zero hX.aemeasurable h0]
  have hl : HasLaw X (gaussianReal 0 Var[X; P].toNNReal) P := ⟨hX.aemeasurable, by rw [hX.map_eq_gaussianReal, h0]⟩
  have key : ∀ s : ℝ, s = a / v ∨ s = -(a / v) → P.real {ω | a * (a / v) ≤ s * X ω} ≤ Real.exp (-a ^ 2 / (2 * v)) := by
    intro s hs
    have hsq : s ^ 2 = (a / v) ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hi : Integrable (fun ω => Real.exp (s * X ω)) P := by
      have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := Var[X; P].toNNReal) s
      rw [← hl.map_eq] at h2
      exact h2.comp_aemeasurable hX.aemeasurable
    have h1 := mgf_gaussianReal hl s
    have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => (Real.exp_pos (s * X ω)).le) hi (Real.exp (a * (a / v)))
    simp only [Real.exp_le_exp] at h3
    rw [mgf] at h1
    rw [h1, Real.coe_toNNReal _ (variance_nonneg _ _), zero_mul, zero_add, hsq] at h3
    have h4 : Real.exp (Var[X; P] * (a / v) ^ 2 / 2) ≤ Real.exp (a * (a / v)) * Real.exp (-a ^ 2 / (2 * v)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      calc Var[X; P] * (a / v) ^ 2 / 2 ≤ v * (a / v) ^ 2 / 2 := by gcongr
        _ = a * (a / v) + -a ^ 2 / (2 * v) := by field_simp; ring
    exact le_of_mul_le_mul_left (h3.trans h4) (Real.exp_pos _)
  have hs : 0 ≤ a / v := by positivity
  have hsub : {ω | a < |X ω|} ⊆ {ω | a * (a / v) ≤ a / v * X ω} ∪ {ω | a * (a / v) ≤ -(a / v) * X ω} := by
    intro ω hω
    rcases lt_abs.1 (show a < |X ω| from hω) with h | h
    · left; show a * (a / v) ≤ a / v * X ω; nlinarith
    · right; show a * (a / v) ≤ -(a / v) * X ω; nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine add_le_add ?_ ?_
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (key _ (.inl rfl))
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (key _ (.inr rfl))

/-- Union bound: at most `e^a` events, each of probability at most `c e^{-(a+b)}`. -/
theorem union_exp {ι : Type*} (S : Finset ι) (E : ι → Set Ω) {a b c : ℝ} (hc : 0 ≤ c) (hS : (S.card : ℝ) ≤ Real.exp a)
    (h : ∀ i ∈ S, P (E i) ≤ ENNReal.ofReal (c * Real.exp (-(a + b)))) : P (⋃ i ∈ S, E i) ≤ ENNReal.ofReal (c * Real.exp (-b)) := by
  refine (measure_biUnion_finset_le S E).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by rw [← Real.exp_add]; congr 1; ring
  calc (S.card : ℝ) * (c * Real.exp (-(a + b))) ≤ Real.exp a * (c * Real.exp (-(a + b))) := by gcongr
    _ = c * (Real.exp a * Real.exp (-(a + b))) := by ring
    _ = _ := by rw [h1]

end Tail

/-- The size of the grid of the cube `Q_{N^κ}` at mesh `2^{-t}`, `t ≤ κ N`. -/
theorem exists_grid_band (d κ N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : t ≤ κ * N) :
    ∃ G : Finset (Space d), (G.card : ℝ) ≤ Real.exp (d * (2 * κ + 2) * N) ∧ ∀ x ∈ cube ((N : ℝ) ^ κ), ∃ z ∈ G, x ∈ cubeAt z ((2 : ℝ) ^ (-t)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : (0 : ℝ) < 2 ^ (-t) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨G, h1, h2⟩ := exists_grid d (M := (N : ℝ) ^ κ) hb ⌈(N : ℝ) ^ κ * 2 ^ t⌉₊ (by
    have := Nat.le_ceil ((N : ℝ) ^ κ * 2 ^ t)
    calc (N : ℝ) ^ κ = (N : ℝ) ^ κ * 2 ^ t * 2 ^ (-t) := by rw [mul_assoc, ← Real.rpow_add two_pos]; simp
      _ ≤ _ := by gcongr)
  refine ⟨G, ?_, h2⟩
  have h3 : (N : ℝ) ^ κ * 2 ^ t ≤ Real.exp (2 * κ * N) := by
    have e1 : (N : ℝ) ^ κ ≤ Real.exp (κ * N) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
    have e2 : (2 : ℝ) ^ t ≤ Real.exp (κ * N) := by
      rw [Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.2 ?_
      have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc Real.log 2 * t ≤ Real.log 2 * (κ * N) := by gcongr
        _ ≤ 1 * (κ * N) := by gcongr
        _ = _ := one_mul _
    calc _ ≤ Real.exp (κ * N) * Real.exp (κ * N) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h4 : (2 * (⌈(N : ℝ) ^ κ * 2 ^ t⌉₊ : ℝ) + 1) ≤ Real.exp ((2 * κ + 2) * N) := by
    have h5 := (Nat.ceil_lt_add_one (a := (N : ℝ) ^ κ * 2 ^ t) (by positivity)).le
    have h6 : (1 : ℝ) ≤ Real.exp (2 * κ * N) := Real.one_le_exp (by positivity)
    have h7 : (5 : ℝ) ≤ Real.exp (2 * N) := by
      have := Real.quadratic_le_exp_of_nonneg (x := 2 * (N : ℝ)) (by positivity)
      nlinarith
    calc _ ≤ 5 * Real.exp (2 * κ * N) := by linarith
      _ ≤ Real.exp (2 * N) * Real.exp (2 * κ * N) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc (G.card : ℝ) ≤ (2 * (⌈(N : ℝ) ^ κ * 2 ^ t⌉₊ : ℝ) + 1) ^ d := by exact_mod_cast h1
    _ ≤ Real.exp ((2 * κ + 2) * N) ^ d := pow_le_pow_left₀ (by positivity) h4 _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end ThickPoints.Nc
