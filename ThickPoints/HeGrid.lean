import ThickPoints.HeDefs

/-!
# Step H6: the grid of mesh `2/n` in `[-1,1]^k`

It has at most `(n+1)^k` points, every point of the cube is within sup-distance `2/n` of one of them, and the numbers of the union bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric (Space)
open scoped ENNReal NNReal

namespace ThickPoints.He

variable {k n q : ℕ}

/-- The point of the grid with index `j`. -/
def gridPt (n : ℕ) (j : Fin k → Fin (n + 1)) : Space k := WithLp.toLp 2 fun i => -1 + 2 * ((j i : ℕ) : ℝ) / n

theorem gridPt_mem_grid (j : Fin k → Fin (n + 1)) : gridPt n j ∈ grid k n := fun i => ⟨j i, Nat.lt_succ_iff.1 (j i).2, rfl⟩

theorem exists_gridPt {v : Space k} (hv : v ∈ grid k n) : ∃ j : Fin k → Fin (n + 1), gridPt n j = v := by
  choose j hj hvj using hv
  exact ⟨fun i => ⟨j i, Nat.lt_succ_iff.2 (hj i)⟩, by ext i; exact (hvj i).symm⟩

theorem grid_subset_cube (hn : 1 ≤ n) : grid k n ⊆ cube (d := k) 1 := by
  intro v hv i
  obtain ⟨j, hj, h⟩ := hv i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h1 : 2 * (j : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn']; linarith
  have h2 : 0 ≤ 2 * (j : ℝ) / n := by positivity
  rw [h, abs_le]; constructor <;> linarith

/-- Every point of the cube has a point of the grid near it. -/
theorem exists_grid_near (hn : 1 ≤ n) {v : Space k} (hv : v ∈ cube (d := k) 1) : ∃ v₀ ∈ grid k n, ∀ i, |v i - v₀ i| ≤ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨WithLp.toLp 2 fun i => -1 + 2 * ((⌊(v i + 1) * n / 2⌋₊ : ℕ) : ℝ) / n, fun i => ⟨⌊(v i + 1) * n / 2⌋₊, ?_, rfl⟩, fun i => ?_⟩
  · have := (abs_le.1 (hv i)).2
    refine Nat.floor_le_of_le ?_
    nlinarith
  · have h0 : 0 ≤ (v i + 1) * n / 2 := by
      have := (abs_le.1 (hv i)).1
      have : 0 ≤ v i + 1 := by linarith
      positivity
    have h1 := Nat.floor_le h0
    have h2 := (Nat.lt_floor_add_one ((v i + 1) * n / 2)).le
    simp only
    set m : ℝ := ((⌊(v i + 1) * n / 2⌋₊ : ℕ) : ℝ)
    have e : v i - (-1 + 2 * m / n) = (2 / n) * ((v i + 1) * n / 2 - m) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / n), abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- `(n+1)^k (2/n)^q ≤ 2^{k+q} n^{-(q-k)}`. -/
theorem count_le (hn : 1 ≤ n) (hkq : k < q) :
    ((n + 1 : ℕ) : ℝ≥0) ^ k * (2 / (n : ℝ≥0)) ^ q ≤ 2 ^ (k + q) / (n : ℝ≥0) ^ (q - k) := by
  have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
  have h1 : ((n + 1 : ℕ) : ℝ≥0) ≤ 2 * n := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  calc ((n + 1 : ℕ) : ℝ≥0) ^ k * (2 / (n : ℝ≥0)) ^ q ≤ (2 * (n : ℝ≥0)) ^ k * (2 / (n : ℝ≥0)) ^ q := by gcongr
    _ = 2 ^ (k + q) / (n : ℝ≥0) ^ (q - k) := by
        have e : (n : ℝ≥0) ^ q = (n : ℝ≥0) ^ k * (n : ℝ≥0) ^ (q - k) := by rw [← pow_add]; congr 1; omega
        rw [div_pow, e, mul_pow, pow_add]
        field_simp

/-- Union bound over the grid. -/
theorem measure_grid_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Space k → Set Ω} {c : ℝ≥0∞} (hA : ∀ v ∈ grid k n, P (A v) ≤ c) :
    P (⋃ v ∈ grid k n, A v) ≤ ((n + 1 : ℕ) : ℝ≥0∞) ^ k * c := by
  have hs : (⋃ v ∈ grid k n, A v) ⊆ ⋃ j : Fin k → Fin (n + 1), A (gridPt n j) := by
    refine iUnion₂_subset fun v hv => ?_
    obtain ⟨j, rfl⟩ := exists_gridPt hv
    exact subset_iUnion (fun j => A (gridPt n j)) j
  refine (measure_mono hs).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hA _ (gridPt_mem_grid j)).trans (le_of_eq ?_)))
  simp

end ThickPoints.He
