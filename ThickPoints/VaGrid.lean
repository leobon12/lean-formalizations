import StrongConfluence.GbdTail
import NonposCharge.Proofs.S08OccLoc
import NonposCharge.Proofs.S11FinA

/-!
# Shifted dyadic grids

`idx σ j x`: the cell of side `2^{-j}` which contains `x`, in the dyadic grid shifted by `1/3` in the coordinates `i` with `σ i`; `ctr σ j x`: its centre.
The grids are nested (`idx_succ`), `supD_ctr_le`: distance to the centre, `card_idx`: number of cells which meet a box, `cell_union`: union bound over the cells of level `N`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology Metric
open PositiveQMetric hiding Test
open NonposCharge.Proofs (supD)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric
open StrongConfluence (PinDensity)
open StrongConfluence.Nrm (Test rho0 avg avg_sim measurable_avg)
open StrongConfluence.Gbd (exists_supp avg_eq mem_cbox_of_norm_le)
open scoped ENNReal NNReal

namespace ThickPoints.Va
variable {d : ℕ}

/-- index of the dyadic cell of side `2^{-j}` which contains `x`, in the grid shifted by `1/3` in the coordinates `i` with `σ i` -/
def idx (σ : Fin d → Bool) (j : ℕ) (x : Space d) : Fin d → ℤ := fun i => ⌊2 ^ j * (x i - if σ i then 1 / 3 else 0)⌋
/-- its centre -/
def ctr (σ : Fin d → Bool) (j : ℕ) (x : Space d) : Space d := WithLp.toLp 2 fun i => (2⁻¹ : ℝ) ^ j * (idx σ j x i + 1 / 2) + if σ i then 1 / 3 else 0

/-- halving inside the floor -/
theorem floor_eq_div (t : ℝ) (j : ℕ) : ⌊2 ^ j * t⌋ = ⌊2 ^ (j + 1) * t⌋ / 2 := by
  have h1 := Int.floor_le ((2 : ℝ) ^ (j + 1) * t)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ (j + 1) * t)
  set a := ⌊(2 : ℝ) ^ (j + 1) * t⌋
  rw [pow_succ] at h1 h2
  have h3 : ((2 * (a / 2) : ℤ) : ℝ) ≤ a := by exact_mod_cast (by omega : 2 * (a / 2) ≤ a)
  have h4 : ((a + 1 : ℤ) : ℝ) ≤ (2 * (a / 2) + 2 : ℤ) := by exact_mod_cast (by omega : a + 1 ≤ 2 * (a / 2) + 2)
  push_cast at h3 h4
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- the grids are nested -/
theorem idx_succ (σ : Fin d → Bool) (j : ℕ) (x y : Space d) : idx σ (j + 1) x = idx σ (j + 1) y → idx σ j x = idx σ j y := by
  intro h
  funext i
  have := congrFun h i
  simp only [idx] at this ⊢
  rw [floor_eq_div, this, ← floor_eq_div]

/-- the centre is at sup distance at most half the side -/
theorem supD_ctr_le (σ : Fin d → Bool) (j : ℕ) (x : Space d) : supD (ctr σ j x) x ≤ (2⁻¹ : ℝ) ^ j / 2 := by
  rw [NonposCharge.Proofs.supD_le_iff (by positivity)]
  intro i
  have hp : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := by positivity
  simp only [ctr, idx]
  set s : ℝ := if σ i then 1 / 3 else 0
  have h1 := Int.floor_le ((2 : ℝ) ^ j * (x i - s))
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ j * (x i - s))
  set a : ℝ := (⌊(2 : ℝ) ^ j * (x i - s)⌋ : ℝ)
  have h3 : x i = (2⁻¹ : ℝ) ^ j * (2 ^ j * (x i - s)) + s := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  have h4 : x i - ((2⁻¹ : ℝ) ^ j * (a + 1 / 2) + s) = (2⁻¹ : ℝ) ^ j * (2 ^ j * (x i - s) - a - 1 / 2) := by
    linear_combination h3
  rw [h4, abs_mul, abs_of_pos hp, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rw [abs_le]
  constructor <;> linarith

/-- number of cells of level `j` which meet a box -/
theorem card_idx (d : ℕ) (R : ℝ) : ∃ C : ℕ, ∀ (σ : Fin d → Bool) (j : ℕ), (idx σ j '' cbox (0 : Space d) R).ncard ≤ C * 2 ^ (d * j) ∧ (idx σ j '' cbox (0 : Space d) R).Finite := by
  obtain ⟨M, hM⟩ := exists_nat_ge (R + 1)
  refine ⟨(2 * M + 1) ^ d, fun σ j => ?_⟩
  set B : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M * 2 ^ j : ℤ)) (M * 2 ^ j)
  have hsub : idx σ j '' cbox (0 : Space d) R ⊆ (B : Set (Fin d → ℤ)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have hi := abs_le.1 (hx i)
    simp only [PiLp.zero_apply, sub_zero] at hi
    have hs : (0 : ℝ) ≤ (if σ i then 1 / 3 else 0 : ℝ) ∧ (if σ i then 1 / 3 else 0 : ℝ) ≤ 1 := by split_ifs <;> norm_num
    have h1 : 2 ^ j * (-(M : ℝ)) ≤ 2 ^ j * (x i - if σ i then 1 / 3 else 0) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hp.le
    have h2 : 2 ^ j * (x i - if σ i then 1 / 3 else 0) ≤ 2 ^ j * (M : ℝ) := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hp.le
    rw [Finset.mem_Icc]
    constructor
    · refine Int.le_floor.2 ?_
      push_cast; linarith
    · have h3 := (Int.floor_le _).trans h2
      have h4 : ((idx σ j x i : ℤ) : ℝ) ≤ ((M * 2 ^ j : ℤ) : ℝ) := by push_cast; simp only [idx]; linarith
      exact Int.cast_le.1 h4
  refine ⟨?_, B.finite_toSet.subset hsub⟩
  calc (idx σ j '' cbox (0 : Space d) R).ncard ≤ B.card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub B.finite_toSet
    _ = (2 * (M * 2 ^ j) + 1) ^ d := by
        have h5 : ((M * 2 ^ j : ℤ) + 1 - -(M * 2 ^ j : ℤ)).toNat = 2 * (M * 2 ^ j) + 1 := by
          have : ((M * 2 ^ j : ℤ) + 1 - -(M * 2 ^ j : ℤ)) = ((2 * (M * 2 ^ j) + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        simp only [B, Fintype.card_piFinset, Int.card_Icc, h5, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((2 * M + 1) * 2 ^ j) ^ d := by
        refine Nat.pow_le_pow_left ?_ d
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        nlinarith
    _ = (2 * M + 1) ^ d * 2 ^ (d * j) := by rw [mul_pow, ← pow_mul, mul_comm j d]

theorem idx_eq_of_le {σ : Fin d → Bool} {x y : Space d} {N : ℕ} (h : idx σ N x = idx σ N y) {j : ℕ} (hj : j ≤ N) : idx σ j x = idx σ j y := by
  induction N, hj using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (idx_succ σ n x y h)

theorem ctr_eq_of_le {σ : Fin d → Bool} {x y : Space d} {N : ℕ} (h : idx σ N x = idx σ N y) {j : ℕ} (hj : j ≤ N) : ctr σ j x = ctr σ j y := by
  unfold ctr; rw [idx_eq_of_le h hj]

theorem supD_le_add (z z' x : Space d) : supD z z' ≤ supD z x + supD z' x := by
  have h := norm_sub_le (fun i => x i - z i) (fun i => x i - z' i)
  have e : ((fun i => x i - z i) - fun i => x i - z' i) = fun i => z' i - z i := by funext i; simp
  rwa [e] at h

theorem norm_sub_le_supD (z x : Space d) : ‖x - z‖ ≤ d * supD z x := by
  have h0 : 0 ≤ supD z x := NonposCharge.Proofs.supD_nonneg z x
  have h1 : ∀ i, |(x - z) i| ≤ supD z x := fun i => norm_le_pi_norm (fun i => x i - z i) i
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖(x - z) i‖ ^ 2 ≤ ∑ _i : Fin d, supD z x ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2
    _ = d * supD z x ^ 2 := by simp
    _ ≤ (d * supD z x) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
        exact_mod_cast this

theorem supD_comm (x y : Space d) : supD x y = supD y x := by
  unfold supD; exact norm_sub_rev (WithLp.ofLp y) (WithLp.ofLp x)

theorem cell_union (d : ℕ) (R : ℝ) : ∃ M : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ) (E : (Fin d → Bool) → Space d → Set Ω) (ε : ℝ), 0 ≤ ε →
    (∀ σ x y, idx σ N x = idx σ N y → E σ x ⊆ E σ y) → (∀ σ x, P (E σ x) ≤ ENNReal.ofReal ε) →
      P {ω | ∃ x ∈ cbox (0 : Space d) R, ∃ σ, ω ∈ E σ x} ≤ ENNReal.ofReal (M * 2 ^ (d * N) * ε) := by
  classical
  obtain ⟨M, hM⟩ := card_idx d R
  refine ⟨2 ^ d * M, fun {Ω _} P N E ε hε hE hP => ?_⟩
  have hsub : {ω | ∃ x ∈ cbox (0 : Space d) R, ∃ σ, ω ∈ E σ x} ⊆ ⋃ σ ∈ (Finset.univ : Finset (Fin d → Bool)), ⋃ i ∈ (hM σ N).2.toFinset, ⋃ x ∈ {x | idx σ N x = i}, E σ x := by
    rintro ω ⟨x, hx, σ, hω⟩
    simp only [mem_iUnion, exists_prop]
    exact ⟨σ, Finset.mem_univ _, idx σ N x, (hM σ N).2.mem_toFinset.2 ⟨x, hx, rfl⟩, x, rfl, hω⟩
  have hone : ∀ σ i, P (⋃ x ∈ {x : Space d | idx σ N x = i}, E σ x) ≤ ENNReal.ofReal ε := fun σ i => by
    by_cases h : ∃ y : Space d, idx σ N y = i
    · obtain ⟨y, hy⟩ := h
      exact (measure_mono (iUnion₂_subset fun x hx => hE σ x y (Eq.trans hx hy.symm))).trans (hP σ y)
    · have : (⋃ x ∈ {x : Space d | idx σ N x = i}, E σ x) = ∅ := by
        simp only [iUnion_eq_empty]; exact fun x hx => (h ⟨x, hx⟩).elim
      rw [this, measure_empty]; exact zero_le
  have hcard : ∀ σ : Fin d → Bool, ((hM σ N).2.toFinset.card : ℝ) ≤ M * 2 ^ (d * N) := fun σ => by
    have := (hM σ N).1
    rw [ncard_eq_toFinset_card _ (hM σ N).2] at this
    exact_mod_cast this
  calc _ ≤ ∑ _σ : Fin d → Bool, ENNReal.ofReal (M * 2 ^ (d * N) * ε) := by
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_))
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hone σ i).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcard σ) hε)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin]
        push_cast; ring

end ThickPoints.Va
