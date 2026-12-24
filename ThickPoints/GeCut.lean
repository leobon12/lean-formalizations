import ThickPoints.GeDefs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Step G6b: cutoff families exist -/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric

namespace ThickPoints.Ge

/-- The standard bump: `1` on `B̄(0,1/2)`, support `B(0,1)`. -/
def bump (d : ℕ) : ContDiffBump (0 : Space d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem bump_bounds (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (∀ x, ‖fderiv ℝ (bump d) x‖ ≤ C) ∧
    ∀ x y, ‖fderiv ℝ (bump d) y - fderiv ℝ (bump d) x‖ ≤ C * ‖y - x‖ := by
  have h2 : ContDiff ℝ 2 (bump d) := (bump d).contDiff
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (bump d).hasCompactSupport h2 (by norm_num)
  have h1 : ContDiff ℝ 1 (fderiv ℝ (bump d)) := h2.fderiv_right (by norm_num)
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ((bump d).hasCompactSupport.fderiv (𝕜 := ℝ)) h1 (by norm_num)
  refine ⟨A + B, by positivity, fun x => ?_, fun x y => ?_⟩
  · exact (norm_fderiv_le_of_lipschitz ℝ hA).trans (by simp)
  · refine (lipschitzWith_iff_norm_sub_le.1 hB y x).trans ?_
    gcongr; simp

/-- The bump at `c` of scale `l`. -/
def cutoff {d : ℕ} (l : ℝ) (c x : Space d) : ℝ := bump d (l⁻¹ • (x - c))

theorem contDiff_cutoff {d : ℕ} (l : ℝ) (c : Space d) {n : ℕ∞} : ContDiff ℝ n (cutoff l c) :=
  (bump d).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul l⁻¹)

theorem fderiv_cutoff {d : ℕ} (l : ℝ) (c x : Space d) :
    fderiv ℝ (cutoff l c) x = l⁻¹ • fderiv ℝ (bump d) (l⁻¹ • (x - c)) := by
  have h1 : HasFDerivAt (fun x : Space d => l⁻¹ • (x - c)) (l⁻¹ • ContinuousLinearMap.id ℝ (Space d)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul l⁻¹
  have h2 : DifferentiableAt ℝ (bump d) (l⁻¹ • (x - c)) := ((bump d).contDiff (n := 1)).differentiable (by norm_num) _
  have := (h2.hasFDerivAt.comp x h1).fderiv
  change fderiv ℝ ((bump d) ∘ fun x => l⁻¹ • (x - c)) x = _
  rw [this]; ext v; simp

/-- The lattice point `z/(d+1)`. -/
def lat {d : ℕ} (z : Fin d → ℤ) : Space d := WithLp.toLp 2 fun i => (z i : ℝ) / (d + 1)

@[simp] theorem lat_apply {d : ℕ} (z : Fin d → ℤ) (i : Fin d) : lat z i = (z i : ℝ) / (d + 1) := rfl

/-- At most `(4d+5)^d` lattice points in a ball of radius `2`. -/
theorem ncard_lat {d : ℕ} (y : Space d) : {z : Fin d → ℤ | ‖y - lat z‖ ≤ 2}.Finite ∧ {z : Fin d → ℤ | ‖y - lat z‖ ≤ 2}.ncard ≤ (4 * d + 5) ^ d := by
  classical
  let T : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc ⌈y i * (d + 1) - 2 * (d + 1)⌉ ⌊y i * (d + 1) + 2 * (d + 1)⌋
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hsub : {z : Fin d → ℤ | ‖y - lat z‖ ≤ 2} ⊆ (T : Set (Fin d → ℤ)) := by
    intro z hz
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h := abs_le.1 ((PiLp.norm_apply_le (y - lat z) i).trans hz)
    simp only [PiLp.sub_apply, lat_apply] at h
    have e : y i * (d + 1) - z i = (y i - z i / (d + 1)) * (d + 1) := by field_simp
    refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩ <;> nlinarith [h.1, h.2]
  refine ⟨T.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub T.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ (4 * d + 5) fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc, Int.toNat_le]
  have h1 := Int.floor_le (y i * (d + 1) + 2 * (d + 1))
  have h2 := Int.le_ceil (y i * (d + 1) - 2 * (d + 1))
  have : ((⌊y i * (d + 1) + 2 * (d + 1)⌋ + 1 - ⌈y i * (d + 1) - 2 * (d + 1)⌉ : ℤ) : ℝ) ≤ ((4 * d + 5 : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

/-- The nearest lattice point is at distance at most `1/2`. -/
theorem norm_sub_round {d : ℕ} (y : Space d) : ‖y - lat fun i => round (y i * (d + 1))‖ ≤ 1 / 2 := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have h : ∀ i, ‖(y - lat fun i => round (y i * (d + 1))) i‖ ^ 2 ≤ (1 / (2 * (d + 1))) ^ 2 := fun i => by
    have h := abs_sub_round (y i * (d + 1))
    have e : (y - lat fun i => round (y i * (d + 1))) i = (y i * (d + 1) - round (y i * (d + 1))) / (d + 1) := by
      simp only [PiLp.sub_apply, lat_apply]; field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hd]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← div_div]
    exact div_le_div_of_nonneg_right h hd.le
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- **G6b with smooth cutoffs and a nonnegative constant.** -/
theorem exists_cutoffs (d : ℕ) : ∃ (C₀ : ℝ) (N₁ : ℕ), 0 ≤ C₀ ∧ ∀ r l₀ : ℝ, 0 < r → 0 < l₀ → ∃ (J : Type) (_ : Fintype J), ∀ l, l₀ ≤ l →
    ∃ (χ : J → Space d → ℝ) (c : J → Space d), (∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j)) ∧ IsCutoffs χ c l C₀ N₁ ∧ ∀ x, ‖x‖ ≤ r → ∃ j, χ j x = 1 := by
  classical
  obtain ⟨C, hC, b1, b2⟩ := bump_bounds d
  refine ⟨C, (4 * d + 5) ^ d, hC, fun r l₀ hr hl₀ => ?_⟩
  set M : ℤ := ⌈r / l₀ * (d + 1)⌉ + 1
  let T : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M
  refine ⟨T, inferInstance, fun l hl => ?_⟩
  have hl0 : 0 < l := hl₀.trans_le hl
  have hi : 0 < l⁻¹ := inv_pos.2 hl0
  have hd : (0 : ℝ) < d + 1 := by positivity
  have resc : ∀ (x : Space d) (z : Fin d → ℤ), ‖l⁻¹ • (x - l • lat z)‖ = l⁻¹ * ‖x - l • lat z‖ := fun x z => by
    rw [norm_smul, Real.norm_of_nonneg hi.le]
  have resc' : ∀ (x : Space d) (z : Fin d → ℤ), l⁻¹ • (x - l • lat z) = l⁻¹ • x - lat z := fun x z => by
    rw [smul_sub, inv_smul_smul₀ hl0.ne']
  refine ⟨fun j => cutoff l (l • lat j.1), fun j => l • lat j.1, fun j => contDiff_cutoff _ _, ?_, ?_⟩
  · refine ⟨fun j => (contDiff_cutoff (n := 1) _ _).differentiable (by norm_num), fun j x => ⟨(bump d).nonneg, (bump d).le_one⟩, ?_, ?_, ?_, ?_⟩
    · intro j x hx
      have h : l⁻¹ • (x - l • lat j.1) ∈ Function.support (bump d) := hx
      rw [(bump d).support_eq, mem_ball_zero_iff, resc] at h
      have h' : l⁻¹ * ‖x - l • lat j.1‖ < 1 := h
      rw [inv_mul_lt_iff₀ hl0, mul_one] at h'
      exact h'.le
    · intro j x
      rw [fderiv_cutoff, norm_smul, Real.norm_of_nonneg hi.le, div_eq_inv_mul]
      gcongr; exact b1 _
    · intro j x y
      rw [fderiv_cutoff, fderiv_cutoff, ← smul_sub, norm_smul, Real.norm_of_nonneg hi.le]
      have h := b2 (l⁻¹ • (x - l • lat j.1)) (l⁻¹ • (y - l • lat j.1))
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hi.le] at h
      calc _ ≤ l⁻¹ * (C * (l⁻¹ * ‖y - x‖)) := by gcongr
        _ = _ := by field_simp
    · intro x
      obtain ⟨hf, hn⟩ := ncard_lat (l⁻¹ • x)
      refine le_trans ?_ hn
      refine Set.ncard_le_ncard_of_injOn (fun j : T => j.1) (fun j hj => ?_) (fun _ _ _ _ h => Subtype.ext h) hf
      have hj' : ‖x - l • lat j.1‖ ≤ 2 * l := hj
      change ‖l⁻¹ • x - lat j.1‖ ≤ 2
      rw [← resc', resc, inv_mul_le_iff₀ hl0]; linarith
  · intro x hx
    have hz : (fun i => round ((l⁻¹ • x) i * (d + 1))) ∈ T := by
      simp only [T, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have h1 : |(l⁻¹ • x) i| ≤ r / l₀ := by
        refine (PiLp.norm_apply_le (l⁻¹ • x) i).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hi.le, div_eq_inv_mul]
        gcongr
      have h2 : |(l⁻¹ • x) i * (d + 1)| ≤ r / l₀ * (d + 1) := by
        rw [abs_mul, abs_of_pos hd]; gcongr
      have h3 := abs_le.1 (abs_sub_round ((l⁻¹ • x) i * (d + 1)))
      have h4 := Int.le_ceil (r / l₀ * (d + 1))
      have h5 := abs_le.1 h2
      constructor
      · have : ((-M : ℤ) : ℝ) ≤ round ((l⁻¹ • x) i * (d + 1)) := by simp only [M]; push_cast; linarith
        exact Int.cast_le.1 this
      · have : (round ((l⁻¹ • x) i * (d + 1)) : ℝ) ≤ (M : ℤ) := by simp only [M]; push_cast; linarith
        exact Int.cast_le.1 this
    refine ⟨⟨_, hz⟩, (bump d).one_of_mem_closedBall ?_⟩
    rw [mem_closedBall_zero_iff, resc']
    exact norm_sub_round _

/-- **Step G6b.** -/
theorem main_G6b : StG6b := fun d => by
  obtain ⟨C₀, N₁, _, h⟩ := exists_cutoffs d
  refine ⟨C₀, N₁, fun r l₀ hr hl _ => ?_⟩
  obtain ⟨J, iJ, hJ⟩ := h r l₀ hr hl
  refine ⟨J, iJ, fun l hl' => ?_⟩
  obtain ⟨χ, c, _, h1, h2⟩ := hJ l hl'.1
  exact ⟨χ, c, h1, h2⟩

end ThickPoints.Ge
