import ThickPoints.SkelRT8

/-! M16, part 1: the displacement functions `Y^s_l` made from signs have uniform bounds. -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open ThickPoints.RT8
open PositiveQMetric

namespace ThickPoints.Qn

variable {m : ℕ}

theorem le_sm (k : ℕ) : (k : WithTop ℕ∞) ≤ sm := by
  change ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.2 le_top

/-- The integer points near `x`. -/
def near (x : Space m) : Finset (Fin m → ℤ) := Fintype.piFinset fun i => Finset.Icc ⌈x i - 2⌉ ⌊x i + 2⌋

theorem card_near (x : Space m) : (near x).card ≤ 5 ^ m := by
  unfold near
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ 5 fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  have h1 := Int.floor_le (x i + 2)
  have h2 := Int.le_ceil (x i - 2)
  have h3 : (⌊x i + 2⌋ : ℝ) < ((⌈x i - 2⌉ + 5 : ℤ) : ℝ) := by push_cast; linarith
  have h4 := Int.cast_lt.1 h3
  omega

theorem mem_near {χ : Space m → ℝ} (hχ : IsPart χ) {x y : Space m} (hy : ‖y - x‖ ≤ 1) {j : Fin m → ℤ} (hj : χ (y - intPt j) ≠ 0) : j ∈ near x := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  have h1 := abs_le.1 (hχ.supp _ hj i)
  have h2 := abs_le.1 (((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (y - x) i)).trans hy)
  simp only [intPt, PiLp.sub_apply] at h1 h2
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `Σ_j χ(x - j) s(j)`. -/
def fSign (χ : Space m → ℝ) (s : (Fin m → ℤ) → ℝ) (x : Space m) : ℝ := ∑ᶠ j : Fin m → ℤ, χ (x - intPt j) * s j

theorem fSign_eq {χ : Space m → ℝ} (hχ : IsPart χ) (s : (Fin m → ℤ) → ℝ) {x y : Space m} (hy : ‖y - x‖ ≤ 1) :
    fSign χ s y = ∑ j ∈ near x, χ (y - intPt j) * s j :=
  finsum_eq_sum_of_support_subset _ fun _ hj => mem_near hχ hy (left_ne_zero_of_mul hj)

theorem abs_fSign_le {χ : Space m → ℝ} (hχ : IsPart χ) {s : (Fin m → ℤ) → ℝ} (hs : ∀ j, |s j| ≤ 1) (x : Space m) : |fSign χ s x| ≤ 1 := by
  have h0 : ‖x - x‖ ≤ 1 := by simp
  have h1 := fSign_eq hχ (fun _ => 1) h0
  simp only [fSign, mul_one] at h1
  rw [hχ.sum] at h1
  rw [fSign_eq hχ s h0, h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hχ.nonneg _)]
  exact mul_le_of_le_one_right (hχ.nonneg _) (hs j)

theorem hasCompactSupport {χ : Space m → ℝ} (hχ : IsPart χ) : HasCompactSupport χ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space m) (√(∑ _i : Fin m, (1 : ℝ)))) fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hχ.supp x hx i)

theorem exists_bound {χ : Space m → ℝ} (hχ : IsPart χ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ B := by
  have h : ∀ k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ B := fun k =>
    ((hasCompactSupport hχ).iteratedFDeriv k).exists_bound_of_continuous (hχ.smooth.continuous_iteratedFDeriv (le_sm _))
  choose B hB using h
  have h0 : ∀ k, 0 ≤ B k := fun k => (norm_nonneg _).trans (hB k 0)
  refine ⟨∑ k ∈ Finset.range 5, B k, Finset.sum_nonneg fun k _ => h0 k, fun k hk x => (hB k x).trans ?_⟩
  exact Finset.single_le_sum (f := B) (fun k _ => h0 k) (Finset.mem_range.2 (by omega))

theorem contDiff_term {χ : Space m → ℝ} (hχ : IsPart χ) (s : (Fin m → ℤ) → ℝ) (j : Fin m → ℤ) : ContDiff ℝ sm fun y => χ (y - intPt j) * s j :=
  (hχ.smooth.comp (contDiff_id.sub contDiff_const)).mul contDiff_const

theorem fSign_eventually {χ : Space m → ℝ} (hχ : IsPart χ) (s : (Fin m → ℤ) → ℝ) (x : Space m) :
    fSign χ s =ᶠ[𝓝 x] fun y => ∑ j ∈ near x, χ (y - intPt j) * s j := by
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  exact fSign_eq hχ s (mem_ball_iff_norm.1 hy).le

theorem contDiff_fSign {χ : Space m → ℝ} (hχ : IsPart χ) (s : (Fin m → ℤ) → ℝ) : ContDiff ℝ sm (fSign χ s) :=
  contDiff_iff_contDiffAt.2 fun x => ((ContDiff.sum fun j _ => contDiff_term hχ s j).contDiffAt).congr_of_eventuallyEq (fSign_eventually hχ s x)

theorem norm_fSign_le {χ : Space m → ℝ} (hχ : IsPart χ) {s : (Fin m → ℤ) → ℝ} (hs : ∀ j, |s j| ≤ 1) {B : ℝ} {k : ℕ} (hB : ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ B) (x : Space m) :
    ‖iteratedFDeriv ℝ k (fSign χ s) x‖ ≤ 5 ^ m * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hk := le_sm k
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (fSign_eventually hχ s x) k).eq_of_nhds, iteratedFDeriv_fun_sum_apply fun j _ => ((contDiff_term hχ s j).of_le hk).contDiffAt]
  refine (norm_sum_le_of_le (f := fun j => iteratedFDeriv ℝ k (fun y => χ (y - intPt j) * s j) x) (n := fun _ => B) _ fun j _ => ?_).trans ?_
  · have h1 : (fun y => χ (y - intPt j) * s j) = s j • fun y => χ (y - intPt j) := by ext y; simp [mul_comm]
    have h2 : ContDiff ℝ k fun y => χ (y - intPt j) := (hχ.smooth.comp (contDiff_id.sub contDiff_const)).of_le hk
    rw [h1, iteratedFDeriv_const_smul_apply h2.contDiffAt, norm_smul, iteratedFDeriv_comp_sub, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hs j)).trans (hB _)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near x) hB0

/-- The functions `Y^s_l` at the reveals, `0` at the other steps, are admissible, uniformly in the signs. -/
theorem exists_admissible {χ : Space m → ℝ} (hχ : IsPart χ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ CY : ℝ, 1 ≤ CY ∧ ∀ (p : ℕ → Prop) [DecidablePred p] (s : Signs m), Admissible CY fun l => if p l then ySign χ δ s l else 0 := by
  obtain ⟨B, hB0, hB⟩ := exists_bound hχ
  have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  refine ⟨1 + 5 ^ m * B * δ⁻¹ ^ 4, le_add_of_nonneg_right (by positivity), fun p _ s l => ?_⟩
  have hC : 0 ≤ 1 + 5 ^ m * B * δ⁻¹ ^ 4 := by positivity
  by_cases hp : p l
  swap
  · simp only [hp, ite_false]
    refine ⟨⟨contDiff_const, fun j _ x => ?_⟩, by simp⟩
    rw [show (0 : Space m → ℝ) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; simpa using hC
  simp only [hp, ite_true]
  have hs : ∀ j, |s.1 l j| ≤ 1 := fun j => by rcases s.2 l j with h | h <;> simp [h]
  let L : Space m →L[ℝ] Space m := δ⁻¹ • ContinuousLinearMap.id ℝ (Space m)
  have hL : ‖L‖ ≤ δ⁻¹ := by
    have h1 : ‖L‖ ≤ ‖δ⁻¹‖ * ‖ContinuousLinearMap.id ℝ (Space m)‖ := (norm_smul δ⁻¹ (ContinuousLinearMap.id ℝ (Space m))).le
    rw [Real.norm_of_nonneg (by positivity)] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)
  have hY : ySign χ δ s l = fSign χ (s.1 l) ∘ L := by ext u; simp [ySign, fSign, L]
  rw [hY]
  refine ⟨⟨(contDiff_fSign hχ _).comp L.contDiff, fun k hk u => ?_⟩, fun u => abs_fSign_le hχ hs _⟩
  rw [L.iteratedFDeriv_comp_right (contDiff_fSign hχ _) u (le_sm _)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖L‖ ^ k ≤ δ⁻¹ ^ 4 := (pow_le_pow_left₀ (norm_nonneg _) hL k).trans (pow_le_pow_right₀ hi hk)
  have h2 := mul_le_mul (norm_fSign_le hχ hs (hB k hk) (L u)) h1 (by positivity) (by positivity)
  linarith

end ThickPoints.Qn
