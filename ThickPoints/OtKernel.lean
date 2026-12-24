import ThickPoints.OtCore
import ThickPoints.OsAnnulus
import ThickPoints.OsCurve
import ThickPoints.LhKernels
import ThickPoints.PiMain
import ThickPoints.StatementBKernels

/-!
# Corollary 9.1 for every kernel, for one outcome

The covariances `C_n` of two kernels differ by a bounded amount (`Lh.abs_bandCov_sub_le`), so the insertions of `K` and of the ball kernel differ by a constant, heights by `|β| M`, and the quotients by `t_j` have the same limits. So the theorems of `OtCore` and `OsCurve` for the insertions of the ball kernel, which hold for any functions `H_n`, give those for `K`.

* `upper_kernel`: D18a for `K`; `exists_curve_kernel`: (9.1) for `K`, with D18b; `tendsto_fixed_kernel`: (9.2) for `K`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Ot

variable {d : ℕ} {K : Space d → ℝ}

theorem abs_height_sub_le {f g : Space d → ℝ} (hg : Continuous g) {c : ℝ} (h : ∀ z, |f z - g z| ≤ c) (γ : Curve d) : |height f γ - height g γ| ≤ c := by
  have h1 : ∀ t, height g γ - c ≤ f (γ t) := fun t => by
    have := ST.height_le hg γ t
    linarith [(abs_le.1 (h (γ t))).1]
  obtain ⟨t, ht⟩ := ST.exists_height_eq hg γ
  have h2 : height f γ ≤ f (γ t) := ciInf_le ⟨_, by rintro _ ⟨s, rfl⟩; exact h1 s⟩ t
  have h3 : height g γ - c ≤ height f γ := le_ciInf h1
  exact abs_le.2 ⟨by linarith, by rw [ht]; linarith [(abs_le.1 (h (γ t))).2]⟩

/-- The insertions of `K` and of the ball kernel differ by a constant. -/
theorem abs_insertionK_sub_le [NeZero d] (hK : IsBandKernel K) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) (x y z : Space d), |insertionK K j x y z - insertion j x y z| ≤ M := by
  obtain ⟨M, hM⟩ := Lh.abs_bandCov_sub_le hK (ST.isBandKernel_ballKernel (d := d))
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 0)
  refine ⟨M + M, by linarith, fun j x y z => ?_⟩
  rw [insertionK, insertion, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hM j x z) (hM j y z))

theorem abs_heightK_sub_le {M : ℝ} (hM : ∀ (j : ℕ) (x y z : Space d), |insertionK K j x y z - insertion j x y z| ≤ M) {f : Space d → ℝ} (hf : Continuous f) (β : ℝ) (x y : Space d) (j : ℕ) (γ : Curve d) :
    |height (fun z => f z + β * insertionK K j x y z) γ - height (fun z => f z + β * insertion j x y z) γ| ≤ |β| * M :=
  abs_height_sub_le (hf.add (continuous_const.mul (ST2.continuous_insertion j x y))) (fun z => by
    change |f z + β * insertionK K j x y z - (f z + β * insertion j x y z)| ≤ _
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hM j x y z) (abs_nonneg β)) γ

theorem abs_insertedHeightK_sub_le {M : ℝ} (hM : ∀ (j : ℕ) (x y z : Space d), |insertionK K j x y z - insertion j x y z| ≤ M) {f : Space d → ℝ} (hf : Continuous f) (β : ℝ)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (j : ℕ) :
    |insertedHeightK K β x y U j f - insertedHeight β x y U j f| ≤ |β| * M := by
  have hl := ST2.insertedHeight_isLUB hf β hU hUc hx hy j
  have hk := fun γ => abs_le.1 (abs_heightK_sub_le hM hf β x y j γ)
  have hup : ∀ b ∈ height (fun z => f z + β * insertionK K j x y z) '' pathsBetween {x} {y} U, b ≤ insertedHeight β x y U j f + |β| * M := by
    rintro _ ⟨γ, hγ, rfl⟩
    have h1 := hl.1 ⟨γ, hγ, rfl⟩
    linarith [(hk γ).2]
  have hne : (pathsBetween {x} {y} U).Nonempty := by
    have h := (hU.isConnected_iff_isPathConnected.1 hUc).joinedIn x hx y hy
    exact ⟨h.somePath.toContinuousMap, h.somePath.source, h.somePath.target, h.somePath_mem⟩
  have h1 : insertedHeightK K β x y U j f ≤ insertedHeight β x y U j f + |β| * M := csSup_le (hne.image _) hup
  have h2 : insertedHeight β x y U j f ≤ insertedHeightK K β x y U j f + |β| * M := (isLUB_le_iff hl).2 (by
    rintro _ ⟨γ, hγ, rfl⟩
    have h3 : height (fun z => f z + β * insertionK K j x y z) γ ≤ insertedHeightK K β x y U j f := le_csSup ⟨_, hup⟩ ⟨γ, hγ, rfl⟩
    linarith [(hk γ).1])
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem liminf_ratio_le {u v : ℕ → ℝ} {c : ℝ} (h : ∀ j, |u j - v j| ≤ c) :
    liminf (fun j : ℕ => ((u j / bandTime j : ℝ) : EReal)) atTop ≤ liminf (fun j : ℕ => ((v j / bandTime j : ℝ) : EReal)) atTop := by
  refine Pi.liminf_le_of_close fun η hη => ?_
  filter_upwards [(Lh.tendsto_bandTime.const_div_atTop c).eventually_lt_const hη, Lh.tendsto_bandTime.eventually_gt_atTop 0] with j h1 h2
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h3 : u j / bandTime j ≤ (v j + c) / bandTime j := div_le_div_of_nonneg_right (by linarith [(abs_le.1 (h j)).2]) h2.le
  rw [add_div] at h3
  linarith

/-- An error `O(1)` does not change the lower limit of the quotients by `t_j`. -/
theorem liminf_ratio_eq {u v : ℕ → ℝ} {c : ℝ} (h : ∀ j, |u j - v j| ≤ c) :
    liminf (fun j : ℕ => ((u j / bandTime j : ℝ) : EReal)) atTop = liminf (fun j : ℕ => ((v j / bandTime j : ℝ) : EReal)) atTop :=
  le_antisymm (liminf_ratio_le h) (liminf_ratio_le fun j => by rw [abs_sub_comm]; exact h j)

/-- **D18a for every kernel**: the bound by an annulus between the endpoints. -/
theorem upper_kernel [NeZero d] (hK : IsBandKernel K) {H : ℕ → Space d → ℝ} {a : ℝ} (hH : ∀ n, Continuous (H n)) (hup : Upper H a) (U : Set (Space d)) {x y : Space d} (hxy : x ≠ y) {β : ℝ} (hβ : 0 ≤ β)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ j : ℕ in atTop, ∀ γ ∈ pathsBetween {x} {y} U, height (fun z => H j z + β * insertionK K j x y z) γ ≤ (a + η) * bandTime j := by
  obtain ⟨M, -, hM⟩ := abs_insertionK_sub_le hK
  filter_upwards [hup U x y hxy β hβ (η / 2) (half_pos hη), Lh.tendsto_bandTime.eventually_ge_atTop (|β| * M / (η / 2))] with j h1 h2 γ hγ
  rw [div_le_iff₀ (half_pos hη)] at h2
  have := (abs_le.1 (abs_heightK_sub_le hM (hH j) β x y j γ)).2
  linarith [h1 γ hγ]

/-- **(9.1) for every kernel, for one outcome**, with one curve (D18b) whose inner points have slope at least `a`. -/
theorem exists_curve_kernel (hd : 1 ≤ d) (hK : IsBandKernel K) {H : ℕ → Space d → ℝ} {a : ℝ} (hg : RT4.GoodBands H a) (hup : Upper H a) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    (∀ β : ℝ, 0 ≤ β → liminf (fun j : ℕ => ((insertedHeightK K β x y U j (H j) / bandTime j : ℝ) : EReal)) atTop = rhs H a x y β) ∧
      ∃ γ ∈ pathsBetween {x} {y} U, (∀ t ∈ Ioo (0 : I) 1, (a : EReal) ≤ bandSlope H (γ t)) ∧ ∀ β : ℝ, 0 ≤ β → bandCurveSlope (fun j z => H j z + β * insertionK K j x y z) γ = rhs H a x y β := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨M, -, hM⟩ := abs_insertionK_sub_le hK
  obtain ⟨γ, hγ, hin, hlow⟩ := Os.exists_curve hd hg hU hUc hx hy
  have h := fun β hβ => liminf_eq hg.cont hup hxy hU hUc hx hy hγ hβ (hlow β hβ)
  exact ⟨fun β hβ => (liminf_ratio_eq fun j => abs_insertedHeightK_sub_le hM (hg.cont j) β hU hUc hx hy j).trans (h β hβ).1,
    γ, hγ, hin, fun β hβ => (liminf_ratio_eq fun j => abs_heightK_sub_le hM (hg.cont j) β x y j γ).trans (h β hβ).2⟩

/-- **(9.2) for every kernel, for one outcome** in which both endpoints have slope zero. -/
theorem tendsto_fixed_kernel (hd : 1 ≤ d) (hK : IsBandKernel K) {H : ℕ → Space d → ℝ} {a : ℝ} (ha : 0 < a) (hg : RT4.GoodBands H a) (hup : Upper H a) {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (h0x : Tendsto (fun n : ℕ => H n x / bandTime n) atTop (𝓝 0)) (h0y : Tendsto (fun n : ℕ => H n y / bandTime n) atTop (𝓝 0)) (β : ℝ) :
    Tendsto (fun j : ℕ => insertedHeightK K β x y U j (H j) / bandTime j) atTop (𝓝 (min a β)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨M, -, hM⟩ := abs_insertionK_sub_le hK
  obtain ⟨γ, hγ, -, hlow⟩ := Os.exists_curve hd hg hU hUc hx hy
  have h := tendsto_fixed ha hg.cont hup hxy h0x h0y hU hUc hx hy hγ hlow β
  have h1 : Tendsto (fun j : ℕ => insertedHeightK K β x y U j (H j) / bandTime j - insertedHeight β x y U j (H j) / bandTime j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) (Lh.tendsto_bandTime.const_div_atTop (|β| * M))
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (Lh.bandTime_nonneg j)]
    exact div_le_div_of_nonneg_right (abs_insertedHeightK_sub_le hM (hg.cont j) β hU hUc hx hy j) (Lh.bandTime_nonneg j)
  simpa using h1.add h

end ThickPoints.Ot
