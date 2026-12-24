import ThickPoints.MeField
import ThickPoints.VbLow
import StrongConfluence.GbdVec
import StrongConfluence.NrmNode

/-!
# Step S6, part 3: every point of a path of finite length has lower slope at least `-q`

`M` is the metric of the field `-h`, with charge `q`. If a path of finite `M`-length passes through `x`, it crosses for all large `m` a shell `c + 2^{-m} A(2,3)` with a grid point `c` near `x`; by `VbLow` this costs at least
`2^{-m(ξq + η)} e^{-ξ h_{2^{-m}}(c)}`. So `h_{2^{-m}}(c) ≥ -(q + η/ξ) m log 2 - C`, and the smoothed field at `x` differs from this average by `o(m)` (`Me.ae_close`).

* `refDen`, `smoothed_ref`: the reference average `avg` of the libraries is a smoothing.
* `cross_le_len`: the path costs at least one crossing.
* `slope_ge`: the conclusion, for one distribution.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP.DGZ (latPt latPt_apply cbox obox)
open StrongConfluence StrongConfluence.Nrm StrongConfluence.Tkt StrongConfluence.Crs
open scoped ENNReal

namespace ThickPoints.Vb

variable {d : ℕ}

/-! ### The reference average -/

variable (d) in
/-- `z ↦ ρ₀(-z)`. -/
def refDen : SmoothDensity d where
  toTest :=
    { toFun := fun y => (rho0 d).toFun (-y)
      contDiff' := (rho0 d).toFun.contDiff.comp contDiff_neg
      hasCompactSupport' := (rho0 d).toFun.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
      tsupport_subset' := subset_univ _ }
  nonneg := fun x => (rho0 d).nonneg (-x)
  mass := by
    change ∫ x, (rho0 d).toFun (-x) = 1
    rw [integral_neg_eq_self (fun x => (rho0 d).toFun x)]; exact (rho0 d).mass

theorem smoothed_ref (ε : Scale) (g : Distribution d) (x : Space d) : smoothed (refDen d) ε g x = avg g ε.1 x := by
  rw [Gbd.avg_eq]
  unfold smoothed
  congr 1
  refine TestFunction.ext fun y => ?_
  rw [Gbd.tst_apply ε.2]
  change (ε.1 ^ d)⁻¹ * (rho0 d).toFun (-(ε.1⁻¹ • (x - y))) = _
  rw [← smul_neg, neg_sub]

theorem avg_neg (g : Distribution d) (r : ℝ) (x : Space d) : avg (-g) r x = -avg g r x := by
  rw [Gbd.avg_eq, Gbd.avg_eq]; rfl

/-! ### Grid points -/

theorem exists_grid (x : Space d) (m : ℕ) : ∃ k : Fin d → ℤ, x ∈ cbox (latPt ((2 : ℝ)⁻¹ ^ m) k) (2⁻¹ ^ m) ∧ ∀ R : ℕ, ‖x‖ ≤ R → k ∈ box d (R + 1) m := by
  have hr : (0 : ℝ) < 2⁻¹ ^ m := by positivity
  have h2 : (2 : ℝ)⁻¹ ^ m * 2 ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  refine ⟨fun i => ⌊x i * 2 ^ m⌋, fun i => ?_, fun R hR => mem_box.2 fun i => ?_⟩
  · rw [latPt_apply]
    have h3 := Int.floor_le (x i * 2 ^ m)
    have h4 := Int.lt_floor_add_one (x i * 2 ^ m)
    have e : x i - 2⁻¹ ^ m * (⌊x i * 2 ^ m⌋ : ℝ) = 2⁻¹ ^ m * (x i * 2 ^ m - ⌊x i * 2 ^ m⌋) := by linear_combination (-x i) * h2
    rw [e, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 ⟨by linarith, by linarith⟩)
  · have h3 := Int.floor_le (x i * 2 ^ m)
    have h4 := Int.lt_floor_add_one (x i * 2 ^ m)
    have h5 : |x i * 2 ^ m| ≤ R * 2 ^ m := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le x i).trans hR) (by positivity)
    have h6 := abs_le.1 h5
    push_cast
    rw [abs_le]
    constructor <;> nlinarith [h6.1, h6.2]

theorem norm_sub_le_of_mem {c x : Space d} {r : ℝ} (h : x ∈ cbox c r) : ‖x - c‖ ≤ d * r := by
  calc ‖x - c‖ ≤ ∑ i, ‖(x - c) i‖ := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ ∑ _i : Fin d, r := Finset.sum_le_sum fun i _ => h i
    _ = d * r := by simp

/-! ### A path costs at least one crossing -/

theorem cross_le_len {M : ExtMetric (Space d)} (hM : Reg M) {γ : ℝ → Space d} {a b t : ℝ} (hγ : M.IsCurve γ a b) (hl : M.len γ a b ≠ ∞) (ht : t ∈ Icc a b) {c : Space d} {r : ℝ} (hr : 0 < r)
    (h1 : γ t ∈ cbox c (r * 2)) (h2 : γ a ∉ obox c (r * 3) ∨ γ b ∉ obox c (r * 3)) : shCross M c r 2 3 ≤ M.len γ a b := by
  have e1 : M.len γ a t ≤ M.len γ a b := by rw [← M.len_add γ ht.1 ht.2]; exact le_self_add
  have e2 : M.len γ t b ≤ M.len γ a b := by rw [← M.len_add γ ht.1 ht.2]; exact le_add_self
  rcases h2 with h2 | h2
  · obtain ⟨s, u, hs, hsu, hu, H⟩ := exists_shCrossing' (z := c) hM (⟨ht.1, hγ.2.mono (Icc_subset_Icc le_rfl ht.2)⟩ : M.IsCurve γ a t) (ne_top_of_le_ne_top hl e1) hr two_pos (by norm_num) h2 h1
    have h3 := H.reverse.cross_le
    rw [M.len_reverse _ hsu] at h3
    exact (h3.trans (eVariationOn.mono _ (Icc_subset_Icc hs hu))).trans e1
  · obtain ⟨s, u, hs, hsu, hu, H⟩ := exists_shCrossing (z := c) hM (⟨ht.2, hγ.2.mono (Icc_subset_Icc ht.1 le_rfl)⟩ : M.IsCurve γ t b) (ne_top_of_le_ne_top hl e2) hr two_pos (by norm_num) h1 h2
    exact (H.cross_le.trans (eVariationOn.mono _ (Icc_subset_Icc hs hu))).trans e2

/-- For large `m` the path passes through a shell of size `2^{-m}` around every grid point near `x = γ(t)`. -/
theorem eventually_cross_le {M : ExtMetric (Space d)} (hM : Reg M) {γ : ℝ → Space d} {a b t : ℝ} (hγ : M.IsCurve γ a b) (hl : M.len γ a b ≠ ∞) (hne : γ a ≠ γ b) (ht : t ∈ Icc a b) :
    ∀ᶠ m : ℕ in atTop, ∀ c : Space d, γ t ∈ cbox c (2⁻¹ ^ m) → shCross M c (2⁻¹ ^ m) 2 3 ≤ M.len γ a b := by
  have key : ∀ w : Space d, w ≠ γ t → ∀ᶠ m : ℕ in atTop, ∀ c : Space d, γ t ∈ cbox c ((2 : ℝ)⁻¹ ^ m) → w ∉ obox c (2⁻¹ ^ m * 3) := fun w hw => by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ γ t i := by
      by_contra h; push Not at h; exact hw (PiLp.ext h)
    have h0 : 0 < |w i - γ t i| := abs_pos.2 (sub_ne_zero.2 hi)
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m * 4) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_const 4
    filter_upwards [h1.eventually_lt_const h0] with m hm c hc hwc
    have h2 := abs_sub_le (w i) (c i) (γ t i)
    have h3 := hc i
    have h4 := hwc i
    rw [abs_sub_comm] at h3
    linarith
  have hr : ∀ m : ℕ, (0 : ℝ) < 2⁻¹ ^ m := fun m => by positivity
  by_cases hat : γ a = γ t
  · filter_upwards [key (γ b) fun e => hne (hat.trans e.symm)] with m hm c hc
    exact cross_le_len hM hγ hl ht (hr m) (fun i => (hc i).trans (by linarith [hr m])) (.inr (hm c hc))
  · filter_upwards [key (γ a) hat] with m hm c hc
    exact cross_le_len hM hγ hl ht (hr m) (fun i => (hc i).trans (by linarith [hr m])) (.inl (hm c hc))

/-! ### The slope along a path of finite length -/

/-- From the averages at the scales `2^{-m}` at nearby points to the lower slope. -/
theorem slope_ge_of_avg {ρ : SmoothDensity d} {h : Distribution d} (hc : Me.Close ρ (refDen d) h) {x : Space d} {q : ℝ}
    (H : ∀ κ : ℝ, 0 < κ → ∃ Λ : ℝ, ∀ᶠ m : ℕ in atTop, ∃ y : Space d, x ∈ cbox y (2⁻¹ ^ m) ∧ -(q + κ) * (m * Real.log 2) - Λ ≤ avg h (2⁻¹ ^ m) y) : ((-q : ℝ) : EReal) ≤ slope ρ h x := by
  have hℓ : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_forall_lt fun y hy => ?_
  obtain ⟨β, hβ1, hβ2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hβ : β < -q := EReal.coe_lt_coe_iff.1 hβ2
  refine hβ1.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  obtain ⟨κ, hκ, rfl⟩ : ∃ κ : ℝ, 0 < κ ∧ β = -q - 3 * κ := ⟨(-q - β) / 3, by linarith, by ring⟩
  obtain ⟨Λ, hΛ⟩ := H κ hκ
  obtain ⟨e, he, hE⟩ := hc ‖x‖ 2⁻¹ (max d 1) (by norm_num)
  have h1 : ∀ᶠ m : ℕ in atTop, Λ + |q + 3 * κ| * Real.log 2 ≤ κ * Real.log 2 * m :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hκ hℓ)).eventually_ge_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 (((hΛ.and (he.eventually_lt_const (mul_pos hκ hℓ))).and h1).and (eventually_gt_atTop 0))
  have h2 : ∀ᶠ ε : Scale in smallScales, ε.1 < 2⁻¹ ^ M := tendsto_comap.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2⁻¹ ^ M))
  filter_upwards [h2] with ε hε
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one ε.2 (hε.le.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hMm : M ≤ m := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)).1 (hm1.trans hε)
    omega
  obtain ⟨⟨⟨⟨y, hxy, hy⟩, h3⟩, h4⟩, hm0⟩ := hM m hMm
  have hr : (0 : ℝ) < 2⁻¹ ^ m := by positivity
  have hm0' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have h5 : (2 : ℝ)⁻¹ ^ m ≤ max (d : ℝ) 1 * 2⁻¹ ^ m := le_mul_of_one_le_left hr.le (le_max_right _ _)
  have h6 := hE m ε ⟨2⁻¹ ^ m, hr⟩ x y le_rfl ((norm_sub_le_of_mem hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    ⟨by rw [← pow_succ']; exact hm1.le, hm2.trans h5⟩ ⟨by linarith, h5⟩
  rw [smoothed_ref] at h6
  have h7 := (abs_le.1 h6).1
  rw [div_lt_iff₀ hm0'] at h3
  -- `log(1/ε)` lies between `m log 2` and `(m+1) log 2`
  have l1 : m * Real.log 2 ≤ Real.log (1 / ε.1) := by
    have := Real.log_le_log ε.2 hm2
    rw [Real.log_pow, Real.log_inv] at this
    rw [one_div, Real.log_inv]; linarith
  have l2 : Real.log (1 / ε.1) ≤ m * Real.log 2 + Real.log 2 := by
    have := Real.log_le_log (by positivity) hm1.le
    rw [Real.log_pow, Real.log_inv] at this
    push_cast at this
    rw [one_div, Real.log_inv]; linarith
  have hL : 0 < Real.log (1 / ε.1) := (mul_pos hm0' hℓ).trans_le l1
  rw [EReal.coe_le_coe_iff, le_div_iff₀ hL]
  set L := Real.log (1 / ε.1)
  have h8 : -(|q + 3 * κ| * Real.log 2) ≤ (q + 3 * κ) * (L - m * Real.log 2) := by
    have := abs_mul (q + 3 * κ) (L - m * Real.log 2)
    have h9 := neg_abs_le ((q + 3 * κ) * (L - m * Real.log 2))
    have h10 : |L - m * Real.log 2| ≤ Real.log 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h11 := mul_le_mul_of_nonneg_left h10 (abs_nonneg (q + 3 * κ))
    linarith
  change -(q + κ) * (m * Real.log 2) - Λ ≤ avg h (2⁻¹ ^ m) y at hy
  change -(e m) ≤ smoothed ρ ε h x - avg h (2⁻¹ ^ m) y at h7
  nlinarith

/-- **Along a path of finite length for the metric of `-h` the lower slope of `h` is at least `-q`.** -/
theorem slope_ge {ξ q : ℝ} (hξ : 0 < ξ) {σ : PinDensity (Space d)} {D : Distribution d → LSCMetric (Space d)} {ρ : SmoothDensity d} {h : Distribution d} (hc : Me.Close ρ (refDen d) h)
    (hM : Reg (nrm ξ σ D (-h)).toExtMetric)
    (hlow : ∀ n R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ k ∈ box d R m, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ (1 / ((n : ℝ) + 1))) ≤ ratio ξ q σ D (latPt ((2 : ℝ)⁻¹ ^ m) k) (2⁻¹ ^ m) 2 3 (-h))
    {γ : ℝ → Space d} {a b t : ℝ} (hγ : (nrm ξ σ D (-h)).toExtMetric.IsCurve γ a b) (hl : (nrm ξ σ D (-h)).toExtMetric.len γ a b ≠ ∞) (hne : γ a ≠ γ b) (ht : t ∈ Icc a b) :
    ((-q : ℝ) : EReal) ≤ slope ρ h (γ t) := by
  refine slope_ge_of_avg hc fun κ hκ => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mul_pos hξ hκ)
  obtain ⟨R, hR⟩ := exists_nat_ge ‖γ t‖
  set ℓ := ((nrm ξ σ D (-h)).toExtMetric.len γ a b).toReal + 1 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  refine ⟨Real.log ℓ / ξ, ?_⟩
  filter_upwards [hlow n (R + 1), eventually_cross_le hM hγ hl hne ht] with m h1 h2
  obtain ⟨k, hk, hkR⟩ := exists_grid (γ t) m
  refine ⟨_, hk, ?_⟩
  set c := latPt ((2 : ℝ)⁻¹ ^ m) k
  have hr : (0 : ℝ) < 2⁻¹ ^ m := by positivity
  have hu := unit_pos hr ξ q (-h) c
  have h3 := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hu).ne') (Or.inl ENNReal.ofReal_ne_top)).1 (h1 k (hkR R hR))
  have h4 := h3.trans (h2 c hk)
  rw [← ENNReal.ofReal_mul (by positivity)] at h4
  have h5 : (2⁻¹ ^ m) ^ (1 / ((n : ℝ) + 1)) * unit ξ q (-h) (2⁻¹ ^ m) c ≤ ℓ :=
    ((ENNReal.ofReal_le_iff_le_toReal hl).1 h4).trans (by rw [hℓ]; linarith)
  have h6 := Real.log_le_log (by positivity) h5
  have hlogr : Real.log ((2 : ℝ)⁻¹ ^ m) = -(m * Real.log 2) := by rw [Real.log_pow, Real.log_inv]; ring
  rw [Real.log_mul (by positivity) hu.ne', StrongConfluence.Nrm.unit, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hr, Real.log_rpow hr, Real.log_exp, avg_neg, hlogr] at h6
  have hm : 0 ≤ (m : ℝ) * Real.log 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_right hn.le hm
  have h8 : Real.log ℓ / ξ * ξ = Real.log ℓ := div_mul_cancel₀ _ hξ.ne'
  refine le_of_mul_le_mul_right ?_ hξ
  nlinarith

end ThickPoints.Vb
