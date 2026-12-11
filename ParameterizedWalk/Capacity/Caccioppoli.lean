import ParameterizedWalk.Capacity.WeakC1

/-!
# Caccioppoli estimates for `-Δu + λ u µ = 0`, `0 ≤ u ≤ 1` (packet PW2-C1)

Let `u ∈ C¹(W)` with `0 ≤ u ≤ 1` on `W`, `µ ≥ 0`, `λ ≥ 0`, and `∫_W ⟨∇u, ∇ψ⟩ + λ ∫ u ψ dµ = 0` for every `ψ ∈ C¹_c(W)`
(the Feynman–Kac equation, extended to `C¹_c` by `IsWeakSolution.of_contDiff_one`). For `χ ∈ C_c^∞(W)`:

* `caccioppoli_gradient`: `∫_W χ² |∇u|² ≤ 4 ∫ |∇χ|²` (test `χ² u`);
* `caccioppoli_mass`: `λ ∫ u χ² dµ ≤ 4 ∫ |∇χ|²` (test `χ²`).

Both use only the pointwise inequality `2ab ≤ a²/2 + 2b²`. The second is the uniform mass bound behind `µ(N) = 0`
(step (Z) of bridge B1): the Riesz measures `λ u_λ µ` of the Feynman–Kac functions have locally bounded mass.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Integrability of a function continuous on a compact set of finite measure and vanishing off it. -/
theorem integrable_of_continuousOn_of_support {ρ : Measure (Euc d)} {K : Set (Euc d)} (hK : IsCompact K)
    (hρK : ρ K ≠ ⊤) {F : Euc d → ℝ} (hF : ContinuousOn F K) (hFK : ∀ x ∉ K, F x = 0) : Integrable F ρ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF
  have hon : IntegrableOn F K ρ := by
    refine Measure.integrableOn_of_bounded (M := M) hρK
      (aestronglyMeasurable_of_continuousOn_of_support hK hF hFK) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hM x hx
  exact hon.integrable_of_forall_notMem_eq_zero hFK

/-- A product `χ u` with `χ ∈ C¹` supported in the open set `W` and `u ∈ C¹(W)` is globally `C¹`. -/
theorem contDiff_mul_of_tsupport_subset {W : Set (Euc d)} (hW : IsOpen W) {χ u : Euc d → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχW : tsupport χ ⊆ W) (hu : ContDiffOn ℝ 1 u W) :
    ContDiff ℝ 1 fun x => χ x * u x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ W
  · exact hχ.contDiffAt.mul (hu.contDiffAt (hW.mem_nhds hx))
  · have hxs : x ∉ tsupport χ := fun h => hx (hχW h)
    have hzero : (fun y => χ y * u y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

theorem tsupport_mul_subset_of_left {χ u : Euc d → ℝ} : tsupport (fun x => χ x * u x) ⊆ tsupport χ :=
  tsupport_mul_subset_left

/-- The gradient of `χ u` on `W`. -/
theorem gradient_mul_of_mem {W : Set (Euc d)} (hW : IsOpen W) {χ u : Euc d → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hu : ContDiffOn ℝ 1 u W) {x : Euc d} (hx : x ∈ W) :
    gradient (fun y => χ y * u y) x = χ x • gradient u x + u x • gradient χ x := by
  have hχd : HasFDerivAt χ (fderiv ℝ χ x) x := (hχ.differentiable one_ne_zero x).hasFDerivAt
  have hud : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hf : fderiv ℝ (fun y => χ y * u y) x = χ x • fderiv ℝ u x + u x • fderiv ℝ χ x := (hχd.mul hud).fderiv
  rw [gradient, hf, map_add, map_smul, map_smul]
  rfl

/-! ### The estimates -/

section Caccioppoli

variable {W : Set (Euc d)} {μ : Measure (Euc d)} {lam : ℝ} {u χ : Euc d → ℝ}

/-- `AM-GM` in the form used twice below: `|2 a b⟨p, q⟩| ≤ a²|p|²/2 + 2 b²|q|²`. -/
theorem abs_two_mul_inner_le (a b : ℝ) (p q : Euc d) :
    |2 * a * b * ⟪p, q⟫_ℝ| ≤ a ^ 2 * ‖p‖ ^ 2 / 2 + 2 * (b ^ 2 * ‖q‖ ^ 2) := by
  have h1 : |⟪p, q⟫_ℝ| ≤ ‖p‖ * ‖q‖ := abs_real_inner_le_norm p q
  have h2 : |2 * a * b * ⟪p, q⟫_ℝ| ≤ 2 * (|a| * ‖p‖) * (|b| * ‖q‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * |a| * |b|)
    nlinarith [abs_nonneg a, abs_nonneg b]
  have h3 : 2 * (|a| * ‖p‖) * (|b| * ‖q‖) ≤ (|a| * ‖p‖) ^ 2 / 2 + 2 * (|b| * ‖q‖) ^ 2 := by
    nlinarith [sq_nonneg (|a| * ‖p‖ / 2 - |b| * ‖q‖)]
  calc |2 * a * b * ⟪p, q⟫_ℝ| ≤ (|a| * ‖p‖) ^ 2 / 2 + 2 * (|b| * ‖q‖) ^ 2 := h2.trans h3
    _ = a ^ 2 * ‖p‖ ^ 2 / 2 + 2 * (b ^ 2 * ‖q‖ ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]

variable (hW : IsOpen W) (hu1 : ContDiffOn ℝ 1 u W) (hu0 : ∀ x ∈ W, 0 ≤ u x) (hu1' : ∀ x ∈ W, u x ≤ 1)
  (hlam : 0 ≤ lam)
  (hweak : ∀ ψ : Euc d → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
    (∫ x in W, ⟪gradient u x, gradient ψ x⟫_ℝ) + lam * ∫ x, u x * ψ x ∂μ = 0)
  (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W)
include hW hu1 hu0 hu1' hlam hweak hχ hχc hχW

/-- **Caccioppoli's inequality**: `∫_W χ² |∇u|² ≤ 4 ∫ |∇χ|²`. -/
theorem caccioppoli_gradient :
    ∫ x in W, χ x ^ 2 * ‖gradient u x‖ ^ 2 ≤ 4 * ∫ x, ‖gradient χ x‖ ^ 2 := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  set K := tsupport χ
  have hK : IsCompact K := hχc
  have hρK : (volume.restrict W) K ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt (hK.measure_lt_top (μ := volume))).ne
  have hcgu : ContinuousOn (gradient u) K :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
      ((hu1.continuousOn_fderiv_of_isOpen hW le_rfl).mono hχW)
  have hcgχ : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hχ1.continuous_fderiv one_ne_zero)
  have hcu : ContinuousOn u K := hu1.continuousOn.mono hχW
  have hgχK : ∀ x ∉ K, gradient χ x = 0 := fun x hx => gradient_eq_zero_of_notMem_tsupport hx
  have hχK : ∀ x ∉ K, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  -- the test function `χ² u`
  set c : Euc d → ℝ := fun x => χ x * χ x with hc
  have hc1 : ContDiff ℝ 1 c := hχ1.mul hχ1
  have hcW : tsupport c ⊆ W := (tsupport_mul_subset_left).trans hχW
  have hψ1 : ContDiff ℝ 1 fun x => c x * u x := contDiff_mul_of_tsupport_subset hW hc1 hcW hu1
  have hψc : HasCompactSupport fun x => c x * u x := (hχc.mul_right (f' := χ)).mul_right
  have hψW : tsupport (fun x => c x * u x) ⊆ W := (tsupport_mul_subset_left).trans hcW
  have hgc : ∀ x, gradient c x = (2 * χ x) • gradient χ x := fun x => by
    have hχd : HasFDerivAt χ (fderiv ℝ χ x) x := (hχ1.differentiable one_ne_zero x).hasFDerivAt
    have hf : fderiv ℝ c x = χ x • fderiv ℝ χ x + χ x • fderiv ℝ χ x := (hχd.mul hχd).fderiv
    rw [gradient, hf, map_add, map_smul, two_mul, add_smul]
    rfl
  have hgψ : ∀ x ∈ W, ⟪gradient u x, gradient (fun y => c y * u y) x⟫_ℝ =
      χ x ^ 2 * ‖gradient u x‖ ^ 2 + 2 * u x * χ x * ⟪gradient u x, gradient χ x⟫_ℝ := by
    intro x hx
    rw [gradient_mul_of_mem hW hc1 hu1 hx, hgc]
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hc]
    ring
  have hw := hweak _ hψ1 hψc hψW
  rw [setIntegral_congr_fun hW.measurableSet hgψ] at hw
  -- integrability
  have hiI : Integrable (fun x => χ x ^ 2 * ‖gradient u x‖ ^ 2) (volume.restrict W) :=
    integrable_of_continuousOn_of_support hK hρK
      ((hχ.continuous.pow 2).continuousOn.mul (hcgu.norm.pow 2)) fun x hx => by rw [hχK x hx]; ring
  have hiJ : Integrable (fun x => 2 * u x * χ x * ⟪gradient u x, gradient χ x⟫_ℝ) (volume.restrict W) :=
    integrable_of_continuousOn_of_support hK hρK
      (((continuousOn_const.mul hcu).mul hχ.continuous.continuousOn).mul (hcgu.inner hcgχ.continuousOn))
      fun x hx => by rw [hχK x hx]; ring
  have hiQ : Integrable (fun x => u x ^ 2 * ‖gradient χ x‖ ^ 2) (volume.restrict W) :=
    integrable_of_continuousOn_of_support hK hρK ((hcu.pow 2).mul (hcgχ.norm.pow 2).continuousOn)
      fun x hx => by rw [hgχK x hx]; simp
  rw [integral_add hiI hiJ] at hw
  -- the zeroth-order term is nonnegative
  have hP : 0 ≤ lam * ∫ x, u x * (c x * u x) ∂μ :=
    mul_nonneg hlam (integral_nonneg fun x => by
      have : u x * (c x * u x) = (χ x * u x) ^ 2 := by simp only [hc]; ring
      rw [this]
      positivity)
  set I := ∫ x in W, χ x ^ 2 * ‖gradient u x‖ ^ 2
  set J := ∫ x in W, 2 * u x * χ x * ⟪gradient u x, gradient χ x⟫_ℝ
  have hJ : -J ≤ I / 2 + 2 * ∫ x in W, u x ^ 2 * ‖gradient χ x‖ ^ 2 := by
    have h1 : -J ≤ ∫ x in W, |2 * u x * χ x * ⟪gradient u x, gradient χ x⟫_ℝ| := by
      rw [← integral_neg]
      exact integral_mono hiJ.neg hiJ.abs fun x => neg_le_abs _
    refine h1.trans ?_
    have h2 : ∫ x in W, |2 * u x * χ x * ⟪gradient u x, gradient χ x⟫_ℝ| ≤
        ∫ x in W, (χ x ^ 2 * ‖gradient u x‖ ^ 2 / 2 + 2 * (u x ^ 2 * ‖gradient χ x‖ ^ 2)) := by
      refine integral_mono hiJ.abs ((hiI.div_const 2).add (hiQ.const_mul 2)) fun x => ?_
      have := abs_two_mul_inner_le (χ x) (u x) (gradient u x) (gradient χ x)
      calc |2 * u x * χ x * ⟪gradient u x, gradient χ x⟫_ℝ| = |2 * χ x * u x * ⟪gradient u x, gradient χ x⟫_ℝ| := by
            ring_nf
        _ ≤ _ := this
    refine h2.trans (le_of_eq ?_)
    rw [integral_add (hiI.div_const 2) (hiQ.const_mul 2), integral_div, integral_const_mul]
  have hQ : ∫ x in W, u x ^ 2 * ‖gradient χ x‖ ^ 2 ≤ ∫ x, ‖gradient χ x‖ ^ 2 := by
    have hiχ : Integrable fun x => ‖gradient χ x‖ ^ 2 :=
      (hcgχ.norm.pow 2).integrable_of_hasCompactSupport
        ((hχc.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp) |>.mono' fun x hx => by
          simp only [Function.mem_support, ne_eq] at hx
          refine subset_tsupport _ ?_
          simp only [Function.mem_support, ne_eq, Function.comp_apply]
          rwa [← (show ‖gradient χ x‖ = ‖fderiv ℝ χ x‖ by simp [gradient])])
    calc ∫ x in W, u x ^ 2 * ‖gradient χ x‖ ^ 2 ≤ ∫ x in W, ‖gradient χ x‖ ^ 2 := by
          refine setIntegral_mono_on hiQ hiχ.integrableOn hW.measurableSet fun x hx => ?_
          have h0 := hu0 x hx
          have h1 := hu1' x hx
          have : u x ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖gradient χ x‖]
      _ ≤ ∫ x, ‖gradient χ x‖ ^ 2 :=
          setIntegral_le_integral hiχ (Eventually.of_forall fun x => by positivity)
  linarith

omit hW hu1 hu0 hu1' hlam hweak hχW in
/-- The integrability of `|∇χ|²` for a test function. -/
theorem integrable_norm_gradient_sq_of_test : Integrable fun x => ‖gradient χ x‖ ^ 2 := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hcgχ : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hχ1.continuous_fderiv one_ne_zero)
  refine (hcgχ.norm.pow 2).integrable_of_hasCompactSupport (hχc.mono' fun x hx => ?_)
  by_contra hmem
  exact hx (by simp [gradient_eq_zero_of_notMem_tsupport hmem])

/-- **The mass bound**: `λ ∫ u χ² dµ ≤ 4 ∫ |∇χ|²`. -/
theorem caccioppoli_mass : lam * ∫ x, u x * χ x ^ 2 ∂μ ≤ 4 * ∫ x, ‖gradient χ x‖ ^ 2 := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  set K := tsupport χ
  have hK : IsCompact K := hχc
  have hρK : (volume.restrict W) K ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt (hK.measure_lt_top (μ := volume))).ne
  have hcgu : ContinuousOn (gradient u) K :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
      ((hu1.continuousOn_fderiv_of_isOpen hW le_rfl).mono hχW)
  have hcgχ : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hχ1.continuous_fderiv one_ne_zero)
  have hgχK : ∀ x ∉ K, gradient χ x = 0 := fun x hx => gradient_eq_zero_of_notMem_tsupport hx
  have hχK : ∀ x ∉ K, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  set c : Euc d → ℝ := fun x => χ x * χ x with hc
  have hc1 : ContDiff ℝ 1 c := hχ1.mul hχ1
  have hcc : HasCompactSupport c := hχc.mul_right
  have hcW : tsupport c ⊆ W := (tsupport_mul_subset_left).trans hχW
  have hgc : ∀ x, gradient c x = (2 * χ x) • gradient χ x := fun x => by
    have hχd : HasFDerivAt χ (fderiv ℝ χ x) x := (hχ1.differentiable one_ne_zero x).hasFDerivAt
    have hf : fderiv ℝ c x = χ x • fderiv ℝ χ x + χ x • fderiv ℝ χ x := (hχd.mul hχd).fderiv
    rw [gradient, hf, map_add, map_smul, two_mul, add_smul]
    rfl
  have hw := hweak c hc1 hcc hcW
  have hgi : ∀ x, ⟪gradient u x, gradient c x⟫_ℝ = 2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ := fun x => by
    rw [hgc, inner_smul_right]; ring
  simp only [hgi] at hw
  have hiJ : Integrable (fun x => 2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ) (volume.restrict W) :=
    integrable_of_continuousOn_of_support hK hρK
      ((continuousOn_const.mul hχ.continuous.continuousOn).mul (hcgu.inner hcgχ.continuousOn))
      fun x hx => by rw [hχK x hx]; ring
  have hiI : Integrable (fun x => χ x ^ 2 * ‖gradient u x‖ ^ 2) (volume.restrict W) :=
    integrable_of_continuousOn_of_support hK hρK
      ((hχ.continuous.pow 2).continuousOn.mul (hcgu.norm.pow 2)) fun x hx => by rw [hχK x hx]; ring
  have hiχ := integrable_norm_gradient_sq_of_test hχ hχc
  have hcac := caccioppoli_gradient hW hu1 hu0 hu1' hlam hweak hχ hχc hχW
  have hmass : lam * ∫ x, u x * χ x ^ 2 ∂μ = -∫ x in W, 2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ := by
    have : ∫ x, u x * c x ∂μ = ∫ x, u x * χ x ^ 2 ∂μ := by
      congr 1; funext x; simp only [hc]; ring
    rw [this] at hw
    linarith
  rw [hmass]
  have h1 : -∫ x in W, 2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ ≤
      ∫ x in W, |2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ| := by
    rw [← integral_neg]
    exact integral_mono hiJ.neg hiJ.abs fun x => neg_le_abs _
  have h2 : ∫ x in W, |2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ| ≤
      ∫ x in W, (χ x ^ 2 * ‖gradient u x‖ ^ 2 / 2 + 2 * ((1 : ℝ) ^ 2 * ‖gradient χ x‖ ^ 2)) := by
    refine integral_mono hiJ.abs ((hiI.div_const 2).add ((hiχ.integrableOn.const_mul 1).const_mul 2 |>.congr
      (Eventually.of_forall fun x => by ring))) fun x => ?_
    have := abs_two_mul_inner_le (χ x) 1 (gradient u x) (gradient χ x)
    calc |2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ| = |2 * χ x * 1 * ⟪gradient u x, gradient χ x⟫_ℝ| := by
          ring_nf
      _ ≤ _ := this
  have h3 : ∫ x in W, (χ x ^ 2 * ‖gradient u x‖ ^ 2 / 2 + 2 * ((1 : ℝ) ^ 2 * ‖gradient χ x‖ ^ 2)) =
      (∫ x in W, χ x ^ 2 * ‖gradient u x‖ ^ 2) / 2 + 2 * ∫ x in W, ‖gradient χ x‖ ^ 2 := by
    rw [integral_add (hiI.div_const 2) ((hiχ.integrableOn.const_mul 1).const_mul 2 |>.congr
      (Eventually.of_forall fun x => by ring)), integral_div]
    congr 1
    rw [← integral_const_mul]
    congr 1; funext x; ring
  have h4 : ∫ x in W, ‖gradient χ x‖ ^ 2 ≤ ∫ x, ‖gradient χ x‖ ^ 2 :=
    setIntegral_le_integral hiχ (Eventually.of_forall fun x => by positivity)
  calc -∫ x in W, 2 * 1 * χ x * ⟪gradient u x, gradient χ x⟫_ℝ
      ≤ (∫ x in W, χ x ^ 2 * ‖gradient u x‖ ^ 2) / 2 + 2 * ∫ x in W, ‖gradient χ x‖ ^ 2 :=
        h1.trans (h2.trans h3.le)
    _ ≤ (4 * ∫ x, ‖gradient χ x‖ ^ 2) / 2 + 2 * ∫ x, ‖gradient χ x‖ ^ 2 := by
        gcongr
    _ = 4 * ∫ x, ‖gradient χ x‖ ^ 2 := by ring

end Caccioppoli

end ParameterizedWalk
