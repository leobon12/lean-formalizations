import PositiveQMetric.Field.WhiteNoise
import HigherDimLQGMetric.Field.Bump

/-!
# The compactly supported mollifier in (2.7)

This is the paper's arbitrary `ρ`, not the Fourier-derived `convKernel` of HigherDimLQGMetric.
Pairing with a compactly supported smooth translate makes sense for every distribution, with no
limit, arbitrary extension, or fallback value.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set TopologicalSpace

namespace PositiveQMetric

/-- The real smooth compactly supported tests on Euclidean space, reused verbatim. -/
abbrev Test (d : ℕ) := HigherDimLQGMetric.TestRd d

/-- The actual continuous dual of the test-function space, with its cylinder sigma algebra. -/
abbrev Distribution (d : ℕ) := HigherDimLQGMetric.DistRd d

/-- The nonnegative radial unit-integral test function fixed before (2.7). -/
abbrev Mollifier (d : ℕ) := {ρ : Test d //
  (∀ x, 0 ≤ ρ x) ∧ (∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y) ∧ ∫ x, ρ x = 1}

/-- The literal scaled kernel `ρ_ε(x) = ε^{-d} ρ(x/ε)`, with positive `ε`. -/
def mollifierAt {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x : Space d) : ℝ :=
  (ε.1 ^ d)⁻¹ * ρ.1 (ε.1⁻¹ • x)

/-- The test `y ↦ ρ_ε(x-y)` used to pair a distribution with the mollifier. -/
def mollifierTest {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x : Space d) : Test d where
  toFun y := mollifierAt ρ ε (x - y)
  contDiff' := contDiff_const.mul (ρ.1.contDiff.comp
    ((contDiff_const.sub contDiff_id).const_smul _))
  hasCompactSupport' := by
    have hs := ρ.1.hasCompactSupport.comp_homeomorph
      ((Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero ε.1⁻¹ (inv_ne_zero ε.2.ne')))
    exact hs.mul_left
  tsupport_subset' := subset_univ _

/-- The convolution `h * ρ_ε`, defined by its distributional pairing. -/
def mollify {d : ℕ} (ρ : Mollifier d) (ε : Scale) (h : Distribution d) (x : Space d) : ℝ :=
  h (mollifierTest ρ ε x)

theorem mollifierTest_apply {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x y : Space d) :
    mollifierTest ρ ε x y = (ε.1 ^ d)⁻¹ * ρ.1 (ε.1⁻¹ • (x - y)) := rfl

/-- The polynomial and real-power normalizations agree on the source carrier. -/
theorem mollifierAt_eq_rpow {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x : Space d) :
    mollifierAt ρ ε x = ε.1 ^ (-(d : ℝ)) * ρ.1 (ε.1⁻¹ • x) := by
  rw [Real.rpow_neg ε.2.le, Real.rpow_natCast]
  rfl

theorem mollifierTest_nonneg {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x y : Space d) :
    0 ≤ mollifierTest ρ ε x y :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg ε.2.le _)) (ρ.2.1 _)

/-- Unit mass, including the translation and reflection appearing in convolution. -/
theorem integral_mollifierTest {d : ℕ} (ρ : Mollifier d) (ε : Scale) (x : Space d) :
    ∫ y, mollifierTest ρ ε x y = 1 := by
  simp only [mollifierTest_apply]
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun y => ρ.1 (ε.1⁻¹ • y)) volume x,
    Measure.integral_comp_smul_of_nonneg volume (fun y => ρ.1 y) ε.1⁻¹
      (hR := inv_nonneg.mpr ε.2.le)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, smul_eq_mul,
    ρ.2.2.2, mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ ε.2.ne')

/-- Translation is continuous in the actual test-function topology. The fixed-support family
lemma is reused from the library; compact support is allowed to grow locally in the center. -/
theorem continuous_mollifierTest {d : ℕ} (ρ : Mollifier d) (ε : Scale) :
    Continuous (mollifierTest ρ ε) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let g := mollifierTest ρ ε (0 : Space d)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    g.hasCompactSupport.isCompact.isBounded
  let S := Metric.closedBall x₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Compacts (Space d) :=
    ⟨Metric.closedBall 0 (‖x₀‖ + max R 0 + 2), isCompact_closedBall _ _⟩
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => g (y + -(x : Space d))) :=
    fun x => g.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ x : S, ∀ y ∉ (K : Set (Space d)), g (y + -(x : Space d)) = 0 := by
    intro x y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hg : ‖y + -(x : Space d)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have hx : ‖(x : Space d) - x₀‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp x.2
    have hy' : ‖x₀‖ + max R 0 + 2 < ‖y‖ := by simpa [K] using hy
    have htri : ‖y‖ ≤ ‖y + -(x : Space d)‖ + ‖(x : Space d) - x₀‖ + ‖x₀‖ := by
      calc ‖y‖ = ‖(y + -(x : Space d)) + ((x : Space d) - x₀) + x₀‖ := by
            congr 1; abel
        _ ≤ _ := norm_add₃_le
    linarith [le_max_left R 0]
  have hD : ∀ i : ℕ, Continuous fun p : S × Space d =>
      iteratedFDeriv ℝ i (fun y => g (y + -(p.1 : Space d))) p.2 := by
    intro i
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (g.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add (continuous_subtype_val.comp continuous_fst).neg)
  have hc := HigherDimLQGMetric.continuous_testFamK K
    (fun (x : S) y => g (y + -(x : Space d))) hs hK hD
  have he : (fun x : S => mollifierTest ρ ε (x : Space d)) =
      HigherDimLQGMetric.ofSuppRd K ∘ HigherDimLQGMetric.testFamK K _ hs hK := by
    funext x
    apply TestFunction.ext
    intro y
    change mollifierAt ρ ε ((x : Space d) - y) = mollifierAt ρ ε (0 - (y + -(x : Space d)))
    congr 1
    abel
  have hlocal : Continuous fun x : S => mollifierTest ρ ε (x : Space d) := by
    rw [he]
    exact (HigherDimLQGMetric.ofSuppRd K).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.mpr hlocal).continuousAt
    (Metric.closedBall_mem_nhds _ one_pos)

/-- Every distribution has a continuous compact-kernel mollification. -/
theorem continuous_mollify {d : ℕ} (ρ : Mollifier d) (ε : Scale) (h : Distribution d) :
    Continuous (mollify ρ ε h) := h.continuous.comp (continuous_mollifierTest ρ ε)

/-- The compact-kernel mollification is jointly measurable in the field and the center. -/
theorem measurable_mollify {d : ℕ} (ρ : Mollifier d) (ε : Scale) :
    Measurable fun p : Distribution d × Space d => mollify ρ ε p.1 p.2 := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : Space d) (h : Distribution d) => mollify ρ ε h x)
    (fun h => continuous_mollify ρ ε h)
    (fun x => HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ ε x))
  exact hm.comp measurable_swap

/-- A continuous-map value with the source formula at every point; no continuity test/fallback. -/
def mollifiedField {d : ℕ} (ρ : Mollifier d) (ε : Scale) (h : Distribution d) : C(Space d, ℝ) :=
  ⟨mollify ρ ε h, continuous_mollify ρ ε h⟩

theorem measurable_mollifiedField {d : ℕ} (ρ : Mollifier d) (ε : Scale) :
    Measurable (mollifiedField ρ ε) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact HigherDimLQGMetric.measurable_distOn_apply (mollifierTest ρ ε x)

end PositiveQMetric
