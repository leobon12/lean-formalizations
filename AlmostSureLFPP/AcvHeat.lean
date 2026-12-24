import AlmostSureLFPP.SkelB6

/-!
# Step HEATF: the heat convolution of a bounded continuous function

`main_b : Skel.StHeatF`. With `w = z + εu` one has `(f ∗ p_{ε²/2})(x) = ∫ p_{1/2}(u) f(x + εu) du`. The right side `heatExt f (t, x)` is defined and continuous for all real `t`, and it is `f(x)` for `t = 0`.
So `t ↦ heatExt f (t, ·)` is a continuous map from `ℝ` to `C(ℝ²)`, and the value at `t = 0` is the limit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open scoped BoundedContinuousFunction

namespace AlmostSureLFPP.Acv

/-- `∫ p_{1/2}(u) f(x + tu) du` -/
def heatExt (f : Space 2 →ᵇ ℝ) (p : ℝ × Space 2) : ℝ := ∫ u : ℂ, LQGMetric.heatKernel (1 / 2) 0 u * f (p.2 + p.1 • planeIso u)

theorem continuous_heatKernel_right (s : ℝ) (z : ℂ) : Continuous (LQGMetric.heatKernel s z) := by
  unfold LQGMetric.heatKernel; fun_prop

theorem continuous_heatExt (f : Space 2 →ᵇ ℝ) : Continuous (heatExt f) := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have h0 : ∀ u : ℂ, 0 ≤ LQGMetric.heatKernel (1 / 2) 0 u := fun u => by unfold LQGMetric.heatKernel; positivity
  refine continuous_of_dominated (bound := fun u => LQGMetric.heatKernel (1 / 2) 0 u * ‖f‖) (fun p => ?_) (fun p => ae_of_all _ fun u => ?_)
    ((LQGMetric.integrable_heatKernel _ hs 0).mul_const _) (ae_of_all _ fun u => ?_)
  · exact ((continuous_heatKernel_right _ _).mul (f.continuous.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (h0 u)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (h0 u)
  · exact continuous_const.mul (f.continuous.comp (by fun_prop))

theorem heatExt_zero (f : Space 2 →ᵇ ℝ) (x : Space 2) : heatExt f (0, x) = f x := by
  simp only [heatExt, zero_smul, add_zero]
  rw [integral_mul_const, LQGMetric.integral_heatKernel _ (by norm_num), one_mul]

theorem heatExt_eq (f : Space 2 →ᵇ ℝ) (ε : Scale) (x : Space 2) : heatExt f (ε.1, x) = heatConv ε f x := by
  have hε : 0 < ε.1 := ε.2
  set z : ℂ := planeIso.symm x with hz
  set F : ℂ → ℝ := fun w => LQGMetric.heatKernel (ε.1 ^ 2 / 2) z w * f (planeIso w) with hF
  have h1 : heatConv ε f x = ∫ w, F (z + w) := (integral_add_left_eq_self F z).symm
  have h2 := Measure.integral_comp_smul (volume : Measure ℂ) (fun w => F (z + w)) ε.1
  rw [Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul] at h2
  have h3 : ∫ w, F (z + w) = ε.1 ^ 2 * ∫ u : ℂ, F (z + ε.1 • u) := by
    rw [h2]; field_simp
  rw [h1, h3, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have h4 : planeIso (z + ε.1 • u) = x + ε.1 • planeIso u := by rw [map_add, map_smul, hz, planeIso.apply_symm_apply]
  have h5 : ε.1 ^ 2 * LQGMetric.heatKernel (ε.1 ^ 2 / 2) z (z + ε.1 • u) = LQGMetric.heatKernel (1 / 2) 0 u := by
    unfold LQGMetric.heatKernel
    have e1 : ‖z - (z + ε.1 • u)‖ = ε.1 * ‖u‖ := by rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    have e2 : -(ε.1 * ‖u‖) ^ 2 / (2 * (ε.1 ^ 2 / 2)) = -‖(0 : ℂ) - u‖ ^ 2 / (2 * (1 / 2)) := by rw [zero_sub, norm_neg]; field_simp
    rw [e1, e2, ← mul_assoc]
    congr 1
    field_simp
  simp only [hF]
  rw [h4, ← mul_assoc, h5]

/-- **HEATF** -/
theorem main_b : Skel.StHeatF := by
  intro f
  let G : C(ℝ × Space 2, ℝ) := ⟨heatExt f, continuous_heatExt f⟩
  refine ⟨fun ε => G.curry ε.1, fun ε x => heatExt_eq f ε x, ?_⟩
  have h0 : G.curry 0 = f.toContinuousMap := ContinuousMap.ext fun x => heatExt_zero f x
  rw [← h0]
  exact (G.curry.continuous.tendsto 0).comp tendsto_comap

end AlmostSureLFPP.Acv
