import AlmostSureLFPP.SkelC3
import AlmostSureLFPP.SpcMain
import AlmostSureLFPP.DirShift
import HigherDimLQGMetric.ConvField.Regularize

/-!
# C4, the decomposition of the convolution (statement) and pairings with test functions

`Dec W' o' k ϱ`: in law and up to constants, `h ∗ ϱ_ε`, `ε = 2^{-(w+k)}`, is `W'.cut o' 2^{-w} + V(2^w ·)`, where `V` is one Gaussian field, independent of the world `W'`, with bounded variance and covariances which tend to `0` at infinity. "Up to constants": both sides minus their value at `0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont testAffinePull)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Upc
variable {d : ℕ}

/-- `X - X(0)` -/
def pin0 (X : C(Space d, ℝ)) : C(Space d, ℝ) := X - ContinuousMap.const _ (X 0)

/-- `X(r ·)` -/
def dil (r : ℝ) (X : C(Space d, ℝ)) : C(Space d, ℝ) := X.comp ⟨fun x => r • x, continuous_const_smul r⟩

@[simp] theorem pin0_apply (X : C(Space d, ℝ)) (x : Space d) : pin0 X x = X x - X 0 := rfl
@[simp] theorem dil_apply (r : ℝ) (X : C(Space d, ℝ)) (x : Space d) : dil r X x = X (r • x) := rfl

theorem measurable_eval (x : Space d) : Measurable fun X : C(Space d, ℝ) => X x := ContinuousMap.measurable_iff_eval.1 measurable_id x

theorem measurable_pin0 : Measurable (pin0 (d := d)) := ContinuousMap.measurable_iff_eval.2 fun x => (measurable_eval x).sub (measurable_eval 0)

theorem measurable_dil (r : ℝ) : Measurable (dil (d := d) r) := ContinuousMap.measurable_iff_eval.2 fun x => measurable_eval (r • x)

theorem pin0_add_const (X : C(Space d, ℝ)) (c : ℝ) : pin0 (X + ContinuousMap.const _ c) = pin0 X := by ext x; simp

/-- the micro-noise: bounded variance, covariances which tend to `0` at infinity -/
structure Micro {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (V : Ω → C(Space d, ℝ)) (σ : ℝ) : Prop where
  gauss : IsCGauss P V
  var : ∀ x, ∫ ω, V ω x ^ 2 ∂P ≤ σ ^ 2
  decay : ∀ γ : ℝ, 0 < γ → ∃ A : ℝ, 0 < A ∧ ∀ x y, y ∉ cbox x A → |∫ ω, V ω x * V ω y ∂P| ≤ γ

/-- **the decomposition of the convolution** -/
def Dec [NeZero d] {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} (W' : World (d := d) P') (o' : Option (Mollifier d)) (k : ℝ) (ϱ : Mollifier d) : Prop :=
  ∃ (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₂) (V : Ω₂ → C(Space d, ℝ)) (σ : ℝ), Micro P₂ V σ ∧
    (∀ w : ℝ, 0 ≤ w → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      P.map (fun ω => pin0 (mollifiedField ϱ (dep (w + k)) (h ω))) = (P'.prod P₂).map fun p => pin0 (W'.cut o' (dep w) p.1 + dil ((2 : ℝ) ^ w) (V p.2))) ∧
    (∀ ε, Measurable (W'.cut o' ε)) ∧
    ∀ (φ : Test d) (w : ℕ → ℝ), Tendsto w atTop atTop → TendstoInMeasure P' (fun n ω => ∫ x, φ x * W'.cut o' (dep (w n)) ω x) atTop fun ω => W'.h ω φ

/-! ### Convolutions tend to the distribution -/

theorem testAffinePull_mollifierTest (ϱ : Mollifier d) (ε : Scale) (y : Space d) : testAffinePull 1 y (mollifierTest ϱ ε 0) = mollifierTest ϱ ε y := by
  ext x
  rw [HigherDimLQGMetric.testAffinePull_one_apply, mollifierTest_apply, mollifierTest_apply]
  congr 1
  refine ϱ.2.2.1 _ _ ?_
  rw [norm_smul, norm_smul, zero_sub, norm_neg, norm_sub_rev]

/-- `∫ φ (g ∗ ϱ_ε) = ∫ ϱ_ε(t) g(φ(· - t)) dt` -/
theorem pair_swap (ϱ : Mollifier d) (ε : Scale) (g : Distribution d) (φ : Test d) :
    ∫ y, φ y * mollify ϱ ε g y = ∫ t, mollifierTest ϱ ε 0 t * g (testAffinePull 1 t φ) := by
  obtain ⟨R, hR⟩ := HigherDimLQGMetric.l2b_exists_test_support_radius φ
  obtain ⟨R', hR'⟩ := HigherDimLQGMetric.l2b_exists_test_support_radius (mollifierTest ϱ ε 0)
  let K : TopologicalSpace.Compacts (Space d) := ⟨Metric.closedBall 0 (R + R'), isCompact_closedBall _ _⟩
  have hK : ∀ (f g : Test d) (a b : ℝ), a + b = R + R' → (∀ y, a < ‖y‖ → f y = 0) → (∀ y, b < ‖y‖ → g y = 0) → ∀ y x, f y * g (x - y) ≠ 0 → x ∈ (K : Set (Space d)) := by
    intro f g a b hab hf hg y x h
    have h1 : ‖y‖ ≤ a := not_lt.1 fun h' => left_ne_zero_of_mul h (hf y h')
    have h2 : ‖x - y‖ ≤ b := not_lt.1 fun h' => right_ne_zero_of_mul h (hg _ h')
    change x ∈ Metric.closedBall 0 (R + R')
    rw [mem_closedBall_zero_iff, ← hab]
    calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  obtain ⟨I₁, hI₁, hT₁⟩ := HigherDimLQGMetric.l2b_exists_conv_pairing_on (K' := K) (mollifierTest ϱ ε 0) φ hR (hK _ _ _ _ rfl hR hR')
  obtain ⟨I₂, hI₂, hT₂⟩ := HigherDimLQGMetric.l2b_exists_conv_pairing_on (K' := K) φ (mollifierTest ϱ ε 0) hR' (hK _ _ _ _ (add_comm _ _) hR' hR)
  have hI : I₁ = I₂ := by
    ext x
    rw [hI₁ x, hI₂ x, ← integral_sub_left_eq_self (fun t => mollifierTest ϱ ε 0 t * φ (x - t)) volume x]
    simp only [sub_sub_cancel, mul_comm]
  have h1 := hT₁ g
  rw [hI, hT₂ g] at h1
  rw [h1]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [testAffinePull_mollifierTest]; rfl)

/-- `∫ φ (g ∗ ϱ_{ε_n}) → g(φ)` for every distribution `g`, `ε_n → 0` -/
theorem tendsto_pair (ϱ : Mollifier d) (g : Distribution d) (φ : Test d) {ε : ℕ → Scale} (hε : Tendsto (fun n => (ε n).1) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, φ y * mollify ϱ (ε n) g y) atTop (𝓝 (g φ)) := by
  obtain ⟨R, hR⟩ := HigherDimLQGMetric.l2b_exists_test_support_radius φ
  let c : C(Space d, ℝ) := ⟨fun t => g (testAffinePull 1 (HigherDimLQGMetric.l2b_unitProj t) φ), g.continuous.comp (HigherDimLQGMetric.l2b_continuous_projected_translate φ R hR)⟩
  have hc : ∀ t : Space d, ‖t‖ ≤ 1 → c t = g (testAffinePull 1 t φ) := fun t ht => by
    change g (testAffinePull 1 (HigherDimLQGMetric.l2b_unitProj t) φ) = _
    rw [HigherDimLQGMetric.l2b_unitProj_eq_self ht]
  have hc0 : c 0 = g φ := by rw [hc 0 (by simp), HigherDimLQGMetric.testAffinePull_one_zero, ContinuousLinearMap.id_apply]
  obtain ⟨r, hr⟩ := HigherDimLQGMetric.l2b_exists_test_support_radius ϱ.1
  have key : ∀ᶠ n in atTop, ∫ y, φ y * mollify ϱ (ε n) g y = mollify ϱ (ε n) (ofCont c) 0 := by
    have h1 : Tendsto (fun n => (ε n).1 * (|r| + 1)) atTop (𝓝 0) := by simpa using hε.mul_const (|r| + 1)
    filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with n hn
    rw [pair_swap, S11.mollify_ofCont_apply]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases h0 : mollifierTest ϱ (ε n) 0 t = 0
    · simp only [h0, zero_mul]
    · simp only
      rw [hc t]
      by_contra h
      refine h0 ?_
      rw [mollifierTest_apply, hr, mul_zero]
      rw [zero_sub, smul_neg, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg (ε n).2.le, lt_inv_mul_iff₀ (ε n).2]
      have := (ε n).2
      nlinarith [le_abs_self r, not_le.1 h]
  refine Tendsto.congr' (key.mono fun _ h => h.symm) ?_
  rw [← hc0, Metric.tendsto_atTop']
  intro η hη
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousAt_iff.1 c.continuous.continuousAt (η / 2) (half_pos hη)
  have h1 : Tendsto (fun n => (ε n).1 * (|r| + 1)) atTop (𝓝 0) := by simpa using hε.mul_const (|r| + 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  refine (Dir.abs_mollify_sub_le' ϱ (ε n) c 0 fun w hw => ?_).trans_lt (half_lt_self hη)
  have hw' : ‖w‖ ≤ r := by
    have hs : tsupport ϱ.1 ⊆ Metric.closedBall 0 r := closure_minimal (fun x hx => mem_closedBall_zero_iff.2 (not_lt.1 fun h => hx (hr x h))) Metric.isClosed_closedBall
    exact mem_closedBall_zero_iff.1 (hs hw)
  rw [← Real.dist_eq]
  refine (hcδ ?_).le
  rw [dist_eq_norm, sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (ε n).2.le]
  have := (ε n).2
  nlinarith [le_abs_self r, hN n hn.le, norm_nonneg w]

theorem tendsto_dep {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) : Tendsto (fun n => (dep (v n)).1) atTop (𝓝 0) :=
  (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp (tendsto_neg_atTop_atBot.comp hv)

end AlmostSureLFPP.Upc
