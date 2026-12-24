import AlmostSureLFPP.SkelC3
import AlmostSureLFPP.SpcMain
import AlmostSureLFPP.DirShift
import HigherDimLQGMetric.ConvField.Regularize

/-!
# Step C5 (`Lwc`): pinned fields, dilations, pairings with test functions

`pin0 X = X - X(0)`, `dil r X = X(r ·)`, `Micro P V σ`: the micro-noise. `tendsto_pair`: `h ∗ ϱ_ε → h` as distributions. `Micro.pair_small`: `V(r_n ·) → 0` as distributions, in probability.
(The same tools for the upper comparison are in `UpcBase.lean`, `UpcPair.lean`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric (IsNormalizedLGF ofCont testAffinePull)
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Lwc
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


theorem tendsto_two_rpow {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) : Tendsto (fun n => (2 : ℝ) ^ (w n)) atTop atTop := by
  refine (Real.tendsto_exp_atTop.comp (hw.const_mul_atTop (Real.log_pos one_lt_two))).congr fun n => ?_
  rw [Function.comp, Real.rpow_def_of_pos two_pos]

theorem tendstoInMeasure_add {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ} (hf : TendstoInMeasure P f atTop F) (hg : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop fun ω => F ω + G ω := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hno
  push Not at hno
  have : f n ω + g n ω - (F ω + G ω) = (f n ω - F ω) + (g n ω - G ω) := by ring
  rw [this] at hω
  linarith [norm_add_le (f n ω - F ω) (g n ω - G ω), hno.1, hno.2]

theorem tendstoInMeasure_const_mul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (hf : TendstoInMeasure P f atTop F) (c : ℝ) :
    TendstoInMeasure P (fun n ω => c * f n ω) atTop fun ω => c * F ω := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf (ε / (|c| + 1)) (by positivity)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  rw [← mul_sub, norm_mul, Real.norm_eq_abs] at hω
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (f n ω - F ω)]

theorem measurable_uncurry_eval {Ω : Type} [MeasurableSpace Ω] {V : Ω → C(Space d, ℝ)} (hV : Measurable V) : Measurable fun p : Ω × Space d => V p.1 p.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) (ω : Ω) => V ω x) (fun ω => (V ω).continuous) fun x => (measurable_eval x).comp hV).comp measurable_swap

theorem Micro.integrable_mul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → C(Space d, ℝ)} {σ : ℝ} (h : Micro P V σ) (x y : Space d) : Integrable (fun ω => V ω x * V ω y) P :=
  (Spc.memLp_eval h.gauss x).integrable_mul (Spc.memLp_eval h.gauss y)

theorem Micro.integral_abs_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → C(Space d, ℝ)} {σ : ℝ} (h : Micro P V σ) (x y : Space d) : ∫ ω, |V ω x * V ω y| ∂P ≤ σ ^ 2 := by
  have h2 : ∀ x, Integrable (fun ω => V ω x ^ 2) P := fun x => (Spc.memLp_eval h.gauss x).integrable_sq
  calc ∫ ω, |V ω x * V ω y| ∂P ≤ ∫ ω, (V ω x ^ 2 + V ω y ^ 2) / 2 ∂P := by
        refine integral_mono (h.integrable_mul x y).abs (((h2 x).add (h2 y)).div_const 2) fun ω => ?_
        simp only [abs_mul]
        nlinarith [sq_nonneg (|V ω x| - |V ω y|), sq_abs (V ω x), sq_abs (V ω y)]
    _ = (∫ ω, V ω x ^ 2 ∂P + ∫ ω, V ω y ^ 2 ∂P) / 2 := by rw [integral_div, integral_add (h2 x) (h2 y)]
    _ ≤ _ := by linarith [h.var x, h.var y]

/-- the second moment of a pairing -/
theorem Micro.second_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → C(Space d, ℝ)} {σ : ℝ} (h : Micro P V σ) (φ : Test d) (r : ℝ) :
    Integrable (fun ω => (∫ x, φ x * V ω (r • x)) ^ 2) P ∧
    ∫ ω, (∫ x, φ x * V ω (r • x)) ^ 2 ∂P = ∫ p : Space d × Space d, φ p.1 * φ p.2 * ∫ ω, V ω (r • p.1) * V ω (r • p.2) ∂P := by
  have hφ : Integrable (fun x => φ x) (volume : Measure (Space d)) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hm := measurable_uncurry_eval h.gauss.measurable
  have hφm : Measurable fun x => φ x := φ.continuous.measurable
  have hF : Measurable fun q : Ω × (Space d × Space d) => φ q.2.1 * φ q.2.2 * (V q.1 (r • q.2.1) * V q.1 (r • q.2.2)) := by
    have h1 : Measurable fun q : Ω × (Space d × Space d) => V q.1 (r • q.2.1) := hm.comp (measurable_fst.prodMk ((measurable_snd.fst).const_smul r))
    have h2 : Measurable fun q : Ω × (Space d × Space d) => V q.1 (r • q.2.2) := hm.comp (measurable_fst.prodMk ((measurable_snd.snd).const_smul r))
    exact ((hφm.comp measurable_snd.fst).mul (hφm.comp measurable_snd.snd)).mul (h1.mul h2)
  have hI : Integrable (fun q : Ω × (Space d × Space d) => φ q.2.1 * φ q.2.2 * (V q.1 (r • q.2.1) * V q.1 (r • q.2.2))) (P.prod (volume.prod volume)) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).2 ⟨Eventually.of_forall fun p => (h.integrable_mul (r • p.1) (r • p.2)).const_mul (φ p.1 * φ p.2), ?_⟩
    refine Integrable.mono' ((hφ.abs.mul_prod hφ.abs).mul_const (σ ^ 2)) hF.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs, abs_mul (φ p.1 * φ p.2), integral_const_mul]
    rw [abs_mul (φ p.1)]
    exact mul_le_mul_of_nonneg_left (h.integral_abs_le _ _) (by positivity)
  have e : ∀ ω, (∫ x, φ x * V ω (r • x)) ^ 2 = ∫ p : Space d × Space d, φ p.1 * φ p.2 * (V ω (r • p.1) * V ω (r • p.2)) := fun ω => by
    rw [sq, ← integral_prod_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  refine ⟨by simp only [e]; exact hI.integral_prod_left, ?_⟩
  simp only [e]
  rw [integral_integral_swap hI]
  simp only [integral_const_mul]

theorem Micro.tendsto_second_moment [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → C(Space d, ℝ)} {σ : ℝ} (h : Micro P V σ) (φ : Test d) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ ω, (∫ x, φ x * V ω (r n • x)) ^ 2 ∂P) atTop (𝓝 0) := by
  simp only [(h.second_moment φ _).2]
  have hφ : Integrable (fun x => φ x) (volume : Measure (Space d)) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hφm : Measurable fun x => φ x := φ.continuous.measurable
  have hm := measurable_uncurry_eval h.gauss.measurable
  rw [← integral_zero (Space d × Space d) ℝ]
  refine tendsto_integral_of_dominated_convergence (fun p => |φ p.1| * |φ p.2| * σ ^ 2) (fun n => ?_) ((hφ.abs.mul_prod hφ.abs).mul_const _) (fun n => Eventually.of_forall fun p => ?_) ?_
  · have h1 : Measurable fun q : Ω × (Space d × Space d) => V q.1 (r n • q.2.1) := hm.comp (measurable_fst.prodMk ((measurable_snd.fst).const_smul (r n)))
    have h2 : Measurable fun q : Ω × (Space d × Space d) => V q.1 (r n • q.2.2) := hm.comp (measurable_fst.prodMk ((measurable_snd.snd).const_smul (r n)))
    exact ((hφm.comp measurable_fst).mul (hφm.comp measurable_snd)).aestronglyMeasurable.mul (h1.mul h2).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (h.integral_abs_le _ _)) (by positivity)
  · have hne : ∀ᵐ p : Space d × Space d, p.1 ≠ p.2 := by
      have hs : MeasurableSet {p : Space d × Space d | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
      have h0 : (volume : Measure (Space d × Space d)) {p : Space d × Space d | p.1 = p.2} = 0 := by
        rw [Measure.volume_eq_prod, Measure.measure_prod_null hs]
        refine Eventually.of_forall fun x => ?_
        have : Prod.mk x ⁻¹' {p : Space d × Space d | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
        exact (congrArg volume this).trans (measure_singleton x)
      exact measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [hne] with p hp
    have hc : Tendsto (fun n => ∫ ω, V ω (r n • p.1) * V ω (r n • p.2) ∂P) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro γ hγ
      obtain ⟨A, hA, H⟩ := h.decay (γ / 2) (half_pos hγ)
      obtain ⟨i, hi⟩ : ∃ i, p.1 i ≠ p.2 i := by
        by_contra hno
        push Not at hno
        exact hp (PiLp.ext hno)
      have hi0 : 0 < |p.2 i - p.1 i| := abs_pos.2 (sub_ne_zero.2 hi.symm)
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hr.eventually_gt_atTop (A / |p.2 i - p.1 i|)).and (hr.eventually_gt_atTop 0))
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨h1, h2⟩ := hN n hn
      rw [Real.dist_eq, sub_zero]
      refine (H _ _ fun hmem => ?_).trans_lt (half_lt_self hγ)
      have h3 := hmem i
      have h4 : |(r n • p.2) i - (r n • p.1) i| = r n * |p.2 i - p.1 i| := by
        rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos h2]
      rw [div_lt_iff₀ hi0] at h1
      have h5 : |(r n • p.2) i - (r n • p.1) i| ≤ A := h3
      rw [h4] at h5
      linarith
    simpa using hc.const_mul (φ p.1 * φ p.2)

/-- the pairings of fields with the laws of `V(r_n ·)`, `r_n → ∞`, tend to `0` in probability -/
theorem Micro.pair_small [NeZero d] {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω} [IsProbabilityMeasure P] {P₁ : Measure Ω₁} {V : Ω → C(Space d, ℝ)} {σ : ℝ} (h : Micro P V σ) (φ : Test d) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {X : ℕ → Ω₁ → C(Space d, ℝ)} (hX : ∀ᶠ n in atTop, Measurable (X n) ∧ P₁.map (X n) = P.map fun ω => dil (r n) (V ω)) : TendstoInMeasure P₁ (fun n ω => ∫ x, φ x * X n ω x) atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hmφ : Measurable fun f : C(Space d, ℝ) => ∫ x, φ x * f x := by
    have : Measurable fun q : C(Space d, ℝ) × Space d => φ q.2 * q.1 q.2 := (φ.continuous.measurable.comp measurable_snd).mul (continuous_eval.measurable)
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hS : MeasurableSet {f : C(Space d, ℝ) | ε ≤ ‖(∫ x, φ x * f x) - 0‖} := measurableSet_le measurable_const (hmφ.sub_const 0).norm
  have hle : ∀ᶠ n in atTop, P₁ {ω | ε ≤ ‖(∫ x, φ x * X n ω x) - 0‖} ≤ ENNReal.ofReal ((ε ^ 2)⁻¹ * ∫ ω, (∫ x, φ x * V ω (r n • x)) ^ 2 ∂P) := by
    filter_upwards [hX] with n hn
    have e1 : P₁ {ω | ε ≤ ‖(∫ x, φ x * X n ω x) - 0‖} = P {ω | ε ≤ ‖(∫ x, φ x * V ω (r n • x)) - 0‖} := by
      have h1 := Measure.map_apply (μ := P₁) hn.1 hS
      rw [hn.2, Measure.map_apply (show Measurable fun ω => dil (r n) (V ω) from (measurable_dil _).comp h.gauss.measurable) hS] at h1
      exact h1.symm
    rw [e1]
    have h2 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (∫ x, φ x * V ω (r n • x)) ^ 2) (Eventually.of_forall fun ω => sq_nonneg _) (h.second_moment φ (r n)).1 (ε ^ 2)
    have h3 : {ω | ε ≤ ‖(∫ x, φ x * V ω (r n • x)) - 0‖} = {ω | ε ^ 2 ≤ (∫ x, φ x * V ω (r n • x)) ^ 2} := by
      ext ω
      simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
      rw [← sq_abs (∫ x, _), sq_le_sq₀ hε.le (abs_nonneg _)]
    rw [h3, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_inv_mul_iff₀ (by positivity)]
    exact h2
  have h0 : Tendsto (fun n => ENNReal.ofReal ((ε ^ 2)⁻¹ * ∫ ω, (∫ x, φ x * V ω (r n • x)) ^ 2 ∂P)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((h.tendsto_second_moment φ hr).const_mul (ε ^ 2)⁻¹)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) hle

end AlmostSureLFPP.Lwc
