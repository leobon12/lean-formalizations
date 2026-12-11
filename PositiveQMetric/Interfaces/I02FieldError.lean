import PositiveQMetric.Interfaces.I02FineTail
import PositiveQMetric.Field.FineSphere
import PositiveQMetric.Prelim.E21WorkingOscillation
import PositiveQMetric.Prelim.E21CutoffComparison

/-!
# I02: the sharp-to-pinned field error on a fixed box (Lemma 2.6 with (2.3))

On one white-noise space carrying the source fields of F-0 (fine `F`, coarse `g`, the
sphere-pinned `h`) and continuous sharp versions `H_t` at every real cutoff, the pinned
convolution `h*ρ_{2^{-t}}` at `t ∈ [n,n+1]` is split, exactly and for every sample, as

  `(H_t*ρ_ε − H_t) + X^f_t + (H_t − H_{n+1}) + (g*ρ_ε − pin)` plus `H_{n+1}`,

(`ε = 2^{-t}`, `X^f_t` the fine part of (2.10)). The four errors are controlled by
* the sharp oscillation at the mollifier's own scale (E-21, `sharp_field_working_oscillation_tail`);
* the exact fine scaling law of (2.10) on each cell of the `2^{-t}` grid (F-0,
  `stationaryFine_scaling_contField`) and the compact Gaussian tail of `X_0` (`I02FineTail`);
* the bounded change of sharp cutoff (E-21, `sharp_cutoff_comparison`);
* the joint Gaussian tail of the coarse field and the pinning constant (F-0, Lemma 2.1,
  `joint_coarse_sphere_tail`).
No kernel-derivative estimate (E-21's P1–P3) is used: the fine part is handled by scaling.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces


/-- The scaled mollifier test only sees a box of radius proportional to the scale. -/
theorem i02_mollifier_support {d : ℕ} (ρ : Mollifier d) :
    ∃ r : ℝ, 0 < r ∧ ∀ (ε : Scale) (x y : Space d), mollifierTest ρ ε x y ≠ 0 →
      y ∈ HigherDimLFPP.Osc.box x (r * ε.1) := by
  obtain ⟨r₀, hr₀⟩ := (ρ.1.hasCompactSupport.isCompact.isBounded).subset_closedBall 0
  refine ⟨max r₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ε x y hxy => ?_⟩
  have hρ : ρ.1 (ε.1⁻¹ • (x - y)) ≠ 0 := by
    intro h0
    apply hxy
    rw [mollifierTest_apply, h0, mul_zero]
  have hmem := hr₀ (subset_tsupport _ hρ)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ε.2)] at hmem
  have hn : ‖x - y‖ ≤ max r₀ 1 * ε.1 := by
    have := (inv_mul_le_iff₀ ε.2).mp hmem
    calc ‖x - y‖ ≤ ε.1 * r₀ := this
      _ ≤ ε.1 * max r₀ 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) ε.2.le
      _ = _ := mul_comm _ _
  intro i
  calc |y i - x i| = |(x - y) i| := by rw [abs_sub_comm]; rfl
    _ ≤ ‖x - y‖ := HigherDimLFPP.DGZ.abs_apply_le_norm _ i
    _ ≤ _ := hn

/-- Mollification by a unit-mass nonnegative kernel does not exceed a bound valid on the
kernel's support box. -/
theorem i02_abs_integral_mollifier_le {d : ℕ} (ρ : Mollifier d) {r : ℝ}
    (hr : ∀ (ε : Scale) (x y : Space d), mollifierTest ρ ε x y ≠ 0 →
      y ∈ HigherDimLFPP.Osc.box x (r * ε.1))
    (ε : Scale) (x : Space d) (f : Space d → ℝ) {M : ℝ}
    (hM : ∀ y ∈ HigherDimLFPP.Osc.box x (r * ε.1), |f y| ≤ M) :
    |∫ y, mollifierTest ρ ε x y * f y| ≤ M := by
  have hint : Integrable (fun y => M * mollifierTest ρ ε x y) :=
    ((mollifierTest ρ ε x).continuous.integrable_of_hasCompactSupport
      (mollifierTest ρ ε x).hasCompactSupport).const_mul M
  have h := norm_integral_le_of_norm_le (f := fun y => mollifierTest ρ ε x y * f y) hint
    (Filter.Eventually.of_forall fun y => ?_)
  · rw [integral_const_mul, integral_mollifierTest, mul_one] at h
    simpa only [Real.norm_eq_abs] using h
  · by_cases h0 : mollifierTest ρ ε x y = 0
    · simp [h0]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifierTest_nonneg ρ ε x y), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM y (hr ε x y h0)) (mollifierTest_nonneg ρ ε x y)

/-- The coarse mollification differs from the field value by at most its oscillation on the
kernel's support box. -/
theorem i02_mollifier_sub_le {d : ℕ} (ρ : Mollifier d) {r : ℝ}
    (hr : ∀ (ε : Scale) (x y : Space d), mollifierTest ρ ε x y ≠ 0 →
      y ∈ HigherDimLFPP.Osc.box x (r * ε.1))
    (ε : Scale) (x : Space d) {f : Space d → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ y ∈ HigherDimLFPP.Osc.box x (r * ε.1), |f y - f x| ≤ M) :
    |(∫ y, mollifierTest ρ ε x y * f y) - f x| ≤ M := by
  have hint : Integrable (fun y => mollifierTest ρ ε x y * f y) :=
    ((mollifierTest ρ ε x).continuous.mul hf).integrable_of_hasCompactSupport
      (mollifierTest ρ ε x).hasCompactSupport.mul_right
  have hint' : Integrable (fun y => mollifierTest ρ ε x y * f x) :=
    ((mollifierTest ρ ε x).continuous.integrable_of_hasCompactSupport
      (mollifierTest ρ ε x).hasCompactSupport).mul_const _
  have he : (∫ y, mollifierTest ρ ε x y * f y) - f x =
      ∫ y, mollifierTest ρ ε x y * (f y - f x) := by
    simp_rw [mul_sub]
    rw [integral_sub hint hint', integral_mul_const, integral_mollifierTest, one_mul]
  rw [he]
  exact i02_abs_integral_mollifier_le ρ hr ε x (fun y => f y - f x) hM

/-- The pinned convolution is the stationary convolution plus the mollified coarse field,
minus the spherical pinning constant. This is the literal identity behind (2.3). -/
theorem i02_mollify_spherePinned {d : ℕ} {Ω : Type*} (ρ : Mollifier d)
    (F : Ω → Distribution d) (g : Ω → C(Space d, ℝ)) (t : ℝ≥0) (ω : Ω) (z : Space d) :
    mollify ρ (dyadicScale t) (spherePinnedField F g ω) z =
      stationaryField ρ t (F ω) z +
        (∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y) -
        HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0 := by
  simp only [mollify, spherePinnedField, HigherDimLQGMetric.addConst_apply, fineCoarseSum,
    stationaryField, integral_mollifierTest, mul_one]
  rw [add_apply, HigherDimLQGMetric.ofCont_apply]
  ring

/-- The fine term of (2.10) at cutoff `t`, uniformly on a box: on each cell of the grid of
mesh `2^{-t}` the rescaled fine term has exactly the law of `X_0` (F-0's scaling law), whose
compact supremum has a Gaussian tail; a union bound over the cells concludes. -/
theorem i02_fine_grid_tail {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {F : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (ρ : Mollifier d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t : ℝ≥0) {H : Space d → Ω → ℝ}
      (hH : IsSharpVersion P W K t H) (R s : ℝ), 0 ≤ s →
      P {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R, s < |stationaryField ρ t
          (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) z|} ≤
        ENNReal.ofReal ((HigherDimLFPP.Osc.grid (0 : Space d) R (dyadicScale t).1).card *
          (C * Real.exp (-c * s ^ 2))) := by
  let V : TopologicalSpace.Compacts (Space d) :=
    ⟨HigherDimLFPP.Osc.box 0 1, HigherDimLFPP.Osc.isCompact_box 0 1⟩
  obtain ⟨c, C, hc, hC, htail⟩ := i02_stationary_compact_tail hW K hF ρ 0 V
  refine ⟨c, C, hc, hC, fun t H hH R s hs => ?_⟩
  classical
  set a : ℝ := (dyadicScale t).1 with ha_def
  have ha : 0 < a := (dyadicScale t).2
  have hbelow : Measurable fun ω => fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩ :=
    HigherDimLQGMetric.wns_measurable_sub_ofCont hF.measurable hH.continuous hH.measurable
  let Y : Space d → Ω → C(Space d, ℝ) := fun q ω =>
    ⟨fun x => stationaryField ρ t (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩)
      (q + a • x), (continuous_stationaryField ρ t _).comp (by fun_prop)⟩
  have hY : ∀ q, Measurable (Y q) := fun q => ContinuousMap.measurable_iff_eval.2 fun x =>
    (HigherDimLQGMetric.measurable_distOn_apply
      (mollifierTest ρ (dyadicScale t) (q + a • x))).comp hbelow
  let Rv : C(Space d, ℝ) → C(V, ℝ) := fun f => ⟨fun x : V => f x.1, f.continuous.comp continuous_subtype_val⟩
  have hRv : Measurable Rv :=
    ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_eval x.1
  let Φ : C(Space d, ℝ) → ℝ := fun f => ‖Rv f‖
  have hΦ : Measurable Φ := continuous_norm.measurable.comp hRv
  have hcell : ∀ q, P {ω | s ≤ Φ (Y q ω)} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^ 2)) := by
    intro q
    have hlaw : P.map (Y q) = P.map (fun ω => mollifiedField ρ (dyadicScale (t - t)) (F ω)) :=
      stationaryFine_scaling_contField hW K hF ρ t t le_rfl q hH
    have hS : MeasurableSet {f : C(Space d, ℝ) | s ≤ Φ f} := measurableSet_le measurable_const hΦ
    have h1 : P {ω | s ≤ Φ (Y q ω)} = P.map (Y q) {f | s ≤ Φ f} :=
      (Measure.map_apply (hY q) hS).symm
    rw [h1, hlaw, Measure.map_apply (f := fun ω => mollifiedField ρ (dyadicScale (t - t)) (F ω))
      ((measurable_mollifiedField ρ _).comp hF.measurable) hS]
    simp only [tsub_self]
    exact htail s hs
  have hsub : {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R, s < |stationaryField ρ t
      (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) z|} ⊆
      ⋃ q ∈ HigherDimLFPP.Osc.grid 0 R a, {ω | s ≤ Φ (Y q ω)} := by
    rintro ω ⟨z, hz, hzs⟩
    set q := HigherDimLFPP.Osc.gridOf 0 R a z
    have hq : q ∈ HigherDimLFPP.Osc.grid 0 R a := HigherDimLFPP.Osc.gridOf_mem_grid 0 ha hz
    let x : Space d := a⁻¹ • (z - q)
    have hx : q + a • x = z := by
      simp only [x, smul_inv_smul₀ ha.ne', add_sub_cancel]
    have hxV : x ∈ HigherDimLFPP.Osc.box (0 : Space d) 1 := by
      intro i
      have h := HigherDimLFPP.Osc.gridOf_coord 0 ha hz i
      have hxi : x i = a⁻¹ * (z i - q i) := rfl
      rw [PiLp.zero_apply, sub_zero, hxi, abs_le]
      constructor
      · have : 0 ≤ a⁻¹ * (z i - q i) := mul_nonneg (inv_nonneg.mpr ha.le) h.1
        linarith
      · rw [inv_mul_le_iff₀ ha]
        linarith [h.2]
    refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
    change s ≤ ‖Rv (Y q ω)‖
    have hle := ContinuousMap.norm_coe_le_norm (Rv (Y q ω)) ⟨x, hxV⟩
    have hval : Rv (Y q ω) ⟨x, hxV⟩ = stationaryField ρ t
        (fineBelow (F ω) ⟨fun u => H u ω, hH.continuous ω⟩) z := by
      simp only [Rv, Y, ContinuousMap.coe_mk, hx]
    rw [hval, Real.norm_eq_abs] at hle
    linarith
  calc P _ ≤ P (⋃ q ∈ HigherDimLFPP.Osc.grid 0 R a, {ω | s ≤ Φ (Y q ω)}) := measure_mono hsub
    _ ≤ ∑ q ∈ HigherDimLFPP.Osc.grid 0 R a, P {ω | s ≤ Φ (Y q ω)} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ HigherDimLFPP.Osc.grid 0 R a, ENNReal.ofReal (C * Real.exp (-c * s ^ 2)) :=
      Finset.sum_le_sum fun q _ => hcell q
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

/-- Sharp fields at two real cutoffs at most two apart, both at most `n+2`, differ on a fixed
box by `O(√(n+1))` with a Gaussian tail (E-21's bounded change of sharp cutoff). -/
theorem i02_sharp_shift_tail {d : ℕ} [NeZero d] (K : NoiseKernel d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B v : ℝ, 0 < B ∧ 0 < v ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W →
      ∀ (n : ℕ) (s₁ s₂ : ℝ≥0), (s₁ : ℝ) ≤ n + 2 → (s₂ : ℝ) ≤ n + 2 → |(s₁ : ℝ) - s₂| ≤ 2 →
      ∀ {H₁ H₂ : Space d → Ω → ℝ}, IsSharpVersion P W K s₁ H₁ → IsSharpVersion P W K s₂ H₂ →
      ∀ u : ℝ, 0 ≤ u →
        P {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
          B * Real.sqrt ((n : ℝ) + 1) + u < |H₁ z ω - H₂ z ω|} ≤
          ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (Real.log 4 + 1)))) := by
  obtain ⟨C, hC, hcmp⟩ := sharp_cutoff_comparison K.2 (M := 4) (by norm_num) hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * Real.sqrt (2 * Real.log 2 + 1), 2 * (Real.log 4 + 1), by positivity,
    by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity, ?_⟩
  intro Ω _ P W hW
  -- the ordered case
  have key : ∀ (n : ℕ) (s₁ s₂ : ℝ≥0), (s₁ : ℝ) ≤ n + 2 → s₂ ≤ s₁ → (s₁ : ℝ) - s₂ ≤ 2 →
      ∀ {H₁ H₂ : Space d → Ω → ℝ}, IsSharpVersion P W K s₁ H₁ → IsSharpVersion P W K s₂ H₂ →
      ∀ u : ℝ, 0 ≤ u →
        P {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
          C * Real.sqrt (2 * Real.log 2 + 1) * Real.sqrt ((n : ℝ) + 1) + u <
            |H₁ z ω - H₂ z ω|} ≤
          ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (Real.log 4 + 1)))) := by
    intro n s₁ s₂ hs₁ h21 hd12 H₁ H₂ hH₁ hH₂ u hu
    have ha : 0 < (dyadicScale s₁).1 := (dyadicScale s₁).2
    have hab : (dyadicScale s₁).1 ≤ (dyadicScale s₂).1 :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast h21))
    have hbM : (dyadicScale s₂).1 ≤ 4 * (dyadicScale s₁).1 := by
      change (2 : ℝ) ^ (-(s₂ : ℝ)) ≤ 4 * (2 : ℝ) ^ (-(s₁ : ℝ))
      have he : (2 : ℝ) ^ (-(s₂ : ℝ)) = (2 : ℝ) ^ ((s₁ : ℝ) - s₂) * (2 : ℝ) ^ (-(s₁ : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (2 : ℝ) ^ ((s₁ : ℝ) - s₂) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hd12
        _ = 4 := by norm_num
    have h := hcmp hW ha hab (dyadicScale_le_one s₂) hbM hH₁ hH₂ (0 : Space d) hu
    refine le_trans (measure_mono ?_) h
    rintro ω ⟨z, hz, hzu⟩
    change C * Real.sqrt (Real.log (1 / (dyadicScale s₁).1) + 1) + u <
      ⨆ y : HigherDimLFPP.Osc.box (0 : Space d) R, |H₁ y ω - H₂ y ω|
    have hcpt : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box _ _)
    have hbdd : BddAbove (Set.range fun y : HigherDimLFPP.Osc.box (0 : Space d) R =>
        |H₁ y ω - H₂ y ω|) :=
      (isCompact_range (((hH₁.continuous ω).sub (hH₂.continuous ω)).abs.comp
        continuous_subtype_val)).bddAbove
    have hsup := le_ciSup hbdd ⟨z, hz⟩
    have hroot : Real.sqrt (Real.log (1 / (dyadicScale s₁).1) + 1) ≤
        Real.sqrt (2 * Real.log 2 + 1) * Real.sqrt ((n : ℝ) + 1) := by
      rw [log_inv_dyadicScale, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have : C * Real.sqrt (Real.log (1 / (dyadicScale s₁).1) + 1) ≤
        C * Real.sqrt (2 * Real.log 2 + 1) * Real.sqrt ((n : ℝ) + 1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hroot hC.le
    linarith
  intro n s₁ s₂ hs₁ hs₂ hd12 H₁ H₂ hH₁ hH₂ u hu
  rcases le_total s₂ s₁ with h21 | h12
  · exact key n s₁ s₂ hs₁ h21 (le_of_abs_le hd12) hH₁ hH₂ u hu
  · have h := key n s₂ s₁ hs₂ h12 (by rw [abs_sub_comm] at hd12; exact le_of_abs_le hd12)
      hH₂ hH₁ u hu
    simpa only [abs_sub_comm] using h

/-- The mollified coarse field minus the pinning constant has a Gaussian tail, uniformly in the
cutoff and on a fixed box (F-0's joint coarse/spherical tail, Lemma 2.1). -/
theorem i02_correction_tail {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {K : NoiseKernel d}
    {F : Ω → Distribution d} {g : Ω → C(Space d, ℝ)}
    (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    (hp : IsPrePinnedVersion P W K (fineCoarseSum F g))
    (ρ : Mollifier d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ (ε : Scale) (x y : Space d), mollifierTest ρ ε x y ≠ 0 →
      y ∈ HigherDimLFPP.Osc.box x (r * ε.1)) (R : ℝ) :
    ∃ A₀ v : ℝ, 0 ≤ A₀ ∧ 0 < v ∧ ∀ s : ℝ, 0 ≤ s →
      P {ω | ∃ (t : ℝ≥0) (z : Space d), z ∈ HigherDimLFPP.Osc.box (0 : Space d) R ∧
        A₀ + 2 * s < |(∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y) -
          HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0|} ≤
        ENNReal.ofReal (4 * Real.exp (-s ^ 2 / (2 * v))) := by
  have hV := HigherDimLFPP.Osc.isCompact_box (0 : Space d) (R + r)
  obtain ⟨A₀, v, hA₀, hv, htail⟩ := hp.joint_coarse_sphere_tail hW hd hg hV
  refine ⟨A₀, v, hA₀, hv, fun s hs => le_trans (measure_mono ?_) (htail s hs)⟩
  rintro ω ⟨t, z, hz, hzs⟩
  change A₀ + 2 * s < compactCoarseSup _ hg.continuous _ hV ω +
    |HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0|
  have hbound : |∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y| ≤
      compactCoarseSup (fun x ω => g ω x) hg.continuous _ hV ω := by
    apply i02_abs_integral_mollifier_le ρ hr (dyadicScale t) z (fun y => g ω y)
    intro y hy
    have hyV : y ∈ HigherDimLFPP.Osc.box (0 : Space d) (R + r) := by
      intro i
      have h1 := hy i
      have h2 := hz i
      simp only [PiLp.zero_apply, sub_zero] at h1 h2 ⊢
      have hε : r * (dyadicScale t).1 ≤ r :=
        mul_le_of_le_one_right hr0 (dyadicScale_le_one t)
      calc |y i| = |(y i - z i) + z i| := by ring_nf
        _ ≤ |y i - z i| + |z i| := abs_add_le _ _
        _ ≤ R + r := by linarith
    have : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) (R + r)) :=
      isCompact_iff_compactSpace.mp hV
    have := ContinuousMap.norm_coe_le_norm
      (⟨fun x : HigherDimLFPP.Osc.box (0 : Space d) (R + r) => g ω x.1,
        (g ω).continuous.comp continuous_subtype_val⟩ :
        C(HigherDimLFPP.Osc.box (0 : Space d) (R + r), ℝ)) ⟨y, hyV⟩
    simpa only [compactCoarseSup, Real.norm_eq_abs, ContinuousMap.coe_mk] using this
  have := abs_sub _ _ |>.trans_lt' hzs
  linarith [abs_sub (∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y)
    (HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0)]

/-- Choice of the multiple of `√(n+1)`: a Gaussian tail beats an exponential prefactor. -/
theorem i02_choose_level {K₀ l c δ : ℝ} (hK₀ : 0 ≤ K₀) (hl : 0 ≤ l) (hc : 0 < c)
    (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, K₀ * Real.exp (l * ((n : ℝ) + 1)) *
      Real.exp (-c * (A * Real.sqrt ((n : ℝ) + 1)) ^ 2) ≤ δ := by
  set L := K₀ / δ with hL
  have hL0 : 0 ≤ L := div_nonneg hK₀ hδ.le
  refine ⟨Real.sqrt ((l + L) / c) + 1, by positivity, fun n => ?_⟩
  set A := Real.sqrt ((l + L) / c) + 1
  have hA : (l + L) / c ≤ A ^ 2 := by
    have h1 : Real.sqrt ((l + L) / c) ≤ A := by linarith
    calc (l + L) / c = Real.sqrt ((l + L) / c) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ A ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hcA : l + L ≤ c * A ^ 2 := by
    rw [div_le_iff₀ hc] at hA; linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : (A * Real.sqrt ((n : ℝ) + 1)) ^ 2 = A ^ 2 * ((n : ℝ) + 1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq, mul_assoc, ← Real.exp_add]
  have hexp : l * ((n : ℝ) + 1) + -c * (A ^ 2 * ((n : ℝ) + 1)) ≤ -L := by
    nlinarith
  have hle : Real.exp (-L) ≤ δ / (K₀ + δ) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have h1 := Real.add_one_le_exp L
    rw [hL] at h1 ⊢
    have hpos : 0 < Real.exp (K₀ / δ) := Real.exp_pos _
    rw [inv_mul_le_iff₀ hpos]
    have : K₀ + δ = δ * (K₀ / δ + 1) := by field_simp
    rw [this, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left h1 hδ.le
  calc K₀ * Real.exp (l * ((n : ℝ) + 1) + -c * (A ^ 2 * ((n : ℝ) + 1)))
      ≤ K₀ * (δ / (K₀ + δ)) :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp).trans hle) hK₀
    _ ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith


theorem i02_measure_union4_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B C D : Set Ω) : μ (A ∪ B ∪ C ∪ D) ≤ μ A + μ B + μ C + μ D := by
  calc μ (A ∪ B ∪ C ∪ D) ≤ μ (A ∪ B ∪ C) + μ D := measure_union_le _ _
    _ ≤ μ (A ∪ B) + μ C + μ D := by gcongr; exact measure_union_le _ _
    _ ≤ μ A + μ B + μ C + μ D := by gcongr; exact measure_union_le _ _

theorem i02_ofReal_add4 {y₁ y₂ y₃ y₄ : ℝ} (h₁ : 0 ≤ y₁) (h₂ : 0 ≤ y₂) (h₃ : 0 ≤ y₃)
    (h₄ : 0 ≤ y₄) : ENNReal.ofReal y₁ + ENNReal.ofReal y₂ + ENNReal.ofReal y₃ +
      ENNReal.ofReal y₄ = ENNReal.ofReal (y₁ + y₂ + y₃ + y₄) := by
  rw [ENNReal.ofReal_add (by positivity) h₄, ENNReal.ofReal_add (by positivity) h₃,
    ENNReal.ofReal_add h₁ h₂]

/-- The grid of mesh `2^{-t}` in a box of radius `R` has at most `(2R+1)^d 2^{d(n+1)}` points
when `t ≤ n+1`. -/
theorem i02_card_grid_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (t : ℝ≥0)
    (htn : (t : ℝ) ≤ n + 1) :
    ((HigherDimLFPP.Osc.grid (0 : Space d) R (dyadicScale t).1).card : ℝ) ≤
      (2 * R + 1) ^ d * Real.exp (d * Real.log 2 * ((n : ℝ) + 1)) := by
  have ha : 0 < (dyadicScale t).1 := (dyadicScale t).2
  refine (HigherDimLFPP.Osc.card_grid_le 0 hR ha).trans ?_
  have hinv : 2 * R / (dyadicScale t).1 = 2 * R * (2 : ℝ) ^ (t : ℝ) := by
    change 2 * R / (2 : ℝ) ^ (-(t : ℝ)) = _
    rw [Real.rpow_neg (by norm_num), div_inv_eq_mul]
  have h2t : (2 : ℝ) ^ (t : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    calc (2 : ℝ) ^ (t : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact htn)
      _ = (2 : ℝ) ^ (n + 1) := Real.rpow_natCast _ _
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hbase : 2 * R / (dyadicScale t).1 + 1 ≤ (2 * R + 1) * (2 : ℝ) ^ (n + 1) := by
    rw [hinv]
    nlinarith
  have hexp : ((2 : ℝ) ^ (n + 1)) ^ d = Real.exp (d * Real.log 2 * ((n : ℝ) + 1)) := by
    rw [← pow_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul,
      Real.log_exp]
    push_cast
    ring_nf
  calc (2 * R / (dyadicScale t).1 + 1) ^ d ≤ ((2 * R + 1) * (2 : ℝ) ^ (n + 1)) ^ d :=
        pow_le_pow_left₀ (by positivity) hbase d
    _ = _ := by rw [mul_pow, hexp]

/-- **Field error on a fixed box (Lemma 2.6 with (2.3)).** For the source fields of F-0 and
continuous sharp versions `H` at every real cutoff on one white-noise space, there are constants
such that for all `n`, `s ≥ 0`:
* the pinned convolution `h*ρ_{2^{-t}}`, `t ∈ [n,n+1]`, and
* the sharp field at any cutoff `t ≤ n+2` with `|t-(n+1)| ≤ 2`
differ from the sharp field at `n+1` on the box by more than `B√(n+1)+5s` with probability at
most `K₀ e^{l(n+1)} e^{-cs²}`. -/
theorem i02_field_error {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (ρ : Mollifier d) {F : Ω → Distribution d} {g : Ω → C(Space d, ℝ)}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    (hp : IsPrePinnedVersion P W K (fineCoarseSum F g))
    (H : ℝ≥0 → Space d → Ω → ℝ) (hH : ∀ t, IsSharpVersion P W K t (H t))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ B K₀ l c : ℝ, 0 < B ∧ 0 ≤ K₀ ∧ 0 ≤ l ∧ 0 < c ∧
      (∀ (n : ℕ) (t : ℝ≥0), (n : ℝ) ≤ t → (t : ℝ) ≤ n + 1 → ∀ s : ℝ, 0 ≤ s →
        P {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
          B * Real.sqrt ((n : ℝ) + 1) + 5 * s <
            |mollify ρ (dyadicScale t) (spherePinnedField F g ω) z - H ((n : ℝ≥0) + 1) z ω|} ≤
          ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * s ^ 2))) ∧
      (∀ (n : ℕ) (t : ℝ≥0), (t : ℝ) ≤ n + 2 → |(t : ℝ) - (n + 1)| ≤ 2 → ∀ s : ℝ, 0 ≤ s →
        P {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
          B * Real.sqrt ((n : ℝ) + 1) + 5 * s < |H t z ω - H ((n : ℝ≥0) + 1) z ω|} ≤
          ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) * Real.exp (-c * s ^ 2))) := by
  have := hW.isProbabilityMeasure
  obtain ⟨r, hr0, hr⟩ := i02_mollifier_support ρ
  obtain ⟨C₁, hC₁, hosc⟩ := sharp_field_working_oscillation_tail K.2 (R := r) hr0.le
  obtain ⟨c₂, C₂, hc₂, hC₂, hfine⟩ := i02_fine_grid_tail hW K hF ρ
  obtain ⟨B₃, v₃, hB₃, hv₃, hshift⟩ := i02_sharp_shift_tail K hR
  obtain ⟨A₀, v₄, hA₀, hv₄, hcorr⟩ := i02_correction_tail hd hW hg hp ρ hr0.le hr R
  have hlog4 : 0 < Real.log 4 + 1 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (2 * R + 1) ^ d := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = d * Real.log 2 := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min C₁⁻¹ c₂) (min (2 * (Real.log 4 + 1))⁻¹ (2 * v₄)⁻¹) :=
    ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min (lt_min (inv_pos.mpr hC₁) hc₂)
    (lt_min (inv_pos.mpr (by positivity)) (inv_pos.mpr (by positivity)))
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (4 + C₂) * G + 6 := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₁ + B₃ + A₀ + 1 := ⟨_, rfl⟩
  -- comparison of Gaussian exponents
  have hgauss : ∀ {x : ℝ}, 0 < x → c ≤ x⁻¹ → ∀ s : ℝ,
      Real.exp (-s ^ 2 / x) ≤ Real.exp (-c * s ^ 2) := by
    intro x hx hcx s
    apply Real.exp_le_exp.mpr
    rw [neg_div, div_eq_inv_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hcx (sq_nonneg s))
  have hc1 : c ≤ C₁⁻¹ := hc ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ c₂ := hc ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ (2 * (Real.log 4 + 1))⁻¹ := hc ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ (2 * v₄)⁻¹ := hc ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt (n : ℕ) : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hX (n : ℕ) : 1 ≤ Real.exp (l * ((n : ℝ) + 1)) :=
    Real.one_le_exp (mul_nonneg hl0 (by positivity))
  have hnn1 (n : ℕ) : (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  refine ⟨B, K₀, l, c, by rw [hB]; positivity, hK₀0, hl0, hc0, ?_, ?_⟩
  · intro n t hnt htn s hs
    set a : ℝ := (dyadicScale t).1 with ha_def
    have ha : 0 < a := (dyadicScale t).2
    have hloga : Real.log (a / a) = 0 := by rw [div_self ha.ne', Real.log_one]
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sqrt ((n : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hS]
    let E1 : Set Ω := {ω | ∃ x ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
      ∃ z ∈ HigherDimLFPP.Osc.box x (r * a), ∃ w ∈ HigherDimLFPP.Osc.box x (r * a),
        C₁ * (Real.log (a / a) + 1) + s < |H t z ω - H t w ω|}
    let E2 : Set Ω := {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R, s <
      |stationaryField ρ t (fineBelow (F ω) ⟨fun u => H t u ω, (hH t).continuous ω⟩) z|}
    let E3 : Set Ω := {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R,
      B₃ * S + s < |H t z ω - H ((n : ℝ≥0) + 1) z ω|}
    let E4 : Set Ω := {ω | ∃ (t' : ℝ≥0) (z : Space d), z ∈ HigherDimLFPP.Osc.box (0 : Space d) R ∧
      A₀ + 2 * s < |(∫ y, mollifierTest ρ (dyadicScale t') z y * g ω y) -
        HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0|}
    have h1 : P E1 ≤ ENNReal.ofReal
        ((HigherDimLFPP.Osc.grid (0 : Space d) R a).card *
          (4 * Real.exp (-s ^ 2 / (C₁ * (Real.log (a / a) + 1))))) :=
      hosc hW ha le_rfl (dyadicScale_le_one t) (hH t) 0 hR hs
    have h2 : P E2 ≤ ENNReal.ofReal
        ((HigherDimLFPP.Osc.grid (0 : Space d) R a).card * (C₂ * Real.exp (-c₂ * s ^ 2))) :=
      hfine t (hH t) R s hs
    have h3 : P E3 ≤ ENNReal.ofReal (2 * Real.exp (-s ^ 2 / (2 * (Real.log 4 + 1)))) := by
      simp only [E3, hS]
      exact hshift hW n t ((n : ℝ≥0) + 1) (by linarith) (by rw [hnn1]; linarith)
        (by rw [hnn1, abs_le]; constructor <;> linarith) (hH t) (hH _) s hs
    have h4 : P E4 ≤ ENNReal.ofReal (4 * Real.exp (-s ^ 2 / (2 * v₄))) := hcorr s hs
    have hsub : {ω | ∃ z ∈ HigherDimLFPP.Osc.box (0 : Space d) R, B * S + 5 * s <
        |mollify ρ (dyadicScale t) (spherePinnedField F g ω) z - H ((n : ℝ≥0) + 1) z ω|} ⊆
        E1 ∪ E2 ∪ E3 ∪ E4 := by
      rintro ω ⟨z, hz, hzs⟩
      by_contra hno
      simp only [mem_union, not_or] at hno
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hno
      have b1 : |coarseMollification ρ t ⟨fun u => H t u ω, (hH t).continuous ω⟩ z - H t z ω| ≤
          C₁ + s := by
        rw [coarseMollification_eq_integral]
        apply i02_mollifier_sub_le ρ hr (dyadicScale t) z ((hH t).continuous ω)
        intro y hy
        by_contra hgt
        apply n1
        refine ⟨z, hz, y, hy, z, fun i => ?_, ?_⟩
        · rw [sub_self, abs_zero]; exact mul_nonneg hr0.le ha.le
        · rw [hloga, zero_add, mul_one]; exact lt_of_not_ge hgt
      have b2 : |stationaryField ρ t (fineBelow (F ω) ⟨fun u => H t u ω, (hH t).continuous ω⟩) z|
          ≤ s := not_lt.mp fun h => n2 ⟨z, hz, h⟩
      have b3 : |H t z ω - H ((n : ℝ≥0) + 1) z ω| ≤ B₃ * S + s :=
        not_lt.mp fun h => n3 ⟨z, hz, h⟩
      have b4 : |(∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y) -
          HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0| ≤ A₀ + 2 * s :=
        not_lt.mp fun h => n4 ⟨t, z, hz, h⟩
      have hdec : mollify ρ (dyadicScale t) (spherePinnedField F g ω) z -
          H ((n : ℝ≥0) + 1) z ω =
          (coarseMollification ρ t ⟨fun u => H t u ω, (hH t).continuous ω⟩ z - H t z ω) +
          stationaryField ρ t (fineBelow (F ω) ⟨fun u => H t u ω, (hH t).continuous ω⟩) z +
          (H t z ω - H ((n : ℝ≥0) + 1) z ω) +
          ((∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y) -
            HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0) := by
        rw [i02_mollify_spherePinned,
          stationaryField_split ρ t (F ω) ⟨fun u => H t u ω, (hH t).continuous ω⟩ z]
        ring
      rw [hdec] at hzs
      have t1 := abs_add_le
        ((coarseMollification ρ t ⟨fun u => H t u ω, (hH t).continuous ω⟩ z - H t z ω) +
          stationaryField ρ t (fineBelow (F ω) ⟨fun u => H t u ω, (hH t).continuous ω⟩) z +
          (H t z ω - H ((n : ℝ≥0) + 1) z ω))
        ((∫ y, mollifierTest ρ (dyadicScale t) z y * g ω y) -
            HigherDimLQGMetric.sphereAvg (fineCoarseSum F g ω) 1 0)
      have t2 := abs_add_three
        (coarseMollification ρ t ⟨fun u => H t u ω, (hH t).continuous ω⟩ z - H t z ω)
        (stationaryField ρ t (fineBelow (F ω) ⟨fun u => H t u ω, (hH t).continuous ω⟩) z)
        (H t z ω - H ((n : ℝ≥0) + 1) z ω)
      have hS1 := hsqrt n
      have hS1' : 1 ≤ S := hS ▸ hS1
      have hCA : C₁ + A₀ ≤ (C₁ + A₀ + 1) * S := by nlinarith only [hS1', hC₁, hA₀]
      have hBS : B * S = B₃ * S + (C₁ + A₀ + 1) * S := by rw [hB]; ring
      linarith only [hzs, t1, t2, b1, b2, b3, b4, hCA, hBS]
    have hcard := i02_card_grid_le (d := d) hR n t htn
    obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = Real.exp (l * ((n : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-c * s ^ 2) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := hEdef ▸ (Real.exp_pos _).le
    have hX1 : 1 ≤ X := hXdef ▸ hX n
    have e1 : Real.exp (-s ^ 2 / (C₁ * (Real.log (a / a) + 1))) ≤ E := by
      rw [hloga, zero_add, mul_one, hEdef]; exact hgauss hC₁ hc1 s
    have e2 : Real.exp (-c₂ * s ^ 2) ≤ E :=
      hEdef ▸ Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
    have e3 : Real.exp (-s ^ 2 / (2 * (Real.log 4 + 1))) ≤ E := hEdef ▸ hgauss (by positivity) hc3 s
    have e4 : Real.exp (-s ^ 2 / (2 * v₄)) ≤ E := hEdef ▸ hgauss (by positivity) hc4 s
    have hcard' : ((HigherDimLFPP.Osc.grid (0 : Space d) R a).card : ℝ) ≤ G * X := by
      rw [hG, hXdef, hl]; exact hcard
    have x1 : ((HigherDimLFPP.Osc.grid (0 : Space d) R a).card : ℝ) *
        (4 * Real.exp (-s ^ 2 / (C₁ * (Real.log (a / a) + 1)))) ≤ G * X * (4 * E) :=
      mul_le_mul hcard' (by linarith only [e1]) (by positivity) (by positivity)
    have x2 : ((HigherDimLFPP.Osc.grid (0 : Space d) R a).card : ℝ) *
        (C₂ * Real.exp (-c₂ * s ^ 2)) ≤ G * X * (C₂ * E) :=
      mul_le_mul hcard' (mul_le_mul_of_nonneg_left e2 hC₂.le) (by positivity) (by positivity)
    have hXE : E ≤ X * E := le_mul_of_one_le_left hE0 hX1
    have x3 : 2 * Real.exp (-s ^ 2 / (2 * (Real.log 4 + 1))) ≤ 2 * X * E := by
      linarith only [e3, hXE]
    have x4 : 4 * Real.exp (-s ^ 2 / (2 * v₄)) ≤ 4 * X * E := by linarith only [e4, hXE]
    have hsum : K₀ * X * E = G * X * (4 * E) + G * X * (C₂ * E) + 2 * X * E + 4 * X * E := by
      rw [hK₀]; ring
    calc P _ ≤ P (E1 ∪ E2 ∪ E3 ∪ E4) := measure_mono hsub
      _ ≤ P E1 + P E2 + P E3 + P E4 := i02_measure_union4_le P E1 E2 E3 E4
      _ ≤ ENNReal.ofReal (((HigherDimLFPP.Osc.grid (0 : Space d) R a).card *
            (4 * Real.exp (-s ^ 2 / (C₁ * (Real.log (a / a) + 1))))) +
          ((HigherDimLFPP.Osc.grid (0 : Space d) R a).card * (C₂ * Real.exp (-c₂ * s ^ 2))) +
          2 * Real.exp (-s ^ 2 / (2 * (Real.log 4 + 1))) + 4 * Real.exp (-s ^ 2 / (2 * v₄))) :=
        (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq
          (i02_ofReal_add4 (by positivity) (by positivity) (by positivity) (by positivity))
      _ ≤ ENNReal.ofReal (K₀ * X * E) :=
        ENNReal.ofReal_le_ofReal (by linarith only [x1, x2, x3, x4, hsum])
      _ = _ := by rw [hXdef, hEdef]
  · intro n t ht2 htd s hs
    have h3 := hshift hW n t ((n : ℝ≥0) + 1) ht2 (by rw [hnn1]; linarith)
      (by rw [hnn1]; exact htd) (hH t) (hH _) s hs
    refine le_trans (measure_mono ?_) (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro ω ⟨z, hz, hzs⟩
      refine ⟨z, hz, lt_of_le_of_lt ?_ hzs⟩
      have hS1 := hsqrt n
      have : B₃ * Real.sqrt ((n : ℝ) + 1) ≤ B * Real.sqrt ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (by positivity)
      linarith
    · have e3 : Real.exp (-s ^ 2 / (2 * (Real.log 4 + 1))) ≤ Real.exp (-c * s ^ 2) :=
        hgauss (by positivity) hc3 s
      have hE0 : 0 ≤ Real.exp (-c * s ^ 2) := (Real.exp_pos _).le
      have hX1 := hX n
      have hK6 : 6 ≤ K₀ := by rw [hK₀]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hX1 hE0,
        mul_le_mul_of_nonneg_right hK6 (mul_nonneg (zero_le_one.trans hX1) hE0)]

end PositiveQMetric.Interfaces
