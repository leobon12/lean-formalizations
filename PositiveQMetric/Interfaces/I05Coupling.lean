import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.Field.Source
import HigherDimLFPP.Field.Exists
import HigherDimLQGMetric.DGZ.Functionals

/-!
# I05: the pinned/stationary field coupling (SV-02.9), proved from F-0

The source field `h` of (2.3) and the stationary convolution field `X_t` of
§2.1 are built on one white noise by the landed F-0 construction
`PositiveQMetric.exists_smooth_source_field`: `h = H_{0,∞} + g − (H_{0,∞}+g)(σ)`
and `X_t = H_{0,∞} * ρ_{2^{-t}}` with the same fine field `H_{0,∞}`. For every
outcome, every real cutoff and every point,

`h * ρ_ε − X_t = g * ρ_ε − (H_{0,∞}+g)(σ)`,

so on a compact `V` the difference is at most `sup_{V'} |g| + |(H_{0,∞}+g)(σ)|`,
`V'` the closed `R_ρ`-neighbourhood of `V` (`ε ≤ 1`). F-0's
`IsPrePinnedVersion.joint_coarse_sphere_tail` gives this variable a Gaussian
tail. No independence and no cutoff-dependent constant is used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric

/-- Statement of step **SV-02.9**, "pinning, common-field kernel coupling, and
the indicator", first exact statement:

"For every bounded compact `V`, there is `Z_V≥0` with
`P(Z_V>s)≤Cexp(-cs²)` after adjusting constants at small `s`, and
`sup_V|(h*ρ_ε)-X_{log₂(1/ε)}|≤Z_V`, `0<ε≤1`."

Specialization: `V` is the closed coordinate cube of radius two. The joint
realization includes the actual stationary convolution integral and a pinned
field with the normalized LGF law. The constants and the error variable are
independent of the cutoff. This is no longer an input: it is proved below by
`i05_pinnedStationaryCoupling` from F-0. -/
def I05PinnedStationaryCoupling (p : Parameters) : Prop :=
  letI : NeZero p.d := ⟨by have := p.dimension; omega⟩
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (K : NoiseKernel p.d)
    (h : Ω → Distribution p.d) (X : ℝ≥0 → Space p.d → Ω → ℝ)
    (Z : Ω → ℝ) (c C : ℝ),
    IsProbabilityMeasure P ∧ IsWhiteNoise P W ∧
    HigherDimLQGMetric.IsNormalizedLGF h P ∧
    (∀ t ω, Continuous fun x => X t x ω) ∧
    (∀ t x, Measurable (X t x)) ∧
    (∀ t x, X t x =ᵐ[P] stationaryIntegral W K p.ρ t x) ∧
    0 < c ∧ 0 ≤ C ∧ (∀ ω, 0 ≤ Z ω) ∧
    (∀ u : ℝ, 0 ≤ u →
      P {ω | u < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2))) ∧
    ∀ᵐ ω ∂P, ∀ t, ∀ x ∈ HigherDimLFPP.DGZ.cbox (0 : Space p.d) 2,
      |mollify p.ρ (dyadicScale t) (h ω) x - X t x ω| ≤ Z ω

/-- The mollified pinned field minus the mollified fine field is the
mollified coarse field plus the pinning constant, for every sample. -/
theorem i05_mollify_pinned_sub {d : ℕ} (ρ : Mollifier d) (ε : Scale)
    (F : Distribution d) (g : C(Space d, ℝ)) (s : ℝ) (x : Space d) :
    mollify ρ ε (addConst (F + ofCont g) s) x - mollify ρ ε F x =
      (∫ u, mollifierTest ρ ε x u * g u) + s := by
  simp only [mollify]
  rw [addConst_apply, integral_mollifierTest, add_apply, ofCont_apply]
  ring

/-- A mollified continuous function is bounded by the supremum of the function
on the `R`-ball about the center, once `tsupport ρ ⊆ B_R(0)` and `ε ≤ 1`. -/
theorem i05_abs_integral_mollifierTest_mul_le {d : ℕ} (ρ : Mollifier d) {ε : Scale}
    (hε : ε.1 ≤ 1) {R : ℝ} (hR : tsupport ρ.1 ⊆ closedBall 0 R)
    (g : C(Space d, ℝ)) (x : Space d) {M : ℝ}
    (hM : ∀ u ∈ closedBall x R, |g u| ≤ M) :
    |∫ u, mollifierTest ρ ε x u * g u| ≤ M := by
  set φ := mollifierTest ρ ε x with hφdef
  have hφ : Integrable (fun u => φ u) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hpt : ∀ u, ‖φ u * g u‖ ≤ M * φ u := by
    intro u
    by_cases h0 : φ u = 0
    · simp only [h0, zero_mul, norm_zero, mul_zero, le_refl]
    have hu : u ∈ closedBall x R := by
      have hs : ε.1⁻¹ • (x - u) ∈ tsupport ρ.1 := by
        apply subset_tsupport
        rw [Function.mem_support]
        intro h
        apply h0
        simp only [φ, mollifierTest_apply, h, mul_zero]
      have hb := mem_closedBall_zero_iff.mp (hR hs)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ε.2] at hb
      have hR0 : 0 ≤ R := le_trans (mul_nonneg (inv_nonneg.mpr ε.2.le) (norm_nonneg _)) hb
      have hxu : ‖x - u‖ ≤ ε.1 * R := by rwa [inv_mul_le_iff₀ ε.2] at hb
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      nlinarith [ε.2]
    rw [norm_mul, Real.norm_of_nonneg (mollifierTest_nonneg ρ ε x u), Real.norm_eq_abs,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hM u hu) (mollifierTest_nonneg ρ ε x u)
  calc
    |∫ u, φ u * g u| = ‖∫ u, φ u * g u‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, M * φ u :=
      norm_integral_le_of_norm_le (hφ.const_mul M) (Filter.Eventually.of_forall hpt)
    _ = M := by rw [integral_const_mul, hφdef, integral_mollifierTest, mul_one]

/-- F-0's shifted Gaussian tail, rewritten in the SV-02.9 form
`P(Z>u) ≤ C exp(-c u²)` for every `u ≥ 0`. -/
theorem i05_gaussian_tail_normalize {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) {A v : ℝ} (hv : 0 < v)
    (h : ∀ t : ℝ, 0 ≤ t → P {ω | A + 2 * t < Z ω} ≤
      ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * v)))) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      P {ω | u < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  set c : ℝ := 1 / (32 * v) with hcdef
  have hc : 0 < c := by positivity
  have hexp1 : 1 ≤ Real.exp (c * (2 * A) ^ 2) := Real.one_le_exp (by positivity)
  refine ⟨c, 4 * Real.exp (c * (2 * A) ^ 2), hc, by positivity, fun u hu => ?_⟩
  by_cases huA : 2 * A ≤ u
  · have ht : 0 ≤ (u - A) / 2 := by linarith
    have hP := h ((u - A) / 2) ht
    rw [show A + 2 * ((u - A) / 2) = u by ring] at hP
    refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : Real.exp (-((u - A) / 2) ^ 2 / (2 * v)) ≤ Real.exp (-c * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hq : u / 4 ≤ (u - A) / 2 := by linarith
      have hsq : (u / 4) ^ 2 ≤ ((u - A) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
      have hcu : -c * u ^ 2 = -(u / 4) ^ 2 / (2 * v) := by
        rw [hcdef]; field_simp; ring
      rw [hcu, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    calc
      4 * Real.exp (-((u - A) / 2) ^ 2 / (2 * v)) ≤
          (4 * Real.exp (c * (2 * A) ^ 2)) * Real.exp (-c * u ^ 2) :=
        mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by positivity)
      _ = _ := rfl
  · replace huA := lt_of_not_ge huA
    calc
      P {ω | u < Z ω} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc, ← Real.exp_add]
        have hsq : u ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ hu huA.le 2
        have hnn : 0 ≤ c * (2 * A) ^ 2 + -c * u ^ 2 := by nlinarith
        have := Real.one_le_exp hnn
        linarith

/-- **SV-02.9 on an arbitrary compact set, for every white noise and kernel.**
F-0's joint construction carries the sphere-pinned field `h` (normalized LGF
law) and the fine field `H_{0,∞}`; the stationary convolution field is
`stationaryField ρ t (H_{0,∞})`. For every compact `V` there is one error
variable with a Gaussian tail bounding `|h*ρ_ε − X_t|` on `V` for **every**
outcome and every real cutoff `t ≥ 0`. -/
theorem i05_correction_bound (d : Dimension) (ρ : Mollifier d.1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d.1 → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d.1) :
    ∃ (F : Ω → Distribution d.1) (g : Ω → C(Space d.1, ℝ)),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F ∧
      IsNormalizedLGF (spherePinnedField F g) P ∧
      ∀ V : Set (Space d.1), IsCompact V →
        ∃ (Z : Ω → ℝ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ (∀ ω, 0 ≤ Z ω) ∧
          (∀ u : ℝ, 0 ≤ u →
            P {ω | u < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2))) ∧
          ∀ ω (t : ℝ≥0), ∀ x ∈ V,
            |mollify ρ (dyadicScale t) (spherePinnedField F g ω) x -
              stationaryField ρ t (F ω) x| ≤ Z ω := by
  have := hW.isProbabilityMeasure
  obtain ⟨F, g, hF, -, hg, -, hp, hn, -⟩ := exists_smooth_source_field d hW K
  refine ⟨F, g, hF, hn, fun V hV => ?_⟩
  obtain ⟨Rρ, hRρ⟩ := (isBounded_iff_subset_closedBall (0 : Space d.1)).1
    ρ.1.hasCompactSupport.isCompact.isBounded
  obtain ⟨RV, hRV⟩ := (isBounded_iff_subset_closedBall (0 : Space d.1)).1 hV.isBounded
  let V' : Set (Space d.1) := closedBall 0 (RV + Rρ)
  have hV' : IsCompact V' := isCompact_closedBall _ _
  obtain ⟨A, v, hA, hv, htail⟩ :=
    hp.joint_coarse_sphere_tail hW (by have := d.2; omega) hg hV'
  let Z : Ω → ℝ := fun ω => compactCoarseSup (fun x ω => g ω x) hg.continuous V' hV' ω +
    |sphereAvg (fineCoarseSum F g ω) 1 0|
  obtain ⟨c, C, hc, hC, hZtail⟩ := i05_gaussian_tail_normalize P Z hv htail
  refine ⟨Z, c, C, hc, hC, fun ω => add_nonneg (by unfold compactCoarseSup; exact norm_nonneg _)
    (abs_nonneg _), hZtail, ?_⟩
  intro ω t x hx
  have hsup : ∀ u ∈ closedBall x Rρ,
      |g ω u| ≤ compactCoarseSup (fun x ω => g ω x) hg.continuous V' hV' ω := by
    intro u hu
    have huV : u ∈ V' := by
      rw [mem_closedBall]
      exact (dist_triangle u x 0).trans
        (by linarith [mem_closedBall.mp hu, mem_closedBall.mp (hRV hx)])
    have : CompactSpace V' := isCompact_iff_compactSpace.mp hV'
    unfold compactCoarseSup
    have hle := ContinuousMap.norm_coe_le_norm
      (⟨fun y : V' => g ω y.1, (hg.continuous ω).comp continuous_subtype_val⟩ : C(V', ℝ))
      ⟨u, huV⟩
    simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk] using hle
  have hdiff := i05_mollify_pinned_sub ρ (dyadicScale t) (F ω) (g ω)
    (-sphereAvg (fineCoarseSum F g ω) 1 0) x
  change |mollify ρ (dyadicScale t) (addConst (F ω + ofCont (g ω))
    (-sphereAvg (fineCoarseSum F g ω) 1 0)) x - mollify ρ (dyadicScale t) (F ω) x| ≤ Z ω
  rw [hdiff]
  calc
    _ ≤ |∫ u, mollifierTest ρ (dyadicScale t) x u * g ω u| +
        |-sphereAvg (fineCoarseSum F g ω) 1 0| := abs_add_le _ _
    _ ≤ Z ω := by
      rw [abs_neg]
      exact add_le_add (i05_abs_integral_mollifierTest_mul_le ρ
        (dyadicScale_le_one t) hRρ (g ω) x hsup) le_rfl

/-- **SV-02.9, specialization used by I05: proved.** The canonical white noise
(`HigherDimLFPP.exists_isWhiteNoise`) and an admissible kernel
(`HigherDimLFPP.exists_isLFPPKernel`) realize `I05PinnedStationaryCoupling`. -/
theorem i05_pinnedStationaryCoupling (p : Parameters) : I05PinnedStationaryCoupling p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  obtain ⟨κ, hκ⟩ := HigherDimLFPP.exists_isLFPPKernel p.d
  let K : NoiseKernel p.d := ⟨κ, hκ⟩
  obtain ⟨F, g, hF, hn, hV⟩ := i05_correction_bound ⟨p.d, p.dimension⟩ p.ρ hW K
  obtain ⟨Z, c, C, hc, hC, hZ0, htail, hbound⟩ :=
    hV _ (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space p.d) 2)
  refine ⟨ℕ → ℝ, inferInstance, LQGDimension.ExistAsm.stdP, W, K, spherePinnedField F g,
    fun t x ω => stationaryField p.ρ t (F ω) x, Z, c, C, hW.isProbabilityMeasure, hW, hn,
    fun t ω => continuous_mollify _ _ _,
    fun t x => (measurable_distOn_apply _).comp hF.measurable,
    fun t x => stationaryField_ae_eq_integral K p.ρ t (fun φ => ?_) x,
    hc, hC, hZ0, htail, Filter.Eventually.of_forall fun ω t x hx => hbound ω t x hx⟩
  simpa only [fineVector_eq_wnsFine] using hF.ae_pairing φ

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i05_pinnedStationaryCoupling
