import PositiveQMetric.Field.Stationary

/-! # Stationarity and scale covariance of the compact-mollifier fields -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal NNReal
namespace PositiveQMetric
open HigherDimLFPP (scaleKernel simL2 simFun simST)
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The translated mollifier has the exact density covariance under positive dilations. -/
theorem mollifierTest_scale (ρ : Mollifier d) (r ε : Scale) (z x u : Space d) :
    mollifierTest ρ ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ (z + r.1 • x) (z + r.1 • u) =
      (r.1 ^ d)⁻¹ * mollifierTest ρ ε x u := by
  simp only [mollifierTest_apply]
  have he : (r.1 * ε.1)⁻¹ • ((z + r.1 • x) - (z + r.1 • u)) = ε.1⁻¹ • (x - u) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul]
    congr 1
    field_simp [r.2.ne', ε.2.ne']
  rw [he, mul_pow, mul_inv_rev]
  ring

omit [NeZero d] in
/-- The point kernel transforms by the white-noise Hilbert-space normalization. -/
theorem scaleKernel_scale (K : NoiseKernel d) (r : Scale) (z u y : Space d)
    {s : ℝ} (hs : 0 < s) :
    scaleKernel K.1 s (z + r.1 • u - y) =
      r.1 ^ (-((d : ℝ) + 1) / 2) *
        scaleKernel K.1 (r.1⁻¹ * s) (u - r.1⁻¹ • (y - z)) := by
  have ha : (r.1⁻¹ * s)⁻¹ • (u - r.1⁻¹ • (y - z)) =
      s⁻¹ • (z + r.1 • u - y) := by
    exact HigherDimLFPP.simST_arg (LinearIsometryEquiv.refl ℝ (Space d)) z u y r.2.ne' s
  unfold scaleKernel
  rw [ha]
  rw [Real.mul_rpow (inv_nonneg.mpr r.2.le) hs.le, ← mul_assoc, ← mul_assoc,
    HigherDimLFPP.sim_rpow_mul_inv_rpow r.2, one_mul]

/-- Spatial change of variables for the convolved noise kernel. -/
theorem wnsConv_mollifier_scale (K : NoiseKernel d) (ρ : Mollifier d) (r ε : Scale)
    (z x y : Space d) {s : ℝ} (hs : 0 < s) :
    KernelBand.wnsConv K s y
        (mollifierTest ρ ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ (z + r.1 • x)) =
      r.1 ^ (-((d : ℝ) + 1) / 2) *
        KernelBand.wnsConv K (r.1⁻¹ * s) (r.1⁻¹ • (y - z)) (mollifierTest ρ ε x) := by
  let f : Space d → ℝ := fun u => scaleKernel K.1 s (u - y) *
    mollifierTest ρ ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ (z + r.1 • x) u
  have hc : (∫ u, f (z + r.1 • u)) = (r.1 ^ d)⁻¹ * ∫ u, f u := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fun u => f (z + u)) r.1
      (hR := r.2.le)
    simpa only [finrank_euclideanSpace, Fintype.card_fin, integral_add_left_eq_self,
      smul_eq_mul] using h
  have he : (fun u => f (z + r.1 • u)) = fun u =>
      r.1 ^ (-((d : ℝ) + 1) / 2) * (r.1 ^ d)⁻¹ *
      (scaleKernel K.1 (r.1⁻¹ * s) (u - r.1⁻¹ • (y - z)) * mollifierTest ρ ε x u) := by
    funext u
    dsimp [f]
    rw [mollifierTest_scale, scaleKernel_scale K r z u y hs]
    ring
  unfold KernelBand.wnsConv
  change (∫ u, f u) = _
  calc
    (∫ u, f u) = r.1 ^ d * ∫ u, f (z + r.1 • u) := by
      rw [hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ r.2.ne'), one_mul]
    _ = _ := by
      rw [he, integral_const_mul]
      have hr : r.1 ^ d ≠ 0 := pow_ne_zero _ r.2.ne'
      field_simp

/-- The convolution vectors transform by the same white-noise isometry as the sharp fields. -/
theorem convolutionVector_scale (K : NoiseKernel d) (ρ : Mollifier d) (r b ε : Scale)
    (z x : Space d) :
    convolutionVector K ⟨r.1 * b.1, mul_pos r.2 b.2⟩ ρ
      ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ (z + r.1 • x) =
      simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2 (convolutionVector K b ρ ε x) := by
  apply Lp.ext
  filter_upwards [(KernelBand.memLp_wnsFn_fine K (mul_pos r.2 b.2)
    (mollifierTest ρ ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ (z + r.1 • x))).coeFn_toLp,
    HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2
      (convolutionVector K b ρ ε x),
    HigherDimLFPP.simFun_congr (LinearIsometryEquiv.refl ℝ (Space d)) z r.2
      (KernelBand.memLp_wnsFn_fine K b.2 (mollifierTest ρ ε x)).coeFn_toLp] with p h1 h2 h3
  rw [show (convolutionVector K ⟨r.1 * b.1, mul_pos r.2 b.2⟩ ρ
      ⟨r.1 * ε.1, mul_pos r.2 ε.2⟩ (z + r.1 • x) : ℝ × Space d → ℝ) p = _ from h1, h2]
  rw [show simFun (LinearIsometryEquiv.refl ℝ (Space d)) z r.1
    (convolutionVector K b ρ ε x) p = _ from h3]
  obtain ⟨s, y⟩ := p
  have hm : r.1⁻¹ * s ∈ Ioo (0 : ℝ) b.1 ↔ s ∈ Ioo 0 (r.1 * b.1) := by
    simp only [mem_Ioo, inv_mul_eq_div, div_pos_iff_of_pos_right r.2, div_lt_iff₀ r.2]
    rw [mul_comm b.1 r.1]
  change (Ioo 0 (r.1 * b.1)).indicator _ s =
    r.1 ^ (-((d : ℝ) + 1) / 2) *
      (Ioo 0 b.1).indicator (fun t => KernelBand.wnsConv K t (r.1⁻¹ • (y-z))
        (mollifierTest ρ ε x)) (r.1⁻¹ * s)
  by_cases hs : s ∈ Ioo 0 (r.1 * b.1)
  · rw [indicator_of_mem hs, indicator_of_mem (hm.mpr hs)]
    exact wnsConv_mollifier_scale K ρ r ε z x y hs.1
  · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hm.mp h)), mul_zero]

/-- Scaling and translation hold jointly for every family of convolution coordinates. -/
theorem convolutionIntegral_scaling {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {W : WhiteNoiseIndex d → Ω → ℝ}
    {W' : WhiteNoiseIndex d → Ω' → ℝ} (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W')
    (K : NoiseKernel d) (ρ : Mollifier d) (r : Scale) (z : Space d)
    {I : Type*} (b ε : I → Scale) (x : I → Space d) :
    P.map (fun ω i => convolutionIntegral W K ⟨r.1 * (b i).1, mul_pos r.2 (b i).2⟩ ρ
      ⟨r.1 * (ε i).1, mul_pos r.2 (ε i).2⟩ (z + r.1 • x i) ω) =
      P'.map (fun ω i => convolutionIntegral W' K (b i) ρ (ε i) (x i) ω) := by
  simp only [convolutionIntegral, convolutionVector_scale]
  exact (hW.comp_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z r.2).map_eq hW'
    (fun i => convolutionVector K (b i) ρ (ε i) (x i))

/-- In particular, the convolution fields are stationary under all translations. -/
theorem convolutionIntegral_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (ρ : Mollifier d) (b ε : Scale) (z : Space d) :
    P.map (fun ω x => convolutionIntegral W K b ρ ε (z + x) ω) =
      P.map (fun ω x => convolutionIntegral W K b ρ ε x ω) := by
  simpa using convolutionIntegral_scaling hW hW K ρ
    ⟨1, zero_lt_one⟩ z (fun _ : Space d => b) (fun _ => ε) id

/-- Multiplication of the physical scales corresponding to the nonnegative time split. -/
theorem dyadicScale_mul_sub (k t : ℝ≥0) (hkt : k ≤ t) :
    (dyadicScale k).1 * (dyadicScale (t-k)).1 = (dyadicScale t).1 := by
  change (2 : ℝ) ^ (-(k : ℝ)) * 2 ^ (-((t-k : ℝ≥0) : ℝ)) = 2 ^ (-(t : ℝ))
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), NNReal.coe_sub hkt]
  congr 1
  ring

/-- The fine term of (2.10), evaluated at `2⁻ᵏ x + z`, has the entire law of `X_{t-k}`. -/
theorem convolution_fine_scaling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (ρ : Mollifier d) (k t : ℝ≥0) (hkt : k ≤ t) (z : Space d) :
    P.map (fun ω x => convolutionIntegral W K (dyadicScale k) ρ (dyadicScale t)
      (z + (dyadicScale k).1 • x) ω) =
      P.map (fun ω x => stationaryIntegral W K ρ (t-k) x ω) := by
  have hb : (⟨(dyadicScale k).1 * 1, mul_pos (dyadicScale k).2 zero_lt_one⟩ : Scale) =
      dyadicScale k := Subtype.ext (mul_one _)
  have he : (⟨(dyadicScale k).1 * (dyadicScale (t-k)).1,
      mul_pos (dyadicScale k).2 (dyadicScale (t-k)).2⟩ : Scale) = dyadicScale t :=
    Subtype.ext (dyadicScale_mul_sub k t hkt)
  simpa only [hb, he, stationaryIntegral, id_eq] using convolutionIntegral_scaling hW hW K ρ
    (dyadicScale k) z (fun _ : Space d => ⟨1, zero_lt_one⟩)
    (fun _ => dyadicScale (t-k)) id

end PositiveQMetric
