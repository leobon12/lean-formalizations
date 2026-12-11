import PositiveQMetric.S11.LFPPArray
import PositiveQMetric.S11.AnnularBlock
import PositiveQMetric.S11.Confinement
import PositiveQMetric.Field.GaussianPairing

/-!
# Field-law consequences of the inputs, for the realization wiring

SV-11.1, SV-11.3, SV-11.4 and SV-11.9; paper text lines 2154–2228 and 2286–2300.
All statements here are about the pinned field law `μ_h = fieldLaw p` and the actual LFPP.

* `prop112_block`: Lemma 2.9's block estimate for the Proposition 11.2 success bits, from E-24's
  proved `e24_annular_density_from_fine_blocks` (through `s11_annularBlockInput_of_labelSystem`)
  and the law of the white-noise realization of the field.
* Large barriers (Lemma 2.1 part, from F-0): the pathwise scaling representation
  `boundaryVal_bigCube_scaling` of the crossing of `B_(2^(j+1)) \ B_(2^j)`, the law invariance of
  the rescaled field (`shiftField_law`, F-0 `wholeSpace_scaling`), and the Gaussian sphere average
  with variance at most `j log 2 + V₀` (`sphereAvg_gaussian`, F-0 `gaussian_sphere_pairing`,
  `wholeSpace_largeSphere_variance`).
* `point_moment_rational`: every fixed rational point distance has a uniform positive moment
  (chaining (12.1) along a segment).
* `menu_moment`: the deterministic-vertex menu moments of SV-11.9 from (12.1).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly HigherDimLQGMetric

variable {p : Parameters} {ε : ℕ → Scale}

/-! ### Lemma 2.9 through E-24 -/

open Classical in
/-- Lemma 2.9's block estimate for the success bits, under the field law. -/
theorem prop112_block (I2 : S11Prop112 p ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ θ : ℕ → I2.Θ, ∃ M : ℕ → ℝ,
      S11AnnularBlockInput (fieldLaw p) L
        (fun k n z m h => I2.bit (θ k) (M k) n z m h) := by
  obtain ⟨L, hL, θ, M, hblock⟩ := s11_annularBlockInput_of_labelSystem I2.PW I2.W I2.whiteNoise
    I2.kernel I2.γ I2.hR I2.hla I2.hlab I2.hδ I2.hδsmall I2.U I2.hU I2.labels I2.scale I2.hscale
    I2.cut
  refine ⟨L, hL, θ, M, fun B hB => ?_⟩
  obtain ⟨C0, hC0⟩ := hblock B hB
  refine ⟨C0, fun z N m hm => ?_⟩
  filter_upwards [hC0 z N m hm] with n hn
  let g : Distribution p.d → (Fin N → Bool) := fun h i => I2.bit (θ C0) (M C0) n z (m i) h
  have hg : Measurable g := measurable_pi_iff.mpr fun i => I2.measurable_bit _ _ _ _ _
  let T : Set (Fin N → Bool) :=
    {b | (((Finset.univ.filter (fun i => b i = true)).card : ℕ) : ℝ) < (N : ℝ) / 2}
  have hS : MeasurableSet (g ⁻¹' T) := hg (Set.to_countable T).measurableSet
  have hset : I2.field ⁻¹' (g ⁻¹' T) =
      {ω | (((Finset.univ.filter (fun i =>
        decide (ω ∈ I2.labels.full (θ C0) (M C0) (I2.scale (m i)) (I2.cut n (m i))
          (HigherDimLFPP.ratPt z)) = true)).card : ℕ) : ℝ) < (N : ℝ) / 2} := by
    ext ω
    simp only [mem_preimage, mem_setOf_eq, T, g, I2.full_eq, decide_eq_true_eq]
  have hlaw := measure_preimage_of_map I2.measurable_field I2.field_law hS
  change fieldLaw p (g ⁻¹' T) ≤ _
  rw [← hlaw, hset]
  exact hn

/-! ### Lemma 2.1 for the large barriers (F-0) -/

theorem ratPt_zero (d : ℕ) : HigherDimLFPP.ratPt (0 : Fin d → ℚ) = 0 := by
  ext i
  simp [HigherDimLFPP.ratPt]

theorem bigCube_openSet_eq (d j : ℕ) (s : ℝ) (hs : (2 : ℝ) ^ j = s) :
    (bigCube d j).openSet = HigherDimLFPP.DGZ.obox 0 s := by
  ext x
  rw [mem_bigCube_iff, ← hs]
  simp only [HigherDimLFPP.DGZ.obox, mem_setOf_eq]
  simp

/-- The sphere average at radius `2^j` about the origin. -/
def sphereG (j : ℕ) (h : Distribution p.d) : ℝ := sphereAvg h (twoPowScale j).1 0

/-- The recentred rescaled field `h(2^j ·) − h_(2^j)(0)`. -/
def shiftField (j : ℕ) (h : Distribution p.d) : Distribution p.d :=
  addConst (affineComp (twoPowScale j).1 0 h) (-sphereAvg h (twoPowScale j).1 0)

theorem measurable_sphereG (j : ℕ) : Measurable (sphereG (p := p) j) :=
  measurable_sphereAvg_left _ 0

theorem measurable_shiftField (j : ℕ) : Measurable (shiftField (p := p) j) :=
  measurable_addConst.comp ((measurable_affineComp _ 0).prodMk
    (measurable_sphereAvg_left _ 0).neg)

/-- Lemma 2.1 scaling (F-0): the rescaled recentred field has the field law. -/
theorem shiftField_law (j : ℕ) : (fieldLaw p).map (shiftField j) = fieldLaw p :=
  wholeSpace_scaling ⟨p.d, p.dimension⟩ (twoPowScale j) 0

/-- The normalizer ratio `2^j a_(ε/2^j)/a_ε` of the scaling representation. -/
def barrierRatio (p : Parameters) (ε : Scale) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * a p (divScale ε (twoPowScale j)) / a p ε

/-- The normalized unit crossing of the rescaled field, at the rescaled cutoff. -/
def unitCrossing (ε : Scale) (j : ℕ) (h : Distribution p.d) : ℝ≥0∞ :=
  boundaryVal p (divScale ε (twoPowScale j)) (bigCube p.d 0) (bigCube p.d 1) (shiftField j h)

theorem boundaryVal_concentric (ε : Scale) (V W : RationalCube p.d) (s₁ s₂ : ℝ)
    (hV : V.openSet = HigherDimLFPP.DGZ.obox 0 s₁) (hW : W.openSet = HigherDimLFPP.DGZ.obox 0 s₂)
    (h : Distribution p.d) :
    boundaryVal p ε V W h =
      ENNReal.ofReal (a p ε)⁻¹ * cubeCrossing (lfppDistance p.ξ.1 p.ρ ε h) 0 s₁ s₂ := by
  unfold boundaryVal cubeCrossing
  rw [hV, hW, ENNReal.mul_iInf_of_ne (by simpa using (a_pos p ε)) ENNReal.ofReal_ne_top]
  refine iInf_congr fun u => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using (a_pos p ε)) ENNReal.ofReal_ne_top]
  refine iInf_congr fun hu => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using (a_pos p ε)) ENNReal.ofReal_ne_top]
  refine iInf_congr fun v => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using (a_pos p ε)) ENNReal.ofReal_ne_top]
  refine iInf_congr fun hv => ?_
  rw [ofReal_prelimitMetric]
  rfl

/-- SV-11.4's scaling representation, pathwise for the actual LFPP:
`X_(n,j) = (2^j a_(ε/2^j)/a_ε) e^(ξ h_(2^j)(0)) Y_(n,j)`. -/
theorem boundaryVal_bigCube_scaling (ε : Scale) (j : ℕ) (h : Distribution p.d) :
    boundaryVal p ε (bigCube p.d j) (bigCube p.d (j + 1)) h =
      ENNReal.ofReal (barrierRatio p ε j * Real.exp (p.ξ.1 * sphereG j h)) *
        unitCrossing ε j h := by
  have hj : (2 : ℝ) ^ j = (twoPowScale j).1 * 1 := by simp [twoPowScale]
  have hj1 : (2 : ℝ) ^ (j + 1) = (twoPowScale j).1 * 2 := by simp [twoPowScale, pow_succ]
  rw [boundaryVal_concentric ε _ _ _ _ (bigCube_openSet_eq p.d j _ hj)
    (bigCube_openSet_eq p.d (j + 1) _ hj1) h,
    cubeCrossing_affine p.ξ.1 p.ρ ε (twoPowScale j) h 0 (sphereG j h) 1 2]
  unfold unitCrossing
  rw [boundaryVal_concentric _ _ _ 1 2 (bigCube_openSet_eq p.d 0 1 (by simp))
    (bigCube_openSet_eq p.d 1 2 (by simp))]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have ha := a_pos p ε
  have ha' := a_pos p (divScale ε (twoPowScale j))
  have hR : 0 ≤ barrierRatio p ε j * Real.exp (p.ξ.1 * sphereG j h) :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) ha'.le) ha.le) (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_mul hR]
  congr 1
  simp only [barrierRatio, sphereG, twoPowScale]
  field_simp
  exact (div_self ha'.ne').symm

/-- Lemma 2.1 (F-0): the sphere average at `2^j` is centred Gaussian with variance
`≤ j log 2 + V₀`. -/
theorem sphereG_gaussian : ∃ V₀ : ℝ, 0 ≤ V₀ ∧ ∀ j : ℕ,
    HasGaussianLaw (sphereG (p := p) j) (fieldLaw p) ∧
      (∫ h, sphereG (p := p) j h ∂fieldLaw p) = 0 ∧
      variance (sphereG (p := p) j) (fieldLaw p) ≤ Real.log 2 * j + V₀ := by
  obtain ⟨C, hC⟩ := wholeSpace_largeSphere_variance ⟨p.d, p.dimension⟩
  refine ⟨max C 0, le_max_right _ _, fun j => ?_⟩
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hH := (wholeSpaceLaw_characterization ⟨p.d, p.dimension⟩).2.1.1
  haveI := wholeSpaceLaw_probability ⟨p.d, p.dimension⟩
  obtain ⟨hG, h0, -⟩ := gaussian_sphere_pairing hd (P := wholeSpaceLaw ⟨p.d, p.dimension⟩)
    (H := id) hH
    (wholeSpace_isGaussianProcess_apply ⟨p.d, p.dimension⟩)
    (wholeSpace_integral_apply ⟨p.d, p.dimension⟩) (twoPowScale j) 0
  refine ⟨hG, h0, ?_⟩
  have hv := hC (twoPowScale j) (by simp [twoPowScale]; exact one_le_pow₀ (by norm_num))
  have hlog : Real.log (twoPowScale j).1 = Real.log 2 * j := by
    simp [twoPowScale, Real.log_pow, mul_comm]
  rw [hlog] at hv
  have := (abs_le.mp hv).2
  change variance (fun h => sphereAvg h (twoPowScale j).1 0) (wholeSpaceLaw _) ≤ _
  linarith [le_max_left C 0]

/-- The unit crossings of the rescaled field have the field law of the unit crossing. -/
theorem lintegral_unitCrossing (ε : Scale) (j : ℕ) (q : ℝ) :
    ∫⁻ h, unitCrossing ε j h ^ q ∂fieldLaw p =
      ∫⁻ h, boundaryVal p (divScale ε (twoPowScale j)) (bigCube p.d 0) (bigCube p.d 1) h ^ q
        ∂fieldLaw p := by
  have hf : Measurable fun h : Distribution p.d =>
      boundaryVal p (divScale ε (twoPowScale j)) (bigCube p.d 0) (bigCube p.d 1) h ^ q :=
    (measurable_boundaryVal p _ _ _).pow_const q
  change ∫⁻ h, (fun h => boundaryVal p (divScale ε (twoPowScale j)) (bigCube p.d 0)
      (bigCube p.d 1) h ^ q) (shiftField j h) ∂fieldLaw p = _
  rw [← lintegral_map hf (measurable_shiftField j), shiftField_law]

theorem measurable_unitCrossing (ε : Scale) (j : ℕ) : Measurable (unitCrossing (p := p) ε j) :=
  (measurable_boundaryVal p _ _ _).comp (measurable_shiftField j)

/-! ### Point moments from (12.1) -/

theorem smallScales_lt {t : ℝ} (ht : 0 < t) : ∀ᶠ ε : Scale in smallScales, ε.1 < t :=
  (tendsto_comap : Tendsto Subtype.val smallScales (𝓝 (0 : ℝ))).eventually (gt_mem_nhds ht)

theorem pointVal_eq (ε : Scale) (x y : Fin p.d → ℚ) (h : Distribution p.d) :
    pointVal p ε x y h = normalizedLFPP p ε h (HigherDimLFPP.ratPt x, HigherDimLFPP.ratPt y) :=
  ofReal_prelimitMetric p ε h _

theorem normalizedLFPP_chain (ε : Scale) (h : Distribution p.d) (w : ℕ → Space p.d) (k : ℕ) :
    normalizedLFPP p ε h (w 0, w k) ≤
      ∑ i ∈ Finset.range k, normalizedLFPP p ε h (w i, w (i + 1)) := by
  induction k with
  | zero =>
    rw [← ofReal_prelimitMetric, (prelimitMetric p ε h).apply_self]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add ih le_rfl)
    simp only [← ofReal_prelimitMetric]
    exact (ENNReal.ofReal_le_ofReal ((prelimitMetric p ε h).apply_triangle _ _ _)).trans
      ENNReal.ofReal_add_le

/-- SV-11.1/SV-11.2: every fixed rational point distance has a uniform positive moment. -/
theorem point_moment_rational (I3 : S11PointMomentLFPP p) (x y : Fin p.d → ℚ) :
    ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ ε in smallScales,
      ∫⁻ h, pointVal p ε x y h ^ q ∂fieldLaw p ≤ K := by
  set X := HigherDimLFPP.ratPt x
  set Y := HigherDimLFPP.ratPt y
  obtain ⟨q, β, C, δ₀, ε₀, hq, hβ, hC, hδ₀, hε₀, hmom⟩ := I3 (‖X‖ + ‖Y‖)
  refine ⟨q, hq, ?_⟩
  by_cases hXY : X = Y
  · refine ⟨0, ENNReal.zero_ne_top, Eventually.of_forall fun ε => le_of_eq ?_⟩
    apply lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h => ?_)
    simp only [Pi.zero_apply]
    show ENNReal.ofReal ((prelimitMetric p ε h).1 (X, Y)) ^ q = 0
    rw [← hXY, (prelimitMetric p ε h).apply_self, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hq]
  have hdist : 0 < dist X Y := dist_pos.mpr hXY
  set k : ℕ := ⌈dist X Y / δ₀⌉₊ + 1 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  let w : ℕ → Space p.d := fun i => X + ((i : ℝ) / k) • (Y - X)
  have hw0 : w 0 = X := by
    show X + (((0 : ℕ) : ℝ) / k) • (Y - X) = X
    simp
  have hwk : w k = Y := by
    show X + ((k : ℝ) / k) • (Y - X) = Y
    rw [div_self hk0.ne', one_smul, add_sub_cancel]
  have hstep (i : ℕ) : dist (w i) (w (i + 1)) = dist X Y / k := by
    have hsub : w i - w (i + 1) = (-(1 / (k : ℝ))) • (Y - X) := by
      simp only [w]
      push_cast
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr hk0), ← dist_eq_norm, dist_comm]
    ring
  have hstep_le : dist X Y / k ≤ δ₀ := by
    rw [div_le_iff₀ hk0]
    have := Nat.le_ceil (dist X Y / δ₀)
    rw [div_le_iff₀ hδ₀] at this
    have hk' : (⌈dist X Y / δ₀⌉₊ : ℝ) ≤ k := by rw [hk]; push_cast; linarith
    nlinarith
  have hnorm (i : ℕ) (hi : i ≤ k) : ‖w i‖ ≤ ‖X‖ + ‖Y‖ := by
    have ht0 : (0 : ℝ) ≤ (i : ℝ) / k := by positivity
    have ht1 : (i : ℝ) / k ≤ 1 := (div_le_one hk0).mpr (by exact_mod_cast hi)
    simp only [w]
    rw [show X + ((i : ℝ) / k) • (Y - X) = (1 - (i : ℝ) / k) • X + ((i : ℝ) / k) • Y by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg ht0]
    nlinarith [norm_nonneg X, norm_nonneg Y]
  -- One bound per link, then sum.
  set b : ℝ≥0∞ := ENNReal.ofReal (C * (dist X Y / k) ^ β) with hb
  refine ⟨(k : ℝ≥0∞) ^ q * ∑ _i ∈ Finset.range k, b, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top k))
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have hpos : 0 < min (dist X Y / k) ε₀ := lt_min (by positivity) hε₀
  filter_upwards [smallScales_lt hpos] with ε hε
  have hεlink : ε.1 < dist X Y / k := hε.trans_le (min_le_left _ _)
  have hε0 : ε.1 ≤ ε₀ := hε.le.trans (min_le_right _ _)
  have hlink (i : ℕ) (hi : i < k) :
      ∫⁻ h, normalizedLFPP p ε h (w i, w (i + 1)) ^ q ∂fieldLaw p ≤ b := by
    have := hmom (w i) (w (i + 1)) (hnorm i hi.le) (hnorm (i + 1) hi) (by rw [hstep]; positivity)
      (by rw [hstep]; exact hstep_le) ε (by rw [hstep]; exact hεlink) hε0
    rwa [hstep] at this
  have hptw (h : Distribution p.d) : pointVal p ε x y h ^ q ≤
      (k : ℝ≥0∞) ^ q * ∑ i ∈ Finset.range k, normalizedLFPP p ε h (w i, w (i + 1)) ^ q := by
    rw [pointVal_eq]
    have hc := normalizedLFPP_chain ε h w k
    rw [hw0, hwk] at hc
    have hsup : ∑ i ∈ Finset.range k, normalizedLFPP p ε h (w i, w (i + 1)) ≤
        (k : ℝ≥0∞) * (Finset.range k).sup fun i => normalizedLFPP p ε h (w i, w (i + 1)) := by
      have := Finset.sum_le_card_nsmul (Finset.range k)
        (fun i => normalizedLFPP p ε h (w i, w (i + 1)))
        ((Finset.range k).sup fun i => normalizedLFPP p ε h (w i, w (i + 1)))
        (fun i hi => Finset.le_sup (f := fun i => normalizedLFPP p ε h (w i, w (i + 1))) hi)
      simpa [nsmul_eq_mul] using this
    calc normalizedLFPP p ε h (X, Y) ^ q
        ≤ ((k : ℝ≥0∞) * (Finset.range k).sup fun i => normalizedLFPP p ε h (w i, w (i + 1))) ^ q :=
          ENNReal.rpow_le_rpow (hc.trans hsup) hq.le
      _ = (k : ℝ≥0∞) ^ q * ((Finset.range k).sup fun i =>
            normalizedLFPP p ε h (w i, w (i + 1))) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ _ := by
          gcongr
          exact s11_finite_menu_power_le_sum _ _ hq
  calc ∫⁻ h, pointVal p ε x y h ^ q ∂fieldLaw p
      ≤ ∫⁻ h, (k : ℝ≥0∞) ^ q *
          ∑ i ∈ Finset.range k, normalizedLFPP p ε h (w i, w (i + 1)) ^ q ∂fieldLaw p :=
        lintegral_mono hptw
    _ = (k : ℝ≥0∞) ^ q * ∑ i ∈ Finset.range k,
          ∫⁻ h, normalizedLFPP p ε h (w i, w (i + 1)) ^ q ∂fieldLaw p := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
          (measurable_normalizedLFPP_field p ε _).pow_const q),
          lintegral_finset_sum _ fun i _ => (measurable_normalizedLFPP_field p ε _).pow_const q]
    _ ≤ (k : ℝ≥0∞) ^ q * ∑ _i ∈ Finset.range k, b := by
        gcongr with i hi
        exact hlink i (Finset.mem_range.mp hi)

/-- SV-11.9's deterministic-vertex menu moments from (12.1), at a fixed centre, for levels shifted
by a finite `j₀`; geometric decay `C θ^j` with `θ = 2^(-β) < 1`. -/
theorem menu_moment (I3 : S11PointMomentLFPP p) (I2 : S11Prop112 p ε) (x₀ : Fin p.d → ℚ) :
    ∃ q : ℝ, 0 < q ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ θ : ℝ≥0∞, θ < 1 ∧ ∃ j₀ : ℕ,
      ∀ j, ∀ v ∈ I2.menu x₀ (j + j₀), ∀ᶠ e in smallScales,
        ∫⁻ h, pointVal p e x₀ v h ^ q ∂fieldLaw p ≤ C * θ ^ j := by
  set X := HigherDimLFPP.ratPt x₀
  set Cm : ℝ := max I2.menuRadius 0 with hCm
  have hCm0 : 0 ≤ Cm := le_max_right _ _
  obtain ⟨q, β, C, δ₀, ε₀, hq, hβ, hC, hδ₀, hε₀, hmom⟩ := I3 (‖X‖ + Cm)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, Cm * (1 / 2 : ℝ) ^ j₀ ≤ δ₀ := by
    have ht : Tendsto (fun j : ℕ => Cm * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul Cm
    obtain ⟨j₀, hj⟩ := (ht.eventually (gt_mem_nhds hδ₀)).exists
    exact ⟨j₀, hj.le⟩
  refine ⟨q, hq, ENNReal.ofReal (C * (Cm * (1 / 2 : ℝ) ^ j₀) ^ β), ENNReal.ofReal_ne_top,
    ENNReal.ofReal ((1 / 2 : ℝ) ^ β), ?_, j₀, fun j v hv => ?_⟩
  · rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  set V := HigherDimLFPP.ratPt v
  have hclose : dist V X ≤ Cm * (1 / 2 : ℝ) ^ (j + j₀) :=
    (I2.menu_close x₀ (j + j₀) v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpow : (1 / 2 : ℝ) ^ (j + j₀) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hgeo : Cm * (1 / 2 : ℝ) ^ (j + j₀) ≤ Cm * (1 / 2 : ℝ) ^ j₀ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hCm0
  by_cases hVX : V = X
  · refine Eventually.of_forall fun e => le_trans (le_of_eq ?_) bot_le
    apply lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h => ?_)
    simp only [Pi.zero_apply]
    show ENNReal.ofReal ((prelimitMetric p e h).1 (X, V)) ^ q = 0
    rw [hVX, (prelimitMetric p e h).apply_self, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hq]
  have hdist : 0 < dist X V := dist_pos.mpr (Ne.symm hVX)
  have hpos : 0 < min (dist X V) ε₀ := lt_min hdist hε₀
  filter_upwards [smallScales_lt hpos] with e he
  have hXV : dist X V ≤ Cm * (1 / 2 : ℝ) ^ (j + j₀) := by rw [dist_comm]; exact hclose
  have hVn : ‖V‖ ≤ ‖X‖ + Cm := by
    have h1 := norm_sub_norm_le V X
    rw [← dist_eq_norm] at h1
    have h2 : Cm * (1 / 2 : ℝ) ^ (j + j₀) ≤ Cm := mul_le_of_le_one_right hCm0 hpow
    linarith
  have hb := hmom X V (le_add_of_nonneg_right hCm0) hVn
    hdist (hXV.trans (hgeo.trans hj₀)) e (he.trans_le (min_le_left _ _))
    (he.le.trans (min_le_right _ _))
  have heq : ∫⁻ h, pointVal p e x₀ v h ^ q ∂fieldLaw p =
      ∫⁻ h, normalizedLFPP p e h (X, V) ^ q ∂fieldLaw p := by
    simp only [pointVal_eq]
    rfl
  rw [heq]
  refine hb.trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : dist X V ^ β ≤ (Cm * (1 / 2 : ℝ) ^ (j + j₀)) ^ β :=
    Real.rpow_le_rpow dist_nonneg hXV hβ.le
  have h2 : (Cm * (1 / 2 : ℝ) ^ (j + j₀)) ^ β =
      (Cm * (1 / 2 : ℝ) ^ j₀) ^ β * ((1 / 2 : ℝ) ^ β) ^ j := by
    rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ j), ← mul_assoc,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_pow_comm (by norm_num)]
  rw [mul_assoc, ← h2]
  exact mul_le_mul_of_nonneg_left h1 hC

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.prop112_block
#print axioms PositiveQMetric.S11.boundaryVal_bigCube_scaling
#print axioms PositiveQMetric.S11.sphereG_gaussian
#print axioms PositiveQMetric.S11.point_moment_rational
#print axioms PositiveQMetric.S11.menu_moment
