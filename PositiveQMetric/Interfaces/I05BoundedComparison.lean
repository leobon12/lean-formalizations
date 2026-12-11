import PositiveQMetric.Interfaces.I05Inputs
import PositiveQMetric.Interfaces.I05Coupling
import PositiveQMetric.Field.Normalizer
import HigherDimLFPP.Exist.Lemma35
import HigherDimLQGMetric.DGZ.NondegBounded
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# I05: bounded comparison for the pinned compact mollification

The source inverse crossing moment is used before pinning. A single uniform
field-error event (the SV-02.9 coupling, proved in `I05Coupling.lean`)
transfers an upper point quantile and a lower crossing probability, with fixed
probability margins. This uses no equality between the stationary point
normalizer and the pinned median.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric.DGZ

private theorem i05_across_le_crossing (p : Parameters) (ε : Scale)
    (h : Distribution p.d) :
    ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ ε h) 0 (1 / 2) (1 / 4)) ≤
      crossing p ε (referenceAnnulus p) h := by
  unfold crossing
  refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
  change _ ≤ weightedDistanceIn p.ξ.1 (mollify p.ρ ε h) univ x y
  rw [weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify p.ρ ε h)
    (pcwJoined_univ x y)]
  exact ENNReal.ofReal_le_ofReal (acrossDist_le_lfppMetric
    (nd_frontier_obox_subset_lsph _ hx) (nd_frontier_obox_subset_lsph _ hy))

private theorem i05_gaussian_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) {c C : ℝ} (hc : 0 < c)
    (htail : ∀ u : ℝ, 0 ≤ u →
      P {ω | u < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2))) :
    ∃ M : ℝ, 0 ≤ M ∧ P {ω | M < Z ω} ≤ (8 : ℝ≥0∞)⁻¹ := by
  have hquad : Tendsto (fun u : ℝ => c * u ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop hc
  have hlim : Tendsto (fun u : ℝ => C * Real.exp (-c * u ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_mul, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hquad)
  obtain ⟨M, hM, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))).exists
  refine ⟨M, hM, (htail M hM).trans ?_⟩
  exact (ENNReal.ofReal_le_ofReal hsmall.le).trans_eq
    (by norm_num [ENNReal.ofReal_div_of_pos])

private theorem i05_scale_is_dyadic (ε : Scale) (hε : ε.1 ≤ 1) :
    ∃ t : ℝ≥0, dyadicScale t = ε := by
  have hlog : Real.log ε.1 ≤ 0 := Real.log_nonpos ε.2.le hε
  let t : ℝ≥0 := ⟨-Real.log ε.1 / Real.log 2,
    div_nonneg (neg_nonneg.mpr hlog) (Real.log_pos (by norm_num)).le⟩
  refine ⟨t, Subtype.ext ?_⟩
  change (2 : ℝ) ^ (-(-Real.log ε.1 / Real.log 2)) = ε.1
  rw [Real.rpow_def_of_pos (by norm_num)]
  have he : Real.log 2 * -(-Real.log ε.1 / Real.log 2) = Real.log ε.1 := by
    field_simp
  rw [he, Real.exp_log ε.2]

private theorem i05_inverse_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : ℝ} {S : Ω → ℝ} (hS : Measurable S)
    (hSpos : ∀ ω, 0 < S ω) {M : ℝ≥0∞} (hM : M < ∞)
    (hmoment : (∫⁻ ω, ENNReal.ofReal b / ENNReal.ofReal (S ω) ∂P) ≤ M) :
    P {ω | S ω ≤ b / (8 * (M.toReal + 1))} ≤ (8 : ℝ≥0∞)⁻¹ := by
  let T : ℝ := 8 * (M.toReal + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hsub : {ω | S ω ≤ b / T} ⊆
      {ω | ENNReal.ofReal T ≤ ENNReal.ofReal b / ENNReal.ofReal (S ω)} := by
    intro ω hω
    apply (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (hSpos ω)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2
    rw [← ENNReal.ofReal_mul hT.le]
    exact ENNReal.ofReal_le_ofReal (by
      have h := (le_div_iff₀ hT).mp hω
      simpa only [mul_comm] using h)
  have hmarkov := meas_ge_le_lintegral_div (μ := P)
    (f := fun ω => ENNReal.ofReal b / ENNReal.ofReal (S ω))
    (measurable_const.div hS.ennreal_ofReal).aemeasurable
    (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top
  refine (measure_mono hsub).trans (hmarkov.trans ?_)
  calc
    _ ≤ M / ENNReal.ofReal T := ENNReal.div_le_div_right hmoment _
    _ = ENNReal.ofReal (M.toReal / T) := by
      rw [ENNReal.ofReal_div_of_pos hT, ENNReal.ofReal_toReal hM.ne]
    _ ≤ ENNReal.ofReal (1 / 8) := ENNReal.ofReal_le_ofReal (by
      rw [div_le_iff₀ hT]
      dsimp [T]
      linarith)
    _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]

/-- I05 from the real stationary inverse crossing estimate and the uniform
smooth-field correction (the latter now proved, `i05_pinnedStationaryCoupling`). -/
private theorem i05_of_coupling (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (coupling : I05PinnedStationaryCoupling p)
    (inverseCrossing : I05StationaryInverseCrossingInput p) :
    BoundedComparisonStatement p := by
  classical
  obtain ⟨Ω, mΩ, P, W, K, h, X, Z, c, C, hP, hW, hh,
    hXc, hXm, hXeq, hc, _, _, htail, hbound⟩ := coupling
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hP
  let _ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  obtain ⟨q, hq, hq1, hinverse⟩ := inverseCrossing exponent hQ K
  obtain ⟨M, hM, hmoment⟩ := hinverse hW X hXc hXm hXeq
  obtain ⟨L, hL, htailL⟩ := i05_gaussian_cutoff P Z hc htail
  let N : Set Ω := {ω | ¬ ∀ t, ∀ x ∈ HigherDimLFPP.DGZ.cbox (0 : Space p.d) 2,
    |mollify p.ρ (dyadicScale t) (h ω) x - X t x ω| ≤ Z ω}
  let Bad : Set Ω := {ω | L < Z ω} ∪ N
  have hN : P N = 0 := by simpa only [ae_iff] using hbound
  have hBad : P Bad ≤ (8 : ℝ≥0∞)⁻¹ := by
    exact (measure_union_le _ _).trans (by simpa only [hN, add_zero] using htailL)
  have hgood (ω : Ω) (hω : ω ∉ Bad) (t : ℝ≥0)
      (x : Space p.d) (hx : x ∈ HigherDimLFPP.DGZ.cbox 0 2) :
      |mollify p.ρ (dyadicScale t) (h ω) x - X t x ω| ≤ L := by
    have hz : Z ω ≤ L := not_lt.mp fun hz => hω (Or.inl hz)
    have hb : ω ∉ N := fun hb => hω (Or.inr hb)
    exact ((not_not.mp hb) t x hx).trans hz
  let A : ℝ := Real.exp (p.ξ.1 * L)
  let T : ℝ := 8 * (M.toReal + 1)
  have hA : 0 < A := Real.exp_pos _
  have hT : 0 < T := by dsimp [T]; positivity
  let b : ℝ≥0 → ℝ := fun t => LQGMetric.lowerQuantile
    (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun x => X t x ω))
    (ENNReal.ofReal q)
  have hpoint (t : ℝ≥0) : Measurable
      (fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun x => X t x ω)) :=
    HigherDimLFPP.measurable_lfppDistance (hXc t) (hXm t) p.ξ.1
  have hlaw : P.map h = wholeSpaceLaw ⟨p.d, p.dimension⟩ :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  have hupper (t : ℝ≥0) : a p (dyadicScale t) ≤ A * b t := by
    have hpin := measurable_internalPointDistance p.ξ.1 p.ρ (dyadicScale t)
    have heq : a p (dyadicScale t) = LQGMetric.lowerQuantile
        (P.map fun ω => internalPointDistance p.ξ.1 p.ρ (dyadicScale t) (h ω))
        (2 : ℝ≥0∞)⁻¹ := by
      rw [a, HigherDimLQGMetric.l6a_lowerMedian_eq_lowerQuantile_map _ _ hpin.aemeasurable,
        ← hlaw, Measure.map_map hpin hh.1.measurable]
      rfl
    rw [heq]
    apply HigherDimLFPP.L35.lowerQuantile_le_mul_of_le_mul
      (hpin.comp hh.1.measurable).aemeasurable (hpoint t).aemeasurable hA.le hBad
    · intro ω hω
      simp only [Function.comp_apply, internalPointDistance,
        HigherDimLFPP.lfppDistance_eq_lfppDistOn]
      have hcomp := HigherDimLFPP.lfppDistOn_le_exp_mul
        (ζ := p.ξ.1) (V := HigherDimLFPP.cube p.d)
        (x := 0) (y := HigherDimLFPP.e₁ p.d)
        (continuous_mollify p.ρ (dyadicScale t) (h ω)) (hXc t ω)
        (fun x hx => hgood ω hω t x (fun i => by
          simpa only [PiLp.zero_apply, sub_zero] using (hx i).le))
      simpa only [abs_of_pos p.ξ.2] using hcomp
    · norm_num
    · norm_num
    · exact ENNReal.ofReal_pos.mpr (by linarith)
    · exact ENNReal.ofReal_lt_one.mpr hq1
    · calc
        (2 : ℝ≥0∞)⁻¹ + 8⁻¹ = ENNReal.ofReal (5 / 8) := by
          apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.ofReal_ne_top).mp
          norm_num [ENNReal.toReal_add]
        _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (by linarith)
  have hlower (t : ℝ≥0) : ENNReal.ofReal (b t / (A * T)) ≤
      Assembly.crossingQuantile p (dyadicScale t) (referenceAnnulus p) 2⁻¹ := by
    let S : Ω → ℝ := fun ω => acrossDist p.ξ.1 (fun x => X t x ω) 0 (1 / 2) (1 / 4)
    have hS : Measurable S := measurable_acrossDist (hXc t) (hXm t) _ _ _ _
    have hSpos (ω : Ω) : 0 < S ω :=
      acrossDist_pos (by have := p.dimension; omega) (hXc t ω)
        (by norm_num) (by norm_num)
    have hsmall : P {ω | S ω ≤ b t / T} ≤ (8 : ℝ≥0∞)⁻¹ :=
      i05_inverse_tail hS hSpos hM (hmoment t)
    have hSp : Measurable fun g : Distribution p.d =>
        ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ (dyadicScale t) g)
          0 (1 / 2) (1 / 4)) :=
      (measurable_acrossDist (fun g => continuous_mollify p.ρ (dyadicScale t) g)
        (fun x => HigherDimLQGMetric.measurable_distOn_apply
          (mollifierTest p.ρ (dyadicScale t) x)) _ _ _ _).ennreal_ofReal
    apply le_sInf
    intro z hz
    by_contra hn
    have hzlt : z < ENNReal.ofReal (b t / (A * T)) := lt_of_not_ge hn
    have hCDF : HigherDimLQGMetric.normLGFLaw p.d
        {g | crossing p (dyadicScale t) (referenceAnnulus p) g ≤ z} ≤
        (4 : ℝ≥0∞)⁻¹ := by
      calc
        _ ≤ HigherDimLQGMetric.normLGFLaw p.d
            {g | ENNReal.ofReal (acrossDist p.ξ.1 (mollify p.ρ (dyadicScale t) g)
              0 (1 / 2) (1 / 4)) ≤ z} :=
          measure_mono fun g hg => (i05_across_le_crossing p _ g).trans hg
        _ = P {ω | ENNReal.ofReal (acrossDist p.ξ.1
            (mollify p.ρ (dyadicScale t) (h ω)) 0 (1 / 2) (1 / 4)) ≤ z} := by
          change wholeSpaceLaw ⟨p.d, p.dimension⟩ _ = _
          rw [← hlaw, Measure.map_apply hh.1.measurable
            (measurableSet_le hSp measurable_const)]
          rfl
        _ ≤ P ({ω | S ω ≤ b t / T} ∪ Bad) := by
          apply measure_mono
          intro ω hω
          by_cases hb : ω ∈ Bad
          · exact Or.inr hb
          apply Or.inl
          have hpin : acrossDist p.ξ.1 (mollify p.ρ (dyadicScale t) (h ω))
              0 (1 / 2) (1 / 4) < b t / (A * T) := by
            apply lt_of_not_ge
            intro hge
            exact (not_le_of_gt hzlt) ((ENNReal.ofReal_le_ofReal hge).trans hω)
          have hcomp : S ω ≤ A * acrossDist p.ξ.1
              (mollify p.ρ (dyadicScale t) (h ω)) 0 (1 / 2) (1 / 4) := by
            apply (acrossDist_le_exp_mul (hXc t ω)
              (continuous_mollify p.ρ (dyadicScale t) (h ω)) (by norm_num)
              (fun x hx => ?_)).trans_eq
              (show Real.exp (|p.ξ.1| * L) * _ = A * _ by rw [abs_of_pos p.ξ.2])
            rw [abs_sub_comm]
            exact hgood ω hb t x (fun i => (hx.1 i).trans (by norm_num))
          have hmul := mul_le_mul_of_nonneg_right hcomp hT.le
          have hpinmul := (lt_div_iff₀ (mul_pos hA hT)).mp hpin
          apply (le_div_iff₀ hT).mpr
          nlinarith
        _ ≤ P {ω | S ω ≤ b t / T} + P Bad := measure_union_le _ _
        _ ≤ 8⁻¹ + 8⁻¹ := add_le_add hsmall hBad
        _ = _ := by
          apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
          norm_num [ENNReal.toReal_add]
    exact (not_le_of_gt (by norm_num : (4 : ℝ≥0∞)⁻¹ < 2⁻¹)) (hz.trans hCDF)
  refine ⟨2⁻¹, A ^ 2 * T, by norm_num, by norm_num,
    mul_pos (sq_pos_of_pos hA) hT, ?_⟩
  intro ε hε
  obtain ⟨t, rfl⟩ := i05_scale_is_dyadic ε hε
  calc
    ENNReal.ofReal (a p (dyadicScale t)) ≤ ENNReal.ofReal (A * b t) :=
      ENNReal.ofReal_le_ofReal (hupper t)
    _ = ENNReal.ofReal (A ^ 2 * T) * ENNReal.ofReal (b t / (A * T)) := by
      rw [← ENNReal.ofReal_mul (mul_pos (sq_pos_of_pos hA) hT).le]
      congr 1
      field_simp
    _ ≤ _ := by gcongr; exact hlower t

/-- **I05 (`BoundedComparisonStatement`)**, with `q = 1/2`. The SV-02.9
pinned/stationary coupling is proved here from F-0
(`i05_pinnedStationaryCoupling`); the only consumed assembly interface is I02,
and the single remaining source input is the SV-10.11 uniform real-cutoff
inverse crossing moment (producer PR-SV-10). -/
theorem i05_holds (p : Parameters) (hQ : 0 < Q p)
    (exponent : ExponentStatement p)
    (inverseCrossing : I05StationaryInverseCrossingInput p) :
    BoundedComparisonStatement p :=
  i05_of_coupling p hQ exponent (i05_pinnedStationaryCoupling p) inverseCrossing

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i05_holds
