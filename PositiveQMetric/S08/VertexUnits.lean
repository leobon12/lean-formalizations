import PositiveQMetric.S08.VertexCore

/-!
# T08-VX: the source model's quantiles in pinned units (`S08VSrcUnitsInput` from Theorem 11.1)

`S08VSrcUnitsInput p` (`S08/VertexCore.lean`) asks, for the source model's stationary field
`X_n = ρ_{2^{-n}} * F` (`F` the fine field below `1`):

* every point quantile `b_n(q)` of `D_n(0, e₁; cube)` is at most a constant times `a_{2^{-n}}`;
* the `p₀`-quantile `c_n` of §7's shell crossing at radius `R` is at least a constant times
  `a_{2^{-n}}`.

Both follow from `UniformEstimates p` (Theorem 11.1 items 2 and 3, for the pinned field under its
law `normLGFLaw`) and the closeness of the fine and the pinned field on a fixed box
(`s10m_fine_pinned_closeR`: `|X_n - X^pin_n| ≤ Z_R`, one random level `Z_R` for every `n`):

* on `{Z_R ≤ M}`, `D_n(fine) ≤ e^{ξM} D_n(pinned)` (point distances in the cube) and
  `D_n(across, pinned) ≤ e^{ξM} D_n(across, fine)` (`acrossDist_le_exp_mul`);
* Markov on Theorem 11.1(3) (point moments) and on Theorem 11.1(2) (inverse crossing moments,
  order `1`), transported to the source model by `srcField_law`.

With this, `t08vx_pinnedCore` holds with no named input: `t08vu_pinnedCore`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

variable {p : Parameters}

/-- The fine and the pinned field at an integer cutoff differ by at most `Z_R` on the closed box
`|·|_∞ ≤ R`. -/
theorem t08vu_close {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → p.ρ.1 v = 0) (n : ℕ)
    (ω : SrcΩ) {R : ℝ} (z : Space p.d) (hz : ∀ i, |z i| ≤ R) :
    |mollify p.ρ (dyadicScale (n : ℝ≥0)) (srcField p.d ω) z -
      sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω z| ≤ s10mZR p R Rρ ω := by
  have h := s10m_fine_pinned_closeR p hRρ0 hRρ (n : ℝ) ω z hz
  rw [t08vx_field_eq, t08vx_field_eq] at h
  rw [abs_sub_comm]
  exact h

theorem t08vu_dyadic_le_one (n : ℕ) : (dyadicScale (n : ℝ≥0)).1 ≤ 1 := by
  simp only [dyadicScale]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)

/-- The pinned law, seen from the source model. -/
theorem t08vu_pinned_prob {B : Set (Distribution p.d)} (hB : MeasurableSet B) :
    srcP (srcField p.d ⁻¹' B) = HigherDimLQGMetric.normLGFLaw p.d B := by
  have h := srcField_law p
  rw [← Measure.map_apply (srcField_measurable p.d) hB, h]
  rfl

/-- **SV-10.8, crossing side.** The `p₀`-quantile of §7's shell crossing of the source model's
stationary field is at least a constant times the pinned normalizer. -/
theorem t08vu_cross (est : UniformEstimates p) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp0 : 0 < p₀)
    (hp1 : p₀ < 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, k * i07cNormalizer p n ≤
      s08SrcQuantile srcP p.ξ.1 R (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) n := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨M, hM0, hMZ⟩ := i07c_exists_level (P := srcP)
    (s10m_measurable_ZR p (2 * (R : ℝ)) Rρ) (q := p₀ / 3) (by positivity)
  set A : Annulus p.d := s10fAnn p.d R (2 * R) hRr (by linarith) with hAdef
  obtain ⟨C, hC, hCb⟩ := est.2.1 A 1 one_pos
  set E : ℝ := Real.exp (p.ξ.1 * M) with hEdef
  have hE : 0 < E := Real.exp_pos _
  refine ⟨p₀ / (3 * C * E), by positivity, fun n => ?_⟩
  rw [t08vx_normalizer_eq]
  set ε : Scale := dyadicScale (n : ℝ≥0) with hεdef
  have hε1 : ε.1 ≤ 1 := t08vu_dyadic_le_one n
  have han : 0 < a p ε := a_pos p ε
  set S : SrcΩ → ℝ := fun ω =>
    S07.shellCrossing p.ξ.1 R (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω)
    with hSdef
  have hSm : Measurable S :=
    HigherDimLQGMetric.DGZ.measurable_acrossDist
      (fun ω => (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω).continuous)
      (measX hF n) p.ξ.1 0 (2 * R) R
  set x0 : ℝ := p₀ / (3 * C * E) * a p ε with hx0def
  have hx0 : 0 < x0 := by positivity
  by_contra hlt
  push_neg at hlt
  set L := s08SrcQuantile srcP p.ξ.1 R (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) n
    with hLdef
  have : IsProbabilityMeasure (srcP.map S) :=
    (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).mpr inferInstance
  have h1 : ENNReal.ofReal p₀ ≤ srcP.map S (Iic L) :=
    (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (ENNReal.ofReal_pos.mpr hp0)
      (ENNReal.ofReal_lt_one.mpr hp1)).mpr le_rfl
  rw [Measure.map_apply hSm measurableSet_Iic] at h1
  have hcrossm : Measurable (crossing p ε A) := i08_measurable_crossing p ε A
  set B : Set (Distribution p.d) := {h | crossing p ε A h ≤ ENNReal.ofReal (E * x0)} with hBdef
  have hBm : MeasurableSet B := measurableSet_le hcrossm measurable_const
  have hsub : S ⁻¹' Iic L ⊆ {ω | M < s10mZR p (2 * (R : ℝ)) Rρ ω} ∪ srcField p.d ⁻¹' B := by
    intro ω hω
    by_cases hZ : M < s10mZR p (2 * (R : ℝ)) Rρ ω
    · exact Or.inl hZ
    right
    push_neg at hZ
    have hcmp : HigherDimLQGMetric.DGZ.acrossDist p.ξ.1 (mollify p.ρ ε (srcField p.d ω)) 0
        (2 * R) R ≤ Real.exp (|p.ξ.1| * M) * S ω := by
      refine HigherDimLQGMetric.DGZ.acrossDist_le_exp_mul (continuous_mollify _ _ _)
        (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω).continuous (by linarith)
        fun z hz => (t08vu_close hRρ0.le hRρv n ω z fun i => ?_).trans hZ
      have h6 := hz.1 i
      simpa only [PiLp.zero_apply, sub_zero] using h6
    rw [abs_of_pos hξ] at hcmp
    show crossing p ε A (srcField p.d ω) ≤ _
    rw [i03_crossing_eq]
    apply ENNReal.ofReal_le_ofReal
    have hSL : S ω ≤ x0 := (show S ω ≤ L from hω).trans hlt.le
    exact hcmp.trans (mul_le_mul_of_nonneg_left hSL hE.le)
  -- Markov on the inverse crossing moment of order `1`
  have hmark : HigherDimLQGMetric.normLGFLaw p.d B ≤ ENNReal.ofReal (p₀ / 3) := by
    set Y : Distribution p.d → ℝ≥0∞ := fun h => ENNReal.ofReal (a p ε) / crossing p ε A h
      with hYdef
    have hY : Measurable Y := measurable_const.div hcrossm
    set c0 : ℝ≥0∞ := ENNReal.ofReal (a p ε) / ENNReal.ofReal (E * x0) with hc0def
    have hc0 : c0 = ENNReal.ofReal (3 * C / p₀) := by
      rw [hc0def, ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      rw [hx0def]
      field_simp
    have hsub2 : B ⊆ {h | c0 ≤ Y h} := fun h hh => ENNReal.div_le_div_left hh _
    have hint : (∫⁻ h, Y h ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal C := by
      have := hCb ε hε1
      simpa only [ENNReal.rpow_one] using this
    have hc0ne : c0 ≠ 0 := by rw [hc0]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    calc HigherDimLQGMetric.normLGFLaw p.d B
        ≤ HigherDimLQGMetric.normLGFLaw p.d {h | c0 ≤ Y h} := measure_mono hsub2
      _ ≤ (∫⁻ h, Y h ∂HigherDimLQGMetric.normLGFLaw p.d) / c0 :=
          meas_ge_le_lintegral_div hY.aemeasurable hc0ne (by rw [hc0]; exact ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal C / c0 := ENNReal.div_le_div_right hint _
      _ = ENNReal.ofReal (p₀ / 3) := by
          rw [hc0, ← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1
          field_simp
  have htot : srcP (S ⁻¹' Iic L) ≤ ENNReal.ofReal (p₀ / 3) + ENNReal.ofReal (p₀ / 3) :=
    calc srcP (S ⁻¹' Iic L)
        ≤ srcP ({ω | M < s10mZR p (2 * (R : ℝ)) Rρ ω} ∪ srcField p.d ⁻¹' B) := measure_mono hsub
      _ ≤ srcP {ω | M < s10mZR p (2 * (R : ℝ)) Rρ ω} + srcP (srcField p.d ⁻¹' B) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (p₀ / 3) + ENNReal.ofReal (p₀ / 3) := by
          rw [t08vu_pinned_prob hBm]
          exact add_le_add hMZ hmark
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at htot
  have hlt2 : ENNReal.ofReal (p₀ / 3 + p₀ / 3) < ENNReal.ofReal p₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hp0).mpr (by linarith)
  exact absurd (h1.trans htot) (not_le.mpr hlt2)

/-- **SV-10.8, point side.** Every point quantile of the source model's stationary field is at
most a constant times the pinned normalizer. -/
theorem t08vu_point (est : UniformEstimates p) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ K : ℝ, ∀ n : ℕ,
      pointQuantile srcP (fun k : ℕ => sourceStationary p.ρ (srcFineAt p.d stdUnit) (k : ℝ≥0))
        p.ξ.1 q n ≤ K * i07cNormalizer p n := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  set r : ℝ := (1 - q) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  obtain ⟨M, hM0, hMZ⟩ := i07c_exists_level (P := srcP) (s10m_measurable_ZR p 2 Rρ) hr
  obtain ⟨q₃, β, hq₃, hβ, hpt, -⟩ := est.2.2
  have hcubeo : IsOpen (HigherDimLFPP.cube p.d) := HigherDimLFPP.isOpen_cube p.d
  set U : TopologicalSpace.Opens (Space p.d) := ⟨HigherDimLFPP.cube p.d, hcubeo⟩ with hUdef
  obtain ⟨C, hC, hCb⟩ := hpt U
    ((HigherDimLFPP.convex_cube p.d).isConnected ⟨0, HigherDimLFPP.zero_mem_cube p.d⟩)
    0 (HigherDimLFPP.e₁ p.d) (HigherDimLFPP.zero_mem_cube p.d) (HigherDimLFPP.e₁_mem_cube p.d)
  set s : ℝ := 2 * q₃ with hsdef
  have hs : 0 < s := by positivity
  set K' : ℝ := (C / r) ^ s⁻¹ with hK'def
  have hK' : 0 < K' := Real.rpow_pos_of_pos (by positivity) _
  have hK's : K' ^ s = C / r := Real.rpow_inv_rpow (by positivity) hs.ne'
  set E : ℝ := Real.exp (p.ξ.1 * M) with hEdef
  have hE : 0 < E := Real.exp_pos _
  refine ⟨E * K', fun n => ?_⟩
  rw [t08vx_normalizer_eq]
  set ε : Scale := dyadicScale (n : ℝ≥0) with hεdef
  have hε1 : ε.1 ≤ 1 := t08vu_dyadic_le_one n
  have han : 0 < a p ε := a_pos p ε
  set X : ℕ → SrcΩ → C(Space p.d, ℝ) := fun k : ℕ =>
    sourceStationary p.ρ (srcFineAt p.d stdUnit) (k : ℝ≥0) with hXdef
  set D : SrcΩ → ℝ := pointDistance p.ξ.1 X n with hDdef
  have hDm : Measurable D :=
    (HigherDimLFPP.measurable_lfppDistOn_continuousMap hcubeo p.ξ.1 0 (HigherDimLFPP.e₁ p.d)).comp
      (measurable_sourceStationary p.ρ hF.measurable _)
  have : IsProbabilityMeasure (srcP.map D) :=
    (Measure.isProbabilityMeasure_map_iff hDm.aemeasurable).mpr inferInstance
  show LQGMetric.lowerQuantile (srcP.map D) (ENNReal.ofReal q) ≤ E * K' * a p ε
  apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1)).mp
  rw [Measure.map_apply hDm measurableSet_Iic]
  set x : ℝ := E * K' * a p ε with hxdef
  -- the pinned point distance and its Markov bound
  set Din : Distribution p.d → ℝ≥0∞ := fun h =>
    lfppDistanceIn p.ξ.1 p.ρ ε h (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d) with hDindef
  have hDinm : Measurable Din := measurable_lfppDistanceIn p.ξ.1 p.ρ ε hcubeo 0 _
  set Y : Distribution p.d → ℝ≥0∞ := fun h => (ENNReal.ofReal (a p ε)⁻¹ * Din h) ^ (2 * q₃)
    with hYdef
  have hY : Measurable Y := (measurable_const.mul hDinm).pow_const _
  set c0 : ℝ≥0∞ := ENNReal.ofReal K' ^ s with hc0def
  have hc0 : c0 = ENNReal.ofReal (C / r) := by
    rw [hc0def, ENNReal.ofReal_rpow_of_nonneg hK'.le hs.le, hK's]
  set B : Set (Distribution p.d) := {h | c0 ≤ Y h} with hBdef
  have hBm : MeasurableSet B := measurableSet_le measurable_const hY
  have hmark : HigherDimLQGMetric.normLGFLaw p.d B ≤ ENNReal.ofReal r := by
    have hint : (∫⁻ h, Y h ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal C := hCb ε hε1
    have hc0ne : c0 ≠ 0 := by rw [hc0]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    calc HigherDimLQGMetric.normLGFLaw p.d B
        ≤ (∫⁻ h, Y h ∂HigherDimLQGMetric.normLGFLaw p.d) / c0 :=
          meas_ge_le_lintegral_div hY.aemeasurable hc0ne (by rw [hc0]; exact ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal C / c0 := ENNReal.div_le_div_right hint _
      _ = ENNReal.ofReal r := by
          rw [hc0, ← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1
          field_simp
  have hsub : (D ⁻¹' Iic x)ᶜ ⊆ {ω | M < s10mZR p 2 Rρ ω} ∪ srcField p.d ⁻¹' B := by
    intro ω hω
    by_cases hZ : M < s10mZR p 2 Rρ ω
    · exact Or.inl hZ
    right
    push_neg at hZ
    have hxD : x < D ω := not_le.mp hω
    have hcmp : D ω ≤ Real.exp (|p.ξ.1| * M) *
        HigherDimLFPP.lfppDistOn p.ξ.1 (mollify p.ρ ε (srcField p.d ω)) (HigherDimLFPP.cube p.d)
          0 (HigherDimLFPP.e₁ p.d) := by
      refine HigherDimLFPP.lfppDistOn_le_exp_mul
        (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω).continuous
        (continuous_mollify _ _ _) fun z hz => ?_
      rw [abs_sub_comm]
      refine (t08vu_close hRρ0.le hRρv n ω z fun i => ?_).trans hZ
      exact (le_of_lt (hz i))
    rw [abs_of_pos hξ] at hcmp
    set dp : ℝ := HigherDimLFPP.lfppDistOn p.ξ.1 (mollify p.ρ ε (srcField p.d ω))
      (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d) with hdpdef
    have hdp : K' * a p ε < dp := by
      by_contra hle
      push_neg at hle
      have : D ω ≤ x := by
        rw [hxdef, mul_assoc]
        exact hcmp.trans (mul_le_mul_of_nonneg_left hle hE.le)
      exact absurd hxD (not_lt.mpr this)
    have hDin : Din (srcField p.d ω) = ENNReal.ofReal dp :=
      weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify _ _ _)
        (HigherDimLFPP.pcwJoined_cube p.d)
    show c0 ≤ Y (srcField p.d ω)
    rw [hc0def, hYdef]
    simp only
    rw [hDin, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.rpow_le_rpow _ hs.le
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div, le_div_iff₀ han]
    exact hdp.le
  have hcompl : srcP (D ⁻¹' Iic x)ᶜ ≤ ENNReal.ofReal (1 - q) := by
    calc srcP (D ⁻¹' Iic x)ᶜ
        ≤ srcP ({ω | M < s10mZR p 2 Rρ ω} ∪ srcField p.d ⁻¹' B) := measure_mono hsub
      _ ≤ srcP {ω | M < s10mZR p 2 Rρ ω} + srcP (srcField p.d ⁻¹' B) := measure_union_le _ _
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [t08vu_pinned_prob hBm]
          exact add_le_add hMZ hmark
      _ = ENNReal.ofReal (1 - q) := by
          rw [← ENNReal.ofReal_add hr.le hr.le, hrdef]
          congr 1
          ring
  have hmeas : MeasurableSet (D ⁻¹' Iic x) := hDm measurableSet_Iic
  have heq : srcP (D ⁻¹' Iic x) = 1 - srcP (D ⁻¹' Iic x)ᶜ := by
    rw [prob_compl_eq_one_sub hmeas, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [heq]
  calc ENNReal.ofReal q = 1 - ENNReal.ofReal (1 - q) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - q)]
        congr 1
        ring
    _ ≤ 1 - srcP (D ⁻¹' Iic x)ᶜ := tsub_le_tsub_left hcompl _

/-- **`S08VSrcUnitsInput` from Theorem 11.1.** -/
theorem t08vu_units (est : UniformEstimates p) : S08VSrcUnitsInput p :=
  fun _R _p₀ hR hp0 hp1 => ⟨fun _q hq0 hq1 => t08vu_point est hq0 hq1, t08vu_cross est hR hp0 hp1⟩

/-- **T08-VX's target**: `S10IntPinnedCore` on both fixed annuli, from `0 < Q` and Theorem 11.1
(`UniformEstimates`) only. -/
theorem t08vu_pinnedCore (hQ : 0 < Q p) (est : UniformEstimates p) :
    ∀ b : Bool, S10IntPinnedCore p (s10fA p.d b) :=
  t08vx_pinnedCore hQ est (t08vu_units est)

/-- **Field 2**: `S11StdCappedInput p` from `0 < Q` and Theorem 11.1. -/
theorem t08vu_stdCappedInput (hQ : 0 < Q p) (est : UniformEstimates p) : S11StdCappedInput p :=
  t08vx_stdCappedInput hQ est (t08vu_units est)

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.t08vu_pinnedCore
#print axioms PositiveQMetric.S11.t08vu_stdCappedInput
