import PositiveQMetric.S08.VertexUnits

/-!
# The upper crossing bound `c_n ≤ K a_n` on T08-VX's source model (PR-SV-08, round 5)

T08-VX's `t08vu_cross` gives the lower bound `c_n ≥ k a_n` for §7's crossing quantiles. Round 5's
clipped cores in pinned units also need the upper bound (to convert `B_N ≤ K_R C_N ≤ K_R c_N` into
`a_N` units). It follows as T08-VX's `t08vu_point` does:

* the shell crossing of `[1, 2]` is at most the LFPP distance from `0` to `2e₁` inside the ball of
  radius `3` (`acrossDist_le_lfppDistOn`);
* on `{Z₃ ≤ M}` the fine distance is at most `e^{ξM}` times the pinned one
  (`lfppDistOn_le_exp_mul`, `t08vu_close`);
* Markov on Theorem 11.1(3)'s point moment for the ball, under `normLGFLaw`, transported by
  `t08vu_pinned_prob`.

* **`s08_cross_upper`**: `∃ K, ∀ n, s08SrcQuantile srcP ξ 1 p₀ ρ F n ≤ K a_{2^{-n}}`.
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces

variable {p : Parameters}

/-- **The upper crossing bound in pinned units** (Theorem 11.1(3) by Markov, plus tightness of the
smooth correction). -/
theorem s08_cross_upper (est : UniformEstimates p) {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    ∃ K : ℝ, ∀ n : ℕ,
      s08SrcQuantile srcP p.ξ.1 ((1 : ℕ) : ℝ) (ENNReal.ofReal p₀) p.ρ (srcFineAt p.d stdUnit) n ≤
        K * i07cNormalizer p n := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hd0 : 0 < p.d := by have := p.dimension; omega
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  set r : ℝ := (1 - p₀) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  obtain ⟨M, hM0, hMZ⟩ := i07c_exists_level (P := srcP) (s10m_measurable_ZR p 3 Rρ) hr
  obtain ⟨q₃, β, hq₃, hβ, hpt, -⟩ := est.2.2
  set V : Set (Space p.d) := Metric.ball 0 3 with hVdef
  have hVo : IsOpen V := Metric.isOpen_ball
  set y0 : Space p.d := (2 : ℝ) • HigherDimLFPP.e₁ p.d with hy0def
  have hy0n : ‖y0‖ = 2 := by
    rw [hy0def, norm_smul, HigherDimLFPP.Lower.norm_e₁ hd0]
    norm_num
  have h0V : (0 : Space p.d) ∈ V := Metric.mem_ball_self (by norm_num)
  have hy0V : y0 ∈ V := by
    rw [hVdef, mem_ball_zero_iff, hy0n]
    norm_num
  have hjoin : HigherDimLFPP.PcwJoined V 0 y0 :=
    HigherDimLFPP.PcwJoined.of_convex (convex_ball 0 3) h0V hy0V
  set U : TopologicalSpace.Opens (Space p.d) := ⟨V, hVo⟩ with hUdef
  obtain ⟨C, hC, hCb⟩ := hpt U ((convex_ball (0 : Space p.d) 3).isConnected ⟨0, h0V⟩) 0 y0 h0V hy0V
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
  set S : SrcΩ → ℝ := fun ω =>
    S07.shellCrossing p.ξ.1 ((1 : ℕ) : ℝ) (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω)
    with hSdef
  have hSm : Measurable S :=
    HigherDimLQGMetric.DGZ.measurable_acrossDist
      (fun ω => (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω).continuous)
      (measX hF n) p.ξ.1 0 (2 * ((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ)
  have : IsProbabilityMeasure (srcP.map S) :=
    (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).mpr inferInstance
  show LQGMetric.lowerQuantile (srcP.map S) (ENNReal.ofReal p₀) ≤ E * K' * a p ε
  apply (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (ENNReal.ofReal_pos.mpr hp0)
    (ENNReal.ofReal_lt_one.mpr hp1)).mp
  rw [Measure.map_apply hSm measurableSet_Iic]
  set x : ℝ := E * K' * a p ε with hxdef
  -- the pinned point distance in the ball and its Markov bound
  set Din : Distribution p.d → ℝ≥0∞ := fun h => lfppDistanceIn p.ξ.1 p.ρ ε h V 0 y0 with hDindef
  have hDinm : Measurable Din := measurable_lfppDistanceIn p.ξ.1 p.ρ ε hVo 0 _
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
  have h0box : (0 : Space p.d) ∈ cbox (0 : Space p.d) ((1 : ℕ) : ℝ) := fun i => by simp
  have hy0box : y0 ∉ obox (0 : Space p.d) (2 * ((1 : ℕ) : ℝ)) := by
    intro h
    have h0 := h ⟨0, hd0⟩
    have hy : y0 ⟨0, hd0⟩ = 2 := by
      rw [hy0def, PiLp.smul_apply, smul_eq_mul]
      have : (HigherDimLFPP.e₁ p.d) ⟨0, hd0⟩ = 1 := by
        show (HigherDimLFPP.e₁ p.d).ofLp ⟨0, hd0⟩ = 1
        rw [HigherDimLFPP.e₁_ofLp]
        simp
      rw [this]
      norm_num
    simp only [PiLp.zero_apply, sub_zero, hy] at h0
    norm_num at h0
  have hsub : (S ⁻¹' Iic x)ᶜ ⊆ {ω | M < s10mZR p 3 Rρ ω} ∪ srcField p.d ⁻¹' B := by
    intro ω hω
    by_cases hZ : M < s10mZR p 3 Rρ ω
    · exact Or.inl hZ
    right
    push_neg at hZ
    have hxS : x < S ω := not_le.mp hω
    have hS1 : S ω ≤ HigherDimLFPP.lfppDistOn p.ξ.1
        (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω) V 0 y0 :=
      HigherDimLQGMetric.DGZ.acrossDist_le_lfppDistOn
        (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω).continuous
        (by norm_num) h0box hy0box hjoin
    have hcmp : HigherDimLFPP.lfppDistOn p.ξ.1
        (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω) V 0 y0 ≤
        Real.exp (|p.ξ.1| * M) *
          HigherDimLFPP.lfppDistOn p.ξ.1 (mollify p.ρ ε (srcField p.d ω)) V 0 y0 := by
      refine HigherDimLFPP.lfppDistOn_le_exp_mul
        (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω).continuous
        (continuous_mollify _ _ _) fun z hz => ?_
      rw [abs_sub_comm]
      refine (t08vu_close hRρ0.le hRρv n ω z fun i => ?_).trans hZ
      have hzi := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at hzi
      have hz3 : ‖z‖ < 3 := mem_ball_zero_iff.mp hz
      linarith
    rw [abs_of_pos hξ] at hcmp
    set dp : ℝ := HigherDimLFPP.lfppDistOn p.ξ.1 (mollify p.ρ ε (srcField p.d ω)) V 0 y0
      with hdpdef
    have hdp : K' * a p ε < dp := by
      by_contra hle
      push_neg at hle
      have : S ω ≤ x := by
        rw [hxdef, mul_assoc]
        exact hS1.trans (hcmp.trans (mul_le_mul_of_nonneg_left hle hE.le))
      exact absurd hxS (not_lt.mpr this)
    have hDin : Din (srcField p.d ω) = ENNReal.ofReal dp :=
      weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify _ _ _) hjoin
    show c0 ≤ Y (srcField p.d ω)
    rw [hc0def, hYdef]
    simp only
    rw [hDin, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.rpow_le_rpow _ hs.le
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_eq_div, le_div_iff₀ han]
    exact hdp.le
  have hcompl : srcP (S ⁻¹' Iic x)ᶜ ≤ ENNReal.ofReal (1 - p₀) := by
    calc srcP (S ⁻¹' Iic x)ᶜ
        ≤ srcP ({ω | M < s10mZR p 3 Rρ ω} ∪ srcField p.d ⁻¹' B) := measure_mono hsub
      _ ≤ srcP {ω | M < s10mZR p 3 Rρ ω} + srcP (srcField p.d ⁻¹' B) := measure_union_le _ _
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [t08vu_pinned_prob hBm]
          exact add_le_add hMZ hmark
      _ = ENNReal.ofReal (1 - p₀) := by
          rw [← ENNReal.ofReal_add hr.le hr.le, hrdef]
          congr 1
          ring
  have hmeas : MeasurableSet (S ⁻¹' Iic x) := hSm measurableSet_Iic
  have heq : srcP (S ⁻¹' Iic x) = 1 - srcP (S ⁻¹' Iic x)ᶜ := by
    rw [prob_compl_eq_one_sub hmeas, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [heq]
  calc ENNReal.ofReal p₀ = 1 - ENNReal.ofReal (1 - p₀) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - p₀)]
        congr 1
        ring
    _ ≤ 1 - srcP (S ⁻¹' Iic x)ᶜ := tsub_le_tsub_left hcompl _

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s08_cross_upper
