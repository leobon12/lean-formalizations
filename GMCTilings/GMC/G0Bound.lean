import GMCTilings.GMC.BallBounds

/-!
# Lemma 3.B, Step 3: the ball bounds pass to `|x|^{-θ} μ`

A deterministic statement. The annuli around the singularity are summed by a pointwise bound of `‖x‖^{-θ}` by a dyadic series.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The dyadic bound of the singular density on a ball. -/
theorem ofReal_rz_le_tsum {θ ρ : ℝ} (hθ : 0 ≤ θ) (hρ : 0 < ρ) {x : Rd d} (hx0 : x ≠ 0) (hx : ‖x‖ < ρ) :
    ENNReal.ofReal (rz θ x) ≤ ∑' j : ℕ, ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) *
      (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have ht0 : 0 < ‖x‖ / ρ := div_pos hn hρ
  have ht1 : ‖x‖ / ρ ≤ 1 := by
    rw [div_le_one hρ]
    exact hx.le
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one ht0 ht1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hlow : ρ * (1 / 2) ^ (j + 1) ≤ ‖x‖ := by
    have := mul_le_mul_of_nonneg_left hj1.le hρ.le
    rwa [mul_div_cancel₀ _ hρ.ne'] at this
  have hupp : ‖x‖ ≤ ρ * (1 / 2) ^ j := by
    have := mul_le_mul_of_nonneg_left hj2 hρ.le
    rwa [mul_div_cancel₀ _ hρ.ne'] at this
  have hmem : x ∈ ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j) := by
    rw [mem_ball_zero_iff]
    have : 0 < ρ * (1 / 2 : ℝ) ^ j := by positivity
    linarith
  calc ENNReal.ofReal (rz θ x) ≤ ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith))
    _ = ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) * (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x := by
        rw [indicator_of_mem hmem]
        simp
    _ ≤ _ := ENNReal.le_tsum (f := fun j : ℕ => ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) *
        (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x) j

/-- **The transfer to `|x|^{-θ} μ`.** -/
theorem isBallBound_withDensity {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {e θ : ℝ} {ℓ : ℕ} (hθ : 0 ≤ θ) (hθe : θ < e)
    (hμ0 : μ {0} = 0) {R : ℝ} (hR : 0 ≤ R) (hb : IsBallBound μ e ℓ R) {μG : Measure (Rd d)} [IsLocallyFiniteMeasure μG]
    (hG : μG = μ.withDensity fun x => ENNReal.ofReal (rz θ x)) : IsBallBound μG (e - θ) ℓ R := by
  obtain ⟨C, c, hC, hc, hbd⟩ := hb
  have hw : Measurable fun x : Rd d => ENNReal.ofReal (rz θ x) := (measurable_rz θ).ennreal_ofReal
  set g := e - θ with hg
  have hgpos : 0 < g := by linarith
  have hbase : ((1 : ℝ) / 2) ^ g < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hgpos
  set S := (1 - ((1 : ℝ) / 2) ^ g)⁻¹ with hS
  have hSpos : 0 < S := inv_pos.2 (by linarith)
  set M := μG (closedBall (0 : Rd d) (R + 1)) with hM
  have hMfin : M ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set K₁ := C * 2 ^ θ * 2 ^ e * S * 3 ^ g with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set C' := C + K₁ + M.toReal * 6 ^ g + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  set c' := (R + 1) ^ (-θ) * c with hc'
  have hc'pos : 0 < c' := by positivity
  refine ⟨C', c', hC'pos, hc'pos, fun z hz r hr hr1 => ?_⟩
  have hrg : 0 ≤ r ^ g := Real.rpow_nonneg hr.le _
  have hμG : ∀ A, MeasurableSet A → μG A = ∫⁻ x in A, ENNReal.ofReal (rz θ x) ∂μ := fun A hA => by
    rw [hG, withDensity_apply _ hA]
  obtain ⟨hup, hlow⟩ := hbd z hz r hr hr1
  constructor
  · rcases le_or_gt (2 * r) ‖z‖ with hzr | hzr
    · -- far from the singularity
      rw [hμG _ isOpen_ball.measurableSet]
      have hle : ∫⁻ x in ball z r, ENNReal.ofReal (rz θ x) ∂μ ≤ ∫⁻ _ in ball z r, ENNReal.ofReal (r ^ (-θ)) ∂μ := by
        refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
        rw [mem_ball, dist_eq_norm] at hx
        have h1 : r ≤ ‖x‖ := by
          have := norm_le_norm_add_norm_sub' z x
          rw [norm_sub_rev] at this
          linarith
        exact Real.rpow_le_rpow_of_nonpos hr h1 (by linarith)
      refine hle.trans ?_
      rw [setLIntegral_const]
      refine (mul_le_mul_right hup _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : r ^ (-θ) * (C * r ^ e) = C * r ^ g := by
        rw [hg, sub_eq_add_neg e θ, Real.rpow_add hr]
        ring
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ hrg
      have : 0 ≤ M.toReal * 6 ^ g := by positivity
      linarith
    · rcases le_or_gt (6 * r) 1 with hr6 | hr6
      · -- near the singularity: dyadic annuli
        set ρ := 3 * r with hρ
        have hρpos : 0 < ρ := by positivity
        have hsub : ball z r ⊆ ball 0 ρ := by
          intro y hy
          rw [mem_ball, dist_eq_norm] at hy
          rw [mem_ball_zero_iff]
          have := norm_le_norm_add_norm_sub' y z
          linarith
        have hne : ∀ᵐ x ∂μ, x ≠ (0 : Rd d) := by
          rw [ae_iff]
          simpa using hμ0
        have hpt : ∀ᵐ x ∂μ, x ∈ ball (0 : Rd d) ρ → ENNReal.ofReal (rz θ x) ≤
            ∑' j : ℕ, ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) * (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x := by
          filter_upwards [hne] with x hx0 hx
          exact ofReal_rz_le_tsum hθ hρpos hx0 (by simpa using hx)
        have hm : ∀ j : ℕ, AEMeasurable (fun x => ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) *
            (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x) (μ.restrict (ball 0 ρ)) := fun j =>
          ((measurable_one.indicator isOpen_ball.measurableSet).const_mul _).aemeasurable
        have h1 : μG (ball z r) ≤ ∫⁻ x in ball 0 ρ, ENNReal.ofReal (rz θ x) ∂μ := by
          rw [← hμG _ isOpen_ball.measurableSet]
          exact measure_mono hsub
        have hsum : ∫⁻ x in ball 0 ρ, ENNReal.ofReal (rz θ x) ∂μ ≤
            ∑' j : ℕ, ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) * μ (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)) := by
          calc ∫⁻ x in ball 0 ρ, ENNReal.ofReal (rz θ x) ∂μ
              ≤ ∫⁻ x in ball 0 ρ, ∑' j : ℕ, ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) *
                  (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x ∂μ :=
                setLIntegral_mono_ae' isOpen_ball.measurableSet hpt
            _ = ∑' j : ℕ, ∫⁻ x in ball 0 ρ, ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) *
                  (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x ∂μ := lintegral_tsum hm
            _ ≤ _ := by
                refine ENNReal.tsum_le_tsum fun j => ?_
                rw [lintegral_const_mul _ (measurable_one.indicator isOpen_ball.measurableSet)]
                refine mul_le_mul_right ?_ _
                calc ∫⁻ x in ball 0 ρ, (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x ∂μ
                    ≤ ∫⁻ x, (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)).indicator 1 x ∂μ := setLIntegral_le_lintegral _ _
                  _ = _ := lintegral_indicator_one isOpen_ball.measurableSet
        have hterm : ∀ j : ℕ, ENNReal.ofReal ((ρ * (1 / 2) ^ (j + 1)) ^ (-θ)) * μ (ball (0 : Rd d) (2 * ρ * (1 / 2) ^ j)) ≤
            ENNReal.ofReal ((C * 2 ^ θ * 2 ^ e * ρ ^ g) * (((1 : ℝ) / 2) ^ g) ^ j) := by
          intro j
          have hsj : 0 < 2 * ρ * (1 / 2 : ℝ) ^ j := by positivity
          have hsj1 : 2 * ρ * (1 / 2 : ℝ) ^ j ≤ 1 := by
            have h3 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have h4 : 2 * ρ ≤ 1 := by rw [hρ]; linarith
            nlinarith
          have h5 := (hbd 0 (by simpa using hR) _ hsj hsj1).1
          refine (mul_le_mul_right h5 _).trans ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hp : (0 : ℝ) < (1 / 2) ^ j := by positivity
          have e2 : (ρ * (1 / 2) ^ (j + 1)) ^ (-θ) = ρ ^ (-θ) * 2 ^ θ * ((1 / 2 : ℝ) ^ j) ^ (-θ) := by
            have e3 : ρ * (1 / 2 : ℝ) ^ (j + 1) = ρ * (1 / 2) * (1 / 2) ^ j := by ring
            rw [e3, Real.mul_rpow (by positivity) hp.le, Real.mul_rpow hρpos.le (by norm_num)]
            have e4 : ((1 : ℝ) / 2) ^ (-θ) = 2 ^ θ := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
            rw [e4]
          have e5 : (2 * ρ * (1 / 2 : ℝ) ^ j) ^ e = 2 ^ e * ρ ^ e * ((1 / 2 : ℝ) ^ j) ^ e := by
            rw [Real.mul_rpow (by positivity) hp.le, Real.mul_rpow (by norm_num) hρpos.le]
          have e6 : ρ ^ g = ρ ^ (-θ) * ρ ^ e := by
            rw [← Real.rpow_add hρpos, hg]
            congr 1
            ring
          have e7 : ((1 : ℝ) / 2) ^ g = ((1 : ℝ) / 2) ^ (-θ) * ((1 : ℝ) / 2) ^ e := by
            rw [← Real.rpow_add (by norm_num), hg]
            congr 1
            ring
          have e8 : (((1 : ℝ) / 2) ^ g) ^ j = ((1 / 2 : ℝ) ^ j) ^ (-θ) * ((1 / 2 : ℝ) ^ j) ^ e := by
            rw [rpow_half_pow, rpow_half_pow, e7, mul_pow]
          rw [e2, e5, e6, e8]
          ring
        have hgeo : ∑' j : ℕ, ENNReal.ofReal ((C * 2 ^ θ * 2 ^ e * ρ ^ g) * (((1 : ℝ) / 2) ^ g) ^ j) =
            ENNReal.ofReal ((C * 2 ^ θ * 2 ^ e * ρ ^ g) * S) := by
          have hs : Summable fun j : ℕ => (C * 2 ^ θ * 2 ^ e * ρ ^ g) * (((1 : ℝ) / 2) ^ g) ^ j :=
            (summable_geometric_of_lt_one (by positivity) hbase).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs, tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) hbase]
        refine h1.trans (hsum.trans ((ENNReal.tsum_le_tsum hterm).trans ?_))
        rw [hgeo]
        refine ENNReal.ofReal_le_ofReal ?_
        have e9 : (C * 2 ^ θ * 2 ^ e * ρ ^ g) * S = K₁ * r ^ g := by
          rw [hK₁, hρ, Real.mul_rpow (by norm_num) hr.le]
          ring
        rw [e9]
        refine mul_le_mul_of_nonneg_right ?_ hrg
        have : 0 ≤ M.toReal * 6 ^ g := by positivity
        linarith
      · -- `r > 1/6`
        have hsub : ball z r ⊆ closedBall (0 : Rd d) (R + 1) := by
          intro y hy
          rw [mem_ball, dist_eq_norm] at hy
          rw [mem_closedBall_zero_iff]
          have := norm_le_norm_add_norm_sub' y z
          linarith
        refine (measure_mono hsub).trans ((le_of_eq (ENNReal.ofReal_toReal hMfin).symm).trans (ENNReal.ofReal_le_ofReal ?_))
        have h6 : 1 ≤ 6 ^ g * r ^ g := by
          rw [← Real.mul_rpow (by norm_num) hr.le]
          exact Real.one_le_rpow (by linarith) hgpos.le
        have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
        calc M.toReal = M.toReal * 1 := (mul_one _).symm
          _ ≤ M.toReal * (6 ^ g * r ^ g) := mul_le_mul_of_nonneg_left h6 hM0
          _ = M.toReal * 6 ^ g * r ^ g := by ring
          _ ≤ C' * r ^ g := by
              refine mul_le_mul_of_nonneg_right ?_ hrg
              rw [hC']
              linarith
  · -- the lower bound
    rw [hμG _ isOpen_ball.measurableSet]
    have hne : ∀ᵐ x ∂μ, x ≠ (0 : Rd d) := by
      rw [ae_iff]
      simpa using hμ0
    have hle : ∫⁻ _ in ball z r, ENNReal.ofReal ((R + 1) ^ (-θ)) ∂μ ≤ ∫⁻ x in ball z r, ENNReal.ofReal (rz θ x) ∂μ := by
      refine setLIntegral_mono_ae' isOpen_ball.measurableSet ?_
      filter_upwards [hne] with x hx0 hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [mem_ball, dist_eq_norm] at hx
      have h1 : ‖x‖ ≤ R + 1 := by
        have := norm_le_norm_add_norm_sub' x z
        linarith
      exact Real.rpow_le_rpow_of_nonpos hxpos h1 (by linarith)
    refine le_trans ?_ hle
    rw [setLIntegral_const]
    refine le_trans ?_ (mul_le_mul_right hlow _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hc']
    ring

end GMCTilings
