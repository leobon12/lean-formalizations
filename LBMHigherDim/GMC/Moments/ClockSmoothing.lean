import LBMHigherDim.GMC.Moments.ClockY
import LBMHigherDim.Brownian.PCAFFacts

/-!
# The smoothing inequality for the clock at `τ_{1/2}` (blueprint L1B, Theorem L1B.8)

* `IsGMCLimitOf.integral_exp_neg_halfClockApprox_le`: Step 1 at the level `δ = 2^{−(j+4)}`, for a fixed good path `b`:
  `E exp(−s A^δ_{τ_{1/2}}(b)) ≤ E exp(−s κ e^{G − v/2} (A'^{8δ}_{τ_{1/2}}(S_A b) + A''^{8δ}_{τ_{1/2}}(S_B b)))` with two
  independent copies of the field (Kahane along the two pieces, `ClockKahane.lean`, and the piece geometry, `ClockY.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

section PerPath

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

theorem dyadic_div_eighth (j : ℕ) : ((1 / 2 : ℝ) ^ (j + 4)) / ((1 / 8 : ℝ≥0) : ℝ) = (1 / 2) ^ (j + 1) := by
  rw [show j + 4 = (j + 1) + 3 by ring, pow_add]; norm_num

theorem lenA_div (b : BrownianPath d) : lenA b / (1 / 8) ^ 2 = (exitBall (1 / 2) (pieceA b)).toNNReal := by
  rw [lenA, mul_div_cancel_left₀ _ (by norm_num)]

theorem lenB_div (b : BrownianPath d) : lenB b / (1 / 8) ^ 2 = (exitBall (1 / 2) (pieceB b)).toNNReal := by
  rw [lenB, mul_div_cancel_left₀ _ (by norm_num)]

/-- **Theorem L1B.8, Step 1, at the level `δ = 2^{−(j+4)}` along a fixed good path** (blueprint L1B): with two
independent copies of the field and `G ~ N(0, v)`, `v = β log 8 + c₀`,
`E exp(−s A^δ_{τ_{1/2}}[µ](b)) ≤ E exp(−s κ e^{G − v/2} (A^{8δ}_{τ_{1/2}}[µ^{(0)}](S_A b) + A^{8δ}_{τ_{1/2}}[µ^{(1)}](S_B b)))`. -/
theorem IsGMCLimitOf.integral_exp_neg_halfClockApprox_le (hμ : IsGMCLimitOf P X β μ)
    (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (hμm : Measurable μ) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ b : BrownianPath d, GoodPath b → ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      ∀ v : ℝ≥0, (v : ℝ) = β * Real.log 8 + c₀ →
        ∫ ω, Real.exp (-(s * halfClockApprox (μ ω) (j + 4) b)) ∂P ≤
          ∫ p, Real.exp (-(s * (κ * Real.exp (p.2 - v / 2) *
            (halfClockApprox (μ (p.1 0)) (j + 1) (pieceA b) + halfClockApprox (μ (p.1 1)) (j + 1) (pieceB b)))))
            ∂((Measure.pi fun _ : Fin 2 => P).prod (gaussianReal 0 v)) := by
  obtain ⟨c₀, κ, hc₀, hκ, H⟩ := hμ.integral_exp_neg_clockApprox_pieces_le hX hlf
  refine ⟨c₀, κ / 64, hc₀, by positivity, fun b hb j s hs v hv => ?_⟩
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hv' : (v : ℝ) = β * Real.log (1 / ((1 / 8 : ℝ≥0) : ℝ)) + c₀ := by rw [hv]; norm_num
  have hδ : (0 : ℝ) < (1 / 2) ^ (j + 4) := by positivity
  have hδr : ((1 / 2 : ℝ) ^ (j + 4)) ≤ ((1 / 8 : ℝ≥0) : ℝ) / 2 := by
    rw [pow_add]
    have : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num
    nlinarith
  have h := H 2 ![0, pieceZ b] (fun i => by
      fin_cases i
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith [hb.norm_pieceZ_le]) (1 / 8) (by norm_num) (NNReal.coe_le_coe.1 (by norm_num))
    (fun i k hik => by
      fin_cases i <;> fin_cases k
      · exact absurd rfl hik
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_sub, norm_neg]
        have := hb.le_norm_pieceZ; norm_num; linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Matrix.cons_val_zero,
          sub_zero]
        have := hb.le_norm_pieceZ; norm_num; linarith
      · exact absurd rfl hik)
    ![b, pieceW b] ![lenA b, lenB b]
    (fun i => by
      fin_cases i
      · exact fun s hs => hb.norm_le_of_le_lenA hs
      · exact fun s hs => hb.norm_le_of_le_lenB hs)
    ((1 / 2) ^ (j + 4)) hδ hδr s hs v hv'
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  rw [dyadic_div_eighth, lenA_div, lenB_div] at h
  have eA : GMCTilings.scalePath 0 (1 / 8) b = pieceA b := rfl
  have eB : GMCTilings.scalePath (pieceZ b) (1 / 8) (pieceW b) = pieceB b := rfl
  rw [eA, eB] at h
  refine le_trans ?_ (le_of_le_of_eq h ?_)
  · -- `A^δ_{τ_{1/2}} ≥ A^δ_{ℓ_A} + A^δ_{ℓ_B}(θ_T b)`
    have hmA : Measurable fun ω => GMCTilings.clockApprox (μ ω) ((1 / 2) ^ (j + 4)) b (lenA b) :=
      (measurable_clockApprox_family hμm hlf hδ (lenA b)).comp (measurable_id.prodMk measurable_const)
    have hmB : Measurable fun ω => GMCTilings.clockApprox (μ ω) ((1 / 2) ^ (j + 4)) (pieceW b) (lenB b) :=
      (measurable_clockApprox_family hμm hlf hδ (lenB b)).comp (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun ω => Real.exp (-(s * (GMCTilings.clockApprox (μ ω) ((1 / 2) ^ (j + 4)) b (lenA b) +
        GMCTilings.clockApprox (μ ω) ((1 / 2) ^ (j + 4)) (pieceW b) (lenB b))))) P := by
      refine Integrable.mono' (integrable_const 1)
        (Real.measurable_exp.comp ((measurable_const.mul (hmA.add hmB)).neg)).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      have := hlf ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hs (add_nonneg (GMCTilings.clockApprox_nonneg _ hδ _ _)
        (GMCTilings.clockApprox_nonneg _ hδ _ _))
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le) hint
      (Eventually.of_forall fun ω => ?_)
    have := hlf ω
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hb.clockApprox_pieces_le (μ ω) (j + 4)) hs))
  · congr 1
    funext p
    congr 3
    simp only [halfClockApprox, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring

end PerPath

/-! ### Independence of the two rescaled pieces (Step 0) -/

/-- `P_0`-a.s. the path is good. -/
theorem ae_goodPath (hd : 2 ≤ d) : ∀ᵐ b ∂(bm (0 : Euc d)), GoodPath b := by
  filter_upwards [ae_bm_eval_zero (0 : Euc d), PCAF.ae_exitBall_ne_top hd (bmOccupation hd) (greenBallFacts hd)
    (by norm_num : (0 : ℝ) < 1 / 2) (by simp : (0 : Euc d) ∈ ball (0 : Euc d) (1 / 2))] with b h1 h2 using ⟨h1, h2⟩

/-- On a good path, piece A only sees the path stopped at `T = τ_{3/8}`. -/
theorem GoodPath.pieceA_stopped_eq {b : BrownianPath d} (hb : GoodPath b) {f : BrownianPath d → ℝ}
    (hloc : ∀ ω ω' : BrownianPath d, ∀ t : ℝ≥0, (∀ s ≤ t, ω s = ω' s) → exitBall (1 / 2) ω ≤ t → f ω' = f ω) :
    f (GMCTilings.scalePath 0 (1 / 8) (stoppedPath (exitBall (3 / 8)) b)) = f (pieceA b) := by
  refine hloc (pieceA b) _ (64 * pieceT b) (fun s hs => ?_) ?_
  · simp only [pieceA, GMCTilings.scalePath_apply, stoppedPath_apply]
    congr 2
    rw [stopAtTime_of_ne_top hb.exitBall38_ne_top, min_eq_left]
    calc (1 / 8 : ℝ≥0) ^ 2 * s ≤ (1 / 8) ^ 2 * (64 * pieceT b) := by gcongr
      _ = pieceT b := scale_eighth_mul _
  · have h1 := hb.lenA_le
    have hfin := hb.exitBall_pieceA_ne_top
    rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe]
    have h2 : (exitBall (1 / 2) (pieceA b)).toNNReal = 64 * lenA b := by
      rw [lenA, ← mul_assoc]; norm_num
    rw [h2]
    gcongr

theorem measurable_pieceA : Measurable (pieceA (d := d)) := measurable_scalePath 0 _

theorem measurable_pieceB : Measurable (pieceB (d := d)) := by
  have hT := (isStoppingTime_exitBall (d := d) (3 / 8)).measurable'
  have h1 : Measurable fun b : BrownianPath d =>
      ((b (exitBall (3 / 8) b).toNNReal, shiftPath (exitBall (3 / 8) b).toNNReal b) : Euc d × BrownianPath d) :=
    (measurable_eval_toNNReal hT).prodMk (measurable_shiftPath_toNNReal hT)
  have e : pieceB (d := d) = (fun p : Euc d × BrownianPath d => GMCTilings.scalePath p.1 (1 / 8) p.2) ∘
      (fun b : BrownianPath d => ((b (exitBall (3 / 8) b).toNNReal, shiftPath (exitBall (3 / 8) b).toNNReal b) :
        Euc d × BrownianPath d)) := rfl
  rw [e]
  exact (measurable_scalePath_uncurry (1 / 8)).comp h1

/-- **Independence of the two rescaled pieces** (blueprint L1B, Theorem L1B.8 Step 0): for Borel `f₀, f₁ ≥ 0` with
`f₀` depending on a path only up to its exit from `B(0, 1/2)`, `E_0[f₀(S_A B) f₁(S_B B)] = E_0[f₀] E_0[f₁]`. -/
theorem integral_pieceA_mul_pieceB (hd : 2 ≤ d) {f₀ f₁ : BrownianPath d → ℝ} (hf₀ : Measurable f₀)
    (hf₁ : Measurable f₁) (h0₀ : ∀ ω, 0 ≤ f₀ ω) (h0₁ : ∀ ω, 0 ≤ f₁ ω)
    (hloc : ∀ ω ω' : BrownianPath d, ∀ t : ℝ≥0, (∀ s ≤ t, ω s = ω' s) → exitBall (1 / 2) ω ≤ t → f₀ ω' = f₀ ω) :
    ∫ b, f₀ (pieceA b) * f₁ (pieceB b) ∂(bm 0) = (∫ ω, f₀ ω ∂(bm 0)) * ∫ ω, f₁ ω ∂(bm 0) := by
  have hA : Measurable (pieceA (d := d)) := measurable_pieceA
  have hB : Measurable (pieceB (d := d)) := measurable_pieceB
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun b => mul_nonneg (h0₀ _) (h0₁ _))
      ((hf₀.comp hA).mul (hf₁.comp hB)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0₀) hf₀.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0₁) hf₁.aestronglyMeasurable, ← ENNReal.toReal_mul]
  congr 1
  set F : BrownianPath d → ℝ≥0∞ := fun H => ENNReal.ofReal (f₀ (GMCTilings.scalePath 0 (1 / 8) H)) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hf₀.comp (measurable_scalePath 0 _))
  have hG : Measurable fun ω => ENNReal.ofReal (f₁ ω) := ENNReal.measurable_ofReal.comp hf₁
  have hfin : ∀ᵐ b ∂(bm (0 : Euc d)), exitBall (3 / 8) b ≠ ⊤ :=
    (ae_goodPath hd).mono fun b hb => hb.exitBall38_ne_top
  have hprod := lintegral_stopped_mul_scale_shift (0 : Euc d) (isStoppingTime_exitBall (3 / 8)) hfin hFm hG
    (r := 1 / 8) (by norm_num)
  have e1 : ∫⁻ b, ENNReal.ofReal (f₀ (pieceA b) * f₁ (pieceB b)) ∂(bm 0) =
      ∫⁻ b, F (stoppedPath (exitBall (3 / 8)) b) * ENNReal.ofReal (f₁ (GMCTilings.scalePath
        (b (exitBall (3 / 8) b).toNNReal) (1 / 8) (shiftPath (exitBall (3 / 8) b).toNNReal b))) ∂(bm 0) := by
    refine lintegral_congr_ae ((ae_goodPath hd).mono fun b hb => ?_)
    simp only [hF]
    rw [hb.pieceA_stopped_eq hloc, ENNReal.ofReal_mul (h0₀ _)]
    rfl
  have e2 : ∫⁻ b, F (stoppedPath (exitBall (3 / 8)) b) ∂(bm 0) = ∫⁻ ω, ENNReal.ofReal (f₀ ω) ∂(bm 0) := by
    have h1 : ∫⁻ b, F (stoppedPath (exitBall (3 / 8)) b) ∂(bm 0) = ∫⁻ b, ENNReal.ofReal (f₀ (pieceA b)) ∂(bm 0) :=
      lintegral_congr_ae ((ae_goodPath hd).mono fun b hb => by simp only [hF]; rw [hb.pieceA_stopped_eq hloc])
    rw [h1, ← lintegral_map (f := fun ω => ENNReal.ofReal (f₀ ω)) (ENNReal.measurable_ofReal.comp hf₀) hA]
    unfold pieceA
    rw [bm_map_scalePath 0 0 (by norm_num), sub_self, smul_zero]
  rw [e1, hprod, e2]

end LBMHigherDim
