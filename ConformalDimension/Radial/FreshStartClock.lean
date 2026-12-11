import ConformalDimension.Radial.FreshStartHitting

/-!
# Fresh start (blueprint B, §B3): the forward clock and the time change `s = τ(w)`

For a forward path `V`, `ξ > 0`, `y > 0`: the forward clock `u(t) = ξ⁻¹ log(1 + ξ² y A_t)` (`fwdU ξ y V t`, the
fresh-start form of Lemma B1.4(e)) is a continuous strictly increasing bijection of `[0, ∞)` onto its range, with
`τ(u(t)) = t` (`fwdTau_fwdU`), `u(τ(ℓ)) = ℓ` at a reached level `ℓ ≥ 0` (`fwdU_fwdTau`), and derivative
`u'(t) = ξ Y_{u(t)}` (`hasDerivAt_fwdU`). Consequently (**time change**, used in Proposition B3.4):

`∫_0^g Y_w^{κ−1} e^{κ ξ w} dw = ξ y^κ ∫_0^{τ(g)} e^{κ ξ V_s} ds`   (`lintegral_fwdY_rpow`, pathwise, every real `κ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

/-- The forward clock `u(t) = ξ⁻¹ log(1 + ξ² y A_t)`. -/
noncomputable def fwdU (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) (t : ℝ) : ℝ := ξ⁻¹ * Real.log (1 + ξ ^ 2 * y * fwdA ξ V t)

variable {ξ y : ℝ} {V : C(ℝ≥0, ℝ)}

theorem one_add_fwdA_pos (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + ξ ^ 2 * y * fwdA ξ V t := by
  have := fwdA_nonneg ξ V ht
  positivity

theorem exp_fwdU (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (ξ * fwdU ξ y V t) = 1 + ξ ^ 2 * y * fwdA ξ V t := by
  rw [fwdU, ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul, Real.exp_log (one_add_fwdA_pos hξ hy ht)]

theorem fwdU_zero : fwdU ξ y V 0 = 0 := by simp [fwdU, fwdA_zero]

theorem strictMonoOn_fwdU (hξ : 0 < ξ) (hy : 0 < y) : StrictMonoOn (fwdU ξ y V) (Ici 0) := by
  intro s hs t ht hst
  unfold fwdU
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (one_add_fwdA_pos hξ hy hs) ?_) (inv_pos.2 hξ)
  have : ξ ^ 2 * y * fwdA ξ V s < ξ ^ 2 * y * fwdA ξ V t :=
    mul_lt_mul_of_pos_left (fwdA_strictMono ξ V hst) (by positivity)
  linarith

theorem continuousOn_fwdU (hξ : 0 < ξ) (hy : 0 < y) : ContinuousOn (fwdU ξ y V) (Ici 0) := by
  refine continuousOn_const.mul (ContinuousOn.log ?_ fun t ht => (one_add_fwdA_pos hξ hy ht).ne')
  exact (continuous_const.add (continuous_const.mul (continuous_fwdA ξ V))).continuousOn

theorem fwdU_nonneg (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fwdU ξ y V t := by
  have := (strictMonoOn_fwdU (V := V) hξ hy).monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  rwa [fwdU_zero] at this

theorem hitsLevel_fwdU (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) : HitsLevel ξ y V (fwdU ξ y V t) :=
  ⟨t, ht, by rw [exp_fwdU hξ hy ht]; simp⟩

/-- `τ(u(t)) = t` for `t ≥ 0`. -/
theorem fwdTau_fwdU (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) : fwdTau ξ y V (fwdU ξ y V t) = t := by
  refine le_antisymm (fwdTau_le_of_hit ht (by rw [exp_fwdU hξ hy ht]; simp)) ?_
  refine le_csInf ⟨t, ht, by rw [exp_fwdU hξ hy ht]; simp⟩ fun s ⟨hs, hC⟩ => ?_
  rw [exp_fwdU hξ hy ht, add_sub_cancel_left] at hC
  have hc : 0 < ξ ^ 2 * y := by positivity
  exact (fwdA_strictMono ξ V).le_iff_le.1 (le_of_mul_le_mul_left hC hc)

/-- `u(τ(ℓ)) = ℓ` at a reached level `ℓ ≥ 0`. -/
theorem fwdU_fwdTau (hξ : 0 < ξ) {ℓ : ℝ} (h : HitsLevel ξ y V ℓ) (hℓ : 0 ≤ ℓ) :
    fwdU ξ y V (fwdTau ξ y V ℓ) = ℓ := by
  rw [fwdU, fwdTau_eq hξ h hℓ, add_sub_cancel, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ hξ.ne', one_mul]

theorem fwdY_fwdU (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) :
    fwdY ξ y V (fwdU ξ y V t) = y * Real.exp (ξ * (V t.toNNReal - fwdU ξ y V t)) := by
  rw [fwdY, fwdTau_fwdU hξ hy ht]

theorem fwdY_fwdU_pos (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) : 0 < fwdY ξ y V (fwdU ξ y V t) := by
  rw [fwdY_fwdU hξ hy ht]; positivity

/-- `u'(t) = ξ Y_{u(t)}` for `t ≥ 0`. -/
theorem hasDerivAt_fwdU (hξ : 0 < ξ) (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fwdU ξ y V) (ξ * fwdY ξ y V (fwdU ξ y V t)) t := by
  have hF : HasDerivAt (fun s => 1 + ξ ^ 2 * y * fwdA ξ V s) (ξ ^ 2 * y * Real.exp (ξ * V t.toNNReal)) t := by
    simpa using ((hasDerivAt_fwdA ξ V t).const_mul (ξ ^ 2 * y)).const_add 1
  have h : HasDerivAt (fwdU ξ y V)
      (ξ⁻¹ * (ξ ^ 2 * y * Real.exp (ξ * V t.toNNReal) / (1 + ξ ^ 2 * y * fwdA ξ V t))) t :=
    (hF.log (one_add_fwdA_pos hξ hy ht).ne').const_mul ξ⁻¹
  refine h.congr_deriv ?_
  rw [fwdY_fwdU hξ hy ht, mul_sub, Real.exp_sub, exp_fwdU hξ hy ht]
  field_simp

/-- **The time change `s = τ(w)`** (blueprint B, proof of Proposition B3.4): at a reached level `g ≥ 0`, for every
real `κ`, `∫_0^g Y_w^{κ−1} e^{κ ξ w} dw = ξ y^κ ∫_0^{τ(g)} e^{κ ξ V_s} ds`. -/
theorem lintegral_fwdY_rpow (hξ : 0 < ξ) (hy : 0 < y) {g : ℝ} (hg : 0 ≤ g) (h : HitsLevel ξ y V g) (κ : ℝ) :
    ∫⁻ w in Icc 0 g, ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1) * Real.exp (κ * ξ * w)) =
      ENNReal.ofReal (ξ * y ^ κ) *
        ∫⁻ s in Icc 0 (fwdTau ξ y V g), ENNReal.ofReal (Real.exp (κ * ξ * V s.toNNReal)) := by
  set τ := fwdTau ξ y V g
  have hτ : 0 ≤ τ := fwdTau_nonneg
  have hsub : Icc 0 τ ⊆ Ici 0 := fun x hx => hx.1
  have himage : fwdU ξ y V '' Icc 0 τ = Icc 0 g := by
    rw [ContinuousOn.image_Icc_of_monotoneOn hτ ((continuousOn_fwdU hξ hy).mono hsub)
      ((strictMonoOn_fwdU hξ hy).monotoneOn.mono hsub), fwdU_zero, fwdU_fwdTau hξ h hg]
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (f := fwdU ξ y V)
    (f' := fun t => ξ * fwdY ξ y V (fwdU ξ y V t)) measurableSet_Icc
    (fun x hx => (hasDerivAt_fwdU hξ hy hx.1).hasDerivWithinAt) ((strictMonoOn_fwdU hξ hy).injOn.mono hsub)
    (fun w => ENNReal.ofReal (fwdY ξ y V w ^ (κ - 1) * Real.exp (κ * ξ * w)))
  rw [himage] at hcv
  rw [hcv, ← lintegral_const_mul (f := fun s : ℝ => ENNReal.ofReal (Real.exp (κ * ξ * V s.toNNReal))) _
    (ENNReal.measurable_ofReal.comp (continuous_expFwd (κ * ξ) V).measurable)]
  refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hY := fwdY_fwdU_pos (V := V) hξ hy hx.1
  have hc : 0 ≤ ξ * y ^ κ := mul_nonneg hξ.le (Real.rpow_nonneg hy.le κ)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (mul_pos hξ hY), ← ENNReal.ofReal_mul hc]
  congr 1
  have hYk : fwdY ξ y V (fwdU ξ y V x) ^ κ =
      y ^ κ * Real.exp (κ * ξ * (V x.toNNReal - fwdU ξ y V x)) := by
    rw [fwdY_fwdU hξ hy hx.1, Real.mul_rpow hy.le (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  calc ξ * fwdY ξ y V (fwdU ξ y V x) * (fwdY ξ y V (fwdU ξ y V x) ^ (κ - 1) *
        Real.exp (κ * ξ * fwdU ξ y V x))
      = ξ * (fwdY ξ y V (fwdU ξ y V x) ^ (κ - 1) * fwdY ξ y V (fwdU ξ y V x)) *
          Real.exp (κ * ξ * fwdU ξ y V x) := by ring
    _ = ξ * fwdY ξ y V (fwdU ξ y V x) ^ κ * Real.exp (κ * ξ * fwdU ξ y V x) := by
        rw [← Real.rpow_add_one hY.ne', sub_add_cancel]
    _ = ξ * y ^ κ * Real.exp (κ * ξ * V x.toNNReal) := by
        rw [hYk, mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf

/-- `∫_0^{τ} e^{μ V_s} ds = A^{(μ)}_τ` as a lintegral over the closed interval. -/
theorem lintegral_Icc_exp_eq_ofReal_fwdA (μ : ℝ) (V : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (μ * V s.toNNReal)) = ENNReal.ofReal (fwdA μ V t) := by
  rw [ofReal_fwdA μ V ht]
  exact setLIntegral_congr Ioc_ae_eq_Icc.symm

end ConformalDimension.Radial
