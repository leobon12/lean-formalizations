import ConformalDimension.Radial.PB10Config
import ConformalDimension.Marks.EnvMoments

/-!
# Proposition B9.1 (a): the past part (packet PB10)

Blueprint B §B9 (a), "Moments" and "Past part": `R(v₀)^q ≤ ξ ∫_{−∞}^{v₀} e^{−ξ(v₀−w)} M(t(w))^q dw` (Jensen for the
probability weight `ξ e^{−ξ(v₀−w)} dw` on `(−∞, v₀]`), hence by Tonelli and the `u`-stationarity of the marks
(PB7's `lintegral_envMark_uClock_rpow_eq`) `E_* R(v₀)^q ≤ E_* M(0)^q`, and Markov's inequality
`P_*[R(v₀) > c] ≤ E_* M(0)^q / c^q` (`palm_envR_gt_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Radial.PB10

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The exponential weight -/

theorem lintegral_exp_Iic {ξ : ℝ} (hξ : 0 < ξ) (v₀ : ℝ) :
    ∫⁻ w in Iic v₀, ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) = ENNReal.ofReal (1 / ξ) := by
  have e : (fun w => Real.exp (-(ξ * (v₀ - w)))) = fun w => Real.exp (-(ξ * v₀)) * Real.exp (ξ * w) := by
    funext w; rw [← Real.exp_add]; ring_nf
  have hint : IntegrableOn (fun w => Real.exp (-(ξ * (v₀ - w)))) (Iic v₀) := by
    rw [e]; exact (integrableOn_exp_mul_Iic hξ v₀).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => (Real.exp_pos _).le), e,
    integral_const_mul, integral_exp_mul_Iic hξ, ← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- The probability weight `ξ e^{−ξ(v₀ − w)} dw` on `(−∞, v₀]`. -/
def expWeight (ξ v₀ : ℝ) : Measure ℝ :=
  (volume.restrict (Iic v₀)).withDensity fun w => ENNReal.ofReal ξ * ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w))))

theorem measurable_expWeight_density (ξ v₀ : ℝ) :
    Measurable fun w : ℝ => ENNReal.ofReal ξ * ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) :=
  measurable_const.mul (Real.measurable_exp.comp ((measurable_const.sub measurable_id).const_mul ξ).neg).ennreal_ofReal

theorem isProbabilityMeasure_expWeight {ξ : ℝ} (hξ : 0 < ξ) (v₀ : ℝ) : IsProbabilityMeasure (expWeight ξ v₀) := by
  constructor
  rw [expWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_Iic hξ, ← ENNReal.ofReal_mul hξ.le,
    mul_one_div_cancel hξ.ne', ENNReal.ofReal_one]

theorem envRg_eq_lintegral_expWeight (ξ v₀ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    envRg ξ g v₀ = ∫⁻ w, g w ∂(expWeight ξ v₀) := by
  rw [expWeight, lintegral_withDensity_eq_lintegral_mul _ (measurable_expWeight_density ξ v₀) hg, envRg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  simp only [Pi.mul_apply, mul_assoc]

/-- **Jensen** for the envelope: `R(v₀)^q ≤ ξ ∫_{−∞}^{v₀} e^{−ξ(v₀−w)} g(w)^q dw` (`q > 1`, `g` measurable). -/
theorem envRg_rpow_le {ξ : ℝ} (hξ : 0 < ξ) (v₀ : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {q : ℝ} (hq : 1 < q) :
    envRg ξ g v₀ ^ q ≤ envRg ξ (fun w => g w ^ q) v₀ := by
  have := isProbabilityMeasure_expWeight hξ v₀
  rw [envRg_eq_lintegral_expWeight ξ v₀ hg, envRg_eq_lintegral_expWeight ξ v₀ (hg.pow_const q)]
  exact lintegral_rpow_le_lintegral_rpow hg.aemeasurable hq

/-! ### Measurability of the marks along `u`-time -/

/-- `(ω, w) ↦ M_ω(t(w))` is jointly measurable. -/
theorem measurable_markU [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hLm : Measurable L) (hξ : 0 < ξ)
    (ha : 0 < a) : Measurable fun p : envSpace d × ℝ => Marks.envMark L a γ ξ (tClock ξ a p.1 p.2) p.1 := by
  have h1 : Measurable fun p : envSpace d × ℝ => tClock ξ a p.1 p.2 := by
    have := (measurable_tClock_uncurry (d := d) hξ ha).comp measurable_swap
    exact this
  have h2 : Measurable fun p : envSpace d × ℝ => ((tClock ξ a p.1 p.2, p.1) : ℝ × envSpace d) :=
    h1.prodMk measurable_fst
  have h3 := (Marks.measurable_envMark hLm a γ ξ).comp h2
  exact h3

/-! ### Markov's inequality for the past part -/

/-- **Past part** (blueprint B §B9 (a)): `P_*[R(v₀) > c] ≤ E_* M(0)^q / c^q` for `q > 1`, `c > 0`. -/
theorem palm_envR_gt_le [NeZero d] {ξ a γ : ℝ} {L : DistRd d → ContMetric d} (hLm : Measurable L) (hξ : 0 < ξ)
    (ha : 0 < a) {q : ℝ} (hq : 1 < q) (v₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    palmLaw d a ξ (Field.residualLaw d) {ω | ENNReal.ofReal c < envR L a γ ξ ω v₀} ≤
      (∫⁻ ω, Marks.envMark L a γ ξ 0 ω ^ q ∂(palmLaw d a ξ (Field.residualLaw d))) / ENNReal.ofReal (c ^ q) := by
  set P := palmLaw d a ξ (Field.residualLaw d) with hP
  have := isProbabilityMeasure_palmLaw (d := d) (μG := Field.residualLaw d) hξ ha
  have hF := measurable_markU (γ := γ) hLm hξ ha
  have hFq : Measurable fun p : envSpace d × ℝ =>
      ENNReal.ofReal (Real.exp (-(ξ * (v₀ - p.2)))) * Marks.envMark L a γ ξ (tClock ξ a p.1 p.2) p.1 ^ q :=
    ((Real.measurable_exp.comp ((measurable_const.sub measurable_snd).const_mul ξ).neg).ennreal_ofReal).mul
      (hF.pow_const q)
  set G : envSpace d → ℝ≥0∞ := fun ω =>
    envRg ξ (fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω ^ q) v₀ with hG
  have hGm : Measurable G := by
    have := (hFq.lintegral_prod_right' (ν := volume.restrict (Iic v₀))).const_mul (ENNReal.ofReal ξ)
    exact this
  have hsub : {ω | ENNReal.ofReal c < envR L a γ ξ ω v₀} ⊆ {ω | ENNReal.ofReal (c ^ q) ≤ G ω} := by
    intro ω hω
    have hmw : Measurable fun w => Marks.envMark L a γ ξ (tClock ξ a ω w) ω := by
      have h1 : Measurable fun w : ℝ => ((ω, w) : envSpace d × ℝ) := measurable_const.prodMk measurable_id
      have := hF.comp h1
      exact this
    rw [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_nonneg hc.le (by linarith)]
    calc ENNReal.ofReal c ^ q ≤ envR L a γ ξ ω v₀ ^ q := ENNReal.rpow_le_rpow hω.le (by linarith)
      _ ≤ G ω := envRg_rpow_le hξ v₀ hmw hq
  have hint : ∫⁻ ω, G ω ∂P = ∫⁻ ω, Marks.envMark L a γ ξ 0 ω ^ q ∂P := by
    simp only [hG, envRg]
    rw [lintegral_const_mul _ (by exact hFq.lintegral_prod_right'),
      lintegral_lintegral_swap hFq.aemeasurable]
    have hstat : ∀ w, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) *
        Marks.envMark L a γ ξ (tClock ξ a ω w) ω ^ q ∂P =
          ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) * ∫⁻ ω, Marks.envMark L a γ ξ 0 ω ^ q ∂P := by
      intro w
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        Marks.lintegral_envMark_uClock_rpow_eq hξ ha hLm γ q w]
    simp_rw [hstat]
    have hexpm : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (-(ξ * (v₀ - w)))) :=
      (Real.measurable_exp.comp ((measurable_const.sub measurable_id).const_mul ξ).neg).ennreal_ofReal
    rw [lintegral_mul_const _ hexpm, lintegral_exp_Iic hξ, ← mul_assoc, ← ENNReal.ofReal_mul hξ.le,
      mul_one_div_cancel hξ.ne', ENNReal.ofReal_one, one_mul]
  have hc0 : ENNReal.ofReal (c ^ q) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hc q)).ne'
  calc P {ω | ENNReal.ofReal c < envR L a γ ξ ω v₀} ≤ P {ω | ENNReal.ofReal (c ^ q) ≤ G ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, G ω ∂P) / ENNReal.ofReal (c ^ q) := meas_ge_le_lintegral_div hGm.aemeasurable hc0 ENNReal.ofReal_ne_top
    _ = _ := by rw [hint]

end ConformalDimension.Radial.PB10
