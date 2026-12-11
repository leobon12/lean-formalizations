import PositiveQMetric.Interfaces.I07CloseCore
import PositiveQMetric.Interfaces.I08Separation
import PositiveQMetric.Interfaces.I01Normalizer
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# IF-07-c: the crossing lower tail in pinned units, from `UniformEstimates`

SV-10.11 (uniform inverse crossing moments, Theorem 11.1(2)) is already part of I06's output
`UniformEstimates p`, which `I07CappedCoreInput` receives as a premise, in the pinned units
`a p ε` of assembly. By Markov's inequality, the first inverse moment gives the crossing lower
tail used by SV-10.14 ("crossing cost at least `a b_t`"), uniformly in `ε ≤ 1`.

`i07cCross` is a measurable real crossing variable, at most the length of every arm, for the
`cross` slot of §10's `s10_cappedMenuInput`: the crossing truncated at the normalizer (so that
an infinite crossing does not become the real `0`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- **Crossing lower tail in pinned units** (SV-10.11 through I06's `UniformEstimates`):
for every `η > 0` there is `lower > 0` with
`P[crossing_ε(A) < lower · a_ε] ≤ η` for every `ε ≤ 1`. -/
theorem i07c_crossing_lower_tail (p : Parameters) (hU : UniformEstimates p) (A : Annulus p.d)
    {η : ℝ} (hη : 0 < η) : ∃ lower : ℝ, 0 < lower ∧ ∀ ε : Scale, ε.1 ≤ 1 →
      HigherDimLQGMetric.normLGFLaw p.d
        {h | crossing p ε A h < ENNReal.ofReal (lower * a p ε)} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, hmom⟩ := hU.2.1 A 1 one_pos
  refine ⟨η / (C + 1), by positivity, fun ε hε => ?_⟩
  set lower := η / (C + 1) with hlower
  have hlpos : 0 < lower := by positivity
  have ha : 0 < a p ε := (i01_holds p).1 ε
  set f : Distribution p.d → ℝ≥0∞ := fun h => ENNReal.ofReal (a p ε) / crossing p ε A h
  have hf : Measurable f := measurable_const.div (i08_measurable_crossing p ε A)
  have hsub : {h | crossing p ε A h < ENNReal.ofReal (lower * a p ε)} ⊆
      {h | ENNReal.ofReal (1 / lower) ≤ f h} := by
    intro h hh
    simp only [mem_ofPred_eq] at hh ⊢
    have hne : crossing p ε A h ≠ ∞ := ne_top_of_lt hh
    rw [ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_pos.mpr ha).ne') (Or.inl hne)]
    calc ENNReal.ofReal (1 / lower) * crossing p ε A h
        ≤ ENNReal.ofReal (1 / lower) * ENNReal.ofReal (lower * a p ε) := by gcongr
      _ = ENNReal.ofReal (a p ε) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have hmom1 : (∫⁻ h, f h ∂HigherDimLQGMetric.normLGFLaw p.d) ≤ ENNReal.ofReal C := by
    simpa [f, ENNReal.rpow_one] using hmom ε hε
  calc HigherDimLQGMetric.normLGFLaw p.d {h | crossing p ε A h < ENNReal.ofReal (lower * a p ε)}
      ≤ HigherDimLQGMetric.normLGFLaw p.d {h | ENNReal.ofReal (1 / lower) ≤ f h} :=
        measure_mono hsub
    _ ≤ (∫⁻ h, f h ∂HigherDimLQGMetric.normLGFLaw p.d) / ENNReal.ofReal (1 / lower) :=
        meas_ge_le_lintegral_div hf.aemeasurable
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (1 / lower) := by gcongr
    _ = ENNReal.ofReal (C / (1 / lower)) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_div_eq_mul_div, div_one, hlower, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- The crossing of `A` at real cutoff `t`, truncated at the pinned normalizer, as a real
random variable (the `cross` slot of `s10_cappedMenuInput`). -/
def i07cCross (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d) : ℝ :=
  (min (crossing p (i07cScale t) A h) (ENNReal.ofReal (i07cNormalizer p t))).toReal

theorem i07c_measurable_cross (p : Parameters) (A : Annulus p.d) (t : ℝ) :
    Measurable (i07cCross p A t) :=
  ((i08_measurable_crossing p (i07cScale t) A).min measurable_const).ennreal_toReal

/-- Every crossing arm is at least as long as the truncated crossing. -/
theorem i07c_cross_le_arm (p : Parameters) (A : Annulus p.d) (t : ℝ) (h : Distribution p.d)
    {P : ℝ → Space p.d}
    (hP : S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) P) :
    ENNReal.ofReal (i07cCross p A t h) ≤ weightedLength p.ξ.1 (i07cField p t h) P := by
  unfold i07cCross
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))]
  exact (min_le_left _ _).trans (i07c_crossing_le_arm p (i07cScale t) A h hP)

/-- **SV-10.11 in the `cross` form of `s10_cappedMenuInput`**, pinned units, all `t ≥ 0`. -/
theorem i07c_cross_tail (p : Parameters) (hU : UniformEstimates p) (A : Annulus p.d) :
    ∀ ε' : ℝ, 0 < ε' → ∃ a' : ℝ, 0 < a' ∧ ∀ t : ℝ, 0 ≤ t →
      HigherDimLQGMetric.normLGFLaw p.d {h | i07cCross p A t h < a' * i07cNormalizer p t} ≤
        ENNReal.ofReal ε' := by
  intro ε' hε'
  obtain ⟨lower, hlower, htail⟩ := i07c_crossing_lower_tail p hU A hε'
  refine ⟨min lower (1 / 2), by positivity, fun t _ht => ?_⟩
  have hb : 0 < i07cNormalizer p t := (i01_holds p).1 _
  have hscale : (i07cScale t).1 ≤ 1 := by
    show (2 : ℝ) ^ (-((Real.toNNReal t : ℝ))) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  refine (measure_mono fun h hh => ?_).trans (htail (i07cScale t) hscale)
  simp only [mem_ofPred_eq] at hh ⊢
  by_contra hcon
  push Not at hcon
  apply (not_le.mpr hh)
  unfold i07cCross
  have hmin : ENNReal.ofReal (min lower (1 / 2) * i07cNormalizer p t) ≤
      min (crossing p (i07cScale t) A h) (ENNReal.ofReal (i07cNormalizer p t)) := by
    refine le_min ?_ ?_
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hcon
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le
    · refine ENNReal.ofReal_le_ofReal ?_
      have : min lower (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
      nlinarith
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))).mp hmin

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i07c_crossing_lower_tail
#print axioms PositiveQMetric.Interfaces.i07c_measurable_cross
#print axioms PositiveQMetric.Interfaces.i07c_cross_le_arm
#print axioms PositiveQMetric.Interfaces.i07c_cross_tail
