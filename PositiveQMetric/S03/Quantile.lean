import PositiveQMetric.Field.LFPP
import HigherDimLFPP.Exist.Quantile

/-!
# The reference point quantile in §3

SV-03.2, paper (3.2), text lines 671–680 (PDF p. 13). The field argument is a
measurable continuous-field process, allowing the convolution process of (3.1)
to be supplied without defining a second field vocabulary. The constraint is
literally the source cube `B₂(0)`, with its specified endpoints `0,e₁`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- The internal point distance `D_n(0,e₁;B₂(0))` in §3. -/
def pointDistance {d : ℕ} {Ω : Type*} (ξ : ℝ)
    (X : ℕ → Ω → C(Space d, ℝ)) (n : ℕ) (ω : Ω) : ℝ :=
  HigherDimLFPP.lfppDistOn ξ (X n ω) (HigherDimLFPP.cube d) 0 (HigherDimLFPP.e₁ d)

/-- The lower `q`-quantile `b_n(q)` of the literal reference distance. -/
def pointQuantile {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → C(Space d, ℝ)) (ξ q : ℝ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile (P.map (pointDistance ξ X n)) (ENNReal.ofReal q)

theorem pointDistance_pos {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} (ξ : ℝ)
    (X : ℕ → Ω → C(Space d, ℝ)) (n : ℕ) (ω : Ω) :
    0 < pointDistance ξ X n ω :=
  HigherDimLFPP.lfppDistOn_pos (X n ω).continuous
    (Ne.symm (HigherDimLFPP.e₁_ne_zero (by omega))) (HigherDimLFPP.pcwJoined_cube d)

theorem measurable_pointDistance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ξ : ℝ) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (pointDistance ξ X n) := by
  exact HigherDimLFPP.measurable_lfppDistOn (fun ω => (X n ω).continuous)
    (fun x => (ContinuousMap.measurable_eval x).comp (hX n))
    (HigherDimLFPP.isOpen_cube d) ξ 0 (HigherDimLFPP.e₁ d)

/-- Positivity includes the terminal convolution field at `n=0`. -/
theorem point_quantile_pos {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → C(Space d, ℝ))
    (hX : ∀ n, Measurable (X n)) (ξ q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < pointQuantile P X ξ q n := by
  exact HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_pointDistance ξ X hX n).aemeasurable
    (Filter.Eventually.of_forall (pointDistance_pos hd ξ X n))
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)

/-- The chosen quantile is finite as an extended value; no atomlessness is needed. -/
theorem point_quantile_finite {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (ξ q : ℝ) (n : ℕ) :
    ENNReal.ofReal (pointQuantile P X ξ q n) < ∞ := ENNReal.ofReal_lt_top

/-- The closed distribution-function bound holds even when the law has atoms. -/
theorem point_quantile_cdf {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → C(Space d, ℝ))
    (hX : ∀ n, Measurable (X n)) (ξ q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ENNReal.ofReal q ≤ P {ω | pointDistance ξ X n ω ≤ pointQuantile P X ξ q n} := by
  have hD := measurable_pointDistance ξ X hX n
  have h := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le
    (μ := P.map (pointDistance ξ X n)) (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1)).2 (le_refl (pointQuantile P X ξ q n))
  rw [Measure.map_apply hD measurableSet_Iic] at h
  exact h

#print axioms point_quantile_pos
#print axioms point_quantile_finite
#print axioms point_quantile_cdf

end PositiveQMetric
