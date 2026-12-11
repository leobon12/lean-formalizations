import PositiveQMetric.S05.Inputs
import PositiveQMetric.S03.Quantile
import PositiveQMetric.S04.Crossing
import PositiveQMetric.Prelim.E22LawChain
import HigherDimLQGMetric.DGZ.FunctionalsMeas
import HigherDimLFPP.Paths.Compare

/-!
# The low wide-shell quantile

SV-05.1, equation (5.1), paper text lines 1182–1188 (PDF p. 22).
The coordinate chain has exactly `R+1` unit edges. The infimum is never
assumed attained, and the strict lower-tail bound permits atoms.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- The source's low quantile of the wide reference shell. Radii are
coordinate-cube radii, with the outer radius first in `acrossDist`. -/
def lowCrossingQuantile {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → C(Space d, ℝ)) (xi p₀ : ℝ) (R : ℕ) (n : ℕ) : ℝ :=
  LQGMetric.lowerQuantile
    (P.map (fun ω => acrossDist xi (X n ω) 0 (2 * R) R)) (ENNReal.ofReal p₀)

theorem measurable_wideCrossing {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (xi : ℝ) (R n : ℕ) :
    Measurable (fun ω => acrossDist xi (X n ω) 0 (2 * R) R) :=
  measurable_acrossDist (fun ω => (X n ω).continuous)
    (fun x => (ContinuousMap.measurable_eval x).comp (hX n)) _ _ _ _

theorem lowCrossingQuantile_pos {d : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (xi : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {R : ℕ} (hR : 0 < R) (n : ℕ) :
    0 < lowCrossingQuantile P X xi p₀ R n := by
  apply HigherDimLFPP.Conc.lowerQuantile_map_pos
    (measurable_wideCrossing X hX xi R n).aemeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
    (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁)
  exact acrossDist_pos hd (X n ω).continuous (Nat.cast_nonneg R)
    (by exact_mod_cast (show R < 2 * R by omega))

theorem lowCrossingQuantile_cdf {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (xi : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (R n : ℕ) :
    ENNReal.ofReal p₀ ≤
      P {ω | acrossDist xi (X n ω) 0 (2 * R) R ≤ lowCrossingQuantile P X xi p₀ R n} := by
  have hm := measurable_wideCrossing X hX xi R n
  have h := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le
    (μ := P.map (fun ω => acrossDist xi (X n ω) 0 (2 * R) R))
    (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁)).2 le_rfl
  rwa [Measure.map_apply hm measurableSet_Iic] at h

/-- Strict lower events have probability at most the low level, including
the deterministic sharp field at depth zero. -/
theorem lowCrossingQuantile_strict_lower {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (xi : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (R n : ℕ) :
    P {ω | acrossDist xi (X n ω) 0 (2 * R) R < lowCrossingQuantile P X xi p₀ R n} ≤
      ENNReal.ofReal p₀ := by
  have hm := measurable_wideCrossing X hX xi R n
  let μ := P.map (fun ω => acrossDist xi (X n ω) 0 (2 * R) R)
  have h := LQGMetric.le_measure_Ici_lowerQuantile (μ := μ)
    (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁)
  have h' : μ (Iio (lowCrossingQuantile P X xi p₀ R n)) ≤ ENNReal.ofReal p₀ := by
    rw [LQGMetric.measure_Iio_eq_one_sub]
    exact (tsub_le_tsub_left h 1).trans (by
      apply tsub_le_iff_right.mpr
      rw [add_tsub_cancel_of_le (ENNReal.ofReal_lt_one.mpr hp₁).le])
  rwa [Measure.map_apply hm measurableSet_Iio] at h'

private def chainVertex (d R i : ℕ) : Space d := ((R : ℝ) + i) • e₁ d

private theorem chainVertex_succ (d R i : ℕ) :
    chainVertex d R (i + 1) = chainVertex d R i + e₁ d := by
  simp only [chainVertex, Nat.cast_add, Nat.cast_one]
  rw [← add_assoc, add_smul, one_smul]

/-- The literal distance comparison underneath (5.1), before taking any
probability. Each term has exactly the reference point geometry. -/
theorem wideCrossing_le_reference_chain {d : ℕ} (hd : 0 < d)
    {R : ℕ} (hR : 0 < R) (xi : ℝ) (φ : C(Space d, ℝ)) :
    acrossDist xi φ 0 (2 * R) R ≤
      ∑ i ∈ Finset.range (R + 1),
        lfppDistOn xi (fun x => φ (chainVertex d R i + x)) (cube d) 0 (e₁ d) := by
  let v := chainVertex d R
  let U := fun i => (fun x => v i + x) '' cube d
  have hv (i : ℕ) : v (i + 1) = v i + e₁ d := chainVertex_succ d R i
  have hjoin (i : ℕ) : PcwJoined (U i) (v i) (v (i + 1)) := by
    apply PcwJoined.of_convex ((convex_cube d).translate (v i))
    · exact ⟨0, zero_mem_cube d, add_zero _⟩
    · exact ⟨e₁ d, e₁_mem_cube d, (hv i).symm⟩
  have hstart : v 0 ∈ cbox (0 : Space d) R := by
    intro i
    simp only [v, chainVertex, Nat.cast_zero, add_zero, PiLp.smul_apply,
      PiLp.zero_apply, sub_zero, smul_eq_mul, e₁_ofLp]
    split_ifs <;> simp [abs_of_nonneg (show (0 : ℝ) ≤ R from Nat.cast_nonneg R)]
  have hstop : v (R + 1) ∉ obox (0 : Space d) (2 * R) := by
    intro h
    have hh := h ⟨0, hd⟩
    simp only [v, chainVertex, PiLp.smul_apply, PiLp.zero_apply, sub_zero,
      smul_eq_mul, e₁_ofLp, ↓reduceIte, mul_one, Nat.cast_add, Nat.cast_one] at hh
    rw [abs_of_nonneg (by positivity)] at hh
    linarith
  have hsum := lfppDistOn_le_sum (ζ := xi) (V := univ) φ.continuous v U
    (fun i => subset_univ _) (R + 1) (fun i _ => hjoin i)
  refine (acrossDist_le_lfppDistOn (ξ := xi) φ.continuous
    (by exact_mod_cast (show R < 2 * R by omega)) hstart hstop
    (pcwJoined_univ _ _)).trans (hsum.trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i hi
  have hsim := lfppDistOn_sim_image (LinearIsometryEquiv.refl ℝ (Space d))
    (v i) (r := 1) (by norm_num) xi φ (cube d) 0 (e₁ d)
  simpa only [LinearIsometryEquiv.coe_refl, id_eq, one_smul, add_zero, one_mul,
    U, hv] using hsim

/-- Equation (5.1). Its sole unproved field-law premise is the exact
translation invariance input from §2. -/
theorem low_crossing_quantile_le_point {d : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (hstationary : FieldTranslationInput P X) (xi : ℝ)
    {R : ℕ} (hR : 0 < R) {p₀ q : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hbudget : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 - p₀) (n : ℕ) :
    lowCrossingQuantile P X xi p₀ R n ≤
      ((R + 1 : ℕ) : ℝ) * pointQuantile P X xi q n := by
  classical
  let copy := fun i : Fin (R + 1) => fun ω =>
    lfppDistOn xi (fun x => X n ω (chainVertex d R i + x)) (cube d) 0 (e₁ d)
  have hlaw (i : Fin (R + 1)) : IdentDistrib (copy i) (pointDistance xi X n) P P := by
    exact (hstationary n (chainVertex d R i)).comp
      (by
        exact HigherDimLFPP.measurable_lfppDistOn
          (fun φ : C(Space d, ℝ) => φ.continuous)
          (fun x => ContinuousMap.measurable_eval x)
          (isOpen_cube d) xi 0 (e₁ d))
  have h := e22_quantile_le_of_law_chain
    (measurable_wideCrossing X hX xi R n).aemeasurable
    (measurable_pointDistance xi X hX n).aemeasurable copy
    (fun i => (hlaw i).aemeasurable_fst) (fun i => (hlaw i).map_eq)
    (fun _ => 1) (fun _ => one_pos) ∅
    (fun ω _ => by
      simp only [one_mul, copy]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        lfppDistOn xi (fun x => X n ω (chainVertex d R i + x)) (cube d) 0 (e₁ d))]
      exact wideCrossing_le_reference_chain hd hR xi (X n ω))
    (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁)
    (ENNReal.ofReal_pos.mpr hq₀) (ENNReal.ofReal_lt_one.mpr hq₁) (by
      simp only [measure_empty, zero_add, Fintype.card_fin]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq₀.le,
        ← ENNReal.ofReal_sub 1 hp₀.le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hbudget)
  simpa only [lowCrossingQuantile, pointQuantile, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using h

end PositiveQMetric

#print axioms PositiveQMetric.lowCrossingQuantile_pos
#print axioms PositiveQMetric.lowCrossingQuantile_cdf
#print axioms PositiveQMetric.lowCrossingQuantile_strict_lower
#print axioms PositiveQMetric.wideCrossing_le_reference_chain
#print axioms PositiveQMetric.low_crossing_quantile_le_point
