import CriticalCase.CD.Radial.Lemma71Plug

/-!
# REV — reverse absolute continuity (step REV of `planning/PLAN-CD-ENDGAME.md`, ruling CR28)

Source: CD Lemma 7.1 (the density `dQ_L/dP_*^- = c J 1{M<L}/L`, l. 1076–1080), with the repair of flaw G-PLAN-1:
`P_*^-` is carried by `⋃_L {M < L}` (step PASTSUP).

Proof. By the density clause of `lemma71_crit`, `Q_L = P_*^-.withDensity (c J 1{M<L}/L)`. Under `P_*^-` the
functional `J` is `1/q` with `q ∼ Exp(2/ξ²)` (`Lemma71.lintegral_critPastLaw_realJ`), so `J > 0` a.s. and the density
is positive on `{M < L}`: `P_*^-|_{M<L} ≪ Q_L`. With PASTSUP, `P_*^- ≪ ∑_n Q_{n+1}`. The other three factors of
`critLaw` and `barrierEnvLaw` coincide, so `critLaw ≪ ∑_n barrierEnvLaw Q_{n+1}` (products and images of sums), and
a countable sum of measures vanishing on `B` vanishes on `B` for every set `B` (`Measure.sum_apply_of_countable`), so no
measurability of `B` is needed.

PASTSUP (`ae_bddAbove_critPastLaw`) is not landed yet: by rule D-6 its probe statement is the hypothesis `hPASTSUP`
of `critLaw_null_of_barrierEnvLaw_null_of`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

namespace ReverseAC

variable {ξ : ℝ}

/-- Under `P_*^-`, `J = ∫_0^∞ e^{ξ X_s} ds ≠ 0` almost surely (`J = 1/q`, `q ∼ Exp(2/ξ²)` has no atom at `0`). -/
theorem ae_realJ_ne_zero (hξ : 0 < ξ) : ∀ᵐ X ∂(critPastLaw ξ), Lemma71.realJ ξ X ≠ 0 := by
  have hm : Measurable (({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton 0)
  have h := Lemma71.lintegral_critPastLaw_realJ hξ hm
  have hS : MeasurableSet (Lemma71.realJ ξ ⁻¹' {0}) := Lemma71.measurable_realJ ξ (measurableSet_singleton 0)
  have hl : ∫⁻ X, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (Lemma71.realJ ξ X) ∂(critPastLaw ξ) =
      critPastLaw ξ (Lemma71.realJ ξ ⁻¹' {0}) := by
    rw [← lintegral_indicator_one hS]
    rfl
  have hr : ∫⁻ q, ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) q⁻¹ ∂(expMeasure (2 / ξ ^ 2)) = 0 := by
    have hz : expMeasure (2 / ξ ^ 2) {0} = 0 :=
      withDensity_absolutelyContinuous _ _ (Real.volume_singleton (a := 0))
    have e : (fun q : ℝ => ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) q⁻¹) =
        ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) := by
      funext q
      by_cases hq : q = 0
      · simp [hq]
      · simp [hq]
    rw [e, lintegral_indicator_one (measurableSet_singleton 0), hz]
  rw [ae_iff]
  have e2 : {X | ¬ Lemma71.realJ ξ X ≠ 0} = Lemma71.realJ ξ ⁻¹' {0} := by
    ext X; simp
  rw [e2, ← hl, h, hr]

/-- On `{M < L}` the inward law is absolutely continuous with respect to `Q_L` (positivity of `c J/L`). -/
theorem restrict_supLt_ac {c L : ℝ} (hξ : 0 < ξ) (hc : 0 < c) (hL : 0 < L) {Q : Measure C(ℝ≥0, ℝ)}
    (hQ : Q = (critPastLaw ξ).withDensity (fun X =>
          ENNReal.ofReal (c * (∫ s in Ioi (0 : ℝ), Real.exp (ξ * X s.toNNReal)) / L) *
            {X : C(ℝ≥0, ℝ) | ∃ m < L, ∀ s, X s ≤ m}.indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X)) :
    (critPastLaw ξ).restrict (Lemma71.supLt L) ≪ Q := by
  set f : C(ℝ≥0, ℝ) → ℝ≥0∞ := fun X => ENNReal.ofReal (c * Lemma71.realJ ξ X / L) *
    (Lemma71.supLt L).indicator (1 : C(ℝ≥0, ℝ) → ℝ≥0∞) X with hf
  have hQf : Q = (critPastLaw ξ).withDensity f := hQ
  have hE := Lemma71.measurableSet_supLt L
  have hfm : Measurable f :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul (Lemma71.measurable_realJ ξ)).div_const L)).mul
      (measurable_one.indicator hE)
  have h1 : (critPastLaw ξ).restrict (Lemma71.supLt L) ≪
      ((critPastLaw ξ).restrict (Lemma71.supLt L)).withDensity f := by
    refine withDensity_absolutelyContinuous' hfm.aemeasurable ?_
    filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae (ae_realJ_ne_zero hξ)] with X hX hJ
    rw [hf]
    simp only
    rw [indicator_of_mem hX, Pi.one_apply, mul_one]
    have hJpos : 0 < Lemma71.realJ ξ X := lt_of_le_of_ne (Lemma71.realJ_nonneg ξ X) (Ne.symm hJ)
    exact (ENNReal.ofReal_pos.2 (div_pos (mul_pos hc hJpos) hL)).ne'
  rw [← restrict_withDensity hE] at h1
  rw [hQf]
  exact h1.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

end ReverseAC

open ReverseAC

/-- **Step REV** (`planning/PLAN-CD-ENDGAME.md`, probe `-- STEP REV`, verbatim), conditional on the probe statement of
PASTSUP (`ae_bddAbove_critPastLaw`, rule D-6): a set null for every barrier environment law `Q_L` (`L ≥ 1` an
integer) is null for `P_*`. No measurability of `B` is assumed. Source: CD Lemma 7.1, l. 1076–1080, with G-PLAN-1. -/
theorem critLaw_null_of_barrierEnvLaw_null_of
    (hPASTSUP : ∀ {ξ : ℝ}, 0 < ξ → ∀ᵐ X ∂(critPastLaw ξ), ∃ m : ℝ, ∀ s, X s ≤ m)
    {d : ℕ} [NeZero d] {ξ : ℝ} (hξ : 0 < ξ) {B : Set (envSpace d)}
    (hB : ∀ L : ℕ, 1 ≤ L → ∀ Q : Measure C(ℝ≥0, ℝ), CriticalCase.Prob.IsQL L Q →
      barrierEnvLaw d Q (Field.residualLaw d) B = 0) :
    critLaw d ξ (Field.residualLaw d) B = 0 := by
  obtain ⟨c, hc, N, -, -, hNQ, -, -, -, hQ⟩ := lemma71_crit (d := d) (μG := Field.residualLaw d) hξ
  have hLpos : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := fun n => by positivity
  choose Q hQL _ using fun n : ℕ => hNQ ((n + 1 : ℕ) : ℝ) (hLpos n)
  have : ∀ n, IsProbabilityMeasure (Q n) := fun n => (hQL n).1
  have := isProbabilityMeasure_critPastLaw hξ
  -- `P_*^- ≪ ∑_n Q_{n+1}`
  have hPQ : critPastLaw ξ ≪ Measure.sum Q := by
    intro s hs
    rw [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero] at hs
    have hcov : critPastLaw ξ (⋃ n : ℕ, Lemma71.supLt ((n + 1 : ℕ) : ℝ))ᶜ = 0 := by
      have h : ∀ᵐ X ∂(critPastLaw ξ), X ∈ ⋃ n : ℕ, Lemma71.supLt ((n + 1 : ℕ) : ℝ) := by
        filter_upwards [hPASTSUP hξ] with X ⟨m, hm⟩
        obtain ⟨n, hn⟩ := exists_nat_gt m
        exact mem_iUnion.2 ⟨n, m, lt_of_lt_of_le hn (by push_cast; linarith), hm⟩
      exact ae_iff.1 h
    rw [← measure_inter_conull hcov, inter_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hac := restrict_supLt_ac hξ hc (hLpos n) ((hQ _ (hLpos n) (Q n) (hQL n)).1)
    rw [← Measure.restrict_apply' (Lemma71.measurableSet_supLt _)]
    exact hac (hs n)
  -- products and images
  have hprod : (BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod
      ((Field.residualLaw d).prod circleLaw) ≪
      Measure.sum (fun n => (BouRabeeGwynne.realWienerLaw.prod (Q n)).prod
        ((Field.residualLaw d).prod circleLaw)) := by
    rw [← Measure.prod_sum_left, ← Measure.prod_sum_right]
    exact (Measure.AbsolutelyContinuous.rfl.prod hPQ).prod Measure.AbsolutelyContinuous.rfl
  have hmap := hprod.map (measurable_glueEnv (d := d))
  rw [Measure.map_sum measurable_glueEnv.aemeasurable] at hmap
  refine hmap ?_
  rw [Measure.sum_apply_of_countable, ENNReal.tsum_eq_zero]
  intro n
  exact hB (n + 1) (by omega) (Q n) (hQL n)

end CriticalCase.CD.Radial
