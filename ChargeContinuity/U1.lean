import ChargeContinuity.U1Sep
import ChargeContinuity.SkelSU
import ChargeContinuity.B11
import ChargeContinuity.B9
import NonposCharge.Proofs.S15Lev

/-!
# `StU1`: generic levels (Lemma 9.1; paper, pages 43, 44)

`main : (∀ K, Skel.StB11 d K) → 2 ≤ d → Skel.StU1 d`, for every `d ≥ 2`; `closed` is the same without the hypothesis `StB11`.

1. `ae_countable`: almost surely only countably many levels are bad: `StB11`, `StrongConfluence.Suc.enclosed`, `U1Sep`, `countable_bad_levels`.
2. `measure_level`: the probability that the level `r` is bad is the same for all `r > 0`: the scale rule with the pin (`B11.ae_scaling`), and the law of the repinned field.
3. `ae_good`: Fubini in the level. All for every whole-space field (any pin, also a random one) and every norm `N`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (InnerBad OuterBad LSC)
open NonposCharge.Proofs (LBad innerBad_iff outerBad_iff lBad_similarity nullMeasurable_lBad_one nullMeasurable_bad ae_section_null countable_bad_levels)
open AllChargeCovariance (IsAdmissible IsWholeSpaceField)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.U1

variable {d : ℕ}

local instance : MeasurableSpace (LSC d) := borel _
local instance : BorelSpace (LSC d) := ⟨rfl⟩

theorem supN_eq_zero (x : Space d) (h : supN d x = 0) : x = 0 := PiLp.ext fun i => congrFun (norm_eq_zero.1 (show ‖WithLp.ofLp x‖ = 0 from h)) i

/-- `0 < r` is needed. The level `0` is inner bad for every `D` for which the origin is not singular, as no point has norm `< 0`. -/
example {D : LSCMetric (Space d)} (h : (0 : Space d) ∈ NonposCharge.nonsing D.toExtMetric) : InnerBad D.toExtMetric (supN d) 0 0 :=
  ⟨0, h, by simp, 1, one_pos, fun y hy => absurd hy (not_lt.2 (apply_nonneg _ _))⟩

variable [NeZero d] {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distr d}

omit [IsProbabilityMeasure P] in
theorem measurable_epi (hD : IsMetricAssignment K t χ D) (hh : IsWholeSpaceField h P) : Measurable fun ω => (D (h ω)).toEpigraph :=
  LSCMetric.measurable_toEpigraph.comp (hD.measurable.comp hh.measurable)

/-- Step 1: almost surely only countably many levels are bad. -/
theorem ae_countable (hd : 2 ≤ d) (ht : 0 < t) (hD : IsMetricAssignment K t χ D) {ρ : PinDensity (Space d)} (hX : IsExponentialMetric t (χ / t) ρ D) (hh : IsWholeSpaceField h P) (N : Seminorm ℝ (Space d)) (hN : ∀ x, N x = 0 → x = 0)
    (z : Space d) : ∀ᵐ ω ∂P, {r : ℝ | LBad (D (h ω)).toEpigraph N z r}.Countable := by
  obtain ⟨K₀, h0, H⟩ := Suc.enclosed hd ht hX
  have hadm := ST.isAdmissible_of_field hh
  filter_upwards [H P h hh K₀ le_rfl, A7.ae_reg hD P h hadm, B11.ae_add_const hD P h hadm] with ω h1 h2 h3
  have e : Nrm.nrm t ρ D (h ω) = D (h ω) := Nrm.lsc_ext fun x => by
    obtain ⟨u, v⟩ := x
    have h4 : D (Lfp.repin ρ (h ω)) (u, v) = _ := h3 (-(h ω ρ.toFun)) u v
    rw [Nrm.nrm_apply, h4, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  rw [e] at h1
  have h5 := countable_bad_levels (exists_countable_dense h2 h0 h1) N hN z
  simpa only [innerBad_iff, outerBad_iff, LBad] using h5

/-- Step 2: the probability that `r` is bad does not depend on `r > 0`. -/
theorem measure_level (ht : 0 < t) (hD : IsMetricAssignment K t χ D) (hh : IsWholeSpaceField h P) (N : Seminorm ℝ (Space d)) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    P {ω | LBad (D (h ω)).toEpigraph N z r} = P {ω | LBad (D (h ω)).toEpigraph N z s} := by
  let ρ := pinA d
  have key : ∀ (r : ℝ) (hr : 0 < r), IsPinnedField ρ (fun ω => addF (similar hr z (h ω)) fun _ => -(similar hr z (h ω) ρ.toFun)) P ∧
      P {ω | LBad (D (h ω)).toEpigraph N z r} = (P.map fun ω => addF (similar hr z (h ω)) fun _ => -(similar hr z (h ω) ρ.toFun)).map (fun g => (D g).toEpigraph) {φ | LBad φ N 0 1} := fun r hr => by
    have hsim : IsWholeSpaceField (fun ω => similar hr z (h ω)) P := Pin.field_iff.2 (by simpa only [Can.similar_eq (NeZero.pos d) hr z] using (Pin.field_iff.1 hh).affineComp hr z)
    have hp := Pin.isPinnedField_repin ρ hsim
    have hY : Measurable fun g => (D g).toEpigraph := LSCMetric.measurable_toEpigraph.comp hD.measurable
    refine ⟨hp, ?_⟩
    rw [Measure.map_map hY hp.field.measurable, Measure.map_apply₀ (hY.comp hp.field.measurable).aemeasurable (nullMeasurable_lBad_one N _)]
    refine measure_congr ?_
    filter_upwards [B11.ae_scaling ht hD ρ P h hh z hr] with ω h1
    refine propext (lBad_similarity hr (a := ENNReal.ofReal (r ^ (t * (χ / t)) * Real.exp (t * similar hr z (h ω) ρ.toFun))) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top fun u v => ?_)
    have h2 := h1 u v
    rw [add_comm z, add_comm z] at h2
    exact h2
  rw [(key r hr).2, (key s hs).2, Pin.law_unique ρ (key r hr).1 (key s hs).1]

/-- **Lemma 9.1** for one assignment, every whole-space field, every norm and centre: a fixed level is almost surely good. -/
theorem ae_good (hd : 2 ≤ d) (ht : 0 < t) (hD : IsMetricAssignment K t χ D) {ρ : PinDensity (Space d)} (hX : IsExponentialMetric t (χ / t) ρ D) (hh : IsWholeSpaceField h P) (N : Seminorm ℝ (Space d)) (hN : ∀ x, N x = 0 → x = 0)
    (z : Space d) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, ¬ InnerBad (D (h ω)).toExtMetric N z r ∧ ¬ OuterBad (D (h ω)).toExtMetric N z r := by
  let μ : Measure ℝ := volume.restrict (Icc 1 2)
  have hμ : NeZero μ := ⟨by simp [μ, Measure.restrict_eq_zero]⟩
  have hF : Measurable fun p : Ω × ℝ => ((D (h p.1)).toEpigraph, p.2) := ((measurable_epi hD hh).comp measurable_fst).prodMk measurable_snd
  have hs : NullMeasurableSet {p : Ω × ℝ | LBad (D (h p.1)).toEpigraph N z p.2} (P.prod μ) :=
    (nullMeasurable_bad N z ((P.prod μ).map fun p => ((D (h p.1)).toEpigraph, p.2))).preimage ⟨hF, Measure.AbsolutelyContinuous.rfl⟩
  have h1 := ae_section_null hs (by
    filter_upwards [ae_countable hd ht hD hX hh N hN z] with ω hω
    exact hω.measure_zero _)
  obtain ⟨s, hs0, hsI⟩ := (h1.and (ae_restrict_mem measurableSet_Icc)).exists
  have h2 : P {ω | LBad (D (h ω)).toEpigraph N z r} = 0 := (measure_level ht hD hh N z hr (one_pos.trans_le hsI.1)).trans hs0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω hω
  rw [innerBad_iff, outerBad_iff]
  exact not_or.1 hω

omit [NeZero d] in
/-- **`StU1`**, from the statement of `StB11`. -/
theorem main [NeZero d] (hB11 : ∀ K : NoiseKernel d, StB11 d K) (hd : 2 ≤ d) : StU1 d := fun K χ D hF t _ ht hr _ _ _ _ _ hh =>
  ae_good hd ht (hF t ht) (hB11 K hd χ D hF t ht (pinA d)) hh.field (supN d) supN_eq_zero 0 hr

/-- **`StU1`** -/
theorem closed (hd : 2 ≤ d) : StU1 d := main (fun K =>
  have h5 : StB5 d K := B5.main (B3.main K)
  B11.main (A4u.main K) (B2.main (B1.main K)) (B6.main h5)) hd

end ChargeContinuity.U1
