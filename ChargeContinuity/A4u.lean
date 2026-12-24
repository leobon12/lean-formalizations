import ChargeContinuity.A4uScale
import ChargeContinuity.SkelA
import StrongConfluence.PreSec

/-!
# Units, deterministic factors

* `TX_smul`: `T_X(cD) = c T_X(D)`; `ae_TX`: `0 < T_X(D_g) < ∞` almost surely, for every admissible field `g`.
* `exists_quantile`: the lower `p`-quantile `m ∈ (0,∞)` of an almost surely positive and finite variable, `P(Y < m) ≤ p ≤ P(Y ≤ m)`.
* `exists_unit`: at one parameter, a factor `κ > 0` with (2.1) for every noise. The law of `X` is the same for all noises (`A2.map_Hfine_eq`), so the factor from one noise serves all.
* `main`: the step. `StA4` (locality) is not used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open AllChargeCovariance (IsAdmissible cylinder)
open NonposCharge (Setup intDist)
open HigherDimLFPP.DGZ (cbox obox)
open scoped Distributions ENNReal

namespace ChargeContinuity.A4u
open Skel (TX IsFam IsUnit2)

/-! ### The lower quantile -/

/-- **The lower `p`-quantile** of an almost surely positive and finite variable is in `(0,∞)`. -/
theorem exists_quantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) (h0 : ∀ᵐ ω ∂P, 0 < Y ω) (h1 : ∀ᵐ ω ∂P, Y ω < ∞)
    {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) : ∃ m : ℝ, 0 < m ∧ P {ω | Y ω < ENNReal.ofReal m} ≤ p ∧ p ≤ P {ω | Y ω ≤ ENNReal.ofReal m} := by
  set A := {a | p ≤ P {ω | Y ω ≤ a}} with hA
  have hne : A.Nonempty := ⟨∞, by simp [hA, hp1.le]⟩
  have hle : p ≤ P {ω | Y ω ≤ sInf A} := by
    obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow A)
    have h2 : {ω | Y ω ≤ sInf A} = ⋂ n, {ω | Y ω ≤ u n} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h n => h.trans (sInf_le (hmem n)), fun h => ge_of_tendsto' hlim h⟩
    rw [h2]
    exact ge_of_tendsto' (tendsto_measure_iInter_atTop (fun n => (hY measurableSet_Iic).nullMeasurableSet) (fun m n hmn ω h => le_trans h (hu hmn)) ⟨0, measure_ne_top _ _⟩) hmem
  have hpos : sInf A ≠ 0 := fun h => by
    have h2 : P {ω | Y ω ≤ sInf A} = 0 := by
      rw [h]; exact measure_mono_null (fun ω hω => not_lt.2 hω) (ae_iff.1 h0)
    rw [h2] at hle; exact hp0.not_ge hle
  have hlt : P {ω | Y ω < sInf A} ≤ p := by
    obtain ⟨u, hu, hlt, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 hpos)
    have h2 : {ω | Y ω < sInf A} = ⋃ n, {ω | Y ω ≤ u n} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ((hlim.eventually (lt_mem_nhds h)).exists).imp fun _ h => h.le, fun ⟨n, h⟩ => h.trans_lt (hlt n).2⟩
    rw [h2]
    refine le_of_tendsto' (tendsto_measure_iUnion_atTop fun m n hmn ω h => le_trans h (hu.monotone hmn)) fun n => ?_
    by_contra h
    exact (hlt n).2.not_ge (sInf_le (not_le.1 h).le)
  have htop : sInf A ≠ ∞ := fun h => by
    have h2 : P {ω | Y ω < sInf A} = 1 := by rw [h]; exact (prob_compl_eq_zero_iff (hY measurableSet_Iio)).1 (ae_iff.1 h1)
    rw [h2] at hlt; exact hp1.not_ge hlt
  exact ⟨(sInf A).toReal, ENNReal.toReal_pos hpos htop, by rwa [ENNReal.ofReal_toReal htop], by rwa [ENNReal.ofReal_toReal htop]⟩

variable {d : ℕ}

/-! ### `T_X` -/

/-- `T_X(cD) = c T_X(D)` -/
theorem TX_smul (c : ℝ) (hc : 0 < c) (D : LSCMetric (Space d)) : TX (ST.smul c hc D).toExtMetric = ENNReal.ofReal c * TX D.toExtMetric := by
  rw [smul_toExtMetric]; exact Tkt.intSetDist_smulMet _ _ _

/-- `T_X` is a Borel function of the metric -/
theorem measurable_TX : Measurable fun M : LSCMetric (Space d) => TX M.toExtMetric := Pre.measurable_shCross 0 1 1 2 zero_le_one one_le_two

/-- `T_X(D)` is at most the distance of a point of `Q(1)` to a point outside the open cube of `Q(2)` -/
theorem TX_le_dist {E : ExtMetric (Space d)} (hE : Tkt.Reg E) {x y : Space d} (hx : x ∈ cbox 0 1) (hy : y ∉ obox 0 2) : TX E ≤ E (x, y) := by
  refine le_of_forall_gt fun e he => ?_
  rw [← Tkt.intDist_univ hE.isLength] at he
  obtain ⟨P, L, hP, h0, h1, hL⟩ := Tkt.exists_arc_lt he
  have hf : E.len P 0 L ≠ ∞ := by rw [hP.len_eq 0 L le_rfl hP.isCurve.1 le_rfl]; exact ENNReal.ofReal_ne_top
  obtain ⟨s, t, h2, h3, h4, hX⟩ := Tkt.exists_shCrossing (z := 0) hE hP.isCurve hf one_pos one_pos one_lt_two (by rw [h0, one_mul]; exact hx) (by rw [h1, one_mul]; exact hy)
  refine hX.cross_le.trans_lt (lt_of_le_of_lt ?_ hL)
  rw [hP.len_eq s t h2 h3 h4]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable [NeZero d] {K : NoiseKernel d} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)}

/-- the centre `4e₁` of the outer ball -/
def far (d : ℕ) [NeZero d] : Space d := EuclideanSpace.single 0 4

omit [NeZero d] in
theorem ball_subset_cbox {x : Space d} (hx : x ∈ Metric.closedBall (0 : Space d) 1) : x ∈ cbox (0 : Space d) 1 := fun i => by
  have := (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx)
  simpa using this

theorem three_le {y : Space d} (hy : y ∈ Metric.closedBall (far d) 1) : 3 ≤ y 0 := by
  have h1 : |y 0 - 4| ≤ 1 := by
    have h2 := (PiLp.norm_apply_le (y - far d) 0).trans (mem_closedBall_iff_norm.1 hy)
    simpa [far] using h2
  linarith [(abs_le.1 h1).1]

theorem ball_far {y : Space d} (hy : y ∈ Metric.closedBall (far d) 1) : y ∉ obox (0 : Space d) 2 := fun h => by
  have h1 : |y 0 - (0 : Space d) 0| < 2 := h 0
  have h2 : (0 : Space d) 0 = 0 := rfl
  rw [h2, sub_zero] at h1
  linarith [(abs_lt.1 h1).2, three_le hy]

theorem ballPair : BallPair (⊤ : Opens (Space d)) 0 (far d) 1 1 :=
  ⟨by simpa using isConnected_univ, one_pos, one_pos, subset_univ _, subset_univ _, Set.disjoint_left.2 fun x hx hy => by
    have h1 : |x 0 - (0 : Space d) 0| ≤ 1 := ball_subset_cbox hx 0
    have h2 : (0 : Space d) 0 = 0 := rfl
    rw [h2, sub_zero] at h1
    linarith [(abs_le.1 h1).2, three_le hy]⟩

/-- **`0 < T_X(D_g) < ∞` almost surely**, for every metric assignment and every admissible field `g` (`X`, `h`, `X_k`). -/
theorem ae_TX (hD : IsMetricAssignment K t χ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (hg : IsAdmissible g P) :
    ∀ᵐ ω ∂P, 0 < TX (D (g ω)).toExtMetric ∧ TX (D (g ω)).toExtMetric < ∞ := by
  filter_upwards [A7.ae_reg hD P g hg, hD.ball_finite P g hg ⊤ _ _ _ _ ballPair] with ω h1 h2
  refine ⟨Tkt.shCross_pos h1 0 one_pos one_lt_two, ?_⟩
  simp only [iInf_lt_iff] at h2
  obtain ⟨x, hx, y, hy, h⟩ := h2
  have h3 : intDist (D (g ω)).toExtMetric univ x y < ∞ := h
  rw [Tkt.intDist_univ h1.isLength] at h3
  exact (TX_le_dist h1 (ball_subset_cbox hx) (ball_far hy)).trans_lt h3

/-! ### The units -/

/-- the law of `T_X(D_X)` is the same for every noise -/
theorem prob_TX_eq (hD : Measurable[cylinder ⊤] D) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    P {ω | TX (D (S.Hfine ω)).toExtMetric ∈ B} = P' {ω | TX (D (S'.Hfine ω)).toExtMetric ∈ B} := by
  have hm : MeasurableSet {g | TX (D g).toExtMetric ∈ B} := (measurable_TX.comp hD) hB
  exact (Measure.map_apply (ST.isAdmissible_X S).1 hm).symm.trans ((congrArg (fun μ : Measure (Distr d) => μ {g | TX (D g).toExtMetric ∈ B}) (A2.map_Hfine_eq S S')).trans (Measure.map_apply (ST.isAdmissible_X S').1 hm))

/-- **The unit at one parameter**: a factor `κ > 0` with `P(κT_X < 1) ≤ p₀ ≤ P(κT_X ≤ 1)` for every noise. -/
theorem exists_unit (hd : 2 ≤ d) (hD : IsMetricAssignment K t χ D) {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1) : ∃ (κ : ℝ) (hκ : 0 < κ), ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    P {ω | TX (ST.smul κ hκ (D (S.Hfine ω))).toExtMetric < 1} ≤ ENNReal.ofReal p₀ ∧ ENNReal.ofReal p₀ ≤ P {ω | TX (ST.smul κ hκ (D (S.Hfine ω))).toExtMetric ≤ 1} := by
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  have hae := ae_TX hD P₀ S₀.Hfine (ST.isAdmissible_X S₀)
  obtain ⟨m, hm, h2, h3⟩ := exists_quantile P₀ ((measurable_TX.comp hD.measurable).comp (ST.isAdmissible_X S₀).1) (hae.mono fun _ h => h.1) (hae.mono fun _ h => h.2)
    (ENNReal.ofReal_pos.2 h0) (ENNReal.ofReal_lt_one.2 h1)
  have c0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  refine ⟨m⁻¹, inv_pos.2 hm, fun {Ω _ P} S => ?_⟩
  have e : ∀ M : LSCMetric (Space d), TX (ST.smul m⁻¹ (inv_pos.2 hm) M).toExtMetric = (ENNReal.ofReal m)⁻¹ * TX M.toExtMetric := fun M => by rw [TX_smul, ENNReal.ofReal_inv_of_pos hm]
  have e1 : ∀ y : ℝ≥0∞, (ENNReal.ofReal m)⁻¹ * y < 1 ↔ y ∈ Iio (ENNReal.ofReal m) := fun y => by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (Or.inl c0) (Or.inl ENNReal.ofReal_ne_top), one_mul, mem_Iio]
  have e2 : ∀ y : ℝ≥0∞, (ENNReal.ofReal m)⁻¹ * y ≤ 1 ↔ y ∈ Iic (ENNReal.ofReal m) := fun y => by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff c0 ENNReal.ofReal_ne_top, one_mul, mem_Iic]
  simp only [e, e1, e2]
  rw [prob_TX_eq hD.measurable S S₀ measurableSet_Iio, prob_TX_eq hD.measurable S S₀ measurableSet_Iic]
  exact ⟨h2, h3⟩

/-- **`StA4u`** -/
theorem main (K : NoiseKernel d) : Skel.StA4u d K := fun hd => by
  refine ⟨fun t χ D hD c hc => isMetricAssignment_smul hD c hc, fun χ D hD p₀ h0 h1 => ?_⟩
  have key : ∀ t : ℝ, ∃ (κ : ℝ) (hκ : 0 < κ), 0 < t → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      P {ω | TX (ST.smul κ hκ (D t (S.Hfine ω))).toExtMetric < 1} ≤ ENNReal.ofReal p₀ ∧ ENNReal.ofReal p₀ ≤ P {ω | TX (ST.smul κ hκ (D t (S.Hfine ω))).toExtMetric ≤ 1} := fun t => by
    by_cases ht : 0 < t
    · obtain ⟨κ, hκ, h⟩ := exists_unit hd (hD t ht) h0 h1
      exact ⟨κ, hκ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h ht⟩
  choose κ hκ h using key
  refine ⟨κ, hκ, fun t ht => isMetricAssignment_smul (hD t ht) _ _, ⟨fun t ht Ω _ P S => ?_, fun t ht Ω _ P S => (h t ht S).2⟩⟩
  refine (measure_mono fun ω hω => ?_).trans (h t ht S).1
  by_contra h2
  refine hω fun s hs => ?_
  rw [mem_singleton_iff.1 hs, ENNReal.ofReal_one]
  exact not_lt.1 h2

end ChargeContinuity.A4u
