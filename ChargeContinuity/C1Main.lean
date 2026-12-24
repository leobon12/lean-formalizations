import ChargeContinuity.C1State
import ChargeContinuity.C1Graph
import ChargeContinuity.A5Main
import ChargeContinuity.A7Main
import ChargeContinuity.SkelSTrans

/-!
# `StC1`, part 3: the functional `g`

* `ae_state`: a property of the field `X` which holds almost surely for every admissible field holds for almost every value of the law of the state (the property need not be measurable); `ae_reg_state`.
* `aemeasurable_F`, `aemeasurable_g`: `F`, `g` are a.e. measurable for the law of the state.
* `map_trans`: `(v,x) ↦ shSt v x` maps `tru ⊗ law` to the law; so `(v,x) ↦ g(shSt v x)` is a.e. measurable and `E ḡ = E g` by Fubini.
* `main : Skel.StC1 d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence NonposCharge StrongConfluence.Tkt
open AllChargeCovariance (IsAdmissible)
open NonposCharge.Proofs.Mean (Fld)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3 ChargeContinuity.A5
open scoped Distributions ENNReal NNReal unitInterval

namespace ChargeContinuity.C1

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem isProbabilityMeasure_st (S : Setup K P) : IsProbabilityMeasure (P.map (stX S)) := by
  have := S.isProbabilityMeasure
  exact ⟨by rw [Measure.map_apply (measurable_stX S) .univ, preimage_univ, measure_univ]⟩

theorem isAdmissible_Hfine (S : Setup K P) : IsAdmissible (E := Space d) S.Hfine P := by
  have h : A2.Xk S 0 = S.Hfine := funext (A2.Xk_zero S)
  exact h ▸ A2.isAdmissible_Xk S 0

/-- **From "almost surely for every admissible field" to "for almost every value of the state"**, for any property `R` of the field. -/
theorem ae_state (hd : 2 ≤ d) {R : Distr d → Prop} (hR : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d), IsAdmissible g P → ∀ᵐ ω ∂P, R (g ω))
    (S : Setup K P) : ∀ᵐ x ∂P.map (stX S), R x.1 := by
  obtain ⟨Ω₀, _, _, P₀, _, S₀, -⟩ := A2.exists_noise hd K
  refine SkelS.ae_transfer_law S₀.fine.measurable (hR P₀ S₀.Hfine (isAdmissible_Hfine S₀)) (h := Prod.fst) measurable_fst ?_
  rw [Measure.map_map measurable_fst (measurable_stX S)]
  exact A2.map_Hfine_eq S S₀

variable {χ pw : ℝ} {Q : Par d}

theorem ae_reg_state (hd : 2 ≤ d) (hD : IsMetricAssignment K Q.t χ Q.D) (S : Setup K P) : ∀ᵐ x ∂P.map (stX S), Reg (Q.E x) :=
  ae_state hd (R := fun g => Reg (Q.D g).toExtMetric) (fun P _ g hg => A7.ae_reg hD P g hg) S

omit [NeZero d] in
theorem continuousOn_weight (hw : IsBdyWeight (V3 d) Q.w pw (Pl3 d)) : ContinuousOn Q.w (V3 d) := hw.smooth.continuousOn

omit [NeZero d] in
variable (d) in
theorem standardBorel_codes (n : ℕ) : StandardBorelSpace (Fin n → C(I, Space d) × ℝ) :=
  @StandardBorelSpace.pi_countable (Fin n) _ (fun _ => C(I, Space d) × ℝ) _ fun _ => inferInstance

/-- the record of a state is a Borel function of the state -/
theorem measurable_rc (hD : IsMetricAssignment K Q.t χ Q.D) : Measurable fun x : St d => ((Q.D x.1, x.2) : Rc d) := (hD.measurable.comp measurable_fst).prodMk measurable_snd

/-- **`F` is a.e. measurable for the law of the state.** -/
theorem aemeasurable_F (hd : 2 ≤ d) (hD : IsMetricAssignment K Q.t χ Q.D) (hw : ContinuousOn Q.w (V3 d)) (S : Setup K P) : AEMeasurable Q.F (P.map (stX S)) := by
  have := isProbabilityMeasure_st S
  have := standardBorel_codes d
  have h : AEMeasurable (fun x : St d => ⨅ n, ⨅ t, ⨅ _ : ((Q.D x.1, x.2), t) ∈ CG (V3 d) n, costG Q n ((Q.D x.1, x.2), t)) (P.map (stX S)) :=
    AEMeasurable.iInf fun n => aemeasurable_iInf_exists (measurable_rc hD).aemeasurable (measurableSet_CG Metric.isOpen_ball n) (measurable_costG Q hw n)
  refine h.congr ?_
  filter_upwards [ae_reg_state hd hD S] with x hx
  exact (F_eq_iInf Q hw hx).symm

/-- **`g` is a.e. measurable for the law of the state.** -/
theorem aemeasurable_g (hd : 2 ≤ d) (hD : IsMetricAssignment K Q.t χ Q.D) (hw : ContinuousOn Q.w (V3 d)) (S : Setup K P) : AEMeasurable Q.g (P.map (stX S)) :=
  Real.measurable_log.comp_aemeasurable ((aemeasurable_F hd hD hw S).min aemeasurable_const).ennreal_toReal

omit [NeZero d] in
/-- `0 ≤ g`, for every `m` -/
theorem g_nonneg (hl : 0 ≤ Q.lam) (x : St d) : 0 ≤ Q.g x := by
  have h1 : min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have h2 : (1 : ℝ≥0∞) ≤ min (Q.F x) (ENNReal.ofReal (Real.exp Q.cap)) := le_min (one_le_two.trans (Q.two_le_F hl x))
    (ENNReal.one_le_ofReal.2 (Real.one_le_exp (div_nonneg (mul_nonneg hl (Nat.cast_nonneg _)) two_pos.le)))
  exact Real.log_nonneg (by simpa using ENNReal.toReal_mono h1 h2)

omit [NeZero d] in
theorem norm_g_le (hl : 0 ≤ Q.lam) (x : St d) : ‖Q.g x‖ ≤ Q.cap := by
  rw [Real.norm_of_nonneg (g_nonneg hl x)]; exact Q.g_le_cap hl x

/-! ### The translations -/

/-- **A state seen from an independent random point has the law of the state.** -/
theorem map_trans (S : Setup K P) (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : Space d × St d => shSt p.1 p.2) (ν.prod (P.map (stX S))) (P.map (stX S)) := by
  have := isProbabilityMeasure_st S
  refine ⟨measurable_shSt2, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply measurable_shSt2 hA, Measure.prod_apply (measurable_shSt2 hA)]
  have h : ∀ v : Space d, P.map (stX S) (Prod.mk v ⁻¹' ((fun p : Space d × St d => shSt p.1 p.2) ⁻¹' A)) = P.map (stX S) A := fun v =>
    (measurePreserving_shSt S v).measure_preimage hA.nullMeasurableSet
  simp only [h, lintegral_const, measure_univ, mul_one]

theorem aemeasurable_trans (hd : 2 ≤ d) (hD : IsMetricAssignment K Q.t χ Q.D) (hw : ContinuousOn Q.w (V3 d)) (S : Setup K P) (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    AEMeasurable (fun p : Space d × St d => Q.g (shSt p.1 p.2)) (ν.prod (P.map (stX S))) :=
  (aemeasurable_g hd hD hw S).comp_quasiMeasurePreserving (map_trans S ν).quasiMeasurePreserving

theorem integrable_trans (hd : 2 ≤ d) (hD : IsMetricAssignment K Q.t χ Q.D) (hw : ContinuousOn Q.w (V3 d)) (hl : 0 ≤ Q.lam) (S : Setup K P) (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    Integrable (fun p : Space d × St d => Q.g (shSt p.1 p.2)) (ν.prod (P.map (stX S))) := by
  have := isProbabilityMeasure_st S
  exact Integrable.of_bound (aemeasurable_trans hd hD hw S ν).aestronglyMeasurable Q.cap (ae_of_all _ fun p => norm_g_le hl _)

/-- `ḡ` is a.e. measurable for the law of the state -/
theorem aemeasurable_gbar (hd : 2 ≤ d) (hD : IsMetricAssignment K Q.t χ Q.D) (hw : ContinuousOn Q.w (V3 d)) (hl : 0 ≤ Q.lam) (S : Setup K P) : AEMeasurable Q.gbar (P.map (stX S)) := by
  have := isProbabilityMeasure_st S
  exact (integrable_trans hd hD hw hl S (tru d Q.m)).integral_prod_right.aestronglyMeasurable.aemeasurable

/-- **`E ḡ = E g`** -/
theorem integral_gbar (hd : 2 ≤ d) (hD : IsMetricAssignment K Q.t χ Q.D) (hw : ContinuousOn Q.w (V3 d)) (hl : 0 ≤ Q.lam) (S : Setup K P) :
    ∫ ω, Q.gbar (stX S ω) ∂P = ∫ ω, Q.g (stX S ω) ∂P := by
  have := isProbabilityMeasure_st S
  have hg := (aemeasurable_g hd hD hw S).aestronglyMeasurable
  have hX := (measurable_stX S).aemeasurable (μ := P)
  rw [← integral_map hX (aemeasurable_gbar hd hD hw hl S).aestronglyMeasurable, ← integral_map hX hg]
  have h1 : ∫ x, Q.gbar x ∂P.map (stX S) = ∫ v, ∫ x, Q.g (shSt v x) ∂P.map (stX S) ∂tru d Q.m :=
    (integral_integral_swap (f := fun (v : Space d) (x : St d) => Q.g (shSt v x)) (integrable_trans hd hD hw hl S (tru d Q.m))).symm
  have h2 : ∀ v : Space d, ∫ x, Q.g (shSt v x) ∂P.map (stX S) = ∫ x, Q.g x ∂P.map (stX S) := fun v => by
    have hp := measurePreserving_shSt S v
    have h3 := integral_map (μ := P.map (stX S)) (measurable_shSt v).aemeasurable (f := Q.g) (by rw [hp.map_eq]; exact hg)
    rw [hp.map_eq] at h3
    exact h3.symm
  rw [h1]
  simp only [h2, integral_const, probReal_univ, one_smul]

/-- **`StC1`, the functional.** -/
theorem main (d : ℕ) [NeZero d] : StC1 d := fun hd _ _ _ Q _ hD hw hl {_ _ _} S =>
  ⟨aemeasurable_g hd hD (continuousOn_weight hw) S, aemeasurable_trans hd hD (continuousOn_weight hw) S (tru d Q.m), integral_gbar hd hD (continuousOn_weight hw) (zero_le_one.trans hl) S⟩

end ChargeContinuity.C1
