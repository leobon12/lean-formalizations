import LBMHigherDim.GMC.L1Phase.FirstMoment
import LBMHigherDim.GMC.L1Phase.NoAtoms
import LBMHigherDim.GMC.L1Phase.IsGMCOf
import LBMHigherDim.GMC.Moments.NegMoment
import LBMHigherDim.Field.GMCScaling
import LBMHigherDim.Field.FieldClass
import LBMHigherDim.GMC.Ident.Inputs
import LBMHigherDim.GMC.FirstMoment

/-!
# The chaos facts (blueprint C §C.0.c, §C.6.1.2; packet PC1 item 2)

`µ := canonGMC γ h̄` (LBMHigherDim's canonical map) for a normalized LGF `h̄` on any probability space, every `d ≥ 2`
and every subcritical `0 < γ < √(2d)` (`γ² < 2d`). Everything is LBMHigherDim's; this file only assembles the facts used
by part C in one place (names `chaos_*`):

* (FIN) `chaos_isLocallyFinite` — `µ` is locally finite (every `ω`; `isLocallyFiniteMeasure_canonGMC`);
* (MOM1) `chaos_lintegral_apply` — `E µ(A) = ∫_A w_γ` (`lintegral_canonGMC_apply_of_sq_lt_two_mul`), and
  `chaos_lintegral_lintegral` — `E ∫ f dµ = ∫ f w_γ` for Borel `f ≥ 0` (glue: the mean measure `P.bind µ` is
  `w_γ dx`); `w_γ = gmcWeight d γ` is continuous and positive (`continuous_gmcWeight`, `gmcWeight_pos`);
* (NEG) `chaos_negMoment` — `E µ(U)^{-q} < ∞` for every nonempty open `U` and `q > 0` (`negMomentGMC` with
  `canonL1PhaseInput`; glue: `U` contains a ball);
* (SCALE) `chaos_scale` — for fixed `c > 0`, `z`: a.s. `µ(z + cA) = c^{d+γ²/2} e^{γ h̄_c(z)} canonGMC γ (h̄^{c,z})(A)`
  for all Borel `A` (`ae_canonGMC_image_sim`, `U = id`), and `h̄^{c,z} = simNorm c id z h̄` has the law of `h̄`
  (`IsNormalizedLGF.map_simNorm`);
* (WEYL) `chaos_weyl` — for a measurable random continuous `f`, `e^{γf} µ` is the spherical-average GMC of `h̄ + f`
  (`isGMCOf_gmcAddFun`);
* (SUPP) `chaos_fullSupport` — a.s. `µ(U) > 0` for every nonempty open `U` (`canonFullSupportInput_of_subcritical`);
* (ATOMS) `chaos_noAtoms` — a.s. `µ{x} = 0` for every `x` (`ae_canonGMC_singleton_eq_zero_of_sq_lt_two_mul`);
* constants: `canonGMC γ (h̄ + c) = e^{γc} µ` (LBMHigherDim's `canonGMC_addConst'`; not restated).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (DistRd IsNormalizedLGF sphereAvg)
open LBMHigherDim (canonGMC gmcWeight)

namespace ConformalDimension.Chaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  {γ : ℝ}

/-- (FIN) The chaos is locally finite, for every `ω`. -/
theorem chaos_isLocallyFinite (hd : 2 ≤ d) (γ : ℝ) (g : DistRd d) : IsLocallyFiniteMeasure (canonGMC γ g) :=
  LBMHigherDim.isLocallyFiniteMeasure_canonGMC hd γ g

/-- (MOM1) `E µ(A) = ∫_A w_γ` for Borel `A`. -/
theorem chaos_lintegral_apply (hd : 2 ≤ d) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P) {A : Set (Rd d)}
    (hA : MeasurableSet A) :
    ∫⁻ ω, canonGMC γ (h ω) A ∂P = ∫⁻ x in A, ENNReal.ofReal (gmcWeight d γ x) :=
  LBMHigherDim.lintegral_canonGMC_apply_of_sq_lt_two_mul hd hγ2 hh hA

omit [IsProbabilityMeasure P] in
/-- The chaos is a measurable random measure. -/
theorem measurable_chaos (hh : IsNormalizedLGF h P) (γ : ℝ) : Measurable fun ω => canonGMC γ (h ω) :=
  (LBMHigherDim.measurable_canonGMC' γ).comp hh.1.measurable

/-- The mean measure of the chaos is `w_γ dx`. -/
theorem bind_chaos (hd : 2 ≤ d) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P) :
    P.bind (fun ω => canonGMC γ (h ω)) =
      (volume : Measure (Rd d)).withDensity fun x => ENNReal.ofReal (gmcWeight d γ x) := by
  ext A hA
  rw [Measure.bind_apply hA (measurable_chaos hh γ).aemeasurable, withDensity_apply _ hA]
  exact chaos_lintegral_apply hd hγ2 hh hA

/-- (MOM1) `E ∫ f dµ = ∫ f w_γ` for Borel `f ≥ 0`. -/
theorem chaos_lintegral_lintegral (hd : 2 ≤ d) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P)
    {f : Rd d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂canonGMC γ (h ω) ∂P = ∫⁻ x, f x * ENNReal.ofReal (gmcWeight d γ x) := by
  rw [← Measure.lintegral_bind (measurable_chaos hh γ).aemeasurable hf.aemeasurable, bind_chaos hd hγ2 hh,
    lintegral_withDensity_eq_lintegral_mul _ (LBMHigherDim.measurable_gmcWeight d γ).ennreal_ofReal hf]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  ring

/-- (NEG) Negative moments of the mass of nonempty open sets: `E µ(U)^{-q} < ∞` (`q > 0`). -/
theorem chaos_negMoment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P)
    {U : Set (Rd d)} (hU : IsOpen U) (hUne : U.Nonempty) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, canonGMC γ (h ω) U ^ (-q) ∂P < ⊤ := by
  obtain ⟨z, hz⟩ := hUne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU z hz
  have hneg := LBMHigherDim.negMomentGMC hd hγ.ne' (fun _ => LBMHigherDim.canonL1PhaseInput hd hγ hγ2)
    P h hh q hq z r hr
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hneg
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (measure_mono hrU) hq.le)

/-- (SCALE) Exact scaling at a fixed centre `z` and scale `c > 0`: a.s., for all Borel `A`,
`µ(z + cA) = c^{d+γ²/2} e^{γ h̄_c(z)} · canonGMC γ (simNorm c id z h̄)(A)`. -/
theorem chaos_scale (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P) {c : ℝ}
    (hc : 0 < c) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ A : Set (Rd d), MeasurableSet A →
      canonGMC γ (h ω) ((fun y => z + c • y) '' A) =
        ENNReal.ofReal (c ^ ((d : ℝ) + γ ^ 2 / 2) * Real.exp (γ * sphereAvg (h ω) c z)) *
          canonGMC γ (LBMHigherDim.simNorm c (LinearIsometryEquiv.refl ℝ (Rd d)) z (h ω)) A := by
  have h1 := LBMHigherDim.ae_canonGMC_image_sim (LBMHigherDim.canonIsGMCOfInput_of_sq_lt_two_mul hd hγ hγ2) hd
    hh hc (LinearIsometryEquiv.refl ℝ (Rd d)) z
  simpa only [LinearIsometryEquiv.coe_refl, id] using h1

omit [IsProbabilityMeasure P] in
/-- (SCALE, law) The rescaled field `simNorm c id z h̄ = h̄(z + c·) − h̄_c(z)` has the law of `h̄`. -/
theorem chaos_scale_law (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {c : ℝ} (hc : 0 < c) (z : Rd d) :
    P.map (fun ω => LBMHigherDim.simNorm c (LinearIsometryEquiv.refl ℝ (Rd d)) z (h ω)) = P.map h :=
  hh.map_simNorm hd hc _ z

/-- (WEYL) For a measurable random continuous `f`, the spherical-average GMC of `h̄ + f` is `e^{γf} µ`. -/
theorem chaos_weyl (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P)
    {f : Ω → C(Rd d, ℝ)} (hf : Measurable fun p : Ω × Rd d => f p.1 p.2) :
    LBMHigherDim.IsGMCOf P γ (fun ω => HigherDimLQGMetric.addFun (h ω) (f ω)) univ
      (fun ω => LBMHigherDim.gmcAddFun γ (h ω) (f ω)) :=
  LBMHigherDim.isGMCOf_gmcAddFun hd (LBMHigherDim.canonIsGMCOfInput_of_sq_lt_two_mul hd hγ hγ2) hh hf

/-- (SUPP) Full support: a.s. `µ(U) > 0` for every nonempty open `U`. -/
theorem chaos_fullSupport (hd : 2 ≤ d) (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ U : Set (Rd d), IsOpen U → U.Nonempty → 0 < canonGMC γ (h ω) U :=
  LBMHigherDim.canonFullSupportInput_of_subcritical hd (fun _ => LBMHigherDim.canonL1PhaseInput hd hγ hγ2) hh

/-- (ATOMS) The chaos has no atoms, a.s. -/
theorem chaos_noAtoms (hd : 2 ≤ d) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ x : Rd d, canonGMC γ (h ω) {x} = 0 :=
  hh.ae_canonGMC_singleton_eq_zero_of_sq_lt_two_mul hd hγ2

/-- The first moment of the mass of a bounded set is finite: `E µ(B̄(z, r)) < ∞`. -/
theorem chaos_lintegral_closedBall_lt_top (hd : 2 ≤ d) (hγ2 : γ ^ 2 < 2 * d) (hh : IsNormalizedLGF h P)
    (z : Rd d) (r : ℝ) : ∫⁻ ω, canonGMC γ (h ω) (closedBall z r) ∂P < ⊤ := by
  rw [chaos_lintegral_apply hd hγ2 hh measurableSet_closedBall]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall
    (g := fun _ => ENNReal.ofReal (sSup ((gmcWeight d γ) '' closedBall z r))) fun x hx => ?_) ?_
  · refine ENNReal.ofReal_le_ofReal (le_csSup ?_ (mem_image_of_mem _ hx))
    exact ((isCompact_closedBall z r).image (LBMHigherDim.continuous_gmcWeight hd γ)).bddAbove
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

end ConformalDimension.Chaos
