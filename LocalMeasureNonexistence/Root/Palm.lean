import LocalMeasureNonexistence.Defs.Basic
import LBMHigherDim.GMC.Path.Rooted
import LBMHigherDim.GMC.L1Phase.IsGMCOf
import LBMHigherDim.GMC.L1Phase.Support
import ConformalDimension.Rooting.Identity
import HigherDimLQGMetric.Thm13.Coupling

/-!
# Packet PALM: the Palm identity and full support of the library GMC on the reference space `hatP` (Route R′)

LM: `source/higher-dimensional-local-measure-nonexistence.txt` §5, (18)–(19), l. 406–427. Graph nodes `LM:eq19`,
`ext:shamov-palm`, `ext:gmc-subcritical` (contract GCR C6 of `planning/PACKETS-LM.md` §5.2: the chaos `µ_Q` of the stationary
field `X` is replaced by the library GMC `LBMHigherDim.canonGMC Q h̄` of the normalized LGF `h̄`, the field `X` by the reference
field on `hatP d = normLGFLaw d ⊗ N(0,1)`, the shift `QK(· − z)` by GST's `insF Q z`, and Lebesgue intensity by the weight
`gmcWeight d Q`; route GCR B3). Also `LM:s5-full-support` (route R′, BYPASS node of B3) as `ae_canonGMC_pos`.

Headlines `palm_hat`, `ae_canonGMC_pos` are copied byte-for-byte from the normative probe
`planning/drafts/PLAN-LM/Probe.lean` (l. 392–397, l. 400–402).

Proof of `palm_hat`: Tonelli over the constant `C ∼ N(0,1)`; for fixed `C` the identity is LBM's
`LBMHigherDim.lintegral_canonGMC_rooted` (GMC/Path/Rooted.lean:236) with the inputs `canonIsGMCOfInput_of_sq_lt_two_mul`
(N1) and CDIM's `ConformalDimension.Rooting.canonFirstMoment_of_sq_lt_two_mul`; then swap `C` and `z` and recombine.
Proof of `ae_canonGMC_pos`: `Prod.fst` is a normalized LGF on `hatP d`
(`HigherDimLQGMetric.l8_isNormalizedLGF_of_map_eq`), and LBM's `canonFullSupportInput_of_sq_lt_two_mul` (N4) applies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Root

variable {d : ℕ}

/-- `Q < √(2d)` with `Q > 0` is the subcritical condition `Q² < 2d` of the library. -/
theorem palm_sq_lt_two_mul {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) : Q ^ 2 < 2 * d :=
  (Real.lt_sqrt hQ.le).1 hQd

/-- The first coordinate of `hatP d` is a normalized LGF (its law is `normLGFLaw d`). -/
theorem isNormalizedLGF_hatP_fst (hd : 2 ≤ d) :
    IsNormalizedLGF (fun p : DistRd d × ℝ => p.1) (hatP d) := by
  have := (normLGFLaw_spec d hd).1
  refine l8_isNormalizedLGF_of_map_eq measurable_fst (normLGFLaw_spec d hd).2.1 ?_
  rw [hatP, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]

/-- `hatP d` is a probability measure. -/
theorem isProbabilityMeasure_hatP (hd : 2 ≤ d) : IsProbabilityMeasure (hatP d) := by
  have := (normLGFLaw_spec d hd).1
  rw [hatP]
  infer_instance

/-- PALM (`ext:shamov-palm`/`LM:eq19` route R′): the Palm identity for `canonGMC Q h̄` on `hatP` (Tonelli over `C`). -/
theorem palm_hat (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    {F : (DistRd d × ℝ) × Rd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, ∫⁻ z, F (p, z) ∂(LBMHigherDim.canonGMC Q p.1) ∂(hatP d) =
      ∫⁻ z, ENNReal.ofReal (LBMHigherDim.gmcWeight d Q z) *
        ∫⁻ p, F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z) ∂(hatP d) := by
  have hQ2 := palm_sq_lt_two_mul hQ hQd
  have := (normLGFLaw_spec d hd).1
  have hin : LBMHigherDim.CanonIsGMCOfInput.{0} d Q := LBMHigherDim.canonIsGMCOfInput_of_sq_lt_two_mul hd hQ hQ2
  have hfm := ConformalDimension.Rooting.canonFirstMoment_of_sq_lt_two_mul hd hQ2
  set μ := normLGFLaw d
  set ν := gaussianReal 0 1
  set w : Rd d → ℝ≥0∞ := fun z => ENNReal.ofReal (LBMHigherDim.gmcWeight d Q z) with hw
  have hwm : Measurable w := (LBMHigherDim.measurable_gmcWeight d Q).ennreal_ofReal
  -- measurability of the left integrand (through the kernel `canonKer`)
  have hG : Measurable fun p : DistRd d × ℝ => ∫⁻ z, F (p, z) ∂(LBMHigherDim.canonGMC Q p.1) := by
    have hk := hF.lintegral_kernel_prod_right'
      (κ := (LBMHigherDim.canonKer (d := d) Q).comap Prod.fst measurable_fst)
    simpa only [ProbabilityTheory.Kernel.comap_apply, LBMHigherDim.canonKer_apply hd] using hk
  -- the shifted integrand as a function of `((z, c), g)`
  set H : (Rd d × ℝ) × DistRd d → ℝ≥0∞ :=
    fun q => F ((q.2 + GMCTilings.Normalizer.insF Q q.1.1, q.1.2), q.1.1) with hHdef
  have hH : Measurable H :=
    hF.comp (((GMCTilings.Normalizer.measurable_add_insF hd Q measurable_snd measurable_fst.fst).prodMk
      measurable_fst.snd).prodMk measurable_fst.fst)
  have hI : Measurable fun x : Rd d × ℝ => ∫⁻ g, H (x, g) ∂μ := hH.lintegral_prod_right'
  have hRz : ∀ z : Rd d, ∫⁻ p, F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z) ∂(hatP d) =
      ∫⁻ c, ∫⁻ g, H ((z, c), g) ∂μ ∂ν := by
    intro z
    have hm : Measurable fun p : DistRd d × ℝ => F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z) :=
      hF.comp (((GMCTilings.Normalizer.measurable_add_insF hd Q measurable_fst measurable_const).prodMk
        measurable_snd).prodMk measurable_const)
    exact lintegral_prod_symm _ hm.aemeasurable
  calc ∫⁻ p, ∫⁻ z, F (p, z) ∂(LBMHigherDim.canonGMC Q p.1) ∂(hatP d)
      = ∫⁻ c, ∫⁻ g, ∫⁻ z, F ((g, c), z) ∂(LBMHigherDim.canonGMC Q g) ∂μ ∂ν :=
        lintegral_prod_symm _ hG.aemeasurable
    _ = ∫⁻ c, (∫⁻ z, w z * ∫⁻ g, H ((z, c), g) ∂μ) ∂ν := by
        refine lintegral_congr fun c => ?_
        have hFc : Measurable fun q : DistRd d × Rd d => F ((q.1, c), q.2) :=
          hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        exact LBMHigherDim.lintegral_canonGMC_rooted hd hin hfm hFc
    _ = ∫⁻ z, (∫⁻ c, w z * ∫⁻ g, H ((z, c), g) ∂μ ∂ν) := by
        refine lintegral_lintegral_swap ?_
        exact ((hwm.comp measurable_snd).mul (hI.comp measurable_swap)).aemeasurable
    _ = ∫⁻ z, w z * (∫⁻ c, ∫⁻ g, H ((z, c), g) ∂μ ∂ν) := by
        refine lintegral_congr fun z => ?_
        exact lintegral_const_mul _ (hI.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
        refine lintegral_congr fun z => ?_
        rw [hRz z]

/-- PALM (`LM:s5-full-support` route R′): `canonGMC Q h̄` charges every nonempty open set, `hatP`-a.s. -/
theorem ae_canonGMC_pos (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) :
    ∀ᵐ p ∂(hatP d), ∀ U : Set (Rd d), IsOpen U → U.Nonempty → 0 < LBMHigherDim.canonGMC Q p.1 U := by
  have := isProbabilityMeasure_hatP hd
  exact LBMHigherDim.canonFullSupportInput_of_sq_lt_two_mul.{0} hd (palm_sq_lt_two_mul hQ hQd)
    (isNormalizedLGF_hatP_fst hd)

/-- Graph node `LM:eq19` (contract `lm.eq19` v1; source l. 419–427, display (19) on a Borel set `V`), route R′ under contract
GCR C6: `E ∫_V F(ĥ, z) Ψ_Q(h̄)(dz) = ∫_V w_Q(z) E F(ĥ + QK̄(z,·), z) dz` on `hatP` (the shift acts on `h̄`; the constant
coordinate is untouched). From `palm_hat` with `F · 1_V`. -/
theorem palm_hat_setLIntegral (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    {F : (DistRd d × ℝ) × Rd d → ℝ≥0∞} (hF : Measurable F) {V : Set (Rd d)} (hV : MeasurableSet V) :
    ∫⁻ p, ∫⁻ z in V, F (p, z) ∂(LBMHigherDim.canonGMC Q p.1) ∂(hatP d) =
      ∫⁻ z in V, ENNReal.ofReal (LBMHigherDim.gmcWeight d Q z) *
        ∫⁻ p, F ((p.1 + GMCTilings.Normalizer.insF Q z, p.2), z) ∂(hatP d) := by
  have hFV : Measurable ((univ ×ˢ V).indicator F) := hF.indicator (MeasurableSet.univ.prod hV)
  have key := palm_hat hd hQ hQd hFV
  have e1 : ∀ p : DistRd d × ℝ, ∀ z, (univ ×ˢ V).indicator F (p, z) = V.indicator (fun z => F (p, z)) z := by
    intro p z
    by_cases hz : z ∈ V <;> simp [indicator, hz, mem_prod]
  simp_rw [e1] at key
  conv_rhs => rw [← lintegral_indicator hV]
  convert key using 1
  · refine lintegral_congr fun p => ?_
    rw [← lintegral_indicator hV]
  · refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ V <;> simp [hz]

/-- Graph node `ext:gmc-subcritical` (contract `lm.ext:gmc-subcritical` v1; LM l. 406–413, [3, §3.4]), route R′ under contract
GCR C6: for `0 < Q < √(2d)` the library chaos `p ↦ canonGMC Q p.1` is the (spherical-average) GMC of the normalized LGF
`p.1` on `hatP` in the sense of LBM's `IsGMCOf` (LBM's (N1), `canonIsGMCOfInput_of_sq_lt_two_mul`). -/
theorem isGMCOf_canonGMC_hat (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) :
    LBMHigherDim.IsGMCOf (hatP d) Q (fun p : DistRd d × ℝ => p.1) Set.univ
      (fun p => LBMHigherDim.canonGMC Q p.1) := by
  have := isProbabilityMeasure_hatP hd
  exact LBMHigherDim.canonIsGMCOfInput_of_sq_lt_two_mul.{0} hd hQ (palm_sq_lt_two_mul hQ hQd)
    (isNormalizedLGF_hatP_fst hd)

/-- Graph node `ext:gmc-subcritical`, intensity clause (LM (18), l. 410, route R′ under contract GCR C6: Lebesgue intensity
becomes `w_Q(z) dz`): `E Ψ_Q(h̄)(A) = ∫_A w_Q` on `hatP`. -/
theorem lintegral_canonGMC_hat (hd : 2 ≤ d) {Q : ℝ} (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    {A : Set (Rd d)} (hA : MeasurableSet A) :
    ∫⁻ p, LBMHigherDim.canonGMC Q p.1 A ∂(hatP d) = ∫⁻ x in A, ENNReal.ofReal (LBMHigherDim.gmcWeight d Q x) := by
  have := (normLGFLaw_spec d hd).1
  have hm : Measurable fun g : DistRd d => LBMHigherDim.canonGMC Q g A :=
    Measure.measurable_coe hA |>.comp (LBMHigherDim.measurable_canonGMC' Q)
  have e : (hatP d).map Prod.fst = normLGFLaw d := by
    rw [hatP, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← ConformalDimension.Rooting.canonFirstMoment_of_sq_lt_two_mul hd (palm_sq_lt_two_mul hQ hQd) A hA, ← e,
    lintegral_map hm measurable_fst]

end LocalMeasureNonexistence.Root
