import PositiveQMetric.S11.NoiseKeepingHstage
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.NoiseKeepingHstage` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.S11

open Assembly

attribute [local instance] epigraphBorel lscMetricTopology lscMetricMeasurable

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

namespace S11LFPPNoiseCouplingA

variable {N : S11NoiseModel p} (C : S11LFPPNoiseCouplingA p ε I2 I8 N)

/-- A relation holding almost surely on the model at every cutoff holds almost surely at every
index of the coupling (measurable relations). -/
theorem ae_of_model_ae {R : ℕ → S11NArray p.d I8.Core N.J → Prop}
    (hR : ∀ n, MeasurableSet {x | R n x})
    (hmodel : ∀ n, ∀ᵐ ω ∂N.PW, R n (noiseArrayA N I2 I8 C.θ C.M n ω)) :
    ∀ᵐ x ∂C.P, ∀ k, R (C.φ k) (x.1 k) := by
  rw [ae_all_iff]
  intro k
  have h : ∀ᵐ y ∂(C.P.map fun x => x.1 k), R (C.φ k) y := by
    rw [C.law k]
    exact (ae_map_iff (measurable_noiseArrayA N I2 I8 C.θ C.M (C.φ k)).aemeasurable
      (hR (C.φ k))).mpr (hmodel (C.φ k))
  exact ae_of_ae_map ((measurable_pi_apply k).comp measurable_fst).aemeasurable h

/-- The limiting noise has the model's noise law. -/
theorem noiseLim_law : C.P.map C.noiseLim = N.PW.map fun ω j => N.noise j ω := by
  have h := congrArg (Measure.map Prod.fst) C.noiseLim_field_law
  rwa [Measure.map_map measurable_fst (C.measurable_noiseLim.prodMk
      C.toPairing.base.measurable_hlim),
    Measure.map_map measurable_fst ((measurable_pi_iff.mpr N.measurable_noise).prodMk
      N.measurable_field)] at h

/-- A measurable relation of the noise coordinates holding a.s. on the model holds a.s. in the
limit. -/
theorem ae_noiseLim {R : (ℕ → ℝ) → Prop} (hR : MeasurableSet {y | R y})
    (hmodel : ∀ᵐ ω ∂N.PW, R fun j => N.noise j ω) : ∀ᵐ x ∂C.P, R (C.noiseLim x) := by
  have h : ∀ᵐ y ∂(C.P.map C.noiseLim), R y := by
    rw [C.noiseLim_law]
    exact (ae_map_iff (measurable_pi_iff.mpr N.measurable_noise).aemeasurable hR).mpr hmodel
  exact ae_of_ae_map C.measurable_noiseLim.aemeasurable h

end S11LFPPNoiseCouplingA

/-- The prelimit metrics of the realization are F-0's normalized approximations. -/
theorem S11LFPPCouplingA.realizationAt_Dext_eq (C : S11LFPPCouplingA p ε I2 I8) (k₀ : ℕ)
    (x : C.Ω) (hω : C.Good k₀ x) (k : ℕ) :
    (C.realizationAt k₀ x hω).Dext k = normalizedApproximation p.ξ.1 p.ρ (ε (C.φ k))
      ⟨a p (ε (C.φ k)), a_pos p _⟩ (C.hk k x) := by
  ext z
  rw [normalizedApproximation_apply]
  change contExtMetric (prelimitMetric p (ε (C.φ k)) (C.hk k x)) z = _
  rw [contExtMetric_apply, ofReal_prelimitMetric]
  rfl

/-- The noise-keeping coupling of the source model. -/
abbrev SrcCouplingA (p : Parameters) (ε : ℕ → Scale) (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) :=
  S11LFPPNoiseCouplingA p ε I2 I8 (srcModel p ε)

namespace SrcCouplingA

variable (C : SrcCouplingA p ε I2 I8)

/-- The coarse correction of copy `k` at scale `s`, read off the coupled noise. -/
def GkA (s k : ℕ) (x : S11NSpace p.d I8.Core (FIdx p.d)) : C(Space p.d, ℝ) :=
  coarseDec p.d (encPart p.d s (C.noisek k x))

/-- The limiting coarse correction at scale `s`. -/
def GlimA (s : ℕ) (x : S11NSpace p.d I8.Core (FIdx p.d)) : C(Space p.d, ℝ) :=
  coarseDec p.d (encPart p.d s (C.noiseLim x))

theorem encPart_srcNoiseA (s : ℕ) (ω : SrcΩ) :
    encPart p.d s (fun n => srcNoise p.d n ω) = coarseEnc (srcCoarse p.d s ω) := by
  funext m
  simp only [encPart, srcNoise_encode, srcNoiseVal]

theorem enc_relA (s : ℕ) (ω : SrcΩ) : encPart p.d s (fun m => srcNoise p.d m ω) =
    coarseEnc (coarseDec p.d (encPart p.d s fun m => srcNoise p.d m ω)) := by
  rw [encPart_srcNoiseA, coarseDec_enc]

/-- Coupled encodings are encodings of the decoded coarse corrections. -/
theorem ae_encA : ∀ᵐ x ∂C.P, ∀ k s, encPart p.d s (C.noisek k x) = coarseEnc (C.GkA s k x) := by
  have h := C.ae_of_model (R := fun _ y => ∀ s, encPart p.d s y.noise =
      coarseEnc (coarseDec p.d (encPart p.d s y.noise)))
    (fun _ => by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun s => measurableSet_eq_fun
        ((continuous_encPart p.d s).measurable.comp (measurable_S11NArray_noise _ _ _))
        (measurable_coarseEnc.comp (measurable_coarseDec.comp
          ((continuous_encPart p.d s).measurable.comp (measurable_S11NArray_noise _ _ _)))))
    (fun n ω s => enc_relA s ω)
  filter_upwards [h] with x hx k s
  exact hx k s

theorem ae_enc_limA : ∀ᵐ x ∂C.P, ∀ s, encPart p.d s (C.noiseLim x) = coarseEnc (C.GlimA s x) := by
  refine C.ae_noiseLim (R := fun y => ∀ s, encPart p.d s y =
      coarseEnc (coarseDec p.d (encPart p.d s y))) ?_ (Eventually.of_forall fun ω s => ?_)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun s => measurableSet_eq_fun (continuous_encPart p.d s).measurable
      (measurable_coarseEnc.comp (measurable_coarseDec.comp (continuous_encPart p.d s).measurable))
  · exact enc_relA s ω

/-- The fine-coordinate relation of an array is a measurable condition. -/
theorem measurableSet_fineRelA (n : ℕ) :
    MeasurableSet {y : S11NArray p.d I8.Core (FIdx p.d) | ∀ j : FIdx p.d, y.fine j =
      fineOf p ε n j y.fieldCoord (coarseDec p.d (encPart p.d j.1 y.noise))} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have hG : Measurable fun y : S11NArray p.d I8.Core (FIdx p.d) =>
      coarseDec p.d (encPart p.d j.1 y.noise) :=
    measurable_coarseDec.comp ((continuous_encPart p.d j.1).measurable.comp
      (measurable_S11NArray_noise _ _ _))
  have h1 : Measurable fun y : S11NArray p.d I8.Core (FIdx p.d) => y.fine j :=
    (measurable_pi_apply j).comp (measurable_S11NArray_fine _ _ _)
  have h2 : Measurable fun y : S11NArray p.d I8.Core (FIdx p.d) =>
      fineOf p ε n j y.fieldCoord (coarseDec p.d (encPart p.d j.1 y.noise)) := by
    unfold fineOf
    exact (measurable_lfppDistanceIn_addFun (measurable_S11NArray_fieldCoord _ _ _)
      (measurable_const.sub hG) _ _ _ j.2.2.1.isOpen _ _).const_mul _
  exact measurableSet_eq_fun h1 h2

/-- Coupled fine coordinates are the perturbed LFPP coordinates of the coupled field copies. -/
theorem ae_fineA : ∀ᵐ x ∂C.P, ∀ k (j : FIdx p.d),
    C.finek k x j = fineOf p ε (C.φ k) j (C.toPairing.base.hk k x) (C.GkA j.1 k x) := by
  have hmodel : ∀ n, ∀ᵐ ω ∂(srcModel p ε).PW, ∀ j : FIdx p.d,
      (noiseArrayA (srcModel p ε) I2 I8 C.θ C.M n ω).fine j =
        fineOf p ε n j (noiseArrayA (srcModel p ε) I2 I8 C.θ C.M n ω).fieldCoord
          (coarseDec p.d (encPart p.d j.1 (noiseArrayA (srcModel p ε) I2 I8 C.θ C.M n ω).noise)) :=
    fun n => (ae_all_iff.mpr fun j => srcFineVal_ae p ε n j).mono fun ω hω j => hω j
  have h := C.ae_of_model_ae (R := fun n y => ∀ j : FIdx p.d, y.fine j =
      fineOf p ε n j y.fieldCoord (coarseDec p.d (encPart p.d j.1 y.noise)))
    (fun n => measurableSet_fineRelA (I8 := I8) n) hmodel
  filter_upwards [h] with x hx k j
  exact hx k j

/-- Locally uniform convergence of the coupled coarse corrections. -/
theorem ae_tendsto_GA : ∀ᵐ x ∂C.P, ∀ s, ∀ K : Set (Space p.d), IsCompact K →
    TendstoUniformlyOn (fun k => (C.GkA s k x : Space p.d → ℝ)) (C.GlimA s x) atTop K := by
  filter_upwards [C.ae_encA, C.ae_enc_limA, C.ae_tendsto_noise_fine] with x henc hlim hconv s K hK
  apply tendstoUniformlyOn_of_coarseEnc _ hK
  have h := ((continuous_encPart p.d s).tendsto _).comp hconv.1
  simp only [Function.comp_def] at h
  rw [hlim s] at h
  exact h.congr fun k => henc k s

end SrcCouplingA

namespace SrcCouplingA

variable (C : SrcCouplingA p ε I2 I8)

/-- **`hcode`.** At a good outcome, the limiting intrinsic code of a stage buffer is the stage
transform of the limiting noise and of the buffer's limiting fine coordinates. -/
theorem ae_codeA (hε : Tendsto ε atTop smallScales) (k₀ : ℕ)
    (hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x) (st : RatStage p.d) (i : Fin st.1)
    {Nb : ℕ} (hNb : ∀ x ∈ (st.2.1 i).openSet, ‖x‖ < Nb) :
    ∀ᵐ x ∂C.P, S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (st.2.1 i).openSet =
      stagePhi st i Nb (C.noiseLim x) (stageBf p.d st i (C.fineLim x)) := by
  have hd : 0 < p.d := parameters_dim_pos p
  have hεφ : Tendsto (fun k => (ε (C.φ k)).1) atTop (𝓝 0) :=
    tendsto_comap_iff.mp (C.toPairing.base.tendsto_cutoff hε)
  filter_upwards [hgood, C.ae_fineA, C.ae_tendsto_GA, C.ae_tendsto_noise_fine] with x hx hfine hG hconv
  let ρr := C.toPairing.base.realizationAt k₀ x hx
  rw [C.toPairing.base.lfppBorelMetric_eq hx hd]
  funext uv
  unfold stagePhi
  rw [S12.Backward.intrinsicRationalArray]
  refine iInf_congr fun hu => iInf_congr fun hv => ?_
  have hlim := internal_eq_lim_fine ρr hd p.ξ.1 p.ρ (fun k => ε (C.φ k)) hεφ
    (fun k => ⟨a p (ε (C.φ k)), a_pos p _⟩) (fun k => C.toPairing.base.hk k x)
    (fun k => C.toPairing.base.realizationAt_Dext_eq k₀ x hx k)
    (fun k => C.GkA st.2.2 k x) (C.GlimA st.2.2 x) (hG st.2.2) (st.2.1 i).isOpen hNb uv.1 uv.2 hu hv
  -- the prelimit coordinates are the coupled fine coordinates, which converge
  have hseq : ∀ m, (⨅ V : BufferPolycube (st.2.1 i).openSet (HigherDimLFPP.ratPt uv.1)
      (HigherDimLFPP.ratPt uv.2), liminf (fun k => ENNReal.ofReal
        (⟨a p (ε (C.φ k)), a_pos p _⟩ : Scale).1⁻¹ * lfppDistanceIn p.ξ.1 p.ρ (ε (C.φ k))
        (addFun (C.toPairing.base.hk k x)
          (coarseDense p.d (coarseIdx (C.GlimA st.2.2 x) Nb m) - C.GkA st.2.2 k x))
        V.1.openSet (HigherDimLFPP.ratPt uv.1) (HigherDimLFPP.ratPt uv.2)) atTop) =
      ⨅ V : BufferPolycube (st.2.1 i).openSet (HigherDimLFPP.ratPt uv.1)
        (HigherDimLFPP.ratPt uv.2),
        stageBf p.d st i (C.fineLim x)
          ⟨(coarseIdx (coarseDec p.d (encPart p.d st.2.2 (C.noiseLim x))) Nb m, V.1, uv.1, uv.2),
            bufferPolycube_subset_K st i V⟩ := by
    intro m
    refine iInf_congr fun V => ?_
    have hc := (continuous_apply (st.2.2, coarseIdx (C.GlimA st.2.2 x) Nb m, V.1, uv.1, uv.2)
      |>.tendsto _).comp hconv.2
    refine Tendsto.liminf_eq (hc.congr fun k => ?_)
    change C.finek k x (st.2.2, coarseIdx (C.GlimA st.2.2 x) Nb m, V.1, uv.1, uv.2) = _
    rw [hfine k]
    rfl
  simp_rw [hseq] at hlim
  exact (hlim.liminf_eq).symm

end SrcCouplingA

end PositiveQMetric.S11

