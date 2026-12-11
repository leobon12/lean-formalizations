import PositiveQMetric.S11.NoiseKeepingFine
import PositiveQMetric.S13.Unconditional

/-!
# The white-noise source model with retained noise and fine-block coordinates

The source field (2.3) realized on F-0's white noise (`HigherDimLFPP.exists_isWhiteNoise`, on
`(ℕ → ℝ, stdP)`), with the actual fine/coarse decomposition at every dyadic cutoff `b_s = 2^{-s}`
(S13: `h = F_{b} + G_{b}` with `F_b` the fine version and `G_b` the continuous coarse correction,
pinning included).

* `srcField p`: the source field; its law is the field law (`srcField_law`).
* `RatStage d`: rational stage codes (finitely many rational polycube buffers and a dyadic scale);
  `stageRegion st j`: their fine footprints (`j = some i`) and the complement (`j = none`).
* Retained **noise coordinates** (`srcNoiseVal`): for every stage and region, countably many
  coordinates `W(e_k)` of the region's full noise restriction (dense, S12's
  `exists_countable_full_noise_coordinates`); and the encodings `coarseEnc (G_{b_s})` of all
  coarse corrections.
* Retained **fine coordinates** (`srcFineVal`): `a_ε⁻¹ D^ε_{F_{b_s} + 𝒢_j}(u, v; V)` for every scale,
  dense-family index, rational polycube and rational pair.
* `srcModel p ε : S11NoiseModel p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)

namespace PositiveQMetric.S11

open Assembly

/-! ### The source objects -/

instance neZero_dim (p : Parameters) : NeZero p.d := ⟨by have := p.dimension; omega⟩

/-- F-0's fixed admissible kernel. -/
def srcKernel (d : ℕ) : NoiseKernel d := ⟨HigherDimLQGMetric.kappa0 d, HigherDimLQGMetric.wns_isLFPPKernel⟩

/-- A support radius of the kernel. -/
theorem exists_srcKernel_radius (d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : Space d, R ≤ ‖v‖ → (srcKernel d).1 v = 0 := by
  obtain ⟨R, hR, hbound⟩ :=
    (srcKernel d).2.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R + 1, by linarith, fun v hv => ?_⟩
  by_contra hne
  have := hbound v (subset_tsupport _ hne)
  linarith

def srcR (d : ℕ) : ℝ := (exists_srcKernel_radius d).choose

theorem srcR_pos (d : ℕ) : 0 < srcR d := (exists_srcKernel_radius d).choose_spec.1

theorem srcR_spec (d : ℕ) : ∀ v : Space d, srcR d ≤ ‖v‖ → (srcKernel d).1 v = 0 :=
  (exists_srcKernel_radius d).choose_spec.2

/-- The source probability space. -/
abbrev SrcΩ := ℕ → ℝ

def srcP : Measure SrcΩ := LQGDimension.ExistAsm.stdP

instance : IsProbabilityMeasure srcP := by unfold srcP; infer_instance

/-- F-0's white noise. -/
def srcW (d : ℕ) : WhiteNoiseIndex d → SrcΩ → ℝ := (HigherDimLFPP.exists_isWhiteNoise d).choose

theorem srcW_spec (d : ℕ) : IsWhiteNoise srcP (srcW d) :=
  (HigherDimLFPP.exists_isWhiteNoise d).choose_spec

/-- The pre-pinned field. -/
def srcH (d : ℕ) [NeZero d] : SrcΩ → Distribution d :=
  (exists_smoothPinned_realization (srcW_spec d) (srcKernel d)).choose

theorem srcH_measurable (d : ℕ) [NeZero d] : Measurable (srcH d) :=
  (exists_smoothPinned_realization (srcW_spec d) (srcKernel d)).choose_spec.1

theorem srcH_pairing (d : ℕ) [NeZero d] (φ : Test d) :
    (fun ω => srcH d ω φ) =ᵐ[srcP]
      srcW d (testNoiseVector (srcKernel d) (smoothPinnedTest φ)) :=
  (exists_smoothPinned_realization (srcW_spec d) (srcKernel d)).choose_spec.2 φ

/-- Continuous point versions of the coarse noise at every cutoff. -/
def srcY (d : ℕ) [NeZero d] (b : Scale) : Space d → SrcΩ → ℝ :=
  (S13.exists_pointVersion (srcW_spec d) (srcKernel d) b).choose

theorem srcY_continuous (d : ℕ) [NeZero d] (b : Scale) (ω : SrcΩ) :
    Continuous fun x => srcY d b x ω :=
  (S13.exists_pointVersion (srcW_spec d) (srcKernel d) b).choose_spec.1 ω

theorem srcY_measurable (d : ℕ) [NeZero d] (b : Scale) (x : Space d) : Measurable (srcY d b x) :=
  (S13.exists_pointVersion (srcW_spec d) (srcKernel d) b).choose_spec.2.1 x

theorem srcY_ae (d : ℕ) [NeZero d] (b : Scale) (x : Space d) :
    srcY d b x =ᵐ[srcP] srcW d (KernelBand.wnsPt (srcKernel d) b.1 x) :=
  (S13.exists_pointVersion (srcW_spec d) (srcKernel d) b).choose_spec.2.2 x

/-- The dyadic cutoff `2^{-s}`. -/
def dyScale (s : ℕ) : Scale := ⟨(1 / 2 : ℝ) ^ s, by positivity⟩

variable (d : ℕ) [NeZero d]

/-- The source field (2.3). -/
def srcField : SrcΩ → Distribution d := S13.srcField (srcH d)

/-- The fine field below `2^{-s}`. -/
def srcFine (s : ℕ) : SrcΩ → Distribution d :=
  S13.srcFine (srcH d) (srcY d) (fun b ω => srcY_continuous d b ω) (dyScale s)

/-- The coarse correction above `2^{-s}`, pinning included. -/
def srcCoarse (s : ℕ) : SrcΩ → C(Space d, ℝ) :=
  S13.srcCorr (srcH d) (srcY d) (fun b ω => srcY_continuous d b ω) (dyScale s)

theorem srcFine_isFineVersion (s : ℕ) :
    IsFineVersion srcP (srcW d) (srcKernel d) (dyScale s) (srcFine d s) :=
  S13.srcFine_isFineVersion (srcW_spec d) (srcKernel d) (srcH_measurable d) (srcH_pairing d)
    (fun b ω => srcY_continuous d b ω) (srcY_measurable d) (srcY_ae d) (dyScale s)

theorem srcCoarse_measurable (s : ℕ) : Measurable (srcCoarse d s) :=
  (S13.srcDecomposition (P := srcP) (srcH_measurable d) (fun b ω => srcY_continuous d b ω)
    (srcY_measurable d) (dyScale s)).1

theorem srcField_decomposition (s : ℕ) :
    ∀ᵐ ω ∂srcP, srcField d ω = addFun (srcFine d s ω) (srcCoarse d s ω) :=
  (S13.srcDecomposition (srcH_measurable d) (fun b ω => srcY_continuous d b ω)
    (srcY_measurable d) (dyScale s)).2

theorem srcField_measurable : Measurable (srcField d) :=
  HigherDimLQGMetric.Measurable.addConst (srcH_measurable d)
    ((HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (srcH_measurable d)).neg

end PositiveQMetric.S11

namespace PositiveQMetric.S11

open Assembly

/-- **The source field has the field law.** -/
theorem srcField_law (p : Parameters) :
    srcP.map (srcField p.d) = fieldLaw p := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hs := isWholeSpaceLGF_of_smoothPinned_realization (srcW_spec p.d) (srcKernel p.d)
    (srcH_measurable p.d) (srcH_pairing p.d)
  have hN := hs.isNormalizedLGF_normalize (by omega) (hs.ae_exists_tendsto_sphereAvgSeq hd2 zero_lt_one 0)
  have hmap := hN.map_id
  have hprob : IsProbabilityMeasure (srcP.map fun ω => HigherDimLQGMetric.addConst (srcH p.d ω)
      (-HigherDimLQGMetric.sphereAvg (srcH p.d ω) 1 0)) :=
    inferInstance
  exact (wholeSpaceLaw_characterization ⟨p.d, p.dimension⟩).2.2 _ hprob hmap

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.srcField_law
#print axioms PositiveQMetric.S11.srcField_decomposition
