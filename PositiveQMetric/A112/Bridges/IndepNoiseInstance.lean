import PositiveQMetric.Bridges.IndepNoiseInstance
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Bridges.IndepAnnulusBlocks
import PositiveQMetric.A112.Bridges.IndepFineIdentify
import PositiveQMetric.A112.Bridges.IndepNoiseKeeping
import PositiveQMetric.A112.S11.CubeCoordinates
import PositiveQMetric.A112.S11.FieldPairings
import PositiveQMetric.A112.S11.FieldPairingsAssembly
import PositiveQMetric.A112.S11.LFPPAlmostSure
import PositiveQMetric.A112.S11.LFPPArray
import PositiveQMetric.A112.S11.LFPPCoupling
import PositiveQMetric.A112.S11.LFPPFieldFacts
import PositiveQMetric.A112.S11.LFPPRealization
import PositiveQMetric.A112.S11.NoiseKeeping
import PositiveQMetric.A112.S11.NoiseKeepingHstage
import PositiveQMetric.A112.S11.NoiseKeepingHstageFinal
import PositiveQMetric.A112.S11.NoiseKeepingStage
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.Bridges.IndepNoiseInstance` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric Classical
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open Assembly S11 S14
open PositiveQMetric.S11.SrcCouplingA (ratExhaustA closure_ratExhaust_subsetA monotone_ratExhaustA
  iUnion_ratExhaustA)

variable {d : ℕ}

theorem exists_ratExhaust_supersetA {K O : Set (Space d)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ k, K ⊆ (ratExhaustA O k).openSet := by
  have hcov : K ⊆ ⋃ k, (ratExhaustA O k).openSet := by
    rw [iUnion_ratExhaustA hO]; exact hKO
  obtain ⟨k, hk⟩ := hK.elim_directed_cover (fun k => (ratExhaustA O k).openSet)
    (fun k => (ratExhaustA O k).isOpen) hcov (monotone_ratExhaustA O).directed_le
  exact ⟨k, hk⟩

/-- The polycube around the test band. -/
def U0SA (a : RatAnnulus d) : RationalPolycube d :=
  ratExhaustA (annRegion a) (exists_ratExhaust_supersetA (isCompact_coordImage
    (isCompact_testBand (WithLp.ofLp a.center) a.radius)) (isOpen_annRegion a) (bandS_subset a)).choose

/-- The polycube around the `j`-th compact set. -/
def UjSA (a : RatAnnulus d) (j : ℕ) : RationalPolycube d :=
  ratExhaustA (annRegion a) (exists_ratExhaust_supersetA (isCompact_coordImage
    (isCompact_workingExhaustion (WithLp.ofLp a.center) a.radius j)) (isOpen_annRegion a)
      (exS_subset a j)).choose

theorem bandS_subset_U0SA (a : RatAnnulus d) : bandS a ⊆ (U0SA a).openSet :=
  (exists_ratExhaust_supersetA (isCompact_coordImage
    (isCompact_testBand (WithLp.ofLp a.center) a.radius)) (isOpen_annRegion a)
      (bandS_subset a)).choose_spec

theorem exS_subset_UjSA (a : RatAnnulus d) (j : ℕ) : exS a j ⊆ (UjSA a j).openSet :=
  (exists_ratExhaust_supersetA (isCompact_coordImage
    (isCompact_workingExhaustion (WithLp.ofLp a.center) a.radius j)) (isOpen_annRegion a)
      (exS_subset a j)).choose_spec

theorem polycube_subset_annRegionA (a : RatAnnulus d) (k : ℕ) :
    (ratExhaustA (annRegion a) k).openSet ⊆ annRegion a :=
  subset_closure.trans (closure_ratExhaust_subsetA _ k)

section Coupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

/-- The decoded array of a polycube, at the annulus' fine scale. -/
def blockArrayA (g : ℕ) (a : RatAnnulus p.d) (V : RationalPolycube p.d) (c : FineBlockCode) :
    RatArr p.d :=
  fun pq => fineArrayLimA (decodeY c) (a.2 + g) V.openSet (polyBound V) pq

theorem measurable_blockArrayA (g : ℕ) (a : RatAnnulus p.d) (V : RationalPolycube p.d) :
    Measurable (blockArrayA g a V) :=
  measurable_pi_iff.mpr fun pq => (measurable_fineArrayLimA _ _ _ pq).comp measurable_decodeY

/-- The coupling's coarse correction at the annulus scale, on S14's carrier. -/
def GfinA (C : SrcCouplingA p ε I2 I8) (g : ℕ) (r : ℝ) (x : S11NSpace p.d I8.Core (FIdx p.d))
    (y : Fin p.d → ℝ) : ℝ :=
  C.GlimA (radIdx r + g) x (coordEquiv p.d y)

/-- The canonical metric on S14's carrier. -/
def DfinA (C : SrcCouplingA p ε I2 I8) (x : S11NSpace p.d I8.Core (FIdx p.d)) :
    LSCMetric (Fin p.d → ℝ) :=
  S14.LSCMetric.toFin (C.toPairing.base.lfppBorelMetric x)

/-- The decoded block array agrees with the coupling's limiting fine coordinates. -/
theorem blockArray_eqA (C : SrcCouplingA p ε I2 I8) (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) (a : RatAnnulus p.d) (V : RationalPolycube p.d)
    (hV : V.openSet ⊆ annRegion a) (x : S11NSpace p.d I8.Core (FIdx p.d)) (pq : RatPair p.d) :
    blockArrayA g a V ((SrcCouplingA.annulusBlocksA C hε hg).Y a x) pq =
      fineArrayLimA (C.fineLim x) (a.2 + g) V.openSet (polyBound V) pq := by
  unfold blockArrayA fineArrayLimA fineArrayAtA
  congr 1
  funext m
  refine iInf_congr fun V' => ?_
  exact congrArg (C.fineLim x) (blkSel_encode g a
    ((coarseIdx (0 : C(Space p.d, ℝ)) (polyBound V) m, V'.1, pq.1, pq.2) : BlkIdx p.d)
    (V'.2.2.2.2.trans hV))

/-- **The identification on one polycube, at a good outcome.** -/
theorem blockArray_identA (C : SrcCouplingA p ε I2 I8) (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {k₀ : ℕ} (x : S11NSpace p.d I8.Core (FIdx p.d))
    (hx : C.toPairing.base.Good k₀ x)
    (hfa : ∀ (s : ℕ) (U : RationalPolycube p.d) (N : ℕ), (∀ y ∈ U.openSet, ‖y‖ < N) →
      ∀ (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)), HigherDimLFPP.ratPt pq.1 ∈ U.openSet →
        HigherDimLFPP.ratPt pq.2 ∈ U.openSet →
        Tendsto (fun m => fineArrayAtA (C.fineLim x) s U.openSet N pq m) atTop
          (𝓝 ((C.toPairing.base.lfppBorelMetric x).toExtMetric.weightedDistOn
            (fun z => Real.exp (-p.ξ.1 * C.GlimA s x z)) U.openSet
            (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))))
    (M : LSCMetric (Fin p.d → ℝ)) (hM : M = DfinA C x)
    (a : RatAnnulus p.d)
    (hGx : Continuous ((fun y => Real.exp (-p.ξ.1 * GfinA C g a.radius x y)) ∘ M.toExtMetric.val))
    (V : RationalPolycube p.d) (hV : V.openSet ⊆ annRegion a) (x' y' : Fin p.d → ℝ)
    (hx' : coordEquiv p.d x' ∈ V.openSet) (hy' : coordEquiv p.d y' ∈ V.openSet) :
    envArr (blockArrayA g a V ((SrcCouplingA.annulusBlocksA C hε hg).Y a x)) x' y' =
      internalEDist ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt ''
          (coordEquiv p.d ⁻¹' V.openSet))
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt x')
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt y') := by
  have hd3 : 3 ≤ p.d := p.dimension
  have hd : 0 < p.d := by omega
  set s := a.2 + g with hs
  set ρr := C.toPairing.base.realizationAt k₀ x hx with hρr
  have hB : C.toPairing.base.lfppBorelMetric x = ρr.metric hd :=
    C.toPairing.base.lfppBorelMetric_eq hx hd
  set w : Space p.d → ℝ := fun z => Real.exp (-p.ξ.1 * C.GlimA s x z) with hwdef
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul (C.GlimA s x).continuous)
  have hwpos : ∀ z, 0 < w z := fun z => Real.exp_pos _
  have hval := sv12_continuous_val (ρr.metric hd) (ρr.metricBallsBoundedInput hd)
  set f : V.openSet × V.openSet → ℝ≥0∞ :=
    ((ρr.limit hd).weighted w (hwc.comp hval) hwpos).internal V.openSet with hfdef
  -- the weight on S14's carrier is `w ∘ coordEquiv`
  have hw' : (fun y => Real.exp (-p.ξ.1 * GfinA C g a.radius x y)) =
      fun y => w (coordEquiv p.d y) := by
    funext y
    simp only [GfinA, hwdef, hs, radIdx_radius]
  -- right-hand side
  have hR : internalEDist ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt ''
        (coordEquiv p.d ⁻¹' V.openSet))
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt x')
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt y') =
      f (⟨coordEquiv p.d x', hx'⟩, ⟨coordEquiv p.d y', hy'⟩) := by
    have e1 := M.toExtMetric.internal_weighted _ hGx (fun _ => Real.exp_pos _)
      (coordEquiv p.d ⁻¹' V.openSet) ⟨x', hx'⟩ ⟨y', hy'⟩
    change (M.toExtMetric.weighted _ hGx _).internal _ (⟨x', hx'⟩, ⟨y', hy'⟩) = _
    rw [e1, hw', hM]
    unfold DfinA
    rw [weightedDistOn_toFin, hB]
    have e2 := (ρr.limit hd).internal_weighted w (hwc.comp hval) hwpos V.openSet
      ⟨coordEquiv p.d x', hx'⟩ ⟨coordEquiv p.d y', hy'⟩
    rw [hfdef, e2]
  -- left-hand side
  have hL : envArr (blockArrayA g a V ((SrcCouplingA.annulusBlocksA C hε hg).Y a x)) x' y' =
      rationalEnvelope V.openSet f (⟨coordEquiv p.d x', hx'⟩, ⟨coordEquiv p.d y', hy'⟩) := by
    refine envArr_eq_rationalEnvelope V.isOpen f _ (fun pq hp hq => ?_) x' y' hx' hy'
    rw [blockArray_eqA C hε hg a V hV x pq]
    have ht := hfa s V (polyBound V) (polyBound_spec V) pq hp hq
    unfold fineArrayLimA
    rw [ht.liminf_eq, hB]
    exact ((ρr.limit hd).internal_weighted w (hwc.comp hval) hwpos V.openSet
      ⟨_, hp⟩ ⟨_, hq⟩).symm
  rw [hL, hR]
  exact (bridged_weighted_intrinsic_eq_rationalEnvelope hd3 ρr w hwc hwpos V.isOpen _).symm

end Coupling

end PositiveQMetric.Bridges

