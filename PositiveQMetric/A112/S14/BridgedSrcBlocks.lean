import PositiveQMetric.S14.BridgedSrcBlocks
import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.A112.Bridges.IndepAnnulusBlocks
import PositiveQMetric.A112.Bridges.IndepFineIdentify
import PositiveQMetric.A112.Bridges.IndepNoiseInstance
import PositiveQMetric.A112.Bridges.IndepNoiseKeeping
import PositiveQMetric.A112.Interfaces.I09Close
import PositiveQMetric.A112.Interfaces.TransferAssembly
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.A112.Interfaces.TransferProjection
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

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S14.BridgedSrcBlocks` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)

variable (d : ℕ) [NeZero d]

section Replica

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

/-- **Named input (INDEP-1 finding F9): Proposition 12.17's complete blocks on the coupling.**
For every finite family of rational annuli with pairwise disjoint footprints there are local
noise coordinates `X i` (functions of the limiting noise) and complementary noise `X₀`, from which
the limiting noise is recovered, such that the complete blocks `(X i (W), Y i)` (with `Y i` the
annulus' limiting fine block, `SrcCouplingA.annulusBlocksA`) are mutually independent and jointly
independent of `X₀ (W)`. -/
def SrcCompleteBlocksInputA (C : SrcCouplingA p ε I2 I8) (hε : Tendsto ε atTop smallScales)
    {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) : Prop :=
  ∀ {n : ℕ} (κ : Fin n → RatAnnulus p.d),
    Pairwise (fun i j => Disjoint
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ i).center (κ i).radius)
      (e24Footprint (e24WorkRegion p.d) (1 / 64) (κ j).center (κ j).radius)) →
    ∃ (X : Fin n → (ℕ → ℝ) → ℝ) (X₀ : (ℕ → ℝ) → ℝ) (Ψ : (Fin n → ℝ) × ℝ → (ℕ → ℝ)),
      (∀ i, Measurable (X i)) ∧ Measurable X₀ ∧ Measurable Ψ ∧
      (∀ᵐ s ∂C.P, Ψ ((fun i => X i (C.noiseLim s)), X₀ (C.noiseLim s)) = C.noiseLim s) ∧
      iIndepFun (fun i s => (X i (C.noiseLim s), (SrcCouplingA.annulusBlocksA C hε hg).Y (κ i) s))
        C.P ∧
      IndepFun (fun s => ((fun i => X i (C.noiseLim s)),
        (fun i => (SrcCouplingA.annulusBlocksA C hε hg).Y (κ i) s))) (fun s => X₀ (C.noiseLim s)) C.P

/-- The shared coarse correction at the annulus scale `2^{-(radIdx r + g)}`, read off the
retained noise coordinates `w`. -/
def sharedCoarseA (g : ℕ) (r : ℝ) (w : ℕ → ℝ) (y : Fin p.d → ℝ) : ℝ :=
  coarseDec p.d (encPart p.d (radIdx r + g) w) (coordEquiv p.d y)

theorem continuous_sharedCoarseA (g : ℕ) (r : ℝ) (w : ℕ → ℝ) :
    Continuous (sharedCoarseA (p := p) g r w) :=
  (coarseDec p.d (encPart p.d (radIdx r + g) w)).continuous.comp (continuous_coordEquiv p.d)

theorem measurable_sharedCoarseA (g : ℕ) (r : ℝ) (y : Fin p.d → ℝ) :
    Measurable fun w => sharedCoarseA (p := p) g r w y :=
  (ContinuousMap.measurable_eval _).comp
    ((measurable_coarseDec).comp (continuous_encPart p.d _).measurable)

/-- **`ArrayBlocks` for the two conditional replicas** of a source-model coupling: the block of
a rational annulus interleaves the two samples' fine blocks; the coarse field deleted is the
shared limiting noise's coarse correction at the annulus scale. -/
def replicaArrayBlocksA (C : SrcCouplingA p ε I2 I8) (hε : Tendsto ε atTop smallScales)
    {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {k₀ : ℕ}
    (hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x)
    (hF9 : SrcCompleteBlocksInputA C hε hg)
    (D E : (ℕ → ℝ) × (S11NSpace p.d I8.Core (FIdx p.d) × S11NSpace p.d I8.Core (FIdx p.d)) →
      LSCMetric (Fin p.d → ℝ))
    (hD : ∀ᵐ x ∂S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernelA C), D x = DfinA C x.2.1)
    (hE : ∀ᵐ x ∂S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernelA C), E x = DfinA C x.2.2)
    (G : ℝ → (ℕ → ℝ) × (S11NSpace p.d I8.Core (FIdx p.d) × S11NSpace p.d I8.Core (FIdx p.d)) →
      (Fin p.d → ℝ) → ℝ)
    (hGa : ∀ (a : RatAnnulus p.d) x, G a.radius x = sharedCoarseA g a.radius x.1)
    (hGD : ∀ r x, Continuous ((fun y => Real.exp (-p.ξ.1 * G r x y)) ∘ (D x).toExtMetric.val))
    (hGE : ∀ r x, Continuous ((fun y => Real.exp (-p.ξ.1 * G r x y)) ∘ (E x).toExtMetric.val)) :
    ArrayBlocks (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernelA C))
      (fun a x => (D x).toExtMetric.weighted _ (hGD a.radius x) (fun _ => Real.exp_pos _))
      (fun a x => (E x).toExtMetric.weighted _ (hGE a.radius x) (fun _ => Real.exp_pos _))
      (e24WorkRegion p.d) (1 / 64) where
  blocks :=
    { Yn := fun _ a x => interleave ((SrcCouplingA.annulusBlocksA C hε hg).Y a x.2.1)
        ((SrcCouplingA.annulusBlocksA C hε hg).Y a x.2.2)
      Y := fun a x => interleave ((SrcCouplingA.annulusBlocksA C hε hg).Y a x.2.1)
        ((SrcCouplingA.annulusBlocksA C hε hg).Y a x.2.2)
      measurable_Yn := fun a => Eventually.of_forall fun _ => measurable_interleave.comp
        ((((SrcCouplingA.annulusBlocksA C hε hg).measurable_Y a).comp
          (measurable_fst.comp measurable_snd)).prodMk
          (((SrcCouplingA.annulusBlocksA C hε hg).measurable_Y a).comp
            (measurable_snd.comp measurable_snd)))
      measurable_Y := fun a => measurable_interleave.comp
        ((((SrcCouplingA.annulusBlocksA C hε hg).measurable_Y a).comp
          (measurable_fst.comp measurable_snd)).prodMk
          (((SrcCouplingA.annulusBlocksA C hε hg).measurable_Y a).comp
            (measurable_snd.comp measurable_snd)))
      tendsto := fun a => ae_of_all _ fun _ => tendsto_const_nhds
      indep := fun N κ hdisj => Eventually.of_forall fun _ => by
        obtain ⟨X, X₀, Ψ, hX, hX₀, hΨ, hΨN, hind, hind₀⟩ := hF9 κ hdisj
        have := i09_nonempty_spaceA C
        have hrep := replica_iIndepFun_blocks C.P C.measurable_noiseLim hX hX₀ hΨ hΨN
          (fun j => (SrcCouplingA.annulusBlocksA C hε hg).measurable_Y (κ j)) hind hind₀
        exact hrep.comp (fun _ t => interleave t.2.1 t.2.2)
          (fun _ => measurable_interleave.comp measurable_snd) }
  U0 a := coordEquiv p.d ⁻¹' (U0SA a).openSet
  Uj a j := coordEquiv p.d ⁻¹' (UjSA a j).openSet
  band_sub a := fun y hy => bandS_subset_U0SA a ⟨y, hy, rfl⟩
  U0_sub a := fun y hy => coordEquiv_mem_annRegion.mp (polycube_subset_annRegionA a _ hy)
  K_sub a j := fun y hy => exS_subset_UjSA a j ⟨y, hy, rfl⟩
  Uj_sub a j := fun y hy => coordEquiv_mem_annRegion.mp (polycube_subset_annRegionA a _ hy)
  ΦD0 a c := blockArrayA g a (U0SA a) (evenPart c)
  ΦE0 a c := blockArrayA g a (U0SA a) (oddPart c)
  ΦE a j c := blockArrayA g a (UjSA a j) (oddPart c)
  meas_ΦD0 a := (measurable_blockArrayA g a _).comp measurable_evenPart
  meas_ΦE0 a := (measurable_blockArrayA g a _).comp measurable_oddPart
  meas_ΦE a j := (measurable_blockArrayA g a _).comp measurable_oddPart
  ident a := by
    have hN := C.measurable_noiseLim
    have := i09_nonempty_spaceA C
    have hfa := PositiveQMetric.Bridges.SrcCouplingA.ae_fineArrayA C hε k₀ hgood
    filter_upwards [replica_ae_one C.P hN hgood, replica_ae_two C.P hN hgood,
      replica_ae_one C.P hN hfa, replica_ae_two C.P hN hfa, hD, hE,
      replica_ae_noise_one C.P hN, replica_ae_noise_two C.P hN] with
      x hx1 hx2 hfa1 hfa2 hDx hEx hn1 hn2
    have hw1 : (fun y => Real.exp (-p.ξ.1 * G a.radius x y)) =
        fun y => Real.exp (-p.ξ.1 * GfinA C g a.radius x.2.1 y) := by
      funext y
      rw [hGa a x]
      simp only [sharedCoarseA, GfinA, SrcCouplingA.GlimA, hn1]
    have hw2 : (fun y => Real.exp (-p.ξ.1 * G a.radius x y)) =
        fun y => Real.exp (-p.ξ.1 * GfinA C g a.radius x.2.2 y) := by
      funext y
      rw [hGa a x]
      simp only [sharedCoarseA, GfinA, SrcCouplingA.GlimA, hn2]
    have hG1 : Continuous ((fun y => Real.exp (-p.ξ.1 * GfinA C g a.radius x.2.1 y)) ∘
        (D x).toExtMetric.val) := hw1 ▸ hGD a.radius x
    have hG2 : Continuous ((fun y => Real.exp (-p.ξ.1 * GfinA C g a.radius x.2.2 y)) ∘
        (E x).toExtMetric.val) := hw2 ▸ hGE a.radius x
    have e1 := weighted_congr_w (D x).toExtMetric hw1 (hGD a.radius x) hG1
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    have e2 := weighted_congr_w (E x).toExtMetric hw2 (hGE a.radius x) hG2
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    have key1 := fun (V : RationalPolycube p.d) (hV : V.openSet ⊆ annRegion a) =>
      blockArray_identA C hε hg x.2.1 hx1 hfa1 (D x) hDx a hG1 V hV
    have key2 := fun (V : RationalPolycube p.d) (hV : V.openSet ⊆ annRegion a) =>
      blockArray_identA C hε hg x.2.2 hx2 hfa2 (E x) hEx a hG2 V hV
    refine ⟨fun x' hx' y' hy' => ?_, fun x' hx' y' hy' => ?_, fun j x' hx' y' hy' => ?_⟩
    · rw [evenPart_interleave, e1]
      exact key1 _ (polycube_subset_annRegionA a _) x' y' hx' hy'
    · rw [oddPart_interleave, e2]
      exact key2 _ (polycube_subset_annRegionA a _) x' y' hx' hy'
    · rw [oddPart_interleave, e2]
      exact key2 _ (polycube_subset_annRegionA a _) x' y' hx' hy'

end Replica

end PositiveQMetric.S14

