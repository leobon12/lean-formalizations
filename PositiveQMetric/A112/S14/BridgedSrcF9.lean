import PositiveQMetric.S14.BridgedSrcF9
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
import PositiveQMetric.A112.S14.BridgedSrcBlocks
import PositiveQMetric.A112.S14.BridgedSrcReplica
import PositiveQMetric.A112.S15.BridgedNoiseKernel

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S14.BridgedSrcF9` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (wnsComplete)

section Model

variable (d : ℕ) [NeZero d]

end Model

section Regions

variable {p : Parameters}

end Regions

section Blocks

variable {p : Parameters} {ε : ℕ → Scale}

end Blocks

section Coupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}

/-- **INDEP-1's finding F9 discharged**: Proposition 12.17's complete multi-scale blocks hold on
every noise-keeping coupling of the source model. -/
theorem srcCompleteBlocksInput_holdsA (C : SrcCouplingA p ε I2 I8)
    (hε : Tendsto ε atTop smallScales) {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) :
    SrcCompleteBlocksInputA C hε hg := by
  intro n κ hdisj
  classical
  -- cutoff margins
  obtain ⟨Rρ, hRρ⟩ := exists_mollifier_radius p.ρ
  set Rρ' := max Rρ 0 with hRρ'def
  have hRρ' : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ' :=
    fun z hz => (hRρ z hz).trans (le_max_left _ _)
  have hε0 : Tendsto (fun m => (ε m).1 * Rρ') atTop (𝓝 0) := by
    have := (tendsto_comap_iff.mp hε).mul_const Rρ'
    simpa using this
  have hsmall : ∀ᶠ m in atTop, ∀ i, (ε m).1 * Rρ' < ((κ i).radius : ℝ) / 8 :=
    eventually_all.mpr fun i => hε0.eventually (gt_mem_nhds (by
      have := (κ i).radius.2; positivity))
  -- laws of the prelimit noise
  have hlawk : ∀ k, C.P.map (C.noisek k) = C.P.map C.noiseLim := by
    intro k
    have h1 := congrArg (Measure.map Prod.fst) (C.joint_law k)
    rw [Measure.map_map measurable_fst ((C.measurable_noisek k).prodMk
        ((C.measurable_finek k).prodMk (C.toPairing.base.measurable_hk k))),
      Measure.map_map measurable_fst ((measurable_pi_iff.mpr (srcModel p ε).measurable_noise).prodMk
        ((measurable_pi_iff.mpr fun j => (srcModel p ε).measurable_fine _ j).prodMk
          (srcModel p ε).measurable_field))] at h1
    rw [C.noiseLim_law]
    exact h1
  have hlaw2 : ∀ k, C.P.map (fun x => (C.noisek k x, C.finek k x)) =
      srcP.map (fun ω => ((fun j => srcNoise p.d j ω), fun jj => srcFineVal p ε (C.φ k) jj ω)) := by
    intro k
    have hproj : Measurable fun t : (ℕ → ℝ) × ((srcModel p ε).J → ℝ≥0∞) × Distribution p.d =>
        (t.1, t.2.1) := by fun_prop
    have hJ : Measurable fun x => (C.noisek k x, C.finek k x, C.toPairing.base.hk k x) :=
      (C.measurable_noisek k).prodMk ((C.measurable_finek k).prodMk (C.toPairing.base.measurable_hk k))
    have hM : Measurable fun ω => ((fun j => (srcModel p ε).noise j ω),
        (fun j => (srcModel p ε).fine (C.φ k) j ω), (srcModel p ε).field ω) :=
      (measurable_pi_iff.mpr (srcModel p ε).measurable_noise).prodMk
        ((measurable_pi_iff.mpr fun j => (srcModel p ε).measurable_fine _ j).prodMk
          (srcModel p ε).measurable_field)
    calc C.P.map (fun x => (C.noisek k x, C.finek k x))
        = (C.P.map fun x => (C.noisek k x, C.finek k x, C.toPairing.base.hk k x)).map
            (fun t : (ℕ → ℝ) × ((srcModel p ε).J → ℝ≥0∞) × Distribution p.d => (t.1, t.2.1)) := by
          rw [Measure.map_map hproj hJ]; rfl
      _ = ((srcModel p ε).PW.map fun ω => ((fun j => (srcModel p ε).noise j ω),
            (fun j => (srcModel p ε).fine (C.φ k) j ω), (srcModel p ε).field ω)).map
            (fun t : (ℕ → ℝ) × ((srcModel p ε).J → ℝ≥0∞) × Distribution p.d => (t.1, t.2.1)) := by
          rw [C.joint_law k]
      _ = _ := by rw [Measure.map_map hproj hM]; rfl
  -- independence at every index with a small cutoff
  have hindk : ∀ k, (∀ i, (ε (C.φ k)).1 * Rρ' < ((κ i).radius : ℝ) / 8) →
      iIndepFun (fun j x => (famZ g κ j (C.noisek k x), famY g κ j (C.finek k x))) C.P := by
    intro k hk
    exact Bridges.iIndepFun_of_map_eq (X := fun x => (C.noisek k x, C.finek k x))
      (X' := fun ω => ((fun j => srcNoise p.d j ω), fun jj => srcFineVal p ε (C.φ k) jj ω))
      ((C.measurable_noisek k).prodMk (C.measurable_finek k))
      ((measurable_srcNoiseVec p.d).prodMk
        (measurable_pi_iff.mpr fun jj => measurable_srcFineVal p ε _ jj)) (hlaw2 k)
      (fun j t => (famZ g κ j t.1, famY g κ j t.2))
      (fun j => ((measurable_famZ g κ j).comp measurable_fst).prodMk
        ((measurable_famY g κ j).comp measurable_snd))
      (model_blocks_indep g hg κ hdisj hRρ' hk)
  -- the local noise along a subsequence
  have hconvN : ∀ᵐ x ∂C.P, Tendsto (fun k => C.noisek k x) atTop (𝓝 (C.noiseLim x)) :=
    C.ae_tendsto_noise_fine.mono fun x h => h.1
  obtain ⟨ns, hns, hZconv⟩ := exists_subseq_tendsto_ae_comp_of_fixed_law
    (U := C.noisek) (Ulim := C.noiseLim) (fun k => C.measurable_noisek k) C.measurable_noiseLim
    hlawk hconvN (f := fun w (j : Option (Fin n)) => famZ g κ j w)
    (measurable_pi_iff.mpr fun j => measurable_famZ g κ j) (B := Real.pi / 2)
    (fun w => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      rw [Real.norm_eq_abs]; exact abs_realEnc_le _)
  have hB : iIndepFun (fun j x => (famZ g κ j (C.noiseLim x), famY g κ j (C.fineLim x))) C.P := by
    refine iIndepFun_of_ae_tendsto
      (Xn := fun t j x => (famZ g κ j (C.noisek (ns t) x), famY g κ j (C.finek (ns t) x)))
      (fun t j => ((measurable_famZ g κ j).comp (C.measurable_noisek _)).prodMk
        ((measurable_famY g κ j).comp (C.measurable_finek _)))
      (fun j => ((measurable_famZ g κ j).comp C.measurable_noiseLim).prodMk
        ((measurable_famY g κ j).comp C.measurable_fineLim)) ?_ ?_
    · have hφ : Tendsto (fun t => C.φ (ns t)) atTop atTop := (C.mono.comp hns).tendsto_atTop
      filter_upwards [hφ.eventually hsmall] with t ht
      exact hindk (ns t) ht
    · intro j
      filter_upwards [hZconv, C.ae_tendsto_noise_fine] with x hZ hNF
      exact (((continuous_apply j).tendsto _).comp hZ).prodMk_nhds
        (((continuous_famY g κ j).tendsto _).comp (hNF.2.comp hns.tendsto_atTop))
  -- the recovery map
  obtain ⟨G, hG, hrel⟩ := model_noise_rel g hg κ hdisj
  let Ψ : (Fin n → ℝ) × ℝ → (ℕ → ℝ) := fun x => G fun j => Option.elim j x.2 x.1
  have hΨ : Measurable Ψ := by
    refine hG.comp (measurable_pi_iff.mpr fun j => ?_)
    rcases j with _ | i
    · exact measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst
  have hΨZ : ∀ y : ℕ → ℝ, Ψ ((fun i => famZ g κ (some i) y), famZ g κ none y) =
      G fun j => famZ g κ j y := by
    intro y
    simp only [Ψ]
    congr 1
    funext j
    rcases j with _ | i <;> rfl
  refine ⟨fun i => famZ g κ (some i), famZ g κ none, Ψ, fun i => measurable_famZ g κ _,
    measurable_famZ g κ _, hΨ, ?_, ?_, ?_⟩
  · -- noise recovery in the limit
    have hm : Measurable fun y : ℕ → ℝ => Ψ ((fun i => famZ g κ (some i) y), famZ g κ none y) :=
      hΨ.comp ((measurable_pi_iff.mpr fun i => measurable_famZ g κ _).prodMk
        (measurable_famZ g κ _))
    have hR : MeasurableSet
        {y : ℕ → ℝ | Ψ ((fun i => famZ g κ (some i) y), famZ g κ none y) = y} :=
      measurableSet_eq_fun hm measurable_id
    refine C.ae_noiseLim hR ?_
    filter_upwards [hrel] with ω hω
    show Ψ _ = _
    rw [hΨZ]
    exact hω.symm
  · exact hB.precomp (Option.some_injective (Fin n))
  · let S : Finset (Option (Fin n)) := Finset.univ.map ⟨some, Option.some_injective _⟩
    let T : Finset (Option (Fin n)) := {none}
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro j hj hjT
      simp only [S, T, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton,
        Function.Embedding.coeFn_mk] at hj hjT
      obtain ⟨i, rfl⟩ := hj
      exact Option.some_ne_none i hjT
    have hmem : ∀ i : Fin n, some i ∈ S := fun i => by
      simp [S]
    have hmemT : none ∈ T := Finset.mem_singleton_self _
    have hIF := hB.indepFun_finset S T hST fun j =>
      ((measurable_famZ g κ j).comp C.measurable_noiseLim).prodMk
        ((measurable_famY g κ j).comp C.measurable_fineLim)
    let φS : ((i : S) → ℝ × FineBlockCode) → (Fin n → ℝ) × (Fin n → FineBlockCode) :=
      fun v => ((fun i => (v ⟨some i, hmem i⟩).1), fun i => (v ⟨some i, hmem i⟩).2)
    let φT : ((i : T) → ℝ × FineBlockCode) → ℝ := fun v => (v ⟨none, hmemT⟩).1
    have hφS : Measurable φS :=
      (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply _)).prodMk
        (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply _))
    have hφT : Measurable φT := measurable_fst.comp (measurable_pi_apply _)
    exact hIF.comp hφS hφT

end Coupling

section Final

variable {p : Parameters}

/-- The per-coupling inputs that remain after F9: SV-14.2 for the limit metric and SV-14.14 on
rational annuli of the replica space. -/
def I09SrcCouplingInputs'A (p : Parameters) : Prop :=
  ∀ (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) (I2 : S11Prop112A p ε)
    (I8 : S11Prop82 p ε) (C : SrcCouplingA p ε I2 I8),
    S13.SV13_16Input C.P (i09CloseCodeA C) ∧
      FullMixedEventBoundOn RatDyadic (S15.replicaLaw (C.P.map C.noiseLim) (i09CloseKernelA C))
        (fun x => LSCMetric.toFin (i09CloseCodeA C x.2.1))
        (fun x => LSCMetric.toFin (i09CloseCodeA C x.2.2)) (fun _ => 1)

/-- **`I09SrcReplicaInputA`** from XFER-1's bundle and the two remaining per-coupling inputs. -/
theorem i09SrcReplicaInput_of_bridged'A (p : Parameters) [NeZero p.d] (H : XferS11InputsA p)
    (hin : I09SrcCouplingInputs'A p) : S15.I09SrcReplicaInputA p := by
  obtain ⟨g, hg⟩ := exists_src_offset p.d
  intro ε hε I2 I8 C
  obtain ⟨hgerm, hfull⟩ := hin ε hε I2 I8 C
  exact i09ReplicaDenseInput_srcA p.dimension H hε C hg (srcCompleteBlocksInput_holdsA C hε hg)
    hgerm hfull

/-- **Interface I09** from XFER-1's bundle and the two remaining per-coupling inputs. -/
theorem i09_holds_src_bridged'A (p : Parameters) [NeZero p.d] (H : XferS11InputsA p)
    (hin : I09SrcCouplingInputs'A p) : FieldDeterminationStatement p :=
  S15.i09_holds_srcA p H (i09SrcReplicaInput_of_bridged'A p H hin)

end Final

end PositiveQMetric.S14

