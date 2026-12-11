import PositiveQMetric.S11.NoiseKeepingStage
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
import PositiveQMetric.A112.S12.BridgedLFPP
import PositiveQMetric.A112.S12.BridgedLFPPProbability

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.NoiseKeepingStage` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112A p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- **SV-12.17's finite stage on the noise-keeping coupling.** Fix finitely many blocks. Their
prelimit block noise is `bx i` of the noise coordinates, their fine coordinates are `bf i` of the
fine-block coordinates, and the complementary noise is `x0` of the noise coordinates. Suppose the
blocks are independent of one another and of the complement on the noise model from cutoff `N0` on,
and the limiting stage codes are a.s. noise-measurable transforms `Φ_i` of their own fine-block
limits. Then the stage codes are conditionally independent given the limiting noise. -/
theorem stage_iCondIndepFun_noiseCouplingA (C : S11LFPPNoiseCouplingA p ε I2 I8 N)
    {ι Cs : Type*} [Fintype ι] {S T Zc : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    [∀ i, SecondCountableTopology (S i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (S i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    [∀ i, SecondCountableTopology (T i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [∀ i, MeasurableSpace (Zc i)] [∀ i, StandardBorelSpace (Zc i)] [∀ i, Nonempty (Zc i)]
    [TopologicalSpace Cs] [MeasurableSpace Cs] [BorelSpace Cs] [SecondCountableTopology Cs]
    [TopologicalSpace.PseudoMetrizableSpace Cs]
    (bx : ∀ i, (ℕ → ℝ) → S i) (hbx : ∀ i, Continuous (bx i))
    (bf : ∀ i, (N.J → ℝ≥0∞) → T i) (hbf : ∀ i, Continuous (bf i))
    (x0 : (ℕ → ℝ) → Cs) (hx0 : Continuous x0) (N0 : ℕ)
    (hindn : ∀ n, N0 ≤ n → iIndepFun (fun i ω => (bx i (fun j => N.noise j ω),
      bf i (fun j => N.fine n j ω))) N.PW)
    (hind₀n : ∀ n, N0 ≤ n → IndepFun (fun ω i => (bx i (fun j => N.noise j ω),
      bf i (fun j => N.fine n j ω))) (fun ω => x0 (fun j => N.noise j ω)) N.PW)
    (Φ : ∀ i, (((∀ i, S i) × Cs) × T i) → Zc i) (hΦ : ∀ i, Measurable (Φ i))
    (code : ∀ i, S11NSpace p.d I8.Core N.J → Zc i)
    (hcode : ∀ i, code i =ᵐ[C.P] fun x =>
      Φ i (((fun i => bx i (C.noiseLim x)), x0 (C.noiseLim x)), bf i (C.fineLim x))) :
    iCondIndepFun (MeasurableSpace.comap
        (fun x => ((fun i => bx i (C.noiseLim x)), x0 (C.noiseLim x))) inferInstance)
      ((Measurable.of_eval fun i => (hbx i).measurable.comp C.measurable_noiseLim).prodMk
        (hx0.measurable.comp C.measurable_noiseLim)).comap_le code C.P := by
  -- The map from an array to (blocks, complement).
  let G : S11NArray p.d I8.Core N.J → (∀ i, S i × T i) × Cs := fun y =>
    ((fun i => (bx i y.noise, bf i y.fine)), x0 y.noise)
  have hGc : Continuous G :=
    (continuous_pi fun i => ((hbx i).comp (continuous_S11NArray_noise _ _ _)).prodMk
      ((hbf i).comp (continuous_S11NArray_fine _ _ _))).prodMk
      (hx0.comp (continuous_S11NArray_noise _ _ _))
  have hGm : Measurable G :=
    (measurable_pi_iff.mpr fun i => ((hbx i).measurable.comp
      (measurable_S11NArray_noise _ _ _)).prodMk
      ((hbf i).measurable.comp (measurable_S11NArray_fine _ _ _))).prodMk
      (hx0.measurable.comp (measurable_S11NArray_noise _ _ _))
  have hN0 (n : ℕ) : N0 ≤ C.φ (n + N0) := le_trans (Nat.le_add_left N0 n) (C.mono.id_le _)
  -- Laws along the coupling and in the limit.
  let νn : ℕ → ProbabilityMeasure ((∀ i, S i × T i) × Cs) := fun n =>
    ⟨C.P.map fun x => G (x.1 (n + N0)), inferInstance⟩
  let ν : ProbabilityMeasure ((∀ i, S i × T i) × Cs) := ⟨C.P.map fun x => G x.2, inferInstance⟩
  have hν : Tendsto νn atTop (𝓝 ν) := by
    have h := (tendstoInDistribution_of_ae_tendsto (μ' := C.P)
      (X := fun n (x : S11NSpace p.d I8.Core N.J) => G (x.1 (n + N0)))
      (Z := fun x => G x.2)
      (fun n => (hGm.comp ((measurable_pi_apply (n + N0)).comp measurable_fst)).aemeasurable)
      (hGm.comp measurable_snd).aemeasurable
      (C.conv.mono fun x hx => (hGc.tendsto _).comp
        (hx.comp (tendsto_add_atTop_nat N0)))).tendsto
    exact h
  have hlawn (n : ℕ) : (νn n : Measure ((∀ i, S i × T i) × Cs)) =
      N.PW.map (fun ω => ((fun i => (bx i (fun j => N.noise j ω),
        bf i (fun j => N.fine (C.φ (n + N0)) j ω))), x0 (fun j => N.noise j ω))) :=
    C.map_law (n + N0) hGm
  have hlaw : (ν : Measure ((∀ i, S i × T i) × Cs)) =
      C.P.map (fun x => ((fun i => (bx i (C.noiseLim x), bf i (C.fineLim x))),
        x0 (C.noiseLim x))) := rfl
  exact stage_iCondIndepFun_of_fine_blocks N.PW C.P
    (Xn := fun _ i ω => bx i (fun j => N.noise j ω))
    (Yn := fun n i ω => bf i (fun j => N.fine (C.φ (n + N0)) j ω))
    (X₀n := fun _ ω => x0 (fun j => N.noise j ω))
    (fun _ i => (hbx i).measurable.comp (measurable_pi_iff.mpr N.measurable_noise))
    (fun n i => (hbf i).measurable.comp
      (measurable_pi_iff.mpr fun j => N.measurable_fine (C.φ (n + N0)) j))
    (fun _ => hx0.measurable.comp (measurable_pi_iff.mpr N.measurable_noise))
    (fun n => hindn _ (hN0 n)) (fun n => hind₀n _ (hN0 n))
    (X := fun i x => bx i (C.noiseLim x)) (Y := fun i x => bf i (C.fineLim x))
    (X₀ := fun x => x0 (C.noiseLim x))
    (fun i => (hbx i).measurable.comp C.measurable_noiseLim)
    (fun i => (hbf i).measurable.comp C.measurable_fineLim)
    (hx0.measurable.comp C.measurable_noiseLim) hlawn hlaw hν Φ hΦ code hcode _ _ rfl

/-- **SV-12.17's finite stage given the limiting noise.** As `stage_iCondIndepFun_noiseCouplingA`,
with the conditioning σ-field generated by ALL the limiting noise coordinates (one σ-field for every
stage, as `lfpp_intrinsic_iCondIndepFun`'s `hstage` requires). The extra hypothesis `hrel` says that
on the noise model the noise coordinates are almost surely a measurable function `G` of the stage's
block and complementary noise. For white noise this holds when the coordinates are closed under
restriction to the footprints (`W(e) = Σ_i W(e 1_{A_i}) + W(e 1_{A_0})`). -/
theorem stage_iCondIndepFun_noiseLimA (C : S11LFPPNoiseCouplingA p ε I2 I8 N)
    {ι Cs : Type*} [Fintype ι] {S T Zc : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    [∀ i, SecondCountableTopology (S i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (S i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    [∀ i, SecondCountableTopology (T i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [∀ i, MeasurableSpace (Zc i)] [∀ i, StandardBorelSpace (Zc i)] [∀ i, Nonempty (Zc i)]
    [TopologicalSpace Cs] [MeasurableSpace Cs] [BorelSpace Cs] [SecondCountableTopology Cs]
    [TopologicalSpace.PseudoMetrizableSpace Cs]
    (bx : ∀ i, (ℕ → ℝ) → S i) (hbx : ∀ i, Continuous (bx i))
    (bf : ∀ i, (N.J → ℝ≥0∞) → T i) (hbf : ∀ i, Continuous (bf i))
    (x0 : (ℕ → ℝ) → Cs) (hx0 : Continuous x0) (N0 : ℕ)
    (hindn : ∀ n, N0 ≤ n → iIndepFun (fun i ω => (bx i (fun j => N.noise j ω),
      bf i (fun j => N.fine n j ω))) N.PW)
    (hind₀n : ∀ n, N0 ≤ n → IndepFun (fun ω i => (bx i (fun j => N.noise j ω),
      bf i (fun j => N.fine n j ω))) (fun ω => x0 (fun j => N.noise j ω)) N.PW)
    (G : ((∀ i, S i) × Cs) → ℕ → ℝ) (hG : Measurable G)
    (hrel : ∀ᵐ ω ∂N.PW, (fun j => N.noise j ω) =
      G ((fun i => bx i (fun j => N.noise j ω)), x0 (fun j => N.noise j ω)))
    (Φ : ∀ i, (((∀ i, S i) × Cs) × T i) → Zc i) (hΦ : ∀ i, Measurable (Φ i))
    (code : ∀ i, S11NSpace p.d I8.Core N.J → Zc i) (hcodem : ∀ i, Measurable (code i))
    (hcode : ∀ i, code i =ᵐ[C.P] fun x =>
      Φ i (((fun i => bx i (C.noiseLim x)), x0 (C.noiseLim x)), bf i (C.fineLim x))) :
    iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le code C.P := by
  let H : (ℕ → ℝ) → (∀ i, S i) × Cs := fun y => ((fun i => bx i y), x0 y)
  have hH : Measurable H :=
    (Measurable.of_eval fun i => (hbx i).measurable).prodMk hx0.measurable
  have hstage := stage_iCondIndepFun_noiseCouplingA C bx hbx bf hbf x0 hx0 N0 hindn hind₀n
    Φ hΦ code hcode
  -- The stage σ-field is inside σ(noise).
  have h12 : MeasurableSpace.comap (fun x => ((fun i => bx i (C.noiseLim x)), x0 (C.noiseLim x)))
      inferInstance ≤ MeasurableSpace.comap C.noiseLim inferInstance :=
    (hH.comp (comap_measurable C.noiseLim)).comap_le
  -- The limiting noise is a.s. a function of the stage's block and complementary noise.
  have hlawN : C.P.map C.noiseLim = N.PW.map fun ω j => N.noise j ω := by
    have h := C.noiseLim_field_law
    have h' := congrArg (Measure.map Prod.fst) h
    rwa [Measure.map_map measurable_fst (C.measurable_noiseLim.prodMk
        C.toPairing.base.measurable_hlim),
      Measure.map_map measurable_fst ((measurable_pi_iff.mpr N.measurable_noise).prodMk
        N.measurable_field)] at h'
  have hrelset : MeasurableSet {y : ℕ → ℝ | y = G (H y)} :=
    measurableSet_eq_fun measurable_id (hG.comp hH)
  have hrelLim : ∀ᵐ x ∂C.P, C.noiseLim x = G (H (C.noiseLim x)) := by
    have h : ∀ᵐ y ∂(C.P.map C.noiseLim), y = G (H y) := by
      rw [hlawN]
      exact (ae_map_iff (measurable_pi_iff.mpr N.measurable_noise).aemeasurable hrelset).mpr hrel
    exact ae_of_ae_map C.measurable_noiseLim.aemeasurable h
  have hnull : ∀ s, MeasurableSet[MeasurableSpace.comap C.noiseLim inferInstance] s →
      ∃ t, MeasurableSet[MeasurableSpace.comap
        (fun x => ((fun i => bx i (C.noiseLim x)), x0 (C.noiseLim x))) inferInstance] t ∧
        s =ᵐ[C.P] t := by
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨(fun x => ((fun i => bx i (C.noiseLim x)), x0 (C.noiseLim x))) ⁻¹' (G ⁻¹' B),
      ⟨G ⁻¹' B, hG hB, rfl⟩, ?_⟩
    filter_upwards [hrelLim] with x hx
    change (C.noiseLim x ∈ B) = (G (H (C.noiseLim x)) ∈ B)
    rw [← hx]
  exact iCondIndepFun_of_le_ae hcodem h12 C.measurable_noiseLim.comap_le hnull hstage

end PositiveQMetric.S11

