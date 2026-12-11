import PositiveQMetric.S11.NoiseKeeping
import PositiveQMetric.S12.FineConditionalIndependence
import PositiveQMetric.S12.BridgedLFPPProbability

/-!
# SV-12.17's finite-stage products on the noise-keeping coupling

Proposition 12.17, paper pp. 49–50, text lines 2621–2657 (SV-12.16 → SV-12.17). At a finite stage,
finitely many working buffers carry fine blocks `(W|A_i, fine coordinates)`. These are independent
of one another and of the complementary noise `W|A_0` before the limit. The limiting stage codes are
noise-measurable transforms `Φ_i(noise, Y_i)` of their own fine-block limits (SV-12.13 weighted
buffered reconstruction and SV-12.10 restoration of the smooth coarse correction). The stage codes
are then conditionally independent given the noise.

S12's `stage_iCondIndepFun_of_fine_blocks` proves this abstractly. It takes:
* a prelimit probability space with block independence at every index;
* a limiting space that is **standard Borel**;
* convergence of the joint laws of (block noise, fine coordinates, complementary noise) to the
  limiting law;
* the identification of the limiting codes.

On the noise-keeping coupling (`NoiseKeeping.lean`), two of these hold automatically:
* the limiting space is the canonical standard Borel space;
* joint-law convergence follows, because the coupling preserves the model's joint law at every index
  and converges almost surely.

So `stage_iCondIndepFun_noiseCoupling` asks only for:
* the prelimit block independence on the noise model, from some cutoff index on;
* the identification of the limiting stage codes.

`prelimit_block_independence` derives the prelimit block independence from block measurability.
The condition is that each block is measurable in its own σ-field, where the σ-fields
(for example S12's `noiseBlockSigma` of the fine footprints and of the complement,
`iIndep_fineBlockSigma`) are independent.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
  {N : S11NoiseModel p}

/-- **Prelimit block independence from block σ-fields.** If the σ-fields `σ (some i)` (blocks) and
`σ none` (complement) are independent, each block `f i` is `σ (some i)`-measurable and `g` is
`σ none`-measurable, then the blocks are mutually independent and jointly independent of `g`. -/
theorem prelimit_block_independence {Ω ι Cs : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {B : ι → Type*} [∀ i, MeasurableSpace (B i)] [MeasurableSpace Cs]
    (σ : Option ι → MeasurableSpace Ω) (hσle : ∀ j, σ j ≤ mΩ) (hσ : iIndep σ μ)
    (f : ∀ i, Ω → B i) (hf : ∀ i, Measurable[σ (some i)] (f i))
    (g : Ω → Cs) (hg : Measurable[σ none] g) :
    iIndepFun f μ ∧ IndepFun (fun ω i => f i ω) g μ := by
  constructor
  · rw [iIndepFun_iff_iIndep (fun i => inferInstance)]
    have h1 : iIndep (fun i : ι => σ (some i)) μ := hσ.precomp (Option.some_injective ι)
    rw [iIndep_iff] at h1 ⊢
    intro s g hg
    exact h1 s fun i hi => (hf i).comap_le _ (hg i hi)
  · rw [IndepFun_iff_Indep]
    have hind := indep_iSup_of_disjoint hσle hσ
      (S := range some) (T := {none}) (by
        rw [Set.disjoint_singleton_right]
        rintro ⟨i, hi⟩
        exact Option.some_ne_none i hi)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
    · calc MeasurableSpace.comap g inferInstance ≤ σ none := hg.comap_le
        _ ≤ ⨆ i ∈ ({none} : Set (Option ι)), σ i := le_iSup₂_of_le none rfl le_rfl
    · have hm : Measurable[⨆ i ∈ range (some : ι → Option ι), σ i] (fun ω i => f i ω) := by
        let _ : MeasurableSpace Ω := ⨆ i ∈ range (some : ι → Option ι), σ i
        refine measurable_pi_iff.mpr fun i => ?_
        exact (hf i).mono (le_iSup₂_of_le (some i) ⟨i, rfl⟩ le_rfl) le_rfl
      exact hm.comap_le

/-- **SV-12.17's finite stage on the noise-keeping coupling.** Fix finitely many blocks. Their
prelimit block noise is `bx i` of the noise coordinates, their fine coordinates are `bf i` of the
fine-block coordinates, and the complementary noise is `x0` of the noise coordinates. Suppose the
blocks are independent of one another and of the complement on the noise model from cutoff `N0` on,
and the limiting stage codes are a.s. noise-measurable transforms `Φ_i` of their own fine-block
limits. Then the stage codes are conditionally independent given the limiting noise. -/
theorem stage_iCondIndepFun_noiseCoupling (C : S11LFPPNoiseCoupling p ε I2 I8 N)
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

/-! ### One conditioning σ-field for every stage: the limiting noise -/

/-- Conditional expectations agree when the conditioning σ-field is enlarged by null sets only. -/
theorem condExp_ae_eq_of_le_ae {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ)
    (hnull : ∀ s, MeasurableSet[m₂] s → ∃ t, MeasurableSet[m₁] t ∧ s =ᵐ[μ] t)
    {f : Ω → ℝ} (hf : Integrable f μ) : μ[f | m₂] =ᵐ[μ] μ[f | m₁] := by
  have h1 : m₁ ≤ mΩ := h12.trans h2
  refine (ae_eq_condExp_of_forall_setIntegral_eq h2 hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨t, ht, hst⟩ := hnull s hs
    rw [setIntegral_congr_set hst, setIntegral_congr_set hst, setIntegral_condExp h1 hf ht]
  · exact (stronglyMeasurable_condExp.mono h12).aestronglyMeasurable

/-- **Conditional independence passes to a conditioning σ-field that differs by null sets.** -/
theorem iCondIndepFun_of_le_ae {Ω ι : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω → β i} (hf : ∀ i, Measurable (f i))
    (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ)
    (hnull : ∀ s, MeasurableSet[m₂] s → ∃ t, MeasurableSet[m₁] t ∧ s =ᵐ[μ] t)
    (h : iCondIndepFun m₁ (h12.trans h2) f μ) : iCondIndepFun m₂ h2 f μ := by
  rw [iCondIndepFun_iff m₁ (h12.trans h2) _ _ hf μ] at h
  rw [iCondIndepFun_iff m₂ h2 _ _ hf μ]
  intro s g hg
  have hgm : ∀ i ∈ s, MeasurableSet (g i) := fun i hi => (hf i).comap_le _ (hg i hi)
  have hint : ∀ t : Set Ω, MeasurableSet t → Integrable (t.indicator fun _ => (1 : ℝ)) μ :=
    fun t ht => (integrable_const 1).indicator ht
  have hI : MeasurableSet (⋂ i ∈ s, g i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi => hgm i hi
  have e1 := condExp_ae_eq_of_le_ae h12 h2 hnull (hint _ hI)
  have e2 : ∀ᵐ ω ∂μ, ∀ i ∈ s, (μ[(g i).indicator fun _ => (1 : ℝ) | m₂]) ω =
      (μ[(g i).indicator fun _ => (1 : ℝ) | m₁]) ω :=
    (eventually_all_finset s).mpr fun i hi => condExp_ae_eq_of_le_ae h12 h2 hnull (hint _ (hgm i hi))
  filter_upwards [e1, h s hg, e2] with ω h1 h2' h3
  rw [h1, h2', Finset.prod_apply, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i hi => (h3 i hi).symm

/-- **SV-12.17's finite stage given the limiting noise.** As `stage_iCondIndepFun_noiseCoupling`,
with the conditioning σ-field generated by ALL the limiting noise coordinates (one σ-field for every
stage, as `lfpp_intrinsic_iCondIndepFun`'s `hstage` requires). The extra hypothesis `hrel` says that
on the noise model the noise coordinates are almost surely a measurable function `G` of the stage's
block and complementary noise. For white noise this holds when the coordinates are closed under
restriction to the footprints (`W(e) = Σ_i W(e 1_{A_i}) + W(e 1_{A_0})`). -/
theorem stage_iCondIndepFun_noiseLim (C : S11LFPPNoiseCoupling p ε I2 I8 N)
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
  have hstage := stage_iCondIndepFun_noiseCoupling C bx hbx bf hbf x0 hx0 N0 hindn hind₀n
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

/-- **SV-12.17 for the actual LFPP limit on the noise-keeping coupling.** On the projection of the
noise-keeping coupling, PR-SV-12's `lfpp_intrinsic_iCondIndepFun` holds with conditioning on the
limiting noise. The standard Borel hypothesis is discharged. The remaining `hstage` is supplied stage
by stage by `stage_iCondIndepFun_noiseLim`. -/
theorem lfpp_intrinsic_iCondIndepFun_noise (C : S11LFPPNoiseCoupling p ε I2 I8 N)
    (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11PointMomentLFPP p)
    {ι : Type*} (U : ι → Set (Space p.d)) (V : ι → ℕ → Set (Space p.d))
    (hVopen : ∀ i k, IsOpen (V i k)) (hVb : ∀ i k, Bornology.IsBounded (V i k))
    (hVmono : ∀ i, Monotone (V i)) (hVU : ∀ i, ⋃ k, V i k = U i)
    (hstage : ∀ k, iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (V i k)) C.P) :
    iCondIndepFun (MeasurableSpace.comap C.noiseLim inferInstance)
      C.measurable_noiseLim.comap_le
      (fun i x => S12.Backward.intrinsicRationalArray
        (C.toPairing.base.lfppBorelMetric x).toExtMetric (U i)) C.P :=
  @lfpp_intrinsic_iCondIndepFun p ε I2 I8 C.toPairing.base (C.standardBorel_toPairing) hQ hε I1 I2c I3
    ι U V hVopen hVb hVmono hVU _ C.measurable_noiseLim.comap_le hstage

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.prelimit_block_independence
#print axioms PositiveQMetric.S11.stage_iCondIndepFun_noiseCoupling
#print axioms PositiveQMetric.S11.condExp_ae_eq_of_le_ae
#print axioms PositiveQMetric.S11.iCondIndepFun_of_le_ae
#print axioms PositiveQMetric.S11.stage_iCondIndepFun_noiseLim
#print axioms PositiveQMetric.S11.lfpp_intrinsic_iCondIndepFun_noise
