import PositiveQMetric.S12.FineLocality
import PositiveQMetric.S12.FineNoiseGeometry
import PositiveQMetric.S12.FineNoiseCoordinates
import PositiveQMetric.S12.FineBlockLimits
import PositiveQMetric.S12.ConditionalBlocks
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import HigherDimLQGMetric.WNSplit.Sigma

/-!
# SV-12.16: fine-buffer blocks, their independence and local conditional kernels

Proposition 12.17, paper pp. 49–50, text lines 2621–2657: "First fix finitely
many compact inner buffers `V_i ⊂ U_i` with positive pairwise separation.
Choose a deterministic scale `s > 0` so small that the spatial white-noise
footprints `A_i = {(y,t) : 0 < t < s, dist(y, V_i) < R_K s + δ}` are disjoint,
with a positive extra margin δ. For sufficiently small convolution cutoffs the
fine field `H_(0,s) ∗ ρ_ε` on `V_i` depends only on `W|A_i`. ... Before taking
limits the complete blocks `(W|A_i, fine-field metric coordinates in V_i)` are
independent of one another and of the complementary white noise. Their joint
limit retains this independence. ... The kernels of the fine coordinates
depend only on their indicated restrictions of W."

* `iIndep_fineBlockSigma`: the completed σ-fields of the whole noise
  restrictions to the fine regions `A_i` and to the complementary region are
  mutually independent (whole blocks, every supported L² test).
* `IsFineVersion.measurable_lfppDistanceIn_fineBlock`: every actual fine LFPP
  coordinate constrained to an open subset of the working buffer is measurable
  in its own block σ-field once `ε R_ρ < δ` (so the complete countable
  buffered block is).
* `indepFun_of_tendsto_joint_law` and `independent_blocks_of_tendsto_joint_law`:
  unconditional independence of whole blocks passes to the compatible weak joint
  limit (no closure of conditional independence is used).
* `fine_buffer_conditional_kernel`: in the limit, the conditional joint law of
  the fine coordinates given ALL the noise coordinates is the product of the
  individual kernels, each evaluated at its own block noise `X_i` only
  (XR-F05: this is the local fine-kernel export).

The identification of the limiting fine coordinates with those of
`e^{-ξ g_s} · D` is SV-12.13 (`weighted_intrinsic_eq_buffered_limits` with
`w_n = e^{-ξ (g_s ∗ ρ_εn)} → e^{-ξ g_s}` locally uniformly), and restoring the
known smooth correction is SV-12.10 (`ExtMetric.weighted_comp`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric

/-- The fine space-scale footprint `A = (0,s) × {y : dist(y,K) < R s + δ}`. -/
def fineRegion {d : ℕ} (K : Set (Space d)) (R s δ : ℝ) : Set (ℝ × Space d) :=
  Ioo 0 s ×ˢ thickening (R * s + δ) K

/-- The fine footprints of the blocks and (index `none`) the complementary
space-scale region. -/
def fineBlockRegion {d : ℕ} {ι : Type*} (K : ι → Set (Space d)) (R s δ : ℝ) :
    Option ι → Set (ℝ × Space d)
  | some i => fineRegion (K i) R s δ
  | none => (⋃ i, fineRegion (K i) R s δ)ᶜ

/-- Positive separation `Δ > 2(R s + δ)` makes all fine footprints and the
complementary region pairwise disjoint. -/
theorem pairwise_disjoint_fineBlockRegion {d : ℕ} {ι : Type*}
    (K : ι → Set (Space d)) {Δ R s δ : ℝ} (hclear : 2 * (R * s + δ) < Δ)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Δ ≤ dist x y) :
    Pairwise fun j k => Disjoint (fineBlockRegion K R s δ j) (fineBlockRegion K R s δ k) := by
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact disjoint_compl_left_iff_subset.mpr (subset_iUnion (fun i => fineRegion (K i) R s δ) j)
  · exact disjoint_compl_right_iff_subset.mpr (subset_iUnion (fun i => fineRegion (K i) R s δ) i)
  · exact pairwise_disjoint_fine_noise_regions K hclear hsep (fun h => hij (congrArg some h))

/-- The completed σ-field of the whole white-noise restriction to a region. -/
@[instance_reducible] def noiseBlockSigma {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex d → Ω → ℝ) (A : Set (ℝ × Space d)) : MeasurableSpace Ω :=
  HigherDimLQGMetric.wnsComplete
    (MeasurableSpace.comap (fullNoiseRestriction W A) MeasurableSpace.pi) P

/-- **SV-12.16, prelimit independence.** The completed σ-fields of the whole
noise restrictions to the fine footprints and to the complementary region are
mutually independent. -/
theorem iIndep_fineBlockSigma {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : ι → Set (Space d)) {Δ R s δ : ℝ} (hclear : 2 * (R * s + δ) < Δ)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Δ ≤ dist x y) :
    iIndep (fun j => noiseBlockSigma P W (fineBlockRegion K R s δ j)) P := by
  apply HigherDimLQGMetric.iIndep_wnsComplete
  exact (independent_full_noise_restrictions hW (fineBlockRegion K R s δ)
    (pairwise_disjoint_fineBlockRegion K hclear hsep)).iIndep

/-- **SV-12.16, locality.** Once `ε R_ρ < δ`, every actual fine LFPP coordinate
constrained to an open subset of the working buffer `K` is measurable in the
completed σ-field of the whole noise restriction to the fine footprint of `K`. -/
theorem IsFineVersion.measurable_lfppDistanceIn_fineBlock {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {Kn : NoiseKernel d} {s : Scale}
    {F : Ω → Distribution d} (hF : IsFineVersion P W Kn s F)
    (ε : Scale) (ρ : Mollifier d) {R Rρ δ : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → Kn.1 v = 0)
    (hRρ : ∀ z ∈ tsupport (ρ.1 : Space d → ℝ), ‖z‖ ≤ Rρ)
    (hcut : ε.1 * Rρ < δ) {K V : Set (Space d)} (hV : IsOpen V) (hVK : V ⊆ K)
    (ξ : ℝ) (x y : Space d) :
    Measurable[noiseBlockSigma P W (fineRegion K R s.1 δ)]
      (fun ω => lfppDistanceIn ξ ρ ε (F ω) V x y) :=
  hF.measurable_lfppDistanceIn_on_buffer ε ρ hR hRρ hcut hV hVK ξ x y

/-- Unconditional independence of two whole blocks survives a compatible weak
joint limit. -/
theorem indepFun_of_tendsto_joint_law
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Un : ℕ → Ω → X} {Vn : ℕ → Ω → Y} {U : Ω' → X} {V : Ω' → Y}
    (hUn : ∀ n, Measurable (Un n)) (hVn : ∀ n, Measurable (Vn n))
    (hU : Measurable U) (hV : Measurable V)
    (hind : ∀ n, IndepFun (Un n) (Vn n) P)
    {νn : ℕ → ProbabilityMeasure (X × Y)} {ν : ProbabilityMeasure (X × Y)}
    (hlawn : ∀ n, (νn n : Measure (X × Y)) = P.map (fun ω => (Un n ω, Vn n ω)))
    (hlaw : (ν : Measure (X × Y)) = P'.map (fun ω => (U ω, V ω)))
    (hν : Tendsto νn atTop (𝓝 ν)) : IndepFun U V P' := by
  let Φ : ProbabilityMeasure (X × Y) → ProbabilityMeasure (X × Y) :=
    fun m => (m.map Prod.fst).prod (m.map Prod.snd)
  have hΦ : Continuous Φ :=
    ProbabilityMeasure.continuous_prod.comp
      ((ProbabilityMeasure.continuous_map continuous_fst).prodMk
        (ProbabilityMeasure.continuous_map continuous_snd))
  have hfst : ∀ (Q : Measure Ω) (A : Ω → X) (B : Ω → Y), Measurable A → Measurable B →
      (Q.map (fun ω => (A ω, B ω))).map Prod.fst = Q.map A := by
    intro Q A B hA hB
    rw [Measure.map_map measurable_fst (hA.prodMk hB)]
    rfl
  have hsnd : ∀ (Q : Measure Ω) (A : Ω → X) (B : Ω → Y), Measurable A → Measurable B →
      (Q.map (fun ω => (A ω, B ω))).map Prod.snd = Q.map B := by
    intro Q A B hA hB
    rw [Measure.map_map measurable_snd (hA.prodMk hB)]
    rfl
  have hprod (n : ℕ) : νn n = Φ (νn n) := by
    apply Subtype.ext
    change (νn n : Measure (X × Y)) =
      ((νn n : Measure (X × Y)).map Prod.fst).prod ((νn n : Measure (X × Y)).map Prod.snd)
    rw [hlawn n, hfst P _ _ (hUn n) (hVn n), hsnd P _ _ (hUn n) (hVn n)]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hUn n).aemeasurable
      (hVn n).aemeasurable).mp (hind n)
  have hlim : ν = Φ ν := tendsto_nhds_unique hν
    (((hΦ.tendsto ν).comp hν).congr fun n => (hprod n).symm)
  have hlim' := congrArg (fun m : ProbabilityMeasure (X × Y) => (m : Measure (X × Y))) hlim
  change (ν : Measure (X × Y)) =
    ((ν : Measure (X × Y)).map Prod.fst).prod ((ν : Measure (X × Y)).map Prod.snd) at hlim'
  have hfst' : (P'.map (fun ω => (U ω, V ω))).map Prod.fst = P'.map U := by
    rw [Measure.map_map measurable_fst (hU.prodMk hV)]; rfl
  have hsnd' : (P'.map (fun ω => (U ω, V ω))).map Prod.snd = P'.map V := by
    rw [Measure.map_map measurable_snd (hU.prodMk hV)]; rfl
  rw [hlaw, hfst', hsnd'] at hlim'
  exact (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mpr hlim'

/-- **SV-12.16, limit kernels.** Suppose the prelimit complete fine blocks
`(X_n i, Y_n i)` are mutually independent and independent of the
complementary noise `X₀ n`, and their joint law (blocks, complement) converges
weakly to that of the limiting blocks `(X i, Y i)` and complement `X₀`. Then
in the limit the conditional joint law of all fine coordinates given ALL the
noise `((X i)_i, X₀)` is the product of the individual kernels
`condDistrib (Y i) (X i)`, each evaluated at its OWN block noise only. -/
theorem fine_buffer_conditional_kernel
    {ι C : Type*} [Fintype ι] {S T : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    [∀ i, SecondCountableTopology (S i)] [∀ i, PseudoMetrizableSpace (S i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    [∀ i, SecondCountableTopology (T i)] [∀ i, PseudoMetrizableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    [PseudoMetrizableSpace C]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Ω') [IsProbabilityMeasure μ]
    {Xn : ℕ → ∀ i, Ω → S i} {Yn : ℕ → ∀ i, Ω → T i} {X₀n : ℕ → Ω → C}
    (hXn : ∀ n i, Measurable (Xn n i)) (hYn : ∀ n i, Measurable (Yn n i))
    (hX₀n : ∀ n, Measurable (X₀n n))
    (hindn : ∀ n, iIndepFun (fun i ω => (Xn n i ω, Yn n i ω)) P)
    (hind₀n : ∀ n, IndepFun (fun ω i => (Xn n i ω, Yn n i ω)) (X₀n n) P)
    {X : ∀ i, Ω' → S i} {Y : ∀ i, Ω' → T i} {X₀ : Ω' → C}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hX₀ : Measurable X₀)
    {νn : ℕ → ProbabilityMeasure ((∀ i, S i × T i) × C)}
    {ν : ProbabilityMeasure ((∀ i, S i × T i) × C)}
    (hlawn : ∀ n, (νn n : Measure ((∀ i, S i × T i) × C)) =
      P.map (fun ω => ((fun i => (Xn n i ω, Yn n i ω)), X₀n n ω)))
    (hlaw : (ν : Measure ((∀ i, S i × T i) × C)) =
      μ.map (fun ω => ((fun i => (X i ω, Y i ω)), X₀ ω)))
    (hν : Tendsto νn atTop (𝓝 ν)) :
    ∀ᵐ x ∂μ.map (fun ω => ((fun i => X i ω), X₀ ω)),
      condDistrib (fun ω i => Y i ω) (fun ω => ((fun i => X i ω), X₀ ω)) μ x =
        Measure.pi (fun i => condDistrib (Y i) (X i) μ (x.1 i)) := by
  have hpairn : ∀ n, Measurable (fun ω i => (Xn n i ω, Yn n i ω)) := fun n =>
    Measurable.of_eval fun i => (hXn n i).prodMk (hYn n i)
  have hpair : Measurable (fun ω i => (X i ω, Y i ω)) :=
    Measurable.of_eval fun i => (hX i).prodMk (hY i)
  -- marginal law of the blocks
  have hνfst : Tendsto (fun n => (νn n).map Prod.fst) atTop (𝓝 (ν.map Prod.fst)) :=
    ((ProbabilityMeasure.continuous_map continuous_fst).tendsto ν).comp hν
  have hlawfst : ∀ n, ((νn n).map Prod.fst : Measure (∀ i, S i × T i)) =
      P.map (fun ω i => (Xn n i ω, Yn n i ω)) := by
    intro n
    rw [ProbabilityMeasure.toMeasure_map, hlawn n,
      Measure.map_map measurable_fst ((hpairn n).prodMk (hX₀n n))]
    rfl
  have hlawfst' : (ν.map Prod.fst : Measure (∀ i, S i × T i)) =
      μ.map (fun ω i => (X i ω, Y i ω)) := by
    rw [ProbabilityMeasure.toMeasure_map, hlaw,
      Measure.map_map measurable_fst (hpair.prodMk hX₀)]
    rfl
  have hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ :=
    independent_blocks_of_tendsto_joint_law (B := fun i => S i × T i)
      (fun n i => (hXn n i).prodMk (hYn n i)) (fun i => (hX i).prodMk (hY i))
      hindn hlawfst hlawfst' hνfst
  have hind₀ : IndepFun (fun ω i => (X i ω, Y i ω)) X₀ μ :=
    indepFun_of_tendsto_joint_law hpairn hX₀n hpair hX₀ hind₀n hlawn hlaw hν
  have hind₀' : IndepFun (fun ω => ((fun i => X i ω), (fun i => Y i ω))) X₀ μ := by
    have hm : Measurable (fun p : ∀ i, S i × T i => ((fun i => (p i).1), (fun i => (p i).2))) :=
      (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
        (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
    exact hind₀.comp hm measurable_id
  exact conditional_product_of_independent_blocks μ hX hY hX₀ hind hind₀'

end PositiveQMetric

#print axioms PositiveQMetric.iIndep_fineBlockSigma
#print axioms PositiveQMetric.IsFineVersion.measurable_lfppDistanceIn_fineBlock
#print axioms PositiveQMetric.indepFun_of_tendsto_joint_law
#print axioms PositiveQMetric.fine_buffer_conditional_kernel
