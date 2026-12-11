import PositiveQMetric.S12.ConditionalProducts

/-!
# SV-12.15–SV-12.17: from product conditional laws to conditional independence

Proposition 12.17, paper pp. 49–50, text lines 2637–2657.

* `iCondIndepFun_of_condDistrib_eq_pi`: if the conditional joint law of finitely
  many coordinates given `N` is a product of probability measures, they are
  conditionally independent given `σ(N)` (`ProbabilityTheory.iCondIndepFun`).
* `fine_iCondIndepFun_of_tendsto`: SV-12.16 in conditional-independence form —
  the limiting fine coordinates are conditionally independent given ALL the
  noise coordinates, from prelimit whole-block independence and joint weak
  convergence.
* `fine_transform_iCondIndepFun_of_tendsto`: the same after noise-measurable
  coordinatewise transformations `Φ_i(noise, Y_i)` (restoring the smooth coarse
  correction, SV-12.10/SV-12.13): this is the finite-stage hypothesis `hstage` of
  `intrinsic_iCondIndepFun` (SV-12.17) once the stage intrinsic codes are
  written as such transforms.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace PositiveQMetric

/-- **Bridge.** A product conditional joint law gives conditional independence. -/
theorem iCondIndepFun_of_condDistrib_eq_pi {Ω ι S : Type*} [Fintype ι]
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [mS : MeasurableSpace S]
    {T : ι → Type*} [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
    [∀ i, Nonempty (T i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : Ω → S} (hN : Measurable N)
    {Z : ∀ i, Ω → T i} (hZ : ∀ i, Measurable (Z i))
    (ν : ∀ i, S → Measure (T i)) (hν : ∀ i x, IsProbabilityMeasure (ν i x))
    (hprod : ∀ᵐ x ∂μ.map N,
      condDistrib (fun ω i => Z i ω) N μ x = Measure.pi (fun i => ν i x)) :
    iCondIndepFun (MeasurableSpace.comap N mS) hN.comap_le Z μ := by
  classical
  have hZvec : Measurable (fun ω i => Z i ω) := Measurable.of_eval hZ
  rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ Z hZ]
  intro s sets hsets
  have hprodΩ : ∀ᵐ ω ∂μ, condDistrib (fun ω i => Z i ω) N μ (N ω) =
      Measure.pi (fun i => ν i (N ω)) := ae_of_ae_map hN.aemeasurable hprod
  let B : ∀ i, Set (T i) := fun i => if i ∈ s then sets i else univ
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    by_cases hi : i ∈ s
    · simp only [B, hi, ↓reduceIte]; exact hsets i hi
    · simp only [B, hi, ↓reduceIte]; exact MeasurableSet.univ
  have hinter : (⋂ i ∈ s, Z i ⁻¹' sets i) = (fun ω i => Z i ω) ⁻¹' (univ.pi B) := by
    ext ω
    simp only [mem_iInter, mem_preimage, mem_univ_pi, B]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte]; exact h i hi
      · simp only [hi, ↓reduceIte, mem_univ]
    · intro h i hi
      have := h i
      simpa only [hi, ↓reduceIte] using this
  have h1 := condDistrib_ae_eq_condExp (μ := μ) hN hZvec (MeasurableSet.univ_pi hB)
  have h2 : ∀ᵐ a ∂μ, ∀ i ∈ s,
      (condDistrib (fun ω i => Z i ω) N μ (N a)).real ((fun z => z i) ⁻¹' sets i) =
        (μ⟦Z i ⁻¹' sets i | mS.comap N⟧) a := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact condDistrib_ae_eq_condExp (μ := μ) hN hZvec
      ((hsets i hi).preimage (measurable_pi_apply i))
  rw [hinter]
  filter_upwards [h1, hprodΩ, h2] with a ha1 hpa ha2
  rw [← ha1, Finset.prod_apply]
  have : ∀ i, IsProbabilityMeasure (ν i (N a)) := fun i => hν i (N a)
  have hmarg : ∀ i ∈ s, (μ⟦Z i ⁻¹' sets i | mS.comap N⟧) a = (ν i (N a)).real (sets i) := by
    intro i hi
    rw [← ha2 i hi, hpa, measureReal_def, measureReal_def,
      ← (measurePreserving_eval (fun i => ν i (N a)) i).measure_preimage
        (hsets i hi).nullMeasurableSet]
  rw [Finset.prod_congr rfl hmarg, hpa, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hfun : ∀ i, ((ν i (N a)) (B i)).toReal = if i ∈ s then (ν i (N a)).real (sets i) else 1 := by
    intro i
    by_cases hi : i ∈ s
    · simp only [B, hi, ↓reduceIte, measureReal_def]
    · simp only [B, hi, ↓reduceIte, measure_univ, ENNReal.toReal_one]
  rw [Finset.prod_congr rfl fun i _ => hfun i, Finset.prod_ite_mem, Finset.univ_inter]

/-- **SV-12.16, conditional-independence form.** Under the hypotheses of
`fine_buffer_conditional_kernel`, the limiting fine coordinates are
conditionally independent given ALL the noise coordinates. -/
theorem fine_iCondIndepFun_of_tendsto
    {ι C : Type*} [Fintype ι] {S T : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    [∀ i, SecondCountableTopology (S i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (S i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    [∀ i, SecondCountableTopology (T i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    [TopologicalSpace.PseudoMetrizableSpace C]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [StandardBorelSpace Ω']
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
    iCondIndepFun (MeasurableSpace.comap (fun ω => ((fun i => X i ω), X₀ ω)) inferInstance)
      ((Measurable.of_eval hX).prodMk hX₀).comap_le Y μ := by
  have hk := fine_buffer_conditional_kernel P μ hXn hYn hX₀n hindn hind₀n hX hY hX₀
    hlawn hlaw hν
  exact iCondIndepFun_of_condDistrib_eq_pi μ ((Measurable.of_eval hX).prodMk hX₀) hY
    (fun i x => condDistrib (Y i) (X i) μ (x.1 i)) (fun i x => inferInstance) hk

/-- **SV-12.16 + SV-12.15 (transform), conditional-independence form.**
Noise-measurable coordinatewise transformations `Φ_i(noise, Y_i)` of the
limiting fine coordinates (for instance restoring the smooth coarse correction)
remain conditionally independent given all the noise. -/
theorem fine_transform_iCondIndepFun_of_tendsto
    {ι C : Type*} [Fintype ι] {S T Z : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    [∀ i, SecondCountableTopology (S i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (S i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    [∀ i, SecondCountableTopology (T i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, StandardBorelSpace (Z i)] [∀ i, Nonempty (Z i)]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    [TopologicalSpace.PseudoMetrizableSpace C]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [StandardBorelSpace Ω']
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
    (hν : Tendsto νn atTop (𝓝 ν))
    (Φ : ∀ i, (((∀ i, S i) × C) × T i) → Z i) (hΦ : ∀ i, Measurable (Φ i)) :
    iCondIndepFun (MeasurableSpace.comap (fun ω => ((fun i => X i ω), X₀ ω)) inferInstance)
      ((Measurable.of_eval hX).prodMk hX₀).comap_le
      (fun i ω => Φ i (((fun i => X i ω), X₀ ω), Y i ω)) μ := by
  have hpairn : ∀ n, Measurable (fun ω i => (Xn n i ω, Yn n i ω)) := fun n =>
    Measurable.of_eval fun i => (hXn n i).prodMk (hYn n i)
  have hpair : Measurable (fun ω i => (X i ω, Y i ω)) :=
    Measurable.of_eval fun i => (hX i).prodMk (hY i)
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
  have hk := conditional_product_transform_of_independent_blocks μ hX hY hX₀ hind hind₀' Φ hΦ
  exact iCondIndepFun_of_condDistrib_eq_pi μ ((Measurable.of_eval hX).prodMk hX₀)
    (fun i => (hΦ i).comp (((Measurable.of_eval hX).prodMk hX₀).prodMk (hY i)))
    (fun i x => (condDistrib (Y i) (X i) μ (x.1 i)).map (fun y => Φ i (x, y)))
    (fun i x => inferInstance) hk

/-- Conditional independence is invariant under almost-everywhere modification
of the coordinates. -/
theorem iCondIndepFun_congr_ae {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f g : ∀ i, Ω → β i} (h : ∀ i, f i =ᵐ[μ] g i)
    (m' : MeasurableSpace Ω) (hm' : m' ≤ mΩ)
    (hf : iCondIndepFun m' hm' f μ) : iCondIndepFun m' hm' g μ := by
  refine Kernel.iIndepFun.congr' hf fun i => ?_
  have hcomp : (@condExpKernel Ω mΩ _ μ _ m') ∘ₘ (@Measure.trim Ω m' mΩ μ hm') = μ :=
    condExpKernel_comp_trim (mΩ := mΩ) (μ := μ) hm'
  have hi : ∀ᵐ ω ∂((@condExpKernel Ω mΩ _ μ _ m') ∘ₘ (@Measure.trim Ω m' mΩ μ hm')),
      f i ω = g i ω := by rw [hcomp]; exact h i
  exact Measure.ae_ae_of_ae_comp hi

/-- **SV-12.16 ⟹ finite-stage hypothesis of SV-12.17.** If the conditioning
σ-field is the one generated by all the stage noise coordinates and every
stage code is almost surely a noise-measurable transform `Φ_i(noise, Y_i)` of
its own limiting fine block (SV-12.13 weighted buffered reconstruction and
SV-12.10 restoration of the smooth correction), then the stage codes are
conditionally independent given that σ-field. -/
theorem stage_iCondIndepFun_of_fine_blocks
    {ι C : Type*} [Fintype ι] {S T Z : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    [∀ i, SecondCountableTopology (S i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (S i)]
    [∀ i, TopologicalSpace (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    [∀ i, SecondCountableTopology (T i)] [∀ i, TopologicalSpace.PseudoMetrizableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, StandardBorelSpace (Z i)] [∀ i, Nonempty (Z i)]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    [TopologicalSpace.PseudoMetrizableSpace C]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [StandardBorelSpace Ω']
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
    (hν : Tendsto νn atTop (𝓝 ν))
    (Φ : ∀ i, (((∀ i, S i) × C) × T i) → Z i) (hΦ : ∀ i, Measurable (Φ i))
    (code : ∀ i, Ω' → Z i)
    (hcode : ∀ i, code i =ᵐ[μ] fun ω => Φ i (((fun i => X i ω), X₀ ω), Y i ω))
    (m' : MeasurableSpace Ω') (hm' : m' ≤ mΩ')
    (hσ : m' = MeasurableSpace.comap (fun ω => ((fun i => X i ω), X₀ ω)) inferInstance) :
    iCondIndepFun m' hm' code μ := by
  subst hσ
  have h := fine_transform_iCondIndepFun_of_tendsto P μ hXn hYn hX₀n hindn hind₀n hX hY hX₀
    hlawn hlaw hν Φ hΦ
  exact iCondIndepFun_congr_ae μ (fun i => (hcode i).symm) _ hm' h

end PositiveQMetric

#print axioms PositiveQMetric.iCondIndepFun_of_condDistrib_eq_pi
#print axioms PositiveQMetric.fine_iCondIndepFun_of_tendsto
#print axioms PositiveQMetric.fine_transform_iCondIndepFun_of_tendsto
#print axioms PositiveQMetric.iCondIndepFun_congr_ae
#print axioms PositiveQMetric.stage_iCondIndepFun_of_fine_blocks
