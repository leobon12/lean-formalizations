import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib
import PositiveQMetric.Appendix.A56Products
import InteractingSLE.Foundations.Measure.Tightness
import LQGMetric.Papers.DFGPS.L2_17Core3B
import LQGMetric.Prob.CondCopies

/-!
# Appendix A.5–A.6: conditional laws and coupled subsequences

Source: *Existence and uniqueness of positive-Q log-correlated metrics in
dimension d ≥ 3*, 16 November 2026, Lemmas A.5–A.6, pp. 100–102.
The statements use Polish spaces, with their Borel sigma algebras, and are
independent of the field and metric constructions elsewhere in the paper.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped unitInterval

namespace PositiveQMetric.Appendix

universe u

/-- Lemma A.5 (pp. 100–101): existence of a Borel probability conditional
kernel, expressed by its full joint-law disintegration. -/
theorem lemmaA5_conditionalDistribution
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y) :
    ∃ K : Kernel S T, IsMarkovKernel K ∧
      P.map (fun ω => (X ω, Y ω)) = P.map X ⊗ₘ K := by
  exact ⟨condDistrib Y X P, inferInstance,
    (compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm⟩

/-- Lemma A.5 (pp. 100–101), the disintegration identity for an arbitrary
integrable real test on the joint state space. -/
theorem lemmaA5_integral
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y)
    {F : S × T → ℝ} (hF : Integrable F (P.map fun ω => (X ω, Y ω))) :
    (∫ ω, F (X ω, Y ω) ∂P) =
      ∫ x, ∫ y, F (x, y) ∂condDistrib Y X P x ∂P.map X := by
  calc
    (∫ ω, F (X ω, Y ω) ∂P) =
        ∫ p, F p ∂P.map (fun ω => (X ω, Y ω)) :=
      (integral_map (hX.prodMk hY).aemeasurable hF.1).symm
    _ = ∫ x, ∫ y, F (x, y) ∂condDistrib Y X P x ∂P.map X := by
      rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
      apply Measure.integral_compProd
      rwa [compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]

/-- Lemma A.5's displayed formula (pp. 100–101), for bounded Borel real
functions. Bounds are expressed by the existence of finite real constants. -/
theorem lemmaA5_boundedTests
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y)
    {f : S → ℝ} {g : T → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hgb : ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) :
    (∫ ω, f (X ω) * g (Y ω) ∂P) =
      ∫ x, f x * (∫ y, g y ∂condDistrib Y X P x) ∂P.map X := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hfg : Integrable (fun p : S × T => f p.1 * g p.2)
      (P.map fun ω => (X ω, Y ω)) := by
    apply Integrable.of_bound ((hf.comp measurable_fst).mul
      (hg.comp measurable_snd)).aestronglyMeasurable (Cf * Cg)
    exact Filter.Eventually.of_forall fun p => by
      change ‖f p.1 * g p.2‖ ≤ Cf * Cg
      rw [norm_mul]
      exact mul_le_mul (hCf p.1) (hCg p.2) (norm_nonneg _) ((norm_nonneg _).trans (hCf p.1))
  simpa only [integral_const_mul] using lemmaA5_integral P hX hY hfg

/-- Lemma A.5 (p. 101): a probability kernel is sampled by its base coordinate
and one independent uniform variable. The identity holds at every base point. -/
theorem lemmaA5_sampleKernel
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] (K : Kernel S T) [IsMarkovKernel K] :
    ∃ Φ : S → I → T, Measurable (uncurry Φ) ∧
      ∀ x, (volume : Measure I).map (Φ x) = K x :=
  K.exists_measurable_map_eq_unitInterval

/-- Lemma A.5 (p. 101), sampling on an arbitrary probability space: a measurable
sampler with the prescribed fibers has the required joint law when driven by
a uniform variable independent of its base coordinate. -/
theorem lemmaA5_sampleKernel_independentUniform
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : Kernel S T) [IsMarkovKernel K]
    {Φ : S → I → T} (hΦ : Measurable (uncurry Φ))
    (hlaw : ∀ x, (volume : Measure I).map (Φ x) = K x)
    {X : Ω → S} {U : Ω → I} (hX : Measurable X) (hU : Measurable U)
    (hind : IndepFun X U P) (hUlaw : P.map U = volume) :
    P.map (fun ω => (X ω, Φ (X ω) (U ω))) = P.map X ⊗ₘ K := by
  have hsample : Measurable (fun p : S × I => (p.1, Φ p.1 p.2)) :=
    measurable_fst.prodMk hΦ
  rw [show (fun ω => (X ω, Φ (X ω) (U ω))) =
      (fun p : S × I => (p.1, Φ p.1 p.2)) ∘ (fun ω => (X ω, U ω)) from rfl,
    ← Measure.map_map hsample (hX.prodMk hU),
    hind.map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable, hUlaw]
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply hsample (hs.prod ht),
    Measure.prod_apply (hsample (hs.prod ht)), Measure.compProd_apply_prod hs ht]
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, ← hlaw x,
      Measure.map_apply hΦ.of_uncurry_left ht]
    congr 1
    ext u
    simp [hx]
  · rw [indicator_of_notMem hx]
    change (volume : Measure I) {u | x ∈ s ∧ Φ x u ∈ t} = 0
    simp [hx]

/-- Lemma A.5 (p. 101), in the form used in the proof of Lemma 13.7:
the original space admits an extension carrying a conditionally independent
copy of `Y` given `X`, with the full conditional product law. -/
theorem lemmaA5_conditionalCopies
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y) :
    ∃ Q : Measure (Ω × T), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      Q.map (fun p => (X p.1, Y p.1, p.2)) =
        P.map X ⊗ₘ (condDistrib Y X P ×ₖ condDistrib Y X P) := by
  exact ⟨LQGMetric.condCopyMeasure Y X P hX, inferInstance,
    LQGMetric.condCopyMeasure_fst hX, LQGMetric.condCopyMeasure_map_triple hX hY⟩

/-- Lemma A.5 (p. 101): the conditional law of finitely many independent pairs
given all their first coordinates is the product of the individual conditional
laws, as one almost-everywhere equality of probability measures. -/
theorem lemmaA5_independentPairs
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {S T : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
    [∀ i, Nonempty (T i)] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ∀ i, Ω → S i} {Y : ∀ i, Ω → T i}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P) :
    ∀ᵐ x ∂P.map (fun ω i => X i ω),
      condDistrib (fun ω i => Y i ω) (fun ω i => X i ω) P x =
        Measure.pi (fun i => condDistrib (Y i) (X i) P (x i)) := by
  have hvecX : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  have hvecY : Measurable (fun ω i => Y i ω) := Measurable.of_eval hY
  change condDistrib (fun ω i => Y i ω) (fun ω i => X i ω) P =ᵐ[_]
    finiteProductKernel (fun i => condDistrib (Y i) (X i) P)
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hvecX hvecY
  apply coordinatePairEquiv.measurableEmbedding.map_injective
  have hbase : P.map (fun ω i => X i ω) = Measure.pi (fun i => P.map (X i)) :=
    (hind.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).map_fun_eq_pi_map
      (fun i => (hX i).aemeasurable)
  rw [hbase, finiteProductKernel_disintegrate,
    Measure.map_map coordinatePairEquiv.measurable (hvecX.prodMk hvecY)]
  change P.map (fun ω i => (X i ω, Y i ω)) = _
  rw [hind.map_fun_eq_pi_map (fun i => ((hX i).prodMk (hY i)).aemeasurable)]
  congr 1
  funext i
  exact (compProd_map_condDistrib (hX i).aemeasurable (hY i).aemeasurable).symm

/-- Lemma A.5, final assertion (p. 101): adjoining a random coordinate
independent of the entire pair leaves its conditional kernel unchanged. -/
theorem lemmaA5_independentComplement
    {Ω S T C : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    [MeasurableSpace C] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → S} {Y : Ω → T} {W : Ω → C}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hind : IndepFun (fun ω => (X ω, Y ω)) W P) :
    ∀ᵐ x ∂P.map (fun ω => (X ω, W ω)),
      condDistrib Y (fun ω => (X ω, W ω)) P x = condDistrib Y X P x.1 := by
  change condDistrib Y (fun ω => (X ω, W ω)) P =ᵐ[_]
    (condDistrib Y X P).prodMkRight C
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hX.prodMk hW) hY
  have hbase : P.map (fun ω => (X ω, W ω)) = (P.map X).prod (P.map W) :=
    (hind.comp measurable_fst measurable_id).map_prod_eq_prod_map_map
      hX.aemeasurable hW.aemeasurable
  have hjoint := hind.map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hW.aemeasurable
  apply Measure.ext_prod₃'
  intro s u t hs hu ht
  rw [Measure.map_apply ((hX.prodMk hW).prodMk hY) ((hs.prod hu).prod ht),
    Measure.compProd_apply_prod (hs.prod hu) ht, hbase]
  have hevent :
      (fun ω => ((X ω, W ω), Y ω)) ⁻¹' ((s ×ˢ u) ×ˢ t) =
      (fun ω => ((X ω, Y ω), W ω)) ⁻¹' ((s ×ˢ t) ×ˢ u) := by
    ext ω
    simp only [mem_preimage, mem_prod]
    tauto
  rw [hevent, ← Measure.map_apply ((hX.prodMk hY).prodMk hW) ((hs.prod ht).prod hu),
    hjoint, Measure.prod_prod]
  simp only [Kernel.prodMkRight_apply]
  rw [setLIntegral_prod (fun a : S × C => condDistrib Y X P a.1 t)
    (((condDistrib Y X P).measurable_coe ht).comp
    measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ ((condDistrib Y X P).measurable_coe ht),
    ← Measure.compProd_apply_prod hs ht,
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]

/-- Lemma A.5 (p. 101), independent pairs with an independent complementary
coordinate included in the conditioning. -/
theorem lemmaA5_independentPairs_complement
    {Ω ι C : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace C]
    {S T : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, StandardBorelSpace (T i)]
    [∀ i, Nonempty (T i)] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : ∀ i, Ω → S i} {Y : ∀ i, Ω → T i} {W : Ω → C}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hW : Measurable W)
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hindW : IndepFun (fun ω => ((fun i => X i ω), (fun i => Y i ω))) W P) :
    ∀ᵐ x ∂P.map (fun ω => ((fun i => X i ω), W ω)),
      condDistrib (fun ω i => Y i ω) (fun ω => ((fun i => X i ω), W ω)) P x =
        Measure.pi (fun i => condDistrib (Y i) (X i) P (x.1 i)) := by
  have hvecX : Measurable (fun ω i => X i ω) := Measurable.of_eval hX
  have hvecY : Measurable (fun ω i => Y i ω) := Measurable.of_eval hY
  have hπ := lemmaA5_independentPairs P hX hY hind
  have hπ' : ∀ᵐ x ∂P.map (fun ω => ((fun i => X i ω), W ω)),
      condDistrib (fun ω i => Y i ω) (fun ω i => X i ω) P x.1 =
        Measure.pi (fun i => condDistrib (Y i) (X i) P (x.1 i)) := by
    apply ae_of_ae_map (f := Prod.fst)
      (p := fun x : ∀ i, S i =>
        condDistrib (fun ω i => Y i ω) (fun ω i => X i ω) P x =
          Measure.pi (fun i => condDistrib (Y i) (X i) P (x i)))
      measurable_fst.aemeasurable
    rwa [Measure.map_map measurable_fst (hvecX.prodMk hW)]
  filter_upwards [lemmaA5_independentComplement P hvecX hvecY hW hindW, hπ'] with x h₁ h₂
  exact h₁.trans h₂

/-- Lemma A.6 (pp. 101–102): a tight sequence of probability laws on a Polish
space has a subsequence realized jointly with an almost surely convergent limit. -/
theorem lemmaA6_coupledSubsequence
    {S : Type u} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : ℕ → ProbabilityMeasure S)
    (hμ : IsTightMeasureSet (range fun n => (μ n : Measure S))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧
        ∃ (Zk : ℕ → Ω → S) (Z : Ω → S),
          (∀ k, Measurable (Zk k)) ∧ Measurable Z ∧
          (∀ k, P.map (Zk k) = (μ (φ k) : Measure S)) ∧
          ∀ᵐ ω ∂P, Tendsto (fun k => Zk k ω) atTop (𝓝 (Z ω)) := by
  obtain ⟨ν, φ, hφ, hlim⟩ :=
    InteractingSLE.Prokhorov.exists_subseq_tendsto_of_isTightMeasureSet μ hμ
  obtain ⟨Ω, mΩ, _, P, hP, Zk, Z, hZk, hZ, hlaw, _, hconv⟩ :=
    LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hlim
  exact ⟨φ, hφ, Ω, mΩ, P, hP, Zk, Z, hZk, hZ, hlaw,
    Filter.Eventually.of_forall hconv⟩

/-- Lemma A.6, final assertion (p. 102): tightness of every coordinate suffices
on a countable product, with one subsequence and the full joint marginal laws. -/
theorem lemmaA6_coupledSubsequence_pi
    {ι : Type u} [Countable ι] {S : ι → Type u}
    [∀ i, TopologicalSpace (S i)] [∀ i, PolishSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    (μ : ℕ → ProbabilityMeasure (∀ i, S i))
    (hμ : ∀ i, IsTightMeasureSet
      (range fun n => (μ n : Measure (∀ i, S i)).map (fun x => x i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧
        ∃ (Zk : ℕ → Ω → ∀ i, S i) (Z : Ω → ∀ i, S i),
          (∀ k, Measurable (Zk k)) ∧ Measurable Z ∧
          (∀ k, P.map (Zk k) = (μ (φ k) : Measure (∀ i, S i))) ∧
          ∀ᵐ ω ∂P, Tendsto (fun k => Zk k ω) atTop (𝓝 (Z ω)) := by
  apply lemmaA6_coupledSubsequence μ
  apply InteractingSLE.Prokhorov.isTightMeasureSet_pi
  intro i
  refine (hμ i).subset ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, rfl⟩

end PositiveQMetric.Appendix

#print axioms PositiveQMetric.Appendix.lemmaA5_conditionalDistribution
#print axioms PositiveQMetric.Appendix.lemmaA5_integral
#print axioms PositiveQMetric.Appendix.lemmaA5_boundedTests
#print axioms PositiveQMetric.Appendix.lemmaA5_sampleKernel
#print axioms PositiveQMetric.Appendix.lemmaA5_sampleKernel_independentUniform
#print axioms PositiveQMetric.Appendix.lemmaA5_conditionalCopies
#print axioms PositiveQMetric.Appendix.lemmaA5_independentPairs
#print axioms PositiveQMetric.Appendix.lemmaA5_independentComplement
#print axioms PositiveQMetric.Appendix.lemmaA5_independentPairs_complement
#print axioms PositiveQMetric.Appendix.lemmaA6_coupledSubsequence
#print axioms PositiveQMetric.Appendix.lemmaA6_coupledSubsequence_pi
