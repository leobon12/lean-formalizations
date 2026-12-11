import PositiveQMetric.S12.Inputs
import PositiveQMetric.Appendix.A78
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Original-space graph convergence and a Borel field version

SV-12.18, Proposition 12.18, paper pp. 50–51, text lines 2659–2681.
`NoiseGraphInput` is exactly the conditional premise of Proposition 12.18,
as required by ruling Q6; Proposition 13.10 is not assumed. The target `T`
is one joint code, so a metric and its rational array
can be retained together without any continuity assertion about evaluation.

The field version is obtained by the measurable limit of the explicit
prelimit field functions. This gives directly the Borel version that the
source obtains by completion followed by Doob–Dynkin.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal

namespace PositiveQMetric

/-- SV-12.18: convergence of the enhanced joint law to a noise graph gives
convergence in probability on the original space, a deterministic almost
sure subsequence of the whole code, and one Borel version depending on the
field whenever every prelimit code is a Borel function of that field. -/
theorem exists_field_borel_version_of_noise_graph_limit
    {Ω S H T : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace H]
    [MetricSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (S × T)) [IsProbabilityMeasure ν]
    (W : Ω → S) (hW : Measurable W) (h : Ω → H) (hh : Measurable h)
    (X : ℕ → H → T) (hX : ∀ n, Measurable (X n))
    (F : S → T) (hgraph : NoiseGraphInput ν (μ.map W) F)
    (hconv : TendstoInDistribution (fun n ω => (W ω, X n (h ω))) atTop id
      (fun _ => μ) ν) :
    TendstoInMeasure μ (fun n ω => X n (h ω)) atTop (F ∘ W) ∧
      ∃ G : H → T, Measurable G ∧ F ∘ W =ᵐ[μ] G ∘ h ∧
        ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∀ᵐ ω ∂μ, Tendsto (fun n => X (ns n) (h ω)) atTop (𝓝 (G (h ω))) := by
  have hF : Measurable F := hgraph.1
  have hlaw : ν.map id = μ.map (fun ω => (W ω, F (W ω))) := by
    rw [Measure.map_id, hgraph.2, Measure.map_map
      (show Measurable (fun w : S => (w, F w)) from measurable_id.prodMk hF) hW]
    rfl
  have hdist : TendstoInDistribution (fun n ω => (W ω, X n (h ω))) atTop
      (fun ω => (W ω, F (W ω))) (fun _ => μ) μ := by
    refine ⟨hconv.forall_aemeasurable, (hW.prodMk (hF.comp hW)).aemeasurable, ?_⟩
    convert hconv.tendsto using 1
    congr 1
    exact Subtype.ext hlaw.symm
  have hprob := Appendix.lemmaA7_graph_limit μ W (fun n ω => X n (h ω)) hF hdist
  refine ⟨hprob, ?_⟩
  obtain ⟨ns, hns, hnsconv⟩ := hprob.exists_seq_tendsto_ae
  let G : H → T := fun g => limUnder atTop (fun n => X (ns n) g)
  have hG : Measurable G :=
    (StronglyMeasurable.limUnder (fun n => (hX (ns n)).stronglyMeasurable)).measurable
  have hGeq : F ∘ W =ᵐ[μ] G ∘ h := by
    filter_upwards [hnsconv] with ω hω
    exact hω.limUnder_eq.symm
  refine ⟨G, hG, hGeq, ns, hns, ?_⟩
  filter_upwards [hnsconv, hGeq] with ω hω heq
  change F (W ω) = G (h ω) at heq
  rw [← heq]
  exact hω

end PositiveQMetric

#print axioms PositiveQMetric.exists_field_borel_version_of_noise_graph_limit
