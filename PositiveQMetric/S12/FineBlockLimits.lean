import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.Basic

/-!
# Independence of complete blocks in a compatible joint limit

SV-12.15–16, Proposition 12.17, text lines 2637–2642. These generic
probability lemmas pass unconditional mutual independence of whole Polish
blocks through their joint law. They make no assertion about closure of
conditional independence.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

namespace PositiveQMetric

variable {ι : Type*} [Fintype ι] {B : ι → Type*}
  [∀ i, MeasurableSpace (B i)] [∀ i, TopologicalSpace (B i)]
  [∀ i, BorelSpace (B i)] [∀ i, SecondCountableTopology (B i)]
  [∀ i, PseudoMetrizableSpace (B i)]

/-- The product of all block marginals of one joint law. -/
def blockProductMarginals (ν : ProbabilityMeasure (∀ i, B i)) :
    ProbabilityMeasure (∀ i, B i) :=
  ProbabilityMeasure.pi (fun i => ν.map (fun x => x i))

/-- Forming the product of finitely many marginals is weakly continuous. -/
theorem continuous_blockProductMarginals :
    Continuous (blockProductMarginals (B := B)) := by
  apply ProbabilityMeasure.continuous_pi.comp
  exact continuous_pi fun i => ProbabilityMeasure.continuous_map (continuous_apply i)

/-- A weak limit of complete product block laws is again a product law. -/
theorem blockLaw_eq_product_of_tendsto
    {νn : ℕ → ProbabilityMeasure (∀ i, B i)} {ν : ProbabilityMeasure (∀ i, B i)}
    (hν : Tendsto νn atTop (𝓝 ν))
    (hprod : ∀ n, νn n = blockProductMarginals (νn n)) :
    ν = blockProductMarginals ν :=
  tendsto_nhds_unique hν
    (((continuous_blockProductMarginals.tendsto ν).comp hν).congr
      (fun n => (hprod n).symm))

/-- Unconditional mutual independence of the whole blocks survives a
compatible weak joint limit, retaining arbitrary vector-valued entries. -/
theorem independent_blocks_of_tendsto_joint_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Xn : ℕ → ∀ i, Ω → B i} {X : ∀ i, Ω' → B i}
    (hXn : ∀ n i, Measurable (Xn n i)) (hX : ∀ i, Measurable (X i))
    (hind : ∀ n, iIndepFun (Xn n) P)
    {νn : ℕ → ProbabilityMeasure (∀ i, B i)} {ν : ProbabilityMeasure (∀ i, B i)}
    (hlawn : ∀ n, (νn n : Measure (∀ i, B i)) = P.map (fun ω i => Xn n i ω))
    (hlaw : (ν : Measure (∀ i, B i)) = P'.map (fun ω i => X i ω))
    (hν : Tendsto νn atTop (𝓝 ν)) : iIndepFun X P' := by
  have hprod (n : ℕ) : νn n = blockProductMarginals (νn n) := by
    apply Subtype.ext
    change (νn n : Measure (∀ i, B i)) =
      Measure.pi (fun i => (νn n : Measure (∀ i, B i)).map (fun x => x i))
    have hmarg : ∀ i, (νn n : Measure (∀ i, B i)).map (fun x => x i) = P.map (Xn n i) := by
      intro i
      rw [hlawn n, Measure.map_map (measurable_pi_apply i) (Measurable.of_eval (hXn n))]
      rfl
    simp_rw [hmarg]
    rw [hlawn n]
    exact (hind n).map_fun_eq_pi_map (fun i => (hXn n i).aemeasurable)
  have hlim := congrArg (fun m : ProbabilityMeasure (∀ i, B i) =>
    (m : Measure (∀ i, B i))) (blockLaw_eq_product_of_tendsto hν hprod)
  change (ν : Measure (∀ i, B i)) =
    Measure.pi (fun i => (ν : Measure (∀ i, B i)).map (fun x => x i)) at hlim
  rw [hlaw] at hlim
  have heval (i : ι) : (P'.map (fun ω j => X j ω)).map (fun x => x i) = P'.map (X i) := by
    rw [Measure.map_map (measurable_pi_apply i) (Measurable.of_eval hX)]
    rfl
  simp_rw [heval] at hlim
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mpr hlim

end PositiveQMetric

#print axioms PositiveQMetric.independent_blocks_of_tendsto_joint_law
