import LQGMetric.Prob.EfronSteinCopy

/-! Lemma 2.4 (2.12), finite independent coordinates, with the paper's
new-minus-old positive-part orientation. -/

open MeasureTheory ProbabilityTheory

namespace PositiveQMetric.Lit

/-- Efron–Stein, (2.12), for a finite family and mutually independent copies. -/
theorem efronStein_finite
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z Z' : ∀ i, Ω → E i}
    (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {f : (∀ i, E i) → ℝ} (hf : Measurable f)
    (hF : MemLp (fun ω => f (fun i => Z i ω)) 2 P) :
    Var[fun ω => f (fun i => Z i ω); P] ≤
      ∑ i, ∫ ω, max (f (Function.update (fun j => Z j ω) i (Z' i ω)) -
        f (fun j => Z j ω)) 0 ^ 2 ∂P := by
  exact LQGMetric.efronStein_copy_posPart hZ hZ' hind hlaw hf hF

end PositiveQMetric.Lit
