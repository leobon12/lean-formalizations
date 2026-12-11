import PositiveQMetric.Lit.ESCountableSigma
import PositiveQMetric.Lit.ESCountableTerm
import LQGMetric.Papers.LM.T1_7E1

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace PositiveQMetric.Lit

/-- Lemma 2.4 (2.12) for countably many independent coordinates. The sum
and variance are extended nonnegative reals, so a divergent sum is allowed. -/
theorem efronStein_countable
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℕ → Type*} [mE : ∀ i, MeasurableSpace (E i)]
    {Z Z' : ∀ i, Ω → E i}
    (hZ : ∀ i, Measurable (Z i)) (hZ' : ∀ i, Measurable (Z' i))
    (hind : iIndep (LQGMetric.esCopySigma Z Z') P)
    (hlaw : ∀ i, P.map (Z' i) = P.map (Z i))
    {f : (∀ i, E i) → ℝ} (hf : Measurable f)
    (hF : MemLp (fun ω => f (fun i => Z i ω)) 2 P) :
    evariance (fun ω => f (fun i => Z i ω)) P ≤
      ∑' i, ∫⁻ ω, ENNReal.ofReal (max
        (f (Function.update (fun j => Z j ω) i (Z' i ω)) - f (fun j => Z j ω)) 0 ^ 2) ∂P := by
  let G := fun i => (mE i).comap (Z i)
  have hle : ∀ i, G i ≤ m₀ := fun i => (hZ i).comap_le
  have hi : iIndep G P := by
    simpa only [G, LQGMetric.esCopySigma, Sum.elim_inl, Function.comp_def] using
      hind.precomp Sum.inl_injective
  have hm : StronglyMeasurable[⨆ i, G i] (fun ω => f (fun j => Z j ω)) :=
    (hf.comp (LQGMetric.es_measurable_vec fun i => le_iSup G i)).stronglyMeasurable
  refine (efronStein_countable_sigma G hle hi hm hF).trans ?_
  apply ENNReal.tsum_le_tsum
  intro i
  have hres := ofReal_integral_eq_lintegral_ofReal
    (hF.sub (hF.condExp one_le_two (m := ⨆ j : {j // j ≠ i}, G j.val))).integrable_sq
    (ae_of_all _ fun ω => sq_nonneg _)
  simp only [Pi.sub_apply] at hres
  rw [← hres]
  rw [efronStein_countable_term hZ hZ' hind hlaw hf hF i]
  exact LQGMetric.LM.t17e_ofReal_integral_le (fun ω => sq_nonneg _)

end PositiveQMetric.Lit
