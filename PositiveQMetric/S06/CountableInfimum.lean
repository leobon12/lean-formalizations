import PositiveQMetric.S06.Objective
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Countable measurable near-minimizers and logarithm integrability

Scalar implementation tools for SV-06.7, Lemma 6.1, paper text
lines 1363–1384. The least-index selection uses `measurable_find`.
The integrability lemma records exactly the positive lower bound and
one integrable competitor needed before Gaussian concentration.
-/

noncomputable section

open Set MeasureTheory

namespace PositiveQMetric

/-- A nonempty countable list of measurable costs admits a measurable strict
near-minimizer whenever its pointwise infimum is bounded below. -/
theorem countable_cost_measurable_near_minimizer
    {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℝ)
    (hf : ∀ k, Measurable (f k)) (hbelow : ∀ ω, BddBelow (range fun k => f k ω))
    {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun ω => ⨅ k, f k ω) ∧
      ∃ k : Ω → ℕ, Measurable k ∧ ∀ ω, f (k ω) ω < (⨅ j, f j ω) + ε := by
  classical
  have hF : Measurable (fun ω => ⨅ k, f k ω) := Measurable.iInf hf
  have hex : ∀ ω, ∃ k, f k ω < (⨅ j, f j ω) + ε := by
    intro ω
    obtain ⟨x, ⟨k, rfl⟩, hx⟩ := exists_lt_of_csInf_lt
      (range_nonempty (fun k => f k ω)) (lt_add_of_pos_right (⨅ k, f k ω) hε)
    exact ⟨k, hx⟩
  refine ⟨hF, fun ω => Nat.find (hex ω), ?_, fun ω => Nat.find_spec (hex ω)⟩
  exact measurable_find hex (fun k => measurableSet_lt (hf k) (hF.add_const ε))

/-- A positive lower bound and a single integrable upper competitor suffice for
the logarithm integrability required before Lemma 2.4. -/
theorem integrable_log_ratio_of_integrable_upper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Ω → ℝ} {C : ℝ} (hC : 0 < C) (hF : Measurable F)
    (hGlow : ∀ ω, 2 * C ≤ F ω) (hupper : ∀ ω, F ω ≤ G ω)
    (hG : Integrable G P) : Integrable (fun ω => Real.log (F ω / C)) P := by
  apply (hG.div_const C).mono' (hF.div_const C).log.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  have hr : 1 ≤ F ω / C := by
    apply (le_div_iff₀ hC).mpr
    linarith [hGlow ω]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hr)]
  exact (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hr)).trans
    (by have hu := div_le_div_of_nonneg_right (hupper ω) hC.le; linarith)

end PositiveQMetric

#print axioms PositiveQMetric.countable_cost_measurable_near_minimizer
#print axioms PositiveQMetric.integrable_log_ratio_of_integrable_upper
