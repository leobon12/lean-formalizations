import PositiveQMetric.Prelim.E21Regularization
import HigherDimLFPP.Field.SupBounds

/-! The bounded change of sharp cutoff in Lemma 2.6. This is uniform in
every pair of cutoffs whose ratio stays bounded. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open HigherDimLFPP

namespace PositiveQMetric

/-- A bounded ratio of sharp cutoffs gives a Gaussian supremum error of
order `sqrt(log(1/a)+1)`, with constants independent of Q. -/
theorem sharp_cutoff_comparison
    {d : ℕ} [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {M R : ℝ} (hM : 1 ≤ M) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 → b ≤ M * a →
      ∀ {H₁ H₂ : Rd d → Ω → ℝ}, IsBandVersion P W κ a 1 H₁ →
      IsBandVersion P W κ b 1 H₂ → ∀ (x₀ : Rd d) {u : ℝ}, 0 ≤ u →
      P {ω | C * Real.sqrt (Real.log (1 / a) + 1) + u <
        ⨆ z : Osc.box x₀ R, |H₁ z ω - H₂ z ω|} ≤
        ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (Real.log M + 1)))) := by
  obtain ⟨L₀, hL₀, hinc⟩ := exists_norm_bandVec_sub_sq_le hκ
  let L := L₀ + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have hV : 0 < Real.log M + 1 := by
    have := Real.log_nonneg hM
    linarith
  obtain ⟨C, hC, hcompare⟩ := gaussian_regularization_comparison (d := d) hL hV hR
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a b} ha hab hb1 hbM {H₁ H₂} h₁ h₂ x₀ {u} hu => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hv : ∀ z : Rd d, ‖bandVec κ a b z‖ ^ 2 ≤ Real.log M + 1 := by
    intro z
    rw [norm_bandVec_sq hκ ha hab]
    have hlog := Real.log_le_log (div_pos hb ha) ((div_le_iff₀ ha).mpr hbM)
    linarith
  have hinc' : ∀ z w : Rd d,
      ‖bandVec κ a b z - bandVec κ a b w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro z w
    refine (hinc a ha b z w).trans ?_
    gcongr
    dsimp [L]
    linarith
  have hdiff := SupB.sub_isBandVersion hκ hW ha hab hb1 h₁ h₂
  exact hcompare hW ha (hab.trans hb1) (bandVec κ a b) hv hinc' H₁ H₂
    h₁.continuous h₂.continuous h₁.measurable h₂.measurable hdiff.ae_eq x₀ hu

end PositiveQMetric

#print axioms PositiveQMetric.sharp_cutoff_comparison
