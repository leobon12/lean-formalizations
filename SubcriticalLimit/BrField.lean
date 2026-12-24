import SubcriticalLimit.BrProp
import SubcriticalLimit.MxWn
import SubcriticalLimit.MxGrid

/-!
# Proposition 4.2 and Corollary 4.3 for the white-noise field of Section 2

At every point the integer heights `k ↦ H_k(z)` form a Gaussian walk, and the mesh `κ e^{-n} ℤ^d` has `O(e^{dn})` points in a ball, so the abstract statements apply.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open PositiveQMetric NonposCharge
open SubcriticalLimit.Mx (Ht qd gridF hvec Ht_ae cov_Ht hasLaw_Ht card_gridF)

namespace SubcriticalLimit.Br

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(H_k(z))_k` is a Gaussian walk. -/
theorem isWalk_Ht (S : Setup K P) (z : Space d) : IsWalk P fun k : ℕ => Ht S k z := by
  refine ⟨?_, fun k => ?_, fun j k hjk => ?_⟩
  · exact (S.whiteNoise.isGaussianProcess_comp fun k : ℕ => hvec K k z).congr fun k => (Ht_ae S k.cast_nonneg z).symm
  · rw [(hasLaw_Ht S k.cast_nonneg z).integral_eq]; simp
  · rw [cov_Ht S j.cast_nonneg k.cast_nonneg, min_eq_left (Nat.cast_le.2 hjk)]
    simp [kernelCovariance_zero]

omit [NeZero d] in
theorem le_qd_sq : (d : ℝ) ≤ qd d ^ 2 / 2 := by
  unfold qd
  rw [Real.sq_sqrt (by positivity)]; linarith

/-- **Corollary 4.3 for the field**: `near n x` is any choice of a point of the mesh next to `x ∈ J`; (3.6) and (3.7) are hypotheses on `ω`. -/
theorem field_tail_sum (S : Setup K P) {p κ ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ : 0 < κ) (hρ : 0 ≤ ρ) {J : Set (Space d)}
    {near : ℕ → Space d → Space d} (hnear : ∀ᶠ n in atTop, ∀ x ∈ J, near n x ∈ gridF d κ ρ n) (a₀ : ℝ) :
    ∀ᵐ ω ∂P, OscBound (qd d) p J near (fun k x => Ht S k x ω) → (∀ a, 0 < a → a < a₀ → LowerBound (qd d) a J fun k x => Ht S k x ω) →
      ∀ η θ : ℝ, 0 < η → 0 < θ → θ < η * a₀ →
      ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ ∀ m : ℕ, m₀ ≤ m → ∀ x ∈ J,
        Summable (fun n : ℕ => Real.exp (-(η * (qd d * (m + n : ℕ) - Ht S (m + n : ℕ) x ω)))) ∧
        ∑' n : ℕ, Real.exp (-(η * (qd d * (m + n : ℕ) - Ht S (m + n : ℕ) x ω))) ≤ C * (m : ℝ) ^ (-θ) := by
  have := S.isProbabilityMeasure
  exact tail_sum_uniform' (q := qd d) (H := fun k x => Ht S k x) (d := d) (Real.sqrt_nonneg _)
    le_qd_sq hp0 hp1 (card_gridF hκ hρ) (fun n z _ => isWalk_Ht S z) hnear a₀

/-- **Proposition 4.2 for the field.** -/
theorem field_visits (S : Setup K P) {p κ ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hκ : 0 < κ) (hρ : 0 ≤ ρ) {J : Set (Space d)}
    {near : ℕ → Space d → Space d} (hnear : ∀ᶠ n in atTop, ∀ x ∈ J, near n x ∈ gridF d κ ρ n) :
    ∀ᵐ ω ∂P, (∃ a, 0 < a ∧ LowerBound (qd d) a J fun k x => Ht S k x ω) → OscBound (qd d) p J near (fun k x => Ht S k x ω) →
      ∀ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ x ∈ J,
        ((Finset.Icc N (2 * N)).filter fun k : ℕ => qd d * k - Ht S k x ω ≤ B * Real.log N).card ≤ Real.log N ^ 4 := by
  have := S.isProbabilityMeasure
  exact visits_polylog (q := qd d) (H := fun k x => Ht S k x) (d := d) (Real.sqrt_nonneg _)
    le_qd_sq hp0 hp1 (card_gridF hκ hρ) (fun n z _ => isWalk_Ht S z) hnear

end SubcriticalLimit.Br
