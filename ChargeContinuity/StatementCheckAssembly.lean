import ChargeContinuity.StatementCanonical
import AllChargeCovariance.StatementCheckMetric
import SupercriticalLQGUniqueness.Frozen.ExistsUnique_isLFPPExponent
import SupercriticalLQGUniqueness.Frozen.Exists_strongLQGMetric_lfppLimit

/-!
# Tests: the main statements fit together

* `exists_isCanonicalMetric`: for every `d ≥ 2` and every `ψ > 0` there is a canonical metric (the finished existence theorems for `d = 2` and `d ≥ 3`).
* `canonical_of_T1`: Corollary 9.2 follows from the Main theorem and Section 9.2. `canonicalValues_of_T3`: the same for Corollary 8.3. The hypotheses `T1`, `T3`, `S92` are the statements of the theorems in `Proofs.lean`.
-/

set_option autoImplicit false
open MeasureTheory
open PositiveQMetric AllChargeCovariance StrongConfluence
open scoped ENNReal

namespace ChargeContinuity.ST

theorem exists_isCanonicalMetric {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ} (hψ : 0 < ψ) : ∃ (q : ℝ) (D : Distr d → LSCMetric (Space d)), IsCanonicalMetric ψ d q D := by
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨Q, hQ, -⟩ := SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ⟨ψ, hψ⟩
    obtain ⟨D, hD, -⟩ := SupercriticalLQGUniqueness.exists_strongLQGMetric_lfppLimit ⟨ψ, hψ⟩ Q hQ
    exact ⟨Q, _, .plane hψ hQ hD⟩
  · obtain ⟨K, hK⟩ := HigherDimLFPP.exists_isLFPPKernel d
    obtain ⟨D, hD⟩ := ST.exists_isStrongMetric hd ⟨K, hK⟩ hψ
    exact ⟨_, D, .higher hψ hd ⟨K, hK⟩ hD⟩

/-- **Corollary 9.2 from the Main theorem and Section 9.2**. -/
theorem canonical_of_T1 {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (T1 : ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), (∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) → (∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) →
      ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat)
    (S92 : ∀ {ψ q : ℝ} {D : Distr d → LSCMetric (Space d)}, IsCanonicalMetric ψ d q D → IsMetricAssignment K ψ (ψ * q) D)
    (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) :
    ∃ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat :=
  T1 (fun ψ => ψ * q ψ) D (fun ψ hψ => S92 (hD ψ hψ)) hN

/-- **Corollary 8.3 for the canonical metrics from Corollary 8.3 and Section 9.2**: `χ(t)/t` is the charge. -/
theorem canonicalValues_of_T3 {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (T3 : ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), (∀ ψ : ℝ, 0 < ψ → IsMetricAssignment K ψ (χ ψ) (D ψ)) → (∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ)) →
      ∀ Dhat : Distr d → ℝ → LSCMetric (Space d), IsContinuousModification D Dhat → ∀ φ : PinDensity (Space d), tsupport φ.toFun ⊆ Metric.closedBall 0 1 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d), IsSpherePinnedField h P →
          ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < ((χ t / t : ℝ) : EReal) →
            Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t)
    (S92 : ∀ {ψ q : ℝ} {D : Distr d → LSCMetric (Space d)}, IsCanonicalMetric ψ d q D → IsMetricAssignment K ψ (ψ * q) D)
    (q : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (hD : ∀ ψ : ℝ, 0 < ψ → IsCanonicalMetric ψ d (q ψ) (D ψ)) (hN : ∀ ψ : ℝ, 0 < ψ → IsNormalized (D ψ))
    (Dhat : Distr d → ℝ → LSCMetric (Space d)) (hDhat : IsContinuousModification D Dhat) (φ : PinDensity (Space d)) (hφ : tsupport φ.toFun ⊆ Metric.closedBall 0 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distr d) (hh : IsSpherePinnedField h P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (x y : Space d), 0 < t → max (upperThickness φ (h ω) x) (upperThickness φ (h ω) y) < (q t : EReal) →
      Dhat (h ω) t (x, y) < ∞ ∧ ContinuousAt (fun s => Dhat (h ω) s (x, y)) t := by
  filter_upwards [T3 (fun ψ => ψ * q ψ) D (fun ψ hψ => S92 (hD ψ hψ)) hN Dhat hDhat φ hφ P h hh] with ω hω t x y ht hxy
  exact hω t x y ht (by rwa [mul_div_cancel_left₀ _ ht.ne'])

end ChargeContinuity.ST
