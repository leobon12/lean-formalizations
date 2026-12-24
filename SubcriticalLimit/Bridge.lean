import SubcriticalLimit.SkelT2
import ChargeContinuity.Proofs

/-!
# Continuity in the parameter: the main theorems of `ChargeContinuity`, in the words of this library

`B00Bridge.stB00a`, `B00Bridge.stB00`: existence of the normalized strong metrics for all `ψ > 0` and their modification which is continuous in `ψ`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric
open AllChargeCovariance (IsStrongMetric setCharge)
open HigherDimLQGMetric (IsNormalizedLGF)
open SubcriticalLimit

namespace SubcriticalLimit.B00Bridge
variable {d : ℕ}

theorem pinned_iff {Ω : Type*} [MeasurableSpace Ω] {h : Ω → Distribution d} {P : Measure Ω} : ChargeContinuity.IsSpherePinnedField h P ↔ IsNormalizedLGF h P :=
  ⟨fun ⟨a, b⟩ => ⟨(AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).1 a, b⟩, fun ⟨a, b⟩ => ⟨(AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 a, b⟩⟩

theorem normalized_iff {D : Distribution d → LSCMetric (Space d)} : ChargeContinuity.IsNormalized D ↔ Skel.CC.IsNormalized D :=
  ⟨fun H _ _ P _ h hh => H P h (pinned_iff.2 hh), fun H _ _ P _ h hh => H P h (pinned_iff.1 hh)⟩

theorem canonical_iff (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} :
    (∃ q, ChargeContinuity.IsCanonicalMetric ψ d q D) ↔ IsStrongMetric ψ (setCharge K ψ) D := by
  refine ⟨fun ⟨q, h⟩ => ?_, fun h => ⟨_, .higher hψ hd K h⟩⟩
  cases h with
  | plane => omega
  | higher _ _ K' h => rwa [AllChargeCovariance.ST.setCharge_kernel hd K K' hψ] at h

theorem lscContinuous {M : ℝ → LSCMetric (Space d)} (h : ChargeContinuity.LscContinuous M) : Skel.CC.LscContinuous M :=
  fun ψn ψ h1 h2 h3 => ⟨(h ψn ψ h1 h2 h3).lower, (h ψn ψ h1 h2 h3).recovery⟩

theorem modification {D : ℝ → Distribution d → LSCMetric (Space d)} {Dhat : Distribution d → ℝ → LSCMetric (Space d)} (H : ChargeContinuity.IsContinuousModification D Dhat) :
    Skel.CC.IsContinuousModification D Dhat :=
  ⟨fun P _ h hh => H.modification P h (pinned_iff.2 hh), fun P _ h hh => (H.continuous P h (pinned_iff.2 hh)).mono fun _ => lscContinuous⟩

/-- `H` is the type of `ChargeContinuity.exists_canonical_normalized` -/
theorem stB00a (hd : 3 ≤ d)
    (H : ∀ {d : ℕ}, 2 ≤ d → ∃ (q : ℝ → ℝ) (D : ℝ → ChargeContinuity.Distr d → LSCMetric (Space d)), ∀ ψ : ℝ, 0 < ψ → ChargeContinuity.IsCanonicalMetric ψ d (q ψ) (D ψ) ∧ ChargeContinuity.IsNormalized (D ψ)) :
    Skel.StB00a d := fun K => by
  obtain ⟨q, D, H⟩ := H (d := d) (by omega)
  exact ⟨D, fun ψ hψ => ⟨(canonical_iff hd K hψ).1 ⟨q ψ, (H ψ hψ).1⟩, normalized_iff.1 (H ψ hψ).2⟩⟩

/-- `H` is the type of `ChargeContinuity.canonical_continuous_modification` -/
theorem stB00 (hd : 3 ≤ d)
    (H : ∀ {d : ℕ}, 2 ≤ d → ∀ (q : ℝ → ℝ) (D : ℝ → ChargeContinuity.Distr d → LSCMetric (Space d)), (∀ ψ : ℝ, 0 < ψ → ChargeContinuity.IsCanonicalMetric ψ d (q ψ) (D ψ)) →
      (∀ ψ : ℝ, 0 < ψ → ChargeContinuity.IsNormalized (D ψ)) → ∃ Dhat : ChargeContinuity.Distr d → ℝ → LSCMetric (Space d), ChargeContinuity.IsContinuousModification D Dhat) :
    Skel.StB00 d := fun K D hD hN => by
  obtain ⟨Dhat, H⟩ := H (d := d) (by omega) (fun ψ => setCharge K ψ) D (fun ψ hψ => .higher hψ hd K (hD ψ hψ)) fun ψ hψ => normalized_iff.2 (hN ψ hψ)
  exact ⟨Dhat, modification H⟩

end SubcriticalLimit.B00Bridge
