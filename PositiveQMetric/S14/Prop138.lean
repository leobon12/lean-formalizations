import PositiveQMetric.S14.MeshAssembly
import PositiveQMetric.S14.FineRestoration

/-!
# Proposition 13.8 from the assembled Lemma 13.7

Paper Proposition 13.8 and (13.10), text lines 3126–3212. The joint
SV-14.11–13 event produced by `meshCoreEventBound_of_steps` has mesh spacings
`r 2^-ℓ` and ratio sequence `β_ℓ = C_τ 2^{5τℓ}`; for `τ < 1/5` the tail charge
`Σ 2^-ℓ β_ℓ` is a convergent geometric series (blueprint SV-14.14: `1 - 5τ > 0`).
This file plugs it into `exists_mixed_connector_seed_event` (SV-14.14) and
`exists_fine_mixedSuccess` (SV-14.17).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- `Σ_ℓ 2^-ℓ · C 2^{5τℓ}` converges for `τ < 1/5`. -/
theorem summable_rscale_mul_pow {C τ : ℝ} (hτ5 : τ < 1 / 5) :
    Summable (fun ℓ : ℕ => rscale ℓ * (C * (2 : ℝ) ^ (5 * τ * ℓ))) := by
  have hq : (2⁻¹ : ℝ) * (2 : ℝ) ^ (5 * τ) < 1 := by
    have h1 : (2 : ℝ) ^ (5 * τ) < 2 := by
      calc (2 : ℝ) ^ (5 * τ) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    linarith
  have hq0 : 0 ≤ (2⁻¹ : ℝ) * (2 : ℝ) ^ (5 * τ) := by positivity
  have hs := (summable_geometric_of_lt_one hq0 hq).mul_left C
  refine hs.congr fun ℓ => ?_
  unfold rscale
  have h : (2 : ℝ) ^ (5 * τ * ℓ) = ((2 : ℝ) ^ (5 * τ)) ^ ℓ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h, mul_pow]
  ring

/-- SV-14.14 from the assembled SV-14.11–13 event. -/
theorem exists_mixed_connector_seed_event_of_mesh {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (hd : 0 < d) (D E : Ω → LSCMetric (Fin d → ℝ))
    {Cτ τ : ℝ} (hCτ : 0 < Cτ) (hτ5 : τ < 1 / 5) (R : ℝ → ℝ)
    (sD : (Fin d → ℝ) → ℝ → Ω → ℝ)
    (hR : ∀ r, 0 < r → 0 < R r) (hsD : ∀ z r ω, 0 < r → 0 < sD z r ω)
    (hmesh : MeshCoreEventBound P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ)) R sD)
    (hinv : DInverseCrossingInput P D sD) :
    FullMixedEventBound P D E R :=
  fullMixedEventBound_of_mesh P hd D E rscale _ R sD
    (fun ℓ => by positivity) (summable_rscale_mul_pow hτ5) hR hsD hmesh hinv

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.summable_rscale_mul_pow
#print axioms PositiveQMetric.S14.exists_mixed_connector_seed_event_of_mesh

namespace PositiveQMetric.S14

open MeasureTheory

/-- SV-14.10 → SV-14.12: the fine shell inverse moments used by
`meshCoreEventBound_of_steps` (hypothesis `hmom`) are exactly the conclusion of
`fine_inverse_crossing_moment_bound`, from a full-field inverse crossing moment of
order `2a` (Theorem 11.1 / §12 for canonical metrics, Lemma 13.2 for strong ones)
and a Gaussian exponential moment of the coarse correction (Lemma 2.5). -/
theorem fineShell_moment_of_full {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → LSCMetric (Fin d → ℝ)) {ξ a : ℝ} (hξ : 0 ≤ ξ) (ha : 0 ≤ a)
    (G : ℕ → Space d → Ω → ℝ) (r : ℝ) (m : Bool) (ℓ : ℕ) (v : Space d)
    (hcont : ∀ ω, Continuous ((fun x => Real.exp (-(ξ * G (ℓ + 1) x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    (c : ℝ) (g O h : Ω → ℝ) (Cfull Cgauss : NNReal)
    (hG : ∀ᵐ ω ∂P, ∀ x ∈ shellSet (r * rscale ℓ) ((coordEquiv d).symm v),
      |G (ℓ + 1) x ω - g ω| ≤ O ω)
    (hF : AEMeasurable (fun ω => (ENNReal.ofReal c * ENNReal.ofReal (Real.exp (ξ * h ω))) /
      (toSpace (cond m (E ω) (D ω)).toExtMetric).internalSetDist
        (shellSet (r * rscale ℓ) ((coordEquiv d).symm v))
        (shellIn (r * rscale ℓ) ((coordEquiv d).symm v))
        (shellOut (r * rscale ℓ) ((coordEquiv d).symm v))) P)
    (hB : AEMeasurable (fun ω => ξ * (g ω - h ω + O ω)) P)
    (hfull : (∫⁻ ω, ((ENNReal.ofReal c * ENNReal.ofReal (Real.exp (ξ * h ω))) /
      (toSpace (cond m (E ω) (D ω)).toExtMetric).internalSetDist
        (shellSet (r * rscale ℓ) ((coordEquiv d).symm v))
        (shellIn (r * rscale ℓ) ((coordEquiv d).symm v))
        (shellOut (r * rscale ℓ) ((coordEquiv d).symm v))) ^ (2 * a) ∂P) ≤ Cfull)
    (hgauss : (∫⁻ ω, ENNReal.ofReal
      (Real.exp ((2 * a) * (ξ * (g ω - h ω + O ω)))) ∂P) ≤ Cgauss) :
    (∫⁻ ω, (ENNReal.ofReal c /
      fineShellCrossing D E ξ G r m ℓ v ω (hcont ω)) ^ a ∂P) ≤
        (Cfull : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (Cgauss : ℝ≥0∞) ^ (1 / (2 : ℝ)) :=
  fine_inverse_crossing_moment_bound P (fun ω => toSpace (cond m (E ω) (D ω)).toExtMetric)
    hξ ha (fun ω x => G (ℓ + 1) x ω) hcont _ _ _ g O h (ENNReal.ofReal c) Cfull Cgauss
    hG hF hB hfull hgauss

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.fineShell_moment_of_full
