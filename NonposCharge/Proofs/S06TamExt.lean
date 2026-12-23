import NonposCharge.Checks.S04
import NonposCharge.Proofs.S10NorB

/-!
# Proposition 6.3 (`prop:tame`): mesh points after an extension of the probability space

Every setup is, without any change of its fields, a setup on the product of its probability space with uniform variables, where mesh points exist.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal unitInterval

namespace NonposCharge.Proofs.S06Tam

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- A setup composed with a measure preserving map. -/
def pull (S : Setup K P) {e : Ω' → Ω} (he : MeasurePreserving e P' P) : Setup K P' where
  W v p := S.W v (e p)
  H s t x p := S.H s t x (e p)
  Hfine p := S.Hfine (e p)
  g p := S.g (e p)
  whiteNoise := isWhiteNoise_comp S.whiteNoise he
  band s t hst := ⟨fun p => (S.band s t hst).continuous (e p), fun x => ((S.band s t hst).measurable x).comp he.measurable,
    fun x => he.quasiMeasurePreserving.ae_eq_comp ((S.band s t hst).ae_eq x)⟩
  band_self s x p := S.band_self s x (e p)
  fine := ⟨S.fine.measurable.comp he.measurable, fun φ => he.quasiMeasurePreserving.ae_eq_comp (S.fine.ae_pairing φ)⟩
  coarse := ⟨fun p => S.coarse.continuous (e p), fun x => (S.coarse.measurable x).comp he.measurable,
    fun x => he.quasiMeasurePreserving.ae_eq_comp (S.coarse.ae_eq x)⟩

theorem insertedOne_pull (S : Setup K P) {e : Ω' → Ω} (he : MeasurePreserving e P' P) (ξ : ℝ) (t : ℝ≥0) (z y : Space d) (p : Ω') :
    (pull S he).insertedOne ξ t z y p = S.insertedOne ξ t z y (e p) := by
  unfold Setup.insertedOne
  rw [(pull S he).bandCov_eq_integral t.coe_nonneg, S.bandCov_eq_integral t.coe_nonneg]
  rfl

/-- To bound the outer measure of an event of a setup it suffices to bound its preimage on an extension with mesh points. -/
theorem exists_mesh (S : Setup K P) (ξ : ℝ) : ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (e : Ω' → Ω)
    (he : MeasurePreserving e P' P), Nonempty (MeshPoints (pull S he) ξ) ∧ ∀ A : Set Ω, P A ≤ P' (e ⁻¹' A) := by
  have := S.isProbabilityMeasure
  obtain ⟨S₁, hW, ⟨X⟩⟩ := MeshPoints.exists_extension K ξ S.whiteNoise
  have he : MeasurePreserving (Prod.fst : Ω × (ℕ × Zd d → I) → Ω) (P.prod (Measure.infinitePi fun _ => volume)) P :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  refine ⟨Ω × (ℕ × Zd d → I), inferInstance, _, _, he, ⟨⟨X.unif, X.sampler, X.measurable_unif, X.map_unif, X.iIndepFun_unif, ?_, X.measurable_sampler, X.sampler_mem,
    X.sampler_congr, X.map_sampler_eq⟩⟩, fun A => ?_⟩
  · have h := X.indepFun_noise
    simp only [hW] at h
    exact h
  · have e : (Prod.fst ⁻¹' A : Set (Ω × (ℕ × Zd d → I))) = A ×ˢ univ := by ext p; simp
    rw [e, Measure.prod_prod, measure_univ, mul_one]

end NonposCharge.Proofs.S06Tam
