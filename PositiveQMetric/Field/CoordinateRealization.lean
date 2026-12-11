import PositiveQMetric.Field.Mollifier
import HigherDimLQGMetric.Field.StandardBorel

/-! # Reconstructing a random distribution from a proved coordinate law

The existing countable Borel embedding of distributions supplies reconstruction. The theorem
is an internal law-transfer tool; no regularity or source construction is assumed as a new
field hypothesis. Its applications must prove the coordinate-law equality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace PositiveQMetric

/-- A random family with the coordinate law of an actual random distribution has a measurable
distribution realization on its own probability space, with every original test pairing. -/
theorem exists_distribution_of_coordinate_law {d : ℕ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    (Z : Ω → Test d → ℝ) (hZ : Measurable Z)
    (h : Ω' → Distribution d) (hh : Measurable h)
    (hlaw : P.map Z = P'.map (fun ω φ => h ω φ)) :
    ∃ H : Ω → Distribution d, Measurable H ∧ ∀ φ : Test d,
      (fun ω => H ω φ) =ᵐ[P] (fun ω => Z ω φ) := by
  let U : TopologicalSpace.Opens (Space d) := ⊤
  let e := HigherDimLQGMetric.measurableEmbedding_pairJ U
  let proj : (Test d → ℝ) → (HigherDimLQGMetric.CoordJ → ℝ) :=
    fun a j => a (HigherDimLQGMetric.comb U j)
  have hp : Measurable proj := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  let R : (Test d → ℝ) → Distribution d := e.invFun ∘ proj
  have hR : Measurable R := e.measurable_invFun.comp hp
  have hRE : ∀ g : Distribution d, R (fun φ => g φ) = g := fun g => e.leftInverse_invFun g
  refine ⟨R ∘ Z, hR.comp hZ, fun φ => ?_⟩
  let A : Set (Test d → ℝ) := {a | R a φ = a φ}
  have hA : MeasurableSet A := measurableSet_eq_fun
    ((HigherDimLQGMetric.measurable_distOn_apply φ).comp hR) (measurable_pi_apply φ)
  have hE : Measurable (fun ω (φ : Test d) => h ω φ) :=
    measurable_pi_iff.mpr fun φ => (HigherDimLQGMetric.measurable_distOn_apply φ).comp hh
  have hae : ∀ᵐ a ∂(P'.map (fun ω φ => h ω φ)), a ∈ A := by
    apply (ae_map_iff hE.aemeasurable hA).mpr
    exact Filter.Eventually.of_forall fun ω => congrArg (fun g : Distribution d => g φ) (hRE (h ω))
  rw [← hlaw] at hae
  exact (ae_map_iff hZ.aemeasurable hA).mp hae

end PositiveQMetric
