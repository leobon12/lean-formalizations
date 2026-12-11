import HigherDimLQGMetric.Field.StandardBorel
import HigherDimLFPP.Field.WhiteNoise
import HigherDimLQGMetric.LGF.Exists

/-! # Appendix A.1: the library's distribution and white-noise coordinates

The complete metric below is compatible with the cylinder sigma field; it is
not asserted to be the usual weak distribution topology. The library models
white noise as an isonormal process, rather than a pointwise linear L² dual.
-/

noncomputable section

open MeasureTheory TopologicalSpace

namespace PositiveQMetric.Appendix

open HigherDimLFPP (Rd)
open HigherDimLQGMetric

/-- A.1: the actual distribution carrier admits a complete separable metric
whose Borel sigma field is exactly the existing cylinder sigma field. -/
theorem lemmaA1_complete_separable_model {d : ℕ} (U : Opens (Rd d)) :
    ∃ m : MetricSpace (DistOn U),
      @CompleteSpace (DistOn U) m.toUniformSpace ∧
      @SeparableSpace (DistOn U) m.toUniformSpace.toTopologicalSpace ∧
      @borel (DistOn U) m.toUniformSpace.toTopologicalSpace = DistOn.measurableSpace U := by
  obtain ⟨t, hB, hP⟩ := (inferInstance : StandardBorelSpace (DistOn U)).polish
  obtain ⟨m, hm, hc⟩ := hP.toIsCompletelyMetrizableSpace.complete
  refine ⟨m, hc, ?_, ?_⟩
  · rw [hm]
    let : TopologicalSpace (DistOn U) := t
    let : SecondCountableTopology (DistOn U) := hP.toSecondCountableTopology
    infer_instance
  · rw [hm]
    exact hB.measurable_eq.symm

/-- A.1: countably many smooth compact-test pairings generate the whole field
sigma field and determine the entire distribution. -/
theorem lemmaA1_countable_test_coordinates {d : ℕ} (U : Opens (Rd d)) :
    DistOn.measurableSpace U = MeasurableSpace.comap
        (fun (h : DistOn U) (j : ℕ × ℕ) => h (distGen U j)) MeasurableSpace.pi ∧
      Function.Injective (fun (h : DistOn U) (j : ℕ × ℕ) => h (distGen U j)) :=
  ⟨distOn_measurableSpace_eq_comap U, injective_distOn_pairings U⟩

/-- A.1: agreement of all countably many field coordinates on one event gives
agreement of the fields on that same event. -/
theorem lemmaA1_retain_entire_field {d : ℕ} {Ω : Type*} (U : Opens (Rd d))
    (h g : Ω → DistOn U) (E : Set Ω)
    (hE : ∀ ω ∈ E, ∀ j : ℕ × ℕ, h ω (distGen U j) = g ω (distGen U j)) :
    ∀ ω ∈ E, h ω = g ω := by
  intro ω hω
  exact injective_distOn_pairings U (funext (hE ω hω))

/-- A.1: continuous Weyl perturbations stay on the same distribution carrier
and depend measurably on the field and continuous perturbation. -/
theorem lemmaA1_continuous_perturbation {d : ℕ} :
    Measurable (fun p : DistRd d × C(Rd d, ℝ) => addFun p.1 p.2) ∧
      ∀ h : DistRd d, ∀ f : C(Rd d, ℝ), ∀ φ : TestRd d,
        addFun h f φ = h φ + ∫ x, φ x * f x :=
  ⟨measurable_addFun, addFun_apply⟩

/-- A.1 in the library's isonormal representation: white noise exists on the
complete separable canonical coordinate space `ℕ → ℝ` with its Borel sigma field. -/
theorem lemmaA1_white_noise_model (d : ℕ) :
    PolishSpace (ℕ → ℝ) ∧ BorelSpace (ℕ → ℝ) ∧
      ∃ W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ,
        HigherDimLFPP.IsWhiteNoise LQGDimension.ExistAsm.stdP W :=
  ⟨inferInstance, inferInstance, HigherDimLFPP.exists_isWhiteNoise d⟩

/-- A.1 for the actual white-noise whole-space field of HigherDimLQGMetric:
both are realized on the same countable canonical coordinate space, and the
distribution pairings are the library's white-noise stochastic integrals. -/
theorem lemmaA1_white_noise_field_model {d : ℕ} (hd : 1 ≤ d) :
    ∃ (W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ) (h : (ℕ → ℝ) → DistRd d),
      HigherDimLFPP.IsWhiteNoise LQGDimension.ExistAsm.stdP W ∧
      IsWholeSpaceLGF h LQGDimension.ExistAsm.stdP ∧
      ∀ φ : TestRd d, (fun ω => h ω φ) =ᵐ[LQGDimension.ExistAsm.stdP]
        W (gramVec (subTheta φ)) :=
  exists_wn_realization hd

end PositiveQMetric.Appendix
