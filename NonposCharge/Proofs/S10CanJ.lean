import NonposCharge.Proofs.S10CanI

/-!
# Proposition 10.5 (`prop:canonsystem`): the assembly

`canonical_scaleFamily_of_parts` has the conclusion of `canonical_scaleFamily`; its only additional hypotheses are the parts of `S10CanD`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Can

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

theorem canon_isScaleFamily.{u} (h1 : PartKey.{u} K ξ) (h2 : PartScaling.{u} K ξ) (h3 : PartLocal.{u} K ξ) (h4 : PartCert d ξ)
    (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    IsScaleFamily K ξ (S.canon ξ) where
  noise := canon_noise hd hξ hq S
  regular := canon_regular hd hξ hq S
  cocycle := canon_cocycle hd hξ hq S
  cameronMartin := canon_cameronMartin hd hξ hq S
  scaling := h2 hd hξ hq S
  local_indep := h3 hd hξ hq S
  certified := canon_certified h1 h4 hd hξ hq S
  bounds := canon_bounds h1 hd hξ hq S

/-- **Proposition 10.5** (`prop:canonsystem`) from the five parts. -/
theorem canonical_scaleFamily_of_parts.{u} (h1 : PartKey.{u} K ξ) (h2 : PartScaling.{u} K ξ) (h3 : PartLocal.{u} K ξ) (h4 : PartCert d ξ) (h5 : PartShell d ξ)
    (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    IsScaleFamily K ξ (S.canon ξ) ∧
    (∀ Pi : Measure (S.limitSet ξ), IsProbabilityMeasure Pi → MeasurePreserving (S.canon ξ).shift Pi Pi →
      IsScaleSystem K ξ (S.canon ξ) Pi) ∧
    ∀ ω : S.limitSet ξ,
      (∃ ω' : S.limitSet ξ, (S.canon ξ).law ω' = ((S.canon ξ).law ω).map (fun p => (p.1, p.2.2, p.2.1)) ∧
        ∀ j, (S.canon ξ).kD j ω' = (S.canon ξ).kE j ω ∧ (S.canon ξ).kE j ω' = (S.canon ξ).kD j ω) ∧
      ∀ X : Triple d → ExtMetric (Space d), (X = fun p => p.2.1) ∨ (X = fun p => p.2.2) →
        (∀ᵐ p ∂(S.canon ξ).law ω, 0 < shellDist (X p) ∧ shellDist (X p) < ∞) ∧
        ∫⁻ p, (shellDist (X p))⁻¹ ∂(S.canon ξ).law ω = 1 := by
  have hA := canon_isScaleFamily h1 h2 h3 h4 hd hξ hq S
  have hb := (limitSet_compact hd hξ hq S).2.2.2.1
  obtain ⟨-, hcD, hcE⟩ := S10Lim.canon_continuous (ξ := ξ) S
  exact ⟨hA, fun Pi hPi hinv => { hA with
      borel := canon_borel hd hξ hq S
      measurable_kD := fun j => (hcD j).measurable
      measurable_kE := fun j => (hcE j).measurable
      measurable_law := canon_measurable_law hd hξ hq S
      probability := hPi
      invariant := hinv },
    fun ω => ⟨exists_swap hd hξ hq S ω, canon_shell h1 h5 hd hξ hq S hA ω⟩⟩

end NonposCharge.Proofs.S10Can
