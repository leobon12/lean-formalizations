import NonposCharge.Proofs.S11Mar
import NonposCharge.Proofs.S10CanB
import NonposCharge.Proofs.S10Nor

/-!
# Theorem 11.1 (`thm:rigidity`), part A: reduction to (11.1)

`reduce`: if `P_ω[D = E] = 1` is not true for `Π`-almost every `ω`, then `Π` conditioned on the environments with `P_ω[D ≠ E] > 0` gives a normalized scale system with (11.1). The set of these environments is
invariant up to a null set by (S3) and `κ = κ'`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Rig

variable {d : ℕ}

/-- The regular pairs with `D = E`. -/
def eqPair (d : ℕ) : Set (ExtMetric (Space d) × ExtMetric (Space d)) :=
  {s | IsLocallyRegular s.1 ∧ IsLocallyRegular s.2 ∧ s.1.fam = s.2.fam}

theorem measurableSet_eqPair : MeasurableSet (eqPair d) := by
  have := S10Can.std (d := d)
  exact (measurable_fst measurableSet_isLocallyRegular).inter ((measurable_snd measurableSet_isLocallyRegular).inter
    (measurableSet_eq_fun (measurable_fam.comp measurable_fst) (measurable_fam.comp measurable_snd)))

theorem mem_eqPair {s : ExtMetric (Space d) × ExtMetric (Space d)} (h1 : IsLocallyRegular s.1) (h2 : IsLocallyRegular s.2) :
    s ∈ eqPair d ↔ s.1 = s.2 := by
  refine ⟨fun h => ?_, fun h => ⟨h1, h2, congrArg _ h⟩⟩
  rw [← NonposCharge.famMet_fam h1, h.2.2, NonposCharge.famMet_fam h2]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O}

theorem ae_eq_iff (hA : IsScaleFamily K ξ A) (ω : O) : (∀ᵐ p ∂A.law ω, p.2.1 = p.2.2) ↔ A.law ω {p | p.2 ∈ eqPair d}ᶜ = 0 := by
  rw [← mem_ae_iff]
  constructor
  · intro h
    filter_upwards [h, hA.regular ω] with p h1 h2 using (mem_eqPair h2.1 h2.2).2 h1
  · intro h
    filter_upwards [h, hA.regular ω] with p h1 h2 using (mem_eqPair h2.1 h2.2).1 h1

/-- If `D = E` almost surely under `P_ω`, then also under `P_{θω}`. -/
theorem ae_eq_shift (hA : IsScaleFamily K ξ A) (ω : O) (hk : ∀ j, A.kE j ω = A.kD j ω) (h : ∀ᵐ p ∂A.law ω, p.2.1 = p.2.2) :
    ∀ᵐ p ∂A.law (A.shift ω), p.2.1 = p.2.2 := by
  obtain ⟨V⟩ := hA.nonempty_field ω
  have hX := Nor.aemeasurable_zoomX hA ω V 1 Nor.isDyadic_zero
  have h3 : (A.law ω).map (Nor.zoomX ξ (A.kD 1 ω) (A.kE 1 ω) (V.1.H 0 (1 : ℕ)) 0 1) = (A.law (A.shift ω)).map fun p => (lowNoise p.1, p.2) :=
    (hA.scaling ω V 1 0 Nor.isDyadic_zero).2
  have hM : MeasurableSet {t : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) | t.2 ∈ eqPair d} := measurable_snd measurableSet_eqPair
  have h1 : ∀ᵐ t ∂(A.law ω).map (Nor.zoomX ξ (A.kD 1 ω) (A.kE 1 ω) (V.1.H 0 (1 : ℕ)) 0 1), t.2 ∈ eqPair d := by
    refine (ae_map_iff hX hM).2 ?_
    filter_upwards [h, hA.regular ω] with p hp hr
    have hc : Continuous fun x => V.1.H 0 (1 : ℕ) x p := V.1.continuous_H (Nat.cast_nonneg _) p
    refine (mem_eqPair (Nor.zoomMet_isLocallyRegular ξ _ hc 0 1 hr.1) (Nor.zoomMet_isLocallyRegular ξ _ hc 0 1 hr.2)).2 ?_
    change zoomMet ξ (A.kD 1 ω) _ 0 1 p.2.1 = zoomMet ξ (A.kE 1 ω) _ 0 1 p.2.2
    rw [hk, hp]
  rw [h3] at h1
  exact (ae_eq_iff hA _).2 (mem_ae_iff.1 ((ae_map_iff Nor.measurable_low.aemeasurable hM).1 h1))

variable [MeasurableSpace O] {Pi : Measure O}

/-- Conditioning on (11.1). -/
theorem reduce (hS : IsScaleSystem K ξ A Pi) (hN : IsNormalized A Pi) (h : ¬ ∀ᵐ ω ∂Pi, ∀ᵐ p ∂A.law ω, p.2.1 = p.2.2) :
    ∃ Pi' : Measure O, IsScaleSystem K ξ A Pi' ∧ IsNormalized A Pi' ∧ IsUnequal A Pi' := by
  have hA := hS.toIsScaleFamily
  have := hS.probability
  let B : Set O := {ω | A.law ω {p | p.2 ∈ eqPair d}ᶜ ≠ 0}
  have hB : MeasurableSet B :=
    (((Measure.measurable_coe (measurable_snd measurableSet_eqPair).compl).comp hS.measurable_law) (measurableSet_singleton 0)).compl
  have hBω : ∀ ω, ω ∈ B ↔ ¬ ∀ᵐ p ∂A.law ω, p.2.1 = p.2.2 := fun ω => (not_congr (ae_eq_iff hA ω)).symm
  have hB0 : Pi B ≠ 0 := fun h0 => h ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω => not_not.1 (mt (hBω ω).2 hω))
  have hle : (A.shift ⁻¹' B : Set O) ≤ᵐ[Pi] B := by
    filter_upwards [hN] with ω hω h1
    exact (hBω ω).2 fun h2 => (hBω _).1 h1 (ae_eq_shift hA ω hω.1 h2)
  have hinv : (A.shift ⁻¹' B : Set O) =ᵐ[Pi] B :=
    ae_eq_of_ae_subset_of_measure_ge hle (hS.invariant.measure_preimage hB.nullMeasurableSet).ge
      (hS.invariant.measurable hB).nullMeasurableSet (measure_ne_top _ _)
  have hac : ProbabilityTheory.cond Pi B ≪ Pi := cond_absolutelyContinuous
  refine ⟨ProbabilityTheory.cond Pi B, { hS with probability := cond_isProbabilityMeasure hB0, invariant := ?_ }, hac.ae_le hN, ?_⟩
  · have h1 := (hS.invariant.restrict_preimage hB).smul_measure (Pi B)⁻¹
    rwa [Measure.restrict_congr_set hinv] at h1
  · have h1 : ∀ᵐ ω ∂ProbabilityTheory.cond Pi B, ω ∈ B := ae_cond_mem hB
    filter_upwards [h1] with ω hω
    exact pos_iff_ne_zero.2 fun h0 => (hBω ω).1 hω (ae_iff.2 h0)

end NonposCharge.Proofs.Rig
