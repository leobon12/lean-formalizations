import NonposCharge.Proofs.S10NorC

/-!
# Lemma 10.8 (`lem:normalize`), normalization of a scale system

`normalized_scaleSystem` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

namespace Nor

variable {O : Type*} {A : ScaleData d O}

theorem leMul_scE_iff (a t : PosReal) (p : Triple d) : LeMul t (scE d a⁻¹ p) ↔ LeMul ((a * t : PosReal) : ℝ) p := by
  refine forall_congr' fun x => forall_congr' fun y => ?_
  show smulMet a⁻¹ p.2.2 (x, y) ≤ ENNReal.ofReal t * p.2.1 (x, y) ↔ _
  rw [smulMet_apply, ofReal_mul, mul_assoc,
    ← ENNReal.mul_le_mul_iff_right (ofReal_ne_zero a) ENNReal.ofReal_ne_top (a := ENNReal.ofReal a), ← mul_assoc, ← ofReal_mul,
    mul_inv_cancel, Positive.val_one, ENNReal.ofReal_one, one_mul]

theorem measurable_inv_posReal : Measurable fun c : PosReal => c⁻¹ :=
  Measurable.subtype_mk (f := fun c : PosReal => (c : ℝ)⁻¹) (h := fun c => inv_pos.2 c.2) measurable_subtype_coe.inv

theorem isNormalized_normalize [NeZero d] [MeasurableSpace O] (Pi : Measure O) {O' : Set O} (h : MapsTo A.shift O' O')
    (hprob : ∀ ω, IsProbabilityMeasure (A.law ω)) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hO : ∀ ω ∈ O', A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) :
    IsNormalized (A.normalize O' h) (Pi.comap Subtype.val) := by
  refine Eventually.of_forall fun ω => ⟨fun _ => rfl, ?_, fun c hc => ?_⟩
  · rw [normalize_law, (scE d (cst A ω)⁻¹).measurableEmbedding.ae_map_iff]
    refine ((ae_leMul_iff hC₁ (hO _ ω.2) (cst A ω)).2 le_rfl).mono fun p hp => ?_
    exact (leMul_scE_iff (cst A ω) 1 p).2 (by rwa [mul_one])
  · rw [normalize_law, (scE d (cst A ω)⁻¹).measurableEmbedding.ae_map_iff]
    intro hae
    rcases le_or_gt c 0 with h0 | h0
    · have := hprob ω
      obtain ⟨p, hp⟩ := hae.exists
      obtain ⟨x, hx⟩ := exists_ne (0 : Space d)
      have h1 := hp x 0
      rw [ENNReal.ofReal_of_nonpos h0, zero_mul, nonpos_iff_eq_zero] at h1
      exact hx ((ExtMetric.eq_zero_iff _ _ _).1 h1)
    · have h1 := (ae_leMul_iff hC₁ (hO _ ω.2) (cst A ω * ⟨c, h0⟩)).1
        (hae.mono fun p hp => (leMul_scE_iff (cst A ω) ⟨c, h0⟩ p).1 hp)
      rw [Positive.val_mul] at h1
      have h2 := (cst A ω).2
      have h3 : (cst A ω : ℝ) * c < cst A ω := mul_lt_of_lt_one_right h2 hc
      exact absurd h1 (not_le.2 h3)

theorem comap_val_apply [MeasurableSpace O] {Pi : Measure O} {O' : Set O} (hm : MeasurableSet O') (h0 : Pi O'ᶜ = 0) (t : Set O) :
    Pi.comap (Subtype.val : O' → O) (Subtype.val ⁻¹' t) = Pi t := by
  rw [comap_subtype_coe_apply hm, Subtype.image_preimage_coe]
  exact measure_congr (inter_ae_eq_right_of_ae_eq_univ (ae_eq_univ.2 h0))

theorem measurePreserving_restrict [MeasurableSpace O] {Pi : Measure O} {f : O → O} (hf : MeasurePreserving f Pi Pi) {O' : Set O}
    (h : MapsTo f O' O') (hm : MeasurableSet O') (h0 : Pi O'ᶜ = 0) :
    MeasurePreserving h.restrict (Pi.comap Subtype.val) (Pi.comap Subtype.val) := by
  have hr : Measurable h.restrict := (hf.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hr, Measure.ext fun s hs => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hs
  rw [Measure.map_apply hr (measurable_subtype_coe ht), comap_val_apply hm h0]
  exact (comap_val_apply hm h0 (f ⁻¹' t)).trans (hf.measure_preimage ht.nullMeasurableSet)

end Nor

open Nor

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

set_option linter.unusedVariables false in
/-- **Lemma 10.8** (`lem:normalize`), normalization. The assumption `charge K ξ ≤ 0` is not used. -/
theorem normalized_scaleSystem (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) [MeasurableSpace O] (A : ScaleData d O)
    (Pi : Measure O) (hA : IsScaleSystem K ξ A Pi) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hC : ∀ᵐ ω ∂Pi, A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) :
    (∃ O' : Set O, MeasurableSet O' ∧ Pi O'ᶜ = 0 ∧ MapsTo A.shift O' O' ∧
      ∀ ω ∈ O', A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) ∧
    ∀ (O' : Set O) (h : MapsTo A.shift O' O'), MeasurableSet O' → Pi O'ᶜ = 0 →
      (∀ ω ∈ O', A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) →
      IsScaleSystem K ξ (A.normalize O' h) (Pi.comap Subtype.val) ∧
        IsNormalized (A.normalize O' h) (Pi.comap Subtype.val) := by
  have hF := hA.toIsScaleFamily
  have hCm : Measurable A.Cstar := measurable_Cstar hF hA.measurable_law
  constructor
  · refine ⟨{ω | ∀ n : ℕ, A.Cstar (A.shift^[n] ω) ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)}, ?_, ?_, fun ω hω n => ?_,
      fun ω hω => hω 0⟩
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun n => (hCm.comp (hA.invariant.measurable.iterate n)) measurableSet_Icc
    · exact ae_all_iff.2 fun n => (hA.invariant.iterate n).quasiMeasurePreserving.ae hC
    · rw [← Function.iterate_succ_apply]; exact hω (n + 1)
  · intro O' h hm h0 hO
    have hprob := fun ω => hF.isProbabilityMeasure ω
    refine ⟨?_, isNormalized_normalize Pi h hprob hC₁ hO⟩
    have := hA.borel
    have := hA.probability
    exact
      { toIsScaleFamily := isScaleFamily_normalize hd hξ hF hC₁ hO
        borel := hm.standardBorel
        measurable_kD := fun j => (hA.measurable_kD j).comp measurable_subtype_coe
        measurable_kE := fun j => (hA.measurable_kD j).comp measurable_subtype_coe
        measurable_law := by
          have := fun ω : O' => hprob ω
          exact measurable_map_scE (κ := fun ω : O' => A.law ω) (hA.measurable_law.comp measurable_subtype_coe)
            (c := fun ω : O' => (cst A ω)⁻¹) (measurable_inv_posReal.comp
              (measurable_toPos.comp (hCm.ennreal_toReal.comp measurable_subtype_coe)))
        probability := ⟨by
          rw [← preimage_univ (f := (Subtype.val : O' → O)), comap_val_apply hm h0]; exact measure_univ⟩
        invariant := measurePreserving_restrict hA.invariant h hm h0 }

end NonposCharge.Proofs
