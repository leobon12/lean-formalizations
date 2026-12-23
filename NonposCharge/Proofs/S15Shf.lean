import NonposCharge.Defs.S15
import PositiveQMetric.Lit.CMEquivalence

/-!
# Lemma 15.18 (`lem:shift`): the laws of `h^p` and `h^p + s(φ - p(φ))` are equivalent

The library has this for the sphere-pinned field and every measurable observation `T`. For the sphere take `T = id`, for a density `ϱ` take `T g = g - g(ϱ)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The normalized shift of the library is the shift by `s(φ - σ(φ))`. -/
theorem shiftNorm_eq_pinShift_sphere (g : Distribution d) (φ : Test d) (s : ℝ) :
    shiftNorm g (s • testC φ) = addFun g (s • pinShift .sphere φ) := by
  have h1 : (Pinning.sphere : Pinning d).value (ofCont (testC φ)) = ∫ u, testC φ u ∂(unitSphereProb d) := by
    change sphereAvg (ofCont (testC φ)) 1 0 = _
    rw [sphereAvg_ofCont]
    simp only [zero_add, one_smul]
  change g + ofCont (s • testC φ) + ofCont (ContinuousMap.const (Space d) _) = g + ofCont (s • pinShift .sphere φ)
  rw [add_assoc, ← ofCont_add]
  congr 2
  ext x
  have h2 : ∫ u, (s • testC φ) u ∂(unitSphereProb d) = s * ∫ u, testC φ u ∂(unitSphereProb d) := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact integral_const_mul _ _
  change s * testC φ x + -(∫ u, (s • testC φ) u ∂(unitSphereProb d)) = s * (testC φ x - Pinning.sphere.value (ofCont (testC φ)))
  rw [h1, h2]
  ring

/-- Pinning by a density after the normalized shift is the shift by `s(φ - ∫φϱ)` after the pinning. -/
theorem density_shiftNorm (ϱ : Test d) (h0 : ∀ x, 0 ≤ ϱ x) (h1 : ∫ x, ϱ x = 1) (g : Distribution d) (φ : Test d) (s : ℝ) :
    addConst (shiftNorm g (s • testC φ)) (-(shiftNorm g (s • testC φ) ϱ)) =
      addFun (addConst g (-(g ϱ))) (s • pinShift (.density ϱ h0 h1) φ) := by
  set c : ℝ := -(∫ u, (s • testC φ) u ∂(unitSphereProb d))
  have e : shiftNorm g (s • testC φ) ϱ = g ϱ + s * ofCont (testC φ) ϱ + c := by
    change addConst (addFun g (s • testC φ)) c ϱ = _
    rw [addConst_apply, h1, mul_one]
    change g ϱ + ofCont (s • testC φ) ϱ + c = _
    rw [ofCont_smul]
    rfl
  rw [e]
  change g + ofCont (s • testC φ) + ofCont (ContinuousMap.const (Space d) c) + ofCont (ContinuousMap.const (Space d) _) =
    g + ofCont (ContinuousMap.const (Space d) _) + ofCont (s • pinShift (.density ϱ h0 h1) φ)
  simp only [add_assoc, ← ofCont_add]
  congr 2
  ext x
  change s * testC φ x + (c + -(g ϱ + (s * ofCont (testC φ) ϱ + c))) = -(g ϱ) + s * (testC φ x - ofCont (testC φ) ϱ)
  ring

/-- **Lemma 15.18** (`lem:shift`). -/
theorem law_shift_equiv [NeZero d] {K : NoiseKernel d} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (φ : Test d) (s : ℝ) :
    P.map (fun ω => addFun (S.hp pin ω) (s • pinShift pin φ)) ≪ P.map (S.hp pin) ∧
      P.map (S.hp pin) ≪ P.map (fun ω => addFun (S.hp pin ω) (s • pinShift pin φ)) := by
  have := S.isProbabilityMeasure
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (s • testC φ) := φ.contDiff.const_smul s
  have hc : HasCompactSupport (s • testC φ) := φ.hasCompactSupport.smul_left (f := fun _ => s)
  have key := fun (T : Distribution d → Distribution d) (hT : Measurable T) =>
    Lit.cameronMartin_observation_equivalence (by omega : 2 ≤ d) (S.isNormalizedLGF_h hd) (s • testC φ) hF hc T hT
  cases pin with
  | sphere =>
    have h := key id measurable_id
    simp only [id, shiftNorm_eq_pinShift_sphere] at h
    exact ⟨h.1, h.2.1⟩
  | density ϱ h0 h1 =>
    have h := key (fun g => addConst g (-(g ϱ))) (measurable_id.addConst (Pinning.density ϱ h0 h1).measurable_value.neg)
    simp only [density_shiftNorm ϱ h0 h1, ← S.hp_density_eq ϱ h0 h1] at h
    exact ⟨h.1, h.2.1⟩

end NonposCharge.Proofs
