import NonposCharge.Proofs.S11Rig
import NonposCharge.Proofs.S10Cmp

/-!
# Corollary 12.1 (`cor:Dequal`), consequence of rigidity

`canonical_rigidity` is the statement of the text.
If `E = c D` almost surely under `P_ω`, then `c = 1` by Proposition 10.5(b) (`eq_one_of_smul`). This is used twice: for `c = C_*(ω)`, after Theorem 11.1 for the normalized system, and under `P_{θ^jω}`, where
(S3) and `D = E` under `P_ω` give `E = (κ_j/κ'_j) D`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

namespace Deq

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `E = c D` almost surely under `P_ω`, then `c = 1`. -/
theorem eq_one_of_smul (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ) (c : PosReal)
    (h : ∀ᵐ p ∂(S.canon ξ).law ω, p.2.2 = smulMet c p.2.1) : c = 1 := by
  have h1 : (1 : ℝ) ≤ c := S10Cmp.one_le_of_leMul hd hξ hq S ω c.2 (h.mono fun p hp x y => by rw [hp, smulMet_apply])
  obtain ⟨ω', hω', -⟩ := ((canonical_scaleFamily hd hξ hq S).2.2 ω).1
  have h2 : (1 : ℝ) ≤ (c⁻¹ : PosReal) := by
    refine S10Cmp.one_le_of_leMul hd hξ hq S ω' (c⁻¹).2 ?_
    have hm : Measurable fun p : Triple d => ((p.1, p.2.2, p.2.1) : Triple d) :=
      measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
    have hi : MeasurableEmbedding fun p : Triple d => ((p.1, p.2.2, p.2.1) : Triple d) :=
      (MeasurableEquiv.mk ⟨_, fun p : Triple d => (p.1, p.2.2, p.2.1), fun _ => rfl, fun _ => rfl⟩ hm hm).measurableEmbedding
    rw [hω', hi.ae_map_iff]
    filter_upwards [h] with p hp x y
    change p.2.1 (x, y) ≤ ENNReal.ofReal (c⁻¹ : PosReal) * p.2.2 (x, y)
    rw [← smulMet_apply, hp, Nor.smulMet_smulMet, inv_mul_cancel, Nor.smulMet_one]
  have h3 : (1 : ℝ) ≤ (c : ℝ)⁻¹ := h2
  exact Subtype.ext (le_antisymm ((one_le_inv₀ c.2).1 h3) h1)

omit [NeZero d] in
/-- `(κ')⁻¹`-zoom of a metric as a multiple of the `κ`-zoom. -/
theorem zoomMet_eq_smul (a b : PosReal) (f : Space d → ℝ) (z : Space d) (j : ℕ) (D : ExtMetric (Space d)) :
    zoomMet ξ b f z j D = smulMet (b⁻¹ * a) (zoomMet ξ a f z j D) := by
  rw [zoomMet, zoomMet, Nor.smulMet_affMet]
  congr 1
  rw [mul_comm (twoPow _) a⁻¹, mul_assoc, mul_inv_cancel_left, mul_comm]

/-- If `D = E` almost surely under `P_ω`, then `E = (κ_j/κ'_j) D` under `P_{θ^jω}`. -/
theorem ae_smul_iterate {O : Type*} {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (j : ℕ) (h : ∀ᵐ p ∂A.law ω, p.2.1 = p.2.2) :
    ∀ᵐ p ∂A.law (A.shift^[j] ω), p.2.2 = smulMet ((A.kE j ω)⁻¹ * A.kD j ω) p.2.1 := by
  obtain ⟨V⟩ := hA.nonempty_field ω
  set c := (A.kE j ω)⁻¹ * A.kD j ω with hc
  have hX := Nor.aemeasurable_zoomX hA ω V j Nor.isDyadic_zero
  have h3 : (A.law ω).map (Nor.zoomX ξ (A.kD j ω) (A.kE j ω) (V.1.H 0 j) 0 j) = (A.law (A.shift^[j] ω)).map fun p => (lowNoise p.1, p.2) :=
    (hA.scaling ω V j 0 Nor.isDyadic_zero).2
  have hM : MeasurableSet {t : LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) | (smulMet c t.2.1, t.2.2) ∈ Rig.eqPair d} :=
    (((Nor.measurable_smulMet_const c).comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
      Rig.measurableSet_eqPair
  have h1 : ∀ᵐ t ∂(A.law ω).map (Nor.zoomX ξ (A.kD j ω) (A.kE j ω) (V.1.H 0 j) 0 j), (smulMet c t.2.1, t.2.2) ∈ Rig.eqPair d := by
    refine (ae_map_iff hX hM).2 ?_
    filter_upwards [h, hA.regular ω] with p hp hr
    have hf : Continuous fun x => V.1.H 0 j x p := V.1.continuous_H (Nat.cast_nonneg _) p
    refine (Rig.mem_eqPair (Nor.isLocallyRegular_smulMet (Nor.zoomMet_isLocallyRegular ξ _ hf 0 j hr.1) c)
      (Nor.zoomMet_isLocallyRegular ξ _ hf 0 j hr.2)).2 ?_
    change smulMet c (zoomMet ξ (A.kD j ω) _ 0 j p.2.1) = zoomMet ξ (A.kE j ω) _ 0 j p.2.2
    rw [← hp, zoomMet_eq_smul (A.kD j ω) (A.kE j ω)]
  rw [h3] at h1
  filter_upwards [(ae_map_iff Nor.measurable_low.aemeasurable hM).1 h1, hA.regular (A.shift^[j] ω)] with p hp hr
  exact ((Rig.mem_eqPair (s := (smulMet c p.2.1, p.2.2)) (Nor.isLocallyRegular_smulMet hr.1 c) hr.2).1 hp).symm

/-- `P_ω[D = E] = 1` implies `κ_j(ω) = κ'_j(ω)` for all `j`. -/
theorem kD_eq_kE (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) (ω : S.limitSet ξ)
    (h : ∀ᵐ p ∂(S.canon ξ).law ω, p.2.1 = p.2.2) (j : ℕ) : (S.canon ξ).kD j ω = (S.canon ξ).kE j ω :=
  (inv_mul_eq_one.1 (eq_one_of_smul hd hξ hq S _ _ (ae_smul_iterate (canonical_scaleFamily hd hξ hq S).1 ω j h))).symm

end Deq

/-- **Corollary 12.1** (`cor:Dequal`), consequence of rigidity. -/
theorem canonical_rigidity (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (Pi : Measure (S.limitSet ξ)) (hPi : IsProbabilityMeasure Pi) (hinv : MeasurePreserving (S.canon ξ).shift Pi Pi) :
    ∀ᵐ ω ∂Pi, (∀ᵐ p ∂(S.canon ξ).law ω, p.2.1 = p.2.2) ∧ ∀ j, (S.canon ξ).kD j ω = (S.canon ξ).kE j ω := by
  have hS := (canonical_scaleFamily hd hξ hq S).2.1 Pi hPi hinv
  obtain ⟨C₁, hC₁, hC⟩ := optimal_constant_bounds (K := K) hd hξ hq
  obtain ⟨⟨O', hm, h0, hmaps, hO⟩, hN⟩ := normalized_scaleSystem hd hξ hq (S.canon ξ) Pi hS hC₁ (Eventually.of_forall fun ω => hC S ω)
  obtain ⟨h1, h2⟩ := hN O' hmaps hm h0 hO
  have h3 : ∀ᵐ ω : O' ∂Pi.comap Subtype.val, ∀ᵐ p ∂(S.canon ξ).law ω, p.2.2 = smulMet (Nor.cst (S.canon ξ) ω) p.2.1 := by
    filter_upwards [rigidity hd hξ hq h1 h2] with ω hω
    rw [Nor.normalize_law, (Nor.scE d _).measurableEmbedding.ae_map_iff] at hω
    filter_upwards [hω] with p hp
    have hp' : p.2.1 = smulMet (Nor.cst (S.canon ξ) ω)⁻¹ p.2.2 := hp
    rw [hp', Nor.smulMet_smulMet, mul_inv_cancel, Nor.smulMet_one]
  have h4 := (ae_restrict_iff_subtype hm (p := fun ω => ∀ᵐ p ∂(S.canon ξ).law ω, p.2.2 = smulMet (Nor.cst (S.canon ξ) ω) p.2.1)).2 h3
  rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0)] at h4
  filter_upwards [h4] with ω hω
  have hc := Deq.eq_one_of_smul hd hξ hq S ω _ hω
  have hD : ∀ᵐ p ∂(S.canon ξ).law ω, p.2.1 = p.2.2 := hω.mono fun p hp => by rw [hp, hc, Nor.smulMet_one]
  exact ⟨hD, Deq.kD_eq_kE hd hξ hq S ω hD⟩

end NonposCharge.Proofs
