import NonposCharge.Checks.S10
import NonposCharge.Proofs.S14StrLoc
import NonposCharge.Proofs.S14Ax
import NonposCharge.Proofs.S02IndScale

/-!
# Lemma 14.2 (`lem:axstructure`)

Part (a) uses (A3) for the input `H_{0,∞}` directly: (A3) holds for all continuous functions simultaneously, so the theorem of Cameron and Martin is not needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (bandVec bandKernel)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- `Tv` as a continuous function. -/
def shiftC (v : TestNoise d) (K : NoiseKernel d) : C(Space d, ℝ) := ⟨v.T K, v.continuous_T K⟩

/-- `⟨v, k_φ⟩ = ∫ φ(x) Tv(x) dx`, where `k_φ` is the vector of `⟨H_{0,∞}, φ⟩`. -/
theorem inner_fineVector_eq (v : TestNoise d) (K : NoiseKernel d) (φ : Test d) :
    ⟪v.toL2, fineVector K ⟨1, zero_lt_one⟩ φ⟫ = ofCont (shiftC v K) φ := by
  obtain ⟨t₀, ht₀⟩ := v.exists_scale
  let t : ℝ := max t₀ 0
  have ht : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-t) → v.toFun p = 0 := fun p hp =>
    ht₀ p (hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (le_max_left _ _))))
  let b : Scale := scaleOf t
  have hb : b.1 ≤ 1 := scaleOf_le_one (le_max_right _ _)
  have hUm : Measurable fun q : Space d × (ℝ × Space d) => bandKernel K.1 b.1 1 q.1 q.2 := by
    simp only [HigherDimLFPP.bandKernel, indicator_apply, HigherDimLFPP.scaleKernel]
    apply Measurable.ite (measurableSet_Ioo.preimage measurable_snd.fst)
    · exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp
        (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
    · exact measurable_const
  have hv : ∀ R : ℝ, ∃ C : ℝ, ∀ u : Space d, ‖u‖ ≤ R → ‖bandVec K.1 b.1 1 u‖ ^ 2 ≤ C := fun R =>
    ⟨Real.log (1 / b.1), fun u _ => (HigherDimLFPP.norm_bandVec_sq K.2 b.2 hb u).le⟩
  have h1 := wns_integral_mul_inner hUm (fun u => HigherDimLFPP.coeFn_bandVec K.2 b.2 1 u) hv φ.continuous φ.hasCompactSupport
    (fineVector_sub_rep K b hb φ) v.toL2
  have h2 : ⟪fineVector K b φ, v.toL2⟫ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_fineVector K b φ,
      (v.smooth.continuous.memLp_of_hasCompactSupport v.compact (p := 2)).coeFn_toLp] with p e1 e2
    rw [e1, TestNoise.toL2, e2, KernelBand.wnsFn]
    by_cases hp : p.1 ∈ Ioo 0 b.1
    · rw [ht p hp.2.le, inner_zero_right]; rfl
    · rw [indicator_of_notMem hp, inner_zero_left]; rfl
  rw [inner_sub_left, h2, sub_zero] at h1
  rw [real_inner_comm, ← h1, ofCont_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change φ x * _ = φ x * v.T K x
  rw [v.T_eq_inner K ht x, bandKer, neg_zero, Real.rpow_zero, real_inner_comm]
  rfl

variable {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The field `H_{0,∞}` of `W + v` is `H_{0,∞} + Tv`. -/
theorem fine_shift_ae_eq (S : Setup K P) (v : TestNoise d) {F : Ω → Distribution d}
    (hF : IsFineVersion P (fun u ω => shiftNoise v.toL2 (fun u' => S.W u' ω) u) K ⟨1, zero_lt_one⟩ F) :
    ∀ᵐ ω ∂P, F ω = addFun (S.Hfine ω) (shiftC v K) := by
  refine ae_eq_distribution (G := fun ω => addFun (S.Hfine ω) (shiftC v K)) fun φ => ?_
  filter_upwards [hF.ae_pairing φ, S.fine.ae_pairing φ] with ω h1 h2
  rw [h1]
  change S.W _ ω + ⟪v.toL2, _⟫ = S.Hfine ω φ + ofCont (shiftC v K) φ
  rw [h2, inner_fineVector_eq]

/-- (A3) with the metric `weylMet`: almost surely for all `f`. -/
theorem ae_weylMet (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {Z : Distribution d → LSCMetric (Space d)} (hZ : IsStrongExpMetric ξ q Z)
    (S : Setup K P) : ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ),
      (Z (addFun (S.Hfine ω) f)).toExtMetric = weylMet (S.barMet Z ω) fun x => Real.exp (ξ * f x) := by
  have := S.isProbabilityMeasure
  have hη := isLGFPlusCont_Hfine hd S
  filter_upwards [hZ.weyl P _ hη, axioms_locallyRegular hd hξ hZ P _ hη] with ω h1 h2 f
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [Setup.barMet, h2.weylMet_apply (by fun_prop) (fun x => Real.exp_pos _)]
  exact h1 f x y

theorem ae_weylMet_sharp (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {Z : Distribution d → LSCMetric (Space d)}
    (hZ : IsStrongExpMetric ξ q Z) (S : Setup K P) (s : ℝ≥0) : ∀ᵐ ω ∂P,
      weylMet (S.barMet Z ω) (fun x => Real.exp (-ξ * S.H 0 s x ω)) = (Z (fineBelow (S.Hfine ω) (S.sharp s ω))).toExtMetric := by
  filter_upwards [ae_weylMet hd hξ hZ S] with ω h
  rw [fineBelow_eq_addFun, h]
  congr 1
  funext x
  rw [ContinuousMap.neg_apply, S.sharp_apply, neg_mul, mul_neg]

/-- **Lemma 14.2** (`lem:axstructure`). -/
theorem axioms_structure (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Z : Distribution d → LSCMetric (Space d)} (hZ : IsStrongExpMetric ξ (charge K ξ) Z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    (∀ (v : TestNoise d) (F : Ω → Distribution d),
      IsFineVersion P (fun u ω => shiftNoise v.toL2 (fun u' => S.W u' ω) u) K ⟨1, zero_lt_one⟩ F →
        ∀ᵐ ω ∂P, (Z (F ω)).toExtMetric = weylMet (S.barMet Z ω) fun x => Real.exp (ξ * v.T K x)) ∧
    (∀ (z : Space d) (j : ℕ) (F : Ω → Distribution d),
      IsFineVersion P (fun v ω => S.W (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ F →
        ∀ᵐ ω ∂P, zoomMet ξ (twoPow (chi K ξ * j)) (fun x => S.H 0 j x ω) z j (S.barMet Z ω) = (Z (F ω)).toExtMetric) ∧
    ∀ R : ℝ, IsKernelRadius K R → ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U → ∀ (j : ℕ) (F : Polycube d),
      (F : Set (Space d)) ⊆ U → ∃ G : Ω → LSCOn F.1,
        Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] G ∧
          ∀ᵐ ω ∂P, (weylMet (S.barMet Z ω) fun x => Real.exp (-ξ * S.H 0 j x ω)).fam F = G ω := by
  have := S.isProbabilityMeasure
  refine ⟨fun v F hF => ?_, fun z j F hF => ?_, fun R hR U hU _ j F hFU => ?_⟩
  · filter_upwards [fine_shift_ae_eq S v hF, ae_weylMet hd hξ hZ S] with ω h1 h2
    rw [h1, h2]; rfl
  · have hj : ((j : ℝ).toNNReal : ℝ) = j := Real.coe_toNNReal _ (Nat.cast_nonneg j)
    have hr : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hη := isLGFPlusCont_fineBelow hd S (j : ℝ).toNNReal
    have h0 : ∀ g : Distribution d, addConst g 0 = g := fun g => by
      have : ContinuousMap.const (Space d) (0 : ℝ) = 0 := rfl
      rw [addConst, addFun, this, ofCont_zero, add_zero]
    have hη' := hη.affine hr z 0
    simp only [h0] at hη'
    have hW := ae_weylMet_sharp hd hξ hZ S (j : ℝ).toNNReal
    rw [hj] at hW
    filter_upwards [hW, (noise_scaling hd S j z (LinearIsometryEquiv.refl ℝ (Space d))).2.2.2 (Nat.cast_nonneg j) F hF,
      hZ.covariance P _ hη _ hr z, hZ.addConst P _ hη'] with ω h1 h2 h3 h4
    have hFω : F ω = affineComp ((2 : ℝ) ^ (-(j : ℝ))) z (fineBelow (S.Hfine ω) (S.sharp (j : ℝ).toNNReal ω)) := by
      ext φ
      rw [h2 φ]; rfl
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    rw [zoomMet, h1, affMet_apply]
    change ENNReal.ofReal _ * Z _ (z + (2 : ℝ) ^ (-(j : ℝ)) • x, z + (2 : ℝ) ^ (-(j : ℝ)) • y) = Z (F ω) (x, y)
    rw [add_comm z, add_comm z, h3, h4, hFω, ← mul_assoc, ← ENNReal.ofReal_mul
      (le_of_lt (Subtype.prop (twoPow (j : ℝ) * (twoPow (chi K ξ * j))⁻¹ : PosReal)))]
    have hc : ((twoPow (j : ℝ) * (twoPow (chi K ξ * j))⁻¹ : PosReal) : ℝ) *
        Real.exp (ξ * (charge K ξ * Real.log ((2 : ℝ) ^ (-(j : ℝ))))) = 1 := by
      change (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (chi K ξ * j))⁻¹ * _ = 1
      rw [Real.log_rpow (by norm_num), ← Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff, chi]
      ring
    rw [hc, ENNReal.ofReal_one, one_mul]
  · obtain ⟨G, hG, hGe⟩ := exists_local_fam hd hZ S hR hU (j : ℝ≥0) F hFU
    have hW := ae_weylMet_sharp hd hξ hZ S (j : ℝ≥0)
    rw [NNReal.coe_natCast] at hG hW
    refine ⟨G, hG, ?_⟩
    filter_upwards [hW, hGe] with ω h1 h2
    rw [h1, h2]

end NonposCharge.Proofs
