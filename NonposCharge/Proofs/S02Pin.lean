import NonposCharge.Proofs.S02IndScale

/-!
# Lemma 2.18, last part (`lem:scaling/pinned`): the pinned fields under scaling

For a test function `φ` with integral zero, `h(φ) = W(κ_φ)`, `κ_φ = testNoiseVector K φ`, and `(κ_φ)° = r^{-d} κ_ψ`, `ψ(y) = φ((y - z)/r)`. So
`h(r · + z)` and `h'` have a.s. the same pairings with `φ - (∫ φ) θ`, for every test function `φ`; hence they differ by a constant, which is found
from the averages over the unit sphere.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (simFun simST simL2)
open scoped NNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem testOrth_refl (φ : Test d) : testOrth (LinearIsometryEquiv.refl ℝ (Space d)) φ = φ := by
  ext x; rfl

/-- The representatives over all scales: `(κ_φ)° = r^{-d} κ_ψ`. -/
theorem simFun_wnsFn_Ioi (K : NoiseKernel d) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) {r : ℝ} (hr : 0 < r)
    (φ : Test d) (p : ℝ × Space d) :
    simFun O z r (KernelBand.wnsFn K (Ioi 0) (φ : Space d → ℝ)) p =
      (r ^ d)⁻¹ * KernelBand.wnsFn K (Ioi 0) (testAffinePull r z (testOrth O φ) : Space d → ℝ) p := by
  obtain ⟨u, y⟩ := p
  have hmem : r⁻¹ * u ∈ Ioi (0 : ℝ) ↔ u ∈ Ioi (0 : ℝ) := by
    rw [mem_Ioi, mem_Ioi, mul_pos_iff_of_pos_left (inv_pos.2 hr)]
  simp only [HigherDimLFPP.simFun, HigherDimLFPP.simST, KernelBand.wnsFn]
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem (hmem.2 hu), indicator_of_mem hu, KernelBand.wnsConv, KernelBand.wnsConv,
      ← integral_comp_sim O z hr, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [pull_apply O z hr, ← mul_assoc, scaleKernel_sim K O z x y hr hu]
  · rw [indicator_of_notMem fun h => hu (hmem.1 h), indicator_of_notMem hu, mul_zero, mul_zero]

variable [NeZero d]

theorem coeFn_testNoiseVector (K : NoiseKernel d) (φ : ZeroMeanTest d) :
    (testNoiseVector K φ : ℝ × Space d → ℝ) =ᵐ[volume] KernelBand.wnsFn K (Ioi 0) (φ.1 : Space d → ℝ) := by
  obtain ⟨M, D, hφ⟩ := exists_isBddSupp_testOn φ.1
  refine (MemLp.coeFn_toLp (test_allScale_pairable K φ)).trans (Eventually.of_forall fun p => ?_)
  exact congrFun (KernelBand.bandFun_posM_sub_eq_wnsFn K (f := (φ.1 : Space d → ℝ)) hφ (Ioi 0)) p

/-- `(κ_φ)° = r^{-d} κ_ψ` in `L²`, `ψ(y) = φ((y - z)/r)`. -/
theorem simL2_testNoiseVector (K : NoiseKernel d) (z : Space d) {r : ℝ} (hr : 0 < r) (φ : ZeroMeanTest d) :
    simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr (testNoiseVector K φ) =
      (r ^ d)⁻¹ • testNoiseVector K (testAffinePull0 r z φ) := by
  apply Lp.ext
  filter_upwards [HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr (testNoiseVector K φ),
    HigherDimLFPP.simFun_congr (LinearIsometryEquiv.refl ℝ (Space d)) z hr (coeFn_testNoiseVector K φ),
    Lp.coeFn_smul (r ^ d)⁻¹ (testNoiseVector K (testAffinePull0 r z φ)),
    coeFn_testNoiseVector K (testAffinePull0 r z φ)] with p h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, simFun_wnsFn_Ioi K _ z hr, testOrth_refl, testAffinePull0_val]

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `h(φ) = W(κ_φ)` for `∫ φ = 0`. -/
theorem h_zeroMean_ae_eq (S : Setup K P) (φ : ZeroMeanTest d) :
    (fun ω => S.h ω φ.1) =ᵐ[P] S.W (testNoiseVector K φ) := by
  filter_upwards [S.isPrePinned.ae_pairing φ.1] with ω h1
  rw [S.h_eq_spherePinnedField, spherePinnedField, addConst_apply, φ.2, mul_zero, add_zero, h1, prePinnedVector, φ.2,
    zero_smul, sub_zero, smoothPinnedTest_of_integral_zero]

/-- `h_t = h - (H_{0,∞} - H_t)` as distributions. -/
theorem ofCont_ht (S : Setup K P) (t : ℝ≥0) (ω : Ω) :
    ofCont (S.ht t ω) = S.h ω - fineBelow (S.Hfine ω) (S.sharp t ω) := by
  rw [Setup.ht, Setup.h, addFun_def, fineBelow, ofCont_add]
  abel

/-- `(H_{0,∞} - H_t)(r · + z) = H'_{0,∞} - H'_{t-c}`, `r = 2^{-c}`. -/
theorem fineBelow_scaling (S : Setup K P) (c : ℝ) (z : Space d) (S' : Setup K P)
    (hW : S'.W = fun v => S.W (noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)) v)) {t t' : ℝ≥0}
    (ht : (t' : ℝ) = t - c) :
    ∀ᵐ ω ∂P, affineComp ((2 : ℝ) ^ (-c)) z (fineBelow (S.Hfine ω) (S.sharp t ω)) =
      fineBelow (S'.Hfine ω) (S'.sharp t' ω) := by
  refine ae_eq_distribution fun φ => ?_
  have h1 := fineBelow_sim_ae_eq S c z (LinearIsometryEquiv.refl ℝ (Space d)) t φ
  have h2 := fineBelow_ae_eq S' t' φ
  rw [hW, ht] at h2
  rw [testOrth_refl] at h1
  exact h1.trans h2.symm

/-- **Lemma 2.18**, last part (`lem:scaling/pinned`). -/
theorem pinned_scaling (hd : 3 ≤ d) (S : Setup K P) (c : ℝ) (z : Space d) (S' : Setup K P)
    (hW : S'.W = fun v => S.W (noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)) v)) :
    (∀ᵐ ω ∂P, affineComp ((2 : ℝ) ^ (-c)) z (S.h ω) =
      HigherDimLQGMetric.addConst (S'.h ω) (sphereAvg (S.h ω) ((2 : ℝ) ^ (-c)) z)) ∧
    ∀ t t' : ℝ≥0, (t' : ℝ) = t - c → ∀ᵐ ω ∂P, ∀ x : Space d,
      S.ht t ω (z + (2 : ℝ) ^ (-c) • x) = S'.ht t' ω x + sphereAvg (S.h ω) ((2 : ℝ) ^ (-c)) z := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-c) := Real.rpow_pos_of_pos (by norm_num) _
  have hzero : ∀ φ : ZeroMeanTest d,
      (fun ω => affineComp ((2 : ℝ) ^ (-c)) z (S.h ω) φ.1) =ᵐ[P] fun ω => S'.h ω φ.1 := fun φ => by
    have h1 := h_zeroMean_ae_eq S' φ
    rw [hW] at h1
    dsimp only at h1
    rw [noiseSim, simL2_testNoiseVector K z hr φ] at h1
    filter_upwards [h1, h_zeroMean_ae_eq S (testAffinePull0 ((2 : ℝ) ^ (-c)) z φ),
      S.whiteNoise.smul_ae ((((2 : ℝ) ^ (-c)) ^ d)⁻¹) (testNoiseVector K (testAffinePull0 ((2 : ℝ) ^ (-c)) z φ))]
      with ω h1 h2 h3
    rw [h1, h3, ← h2, affineComp_apply, testAffinePull0_val]
  have hdist : ∀ᵐ ω ∂P, affineComp ((2 : ℝ) ^ (-c)) z (S.h ω) = addConst (S'.h ω)
      (affineComp ((2 : ℝ) ^ (-c)) z (S.h ω) (theta d) - S'.h ω (theta d)) := by
    refine ae_eq_distribution fun φ => ?_
    filter_upwards [hzero (smoothPinnedTest φ)] with ω h1
    have h2 : (smoothPinnedTest φ).1 = φ - (∫ x, φ x) • theta d := rfl
    rw [h2, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at h1
    rw [addConst_apply]
    linear_combination h1
  have hlgf := S.isNormalizedLGF_h hd
  have hlgf' := S'.isNormalizedLGF_h hd
  have hpin : ∀ᵐ ω ∂P, affineComp ((2 : ℝ) ^ (-c)) z (S.h ω) =
      addConst (S'.h ω) (sphereAvg (S.h ω) ((2 : ℝ) ^ (-c)) z) := by
    filter_upwards [hdist, hlgf.1.ae_sphereAvg_affineComp (by omega) hr z one_pos 0, hlgf'.2,
      hlgf'.1.ae_exists_tendsto_sphereAvgSeq (by omega) one_pos 0] with ω h1 h2 h3 h4
    obtain ⟨a, ha⟩ := h4
    rw [mul_one, smul_zero, zero_add, h1, sphereAvg_addConst_of_tendsto (by omega) ha, h3, zero_add] at h2
    rw [h1, h2]
  refine ⟨hpin, fun t t' ht => ?_⟩
  filter_upwards [hpin, fineBelow_scaling S c z S' hW ht] with ω h1 h2 x
  have h3 : ofCont ((S.ht t ω).comp (affinePt ((2 : ℝ) ^ (-c)) z)) = ofCont (S'.ht t' ω +
      ContinuousMap.const (Space d) (sphereAvg (S.h ω) ((2 : ℝ) ^ (-c)) z)) := by
    rw [← affineComp_ofCont hr, ofCont_ht, affineComp_sub, h1, h2, ofCont_add, ofCont_ht, addConst_def]
    abel
  have h4 := DFunLike.congr_fun (ofCont_injective h3) x
  rw [add_comm z]
  exact h4

end NonposCharge.Proofs
