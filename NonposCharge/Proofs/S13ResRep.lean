import NonposCharge.Proofs.S13ResEnv

/-!
# The pairings of `H_{0,∞} + g` with test functions (for Lemma 13.1)

`coeFn_prePinnedVector`: the kernel of `(H_{0,∞}+g)(φ)` is `tfun K φ`. `continuous_cutTest`: `x ↦ χ(2^{-N}·) Ψ_t(x-·)` is continuous into the test functions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (scaleKernel)

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ}

theorem tfun_eq (K : NoiseKernel d) {φ : Space d → ℝ} (hφ : Integrable φ) (p : ℝ × Space d) :
    tfun K φ p = (Ioi (0 : ℝ)).indicator (fun u => KernelBand.wnsConv K u p.2 φ) p.1 -
      (∫ x, φ x) * (Ici (1 : ℝ)).indicator (fun u => scaleKernel K.1 u (-p.2)) p.1 := by
  by_cases h0 : p.1 ∈ Ioi (0 : ℝ)
  · have h1 := KernelBand.integrable_scaleKernel_mul_wns K p.1 p.2 hφ
    rw [indicator_of_mem h0, KernelBand.wnsConv, ← integral_mul_const, ← integral_sub h1 (hφ.mul_const _), tfun]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [kap, indicator_of_mem h0]
    ring
  · have h1 : p.1 ∉ Ici (1 : ℝ) := fun h => h0 (lt_of_lt_of_le zero_lt_one (mem_Ici.1 h))
    rw [indicator_of_notMem h0, indicator_of_notMem h1, tfun]
    simp [kap, indicator_of_notMem h0, indicator_of_notMem h1]

theorem coeFn_testNoiseVector [NeZero d] (K : NoiseKernel d) (φ : ZeroMeanTest d) :
    (testNoiseVector K φ : ℝ × Space d → ℝ) =ᵐ[volume] KernelBand.wnsFn K (Ioi 0) (φ.1 : Space d → ℝ) := by
  obtain ⟨M, D, hS⟩ := exists_isBddSupp_testOn φ.1
  have hS' : IsBddSupp (φ.1 : Space d → ℝ) M D := hS
  have h := HigherDimLFPP.coeFn_bandVecM (test_allScale_pairable K φ)
  rw [KernelBand.bandFun_posM_sub_eq_wnsFn K hS', ← testNoiseVector_eq_bandVecM] at h
  exact h

theorem coeFn_prePinnedVector [NeZero d] (K : NoiseKernel d) (φ : Test d) :
    (prePinnedVector K φ : ℝ × Space d → ℝ) =ᵐ[volume] tfun K φ := by
  have hφ : Integrable (φ : Space d → ℝ) := integrable_testOn φ
  have hθ : Integrable (theta d : Space d → ℝ) := integrable_testOn (theta d)
  filter_upwards [Lp.coeFn_sub (testNoiseVector K (smoothPinnedTest φ)) ((∫ x, φ x) • KernelBand.wnsPt K 1 0),
    Lp.coeFn_smul (∫ x, φ x) (KernelBand.wnsPt K 1 0), coeFn_testNoiseVector K (smoothPinnedTest φ),
    KernelBand.coeFn_wnsPt K one_pos 0] with p h1 h2 h3 h4
  rw [prePinnedVector, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, tfun_eq K hφ]
  have h5 : KernelBand.wnsFn K (Ioi 0) ((smoothPinnedTest φ).1 : Space d → ℝ) p =
      (Ioi (0 : ℝ)).indicator (fun u => KernelBand.wnsConv K u p.2 φ) p.1 -
        (∫ x, φ x) * (Ioi (0 : ℝ)).indicator (fun u => KernelBand.wnsConv K u p.2 (theta d)) p.1 := by
    simp only [KernelBand.wnsFn, indicator_apply]
    split_ifs
    · exact KernelBand.wnsConv_sub_mul K p.1 p.2 hφ hθ _
    · simp
  rw [h5, KernelBand.wnsPtRep]
  simp only [KernelBand.wnsFn, zero_sub, smul_eq_mul]
  by_cases hp : p.1 ∈ Ici (1 : ℝ)
  · have h0 : p.1 ∈ Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (mem_Ici.1 hp)
    have h6 : p.1 ∉ Ioo (0 : ℝ) 1 := fun h => absurd (mem_Ici.1 hp) (not_le.2 h.2)
    rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem h0, indicator_of_mem h0, indicator_of_notMem h6]
    ring
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    by_cases h0 : p.1 ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h0, indicator_of_mem h0, indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨h0, not_le.1 hp⟩)]
      ring
    · rw [indicator_of_notMem h0, indicator_of_notMem h0, indicator_of_notMem fun h => h0 h.1]
      ring

/-- The derivatives in `y` of a jointly smooth function are jointly continuous. -/
theorem continuous_iteratedFDeriv_right {F : Space d × Space d → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (i : ℕ) :
    Continuous fun p : Space d × Space d => iteratedFDeriv ℝ i (fun y => F (p.1, y)) p.2 := by
  have h : ∀ p : Space d × Space d, iteratedFDeriv ℝ i (fun y => F (p.1, y)) p.2 =
      (iteratedFDeriv ℝ i F p).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ (Space d) (Space d) := by
    intro p
    have h1 : (fun y => F (p.1, y)) = (fun w => F ((p.1, 0) + w)) ∘ ContinuousLinearMap.inr ℝ (Space d) (Space d) := by
      funext y; simp
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w => F ((p.1, (0 : Space d)) + w) := hF.comp (contDiff_const.add contDiff_id)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 _ (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
    simp
  simp_rw [h]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL fun _ => ContinuousLinearMap.inr ℝ (Space d) (Space d)).continuous.comp
    (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top))

theorem continuous_cutTest {K : NoiseKernel d} (Ψ : ResidKernel K) (t : ℝ) (χ : Test d) (N : ℕ) :
    Continuous (Ψ.cutTest t χ N) := by
  have hc : HasCompactSupport fun y : Space d => χ ((2 : ℝ) ^ (-(N : ℝ)) • y) :=
    χ.hasCompactSupport.comp_smul (Real.rpow_pos_of_pos (by norm_num) _).ne'
  let C : Compacts (Space d) := ⟨_, hc.isCompact⟩
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : Space d × Space d => χ ((2 : ℝ) ^ (-(N : ℝ)) • p.2) * Ψ.dil t (p.1 - p.2) :=
    (χ.contDiff.comp ((contDiff_const_smul _).comp contDiff_snd)).mul ((Ψ.contDiff_dil t).comp (contDiff_fst.sub contDiff_snd))
  have hs : ∀ x, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ.cutTest t χ N x) := fun x => (Ψ.cutTest t χ N x).contDiff
  have hK : ∀ x, ∀ y ∉ (C : Set (Space d)), Ψ.cutTest t χ N x y = 0 := by
    intro x y hy
    change χ ((2 : ℝ) ^ (-(N : ℝ)) • y) * _ = 0
    rw [show χ ((2 : ℝ) ^ (-(N : ℝ)) • y) = 0 from image_eq_zero_of_notMem_tsupport (f := fun y : Space d => χ ((2 : ℝ) ^ (-(N : ℝ)) • y)) hy, zero_mul]
  have h := continuous_testFamK C (fun x => (Ψ.cutTest t χ N x : Space d → ℝ)) hs hK (continuous_iteratedFDeriv_right hF)
  have he : Ψ.cutTest t χ N = ofSuppRd C ∘ testFamK C _ hs hK := by
    funext x
    exact TestFunction.ext fun y => rfl
  rw [he]
  exact (ofSuppRd C).continuous.comp h

end NonposCharge.Proofs.S13Res
