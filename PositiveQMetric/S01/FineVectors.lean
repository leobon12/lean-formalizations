import PositiveQMetric.Field.Fine

/-!
# The literal fine integrand `v_φ` of SV-01.6

SV-01.6, deterministic part; paper text lines 202–205. F-0's `fineVector K b φ`
(`Field/Fine.lean`) is the `L²(ℝ × ℝ^d)` class of `KernelBand.wnsFn K (Ioo 0 b) φ`, whose
square integrability is `KernelBand.memLp_wnsFn_fine` (proved for every admissible kernel,
before passing to `toLp`). Here it is identified with the source's literal formula

  `v_φ(u,y) = 1_{0<u<b} u^{-(d+1)/2} ∫ φ(x) K((x-y)/u) dx`.

(The previous draft of this file carried its own copies of these integrands and of F-0's
localization and independence lemmas; they were replaced by F-0's shared vocabulary.)
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter

namespace PositiveQMetric.S01

/-- The fine integrand is square integrable: `v_φ ∈ WN d`. -/
theorem fineIntegrand_memLp {d : ℕ} [NeZero d] (K : NoiseKernel d) (b : Scale) (φ : Test d) :
    MemLp (KernelBand.wnsFn K (Ioo 0 b.1) φ) 2 volume :=
  KernelBand.memLp_wnsFn_fine K b.2 φ

/-- The explicit formula in SV-01.6, including the scale factor and the cutoff. -/
theorem fineVector_source_formula {d : ℕ} [NeZero d] (K : NoiseKernel d) (b : Scale)
    (φ : Test d) :
    (fineVector K b φ : ℝ × Space d → ℝ) =ᵐ[volume]
      (fun p => (Ioo 0 b.1).indicator
        (fun u => u ^ (-((d : ℝ) + 1) / 2) *
          ∫ x, φ x * K.1 (u⁻¹ • (x - p.2))) p.1) := by
  filter_upwards [(KernelBand.memLp_wnsFn_fine K b.2 φ).coeFn_toLp] with p hp
  rw [fineVector, hp]
  unfold KernelBand.wnsFn
  by_cases ht : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_mem ht, indicator_of_mem ht]
    unfold KernelBand.wnsConv HigherDimLFPP.scaleKernel
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]

#print axioms fineIntegrand_memLp
#print axioms fineVector_source_formula

end PositiveQMetric.S01
