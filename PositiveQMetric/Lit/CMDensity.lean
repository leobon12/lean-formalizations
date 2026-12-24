import HigherDimLQGMetric.CM.Holder
import HigherDimLQGMetric.LGF.Law

/-!
# Cameron–Martin density for the sphere-pinned field

Paper §2.3, (2.18). The Gaussian direction is a measurable function of the field
itself. The bound version is an internal adapter; compact smooth membership is
supplied in `CMSmooth`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open HigherDimLFPP (Rd)
open HigherDimLQGMetric

namespace PositiveQMetric.Lit

/-- The pinned LGF law has the explicit Cameron–Martin density. The Gaussian
coordinate is jointly Gaussian with every mean-zero field pairing. -/
theorem cameronMartin_density_of_bound {d : ℕ} (hd : 2 ≤ d)
    {μ : Measure (DistRd d)} [IsProbabilityMeasure μ]
    (hh : IsNormalizedLGF id μ) (F : C(Rd d, ℝ)) {C : ℝ}
    (hF : IsCMBounded F C) :
    ∃ G : DistRd d → ℝ, Measurable G ∧
      (∫ g, G g ∂μ = 0) ∧ (∫ g, G g ^ 2 ∂μ ≤ C ^ 2) ∧
      (∀ φ : TestRd0 d, ∫ g, G g * g φ.1 ∂μ = ∫ x, F x * φ.1 x) ∧
      IsGaussianProcess (Sum.elim (fun _ : Unit => G)
        (fun φ : TestRd0 d => fun g : DistRd d => g φ.1)) μ ∧
      μ.map (fun g => shiftNorm g F) =
        μ.withDensity (fun g => ENNReal.ofReal
          (Real.exp (G g - (∫ g', G g' ^ 2 ∂μ) / 2))) ∧
      (μ.map (fun g => shiftNorm g F)).rnDeriv μ =ᵐ[μ]
        (fun g => ENNReal.ofReal (Real.exp (G g - (∫ g', G g' ^ 2 ∂μ) / 2))) := by
  obtain ⟨G, hGm, hG2, hGcov, hGgp, hG0, hformula⟩ :=
    lgf_cameronMartin_aug hh.1 F hF
  let D : DistRd d → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (Real.exp (G g - (∫ g', G g' ^ 2 ∂μ) / 2))
  have hDm : Measurable D := by fun_prop
  have hd1 : 1 ≤ d := by omega
  have hconv : ∀ᵐ g ∂μ, g ∈ convSet d :=
    hh.1.ae_exists_tendsto_sphereAvgSeq hd (by norm_num) 0
  have hmShift : Measurable (fun g : DistRd d => shiftNorm g F) :=
    (measurable_addConst_left _).comp (measurable_addFun_left F)
  have hmap : μ.map (fun g => shiftNorm g F) = μ.withDensity D := by
    ext A hA
    obtain ⟨A0, hA0, hrepr⟩ := exists_pair0_event_of_normalized hd1 A hA
    have hbase : ∀ᵐ g ∂μ, (g ∈ A ↔ pair0Rd g ∈ A0) := by
      filter_upwards [hconv, hh.2] with g hc hn
      exact hrepr g hc hn
    have hshift : {g | shiftNorm g F ∈ A} =ᵐ[μ]
        {g | pair0Rd (addFun g F) ∈ A0} := by
      filter_upwards [hconv, hh.2] with g hc hn
      rw [← pair0Rd_shiftNorm]
      exact propext (hrepr (shiftNorm g F) (shiftNorm_mem_convSet hd1 hc F)
        (sphereAvg_shiftNorm_zero hd1 hc hn F))
    have hmPairs : Measurable (fun g : DistRd d => pair0Rd (addFun g F)) :=
      measurable_pi_iff.mpr fun φ =>
        (measurable_distOn_apply φ.1).comp (measurable_addFun_left F)
    have hE : MeasurableSet {g | pair0Rd (addFun g F) ∈ A0} :=
      hA0.preimage hmPairs
    calc
      μ.map (fun g => shiftNorm g F) A = μ {g | shiftNorm g F ∈ A} :=
        Measure.map_apply hmShift hA
      _ = μ {g | pair0Rd (addFun g F) ∈ A0} := measure_congr hshift
      _ = ∫⁻ g, A0.indicator (fun _ => (1 : ℝ≥0∞))
          (pair0Rd (addFun g F)) ∂μ := by
        rw [← lintegral_indicator_one hE]
        apply lintegral_congr
        intro g
        classical
        by_cases hg : pair0Rd (addFun g F) ∈ A0 <;> simp [hg]
      _ = ∫⁻ g, A0.indicator (fun _ => (1 : ℝ≥0∞)) (pair0Rd g) * D g ∂μ :=
        hformula _ (measurable_const.indicator hA0)
      _ = ∫⁻ g, A.indicator D g ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hbase] with g hg
        classical
        by_cases ha : g ∈ A <;> simp [← hg, ha]
      _ = μ.withDensity D A := by
        rw [withDensity_apply _ hA, lintegral_indicator hA]
  refine ⟨G, hGm, hG0, hG2, hGcov, hGgp, hmap, ?_⟩
  rw [hmap]
  exact Measure.rnDeriv_withDensity μ hDm

end PositiveQMetric.Lit
