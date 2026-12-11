import HigherDimLFPP.Field.WhiteNoise
import GaussianLQG.Probability.GaussianLp.Split

/-! Orthonormal white-noise coordinates have the countable standard Gaussian law. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace PositiveQMetric.Lit

/-- The law adapter from the project's actual isonormal white noise to the
coordinate space used by the concentration theorem. Any countable orthonormal
family is allowed; completeness is unnecessary for a functional of these
coordinates. -/
theorem whiteNoise_orthonormal_hasLaw
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : HigherDimLFPP.IsWhiteNoise P W)
    {v : ℕ → HigherDimLFPP.WN d} (hv : Orthonormal ℝ v) :
    HasLaw (fun ω n => W (v n) ω) GaussianLQG.stdP P := by
  have := hW.isProbabilityMeasure
  have hgp := hW.isGaussianProcess_comp (fun p : Σ _ : ℕ, Unit => v p.1)
  have hi : iIndepFun (fun n ω (_ : Unit) => W (v n) ω) P := by
    apply hgp.iIndepFun_of_covariance_eq_zero
      (fun n _ => (hW.measurable (v n)).aemeasurable)
    intro n m hnm _ _
    rw [hW.cov_eq]
    exact hv.inner_eq_zero hnm
  have his : iIndepFun (fun n => W (v n)) P :=
    hi.comp (fun _ (g : Unit → ℝ) => g ()) (fun _ => measurable_pi_apply ())
  have hm : ∀ n, Measurable (W (v n)) := fun n => hW.measurable (v n)
  have hsingle : ∀ n, P.map (W (v n)) = gaussianReal 0 1 := by
    intro n
    simpa only [hv.norm_eq_one n, one_pow, Real.toNNReal_one] using
      (hW.hasLaw_single (v n)).map_eq
  refine ⟨(measurable_pi_iff.2 hm).aemeasurable, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm] at his
  simpa only [hsingle, GaussianLQG.stdP, LQGDimension.ExistAsm.stdP] using his

end PositiveQMetric.Lit
