import ConformalDimension.Planar.Field
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.Frozen.IsLGFPlusCont
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The whole-plane GFF on `ℂ` is the whole-space LGF on `ℝ²` (packet PD4, item (a); blueprint D §3.4 items 3–4)

* `logCov_comp_cToR2`: `logCov (φ ∘ e) (ψ ∘ e) = logCovRd φ ψ` for all `φ ψ : ℝ² → ℝ` (change of variables in both
  integrals, `‖e x − e y‖ = ‖x − y‖`).
* Mean-zero test functions correspond (`pull0`, `push0`), since `e` preserves Lebesgue measure.
* `isWholePlaneGFF_iff_toR2 : IsWholePlaneGFF h P ↔ IsWholeSpaceLGF (T ∘ h) P` and
  `isWholeSpaceLGF_iff_ofR2 : IsWholeSpaceLGF g P ↔ IsWholePlaneGFF (T⁻¹ ∘ g) P`: the pairing processes are
  reindexings of each other (a reindexed Gaussian process is Gaussian, `IsGaussianProcess.comp_right`), with the same
  means and covariances.
* the "plus a continuous function" versions `isGFFPlusCont_iff_toR2`, `isLGFPlusCont_iff_ofR2` (the continuous part
  `f` corresponds to `f ∘ e⁻¹`, measurable since precomposition is continuous on `C(·, ℝ)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace ConformalDimension.Planar

open HigherDimLFPP (Rd cToR2 norm_cToR2_sub)

/-- **Covariances correspond**: `∫∫ φ(e x) (−log|x − y|) ψ(e y) = ∫∫ φ(x) (−log|x − y|) ψ(y)`. -/
theorem logCov_comp_cToR2 (φ ψ : Rd 2 → ℝ) :
    LQGMetric.logCov (φ ∘ cToR2) (ψ ∘ cToR2) = HigherDimLQGMetric.logCovRd φ ψ := by
  unfold LQGMetric.logCov HigherDimLQGMetric.logCovRd
  have h1 : ∀ x y : ℂ, (φ ∘ cToR2) x * (-Real.log ‖x - y‖) * (ψ ∘ cToR2) y =
      φ (cToR2 x) * (-Real.log ‖cToR2 x - cToR2 y‖) * ψ (cToR2 y) := fun x y => by
    simp only [Function.comp_apply, norm_cToR2_sub]
  simp_rw [h1]
  rw [← integral_comp_cToR2 (fun x' => ∫ y', φ x' * (-Real.log ‖x' - y'‖) * ψ y')]
  congr 1
  funext x
  exact integral_comp_cToR2 (fun y' => φ (cToR2 x) * (-Real.log ‖cToR2 x - y'‖) * ψ y')

theorem logCov_pullTest (φ ψ : HigherDimLQGMetric.TestRd 2) :
    LQGMetric.logCov (pullTest φ) (pullTest ψ) = HigherDimLQGMetric.logCovRd φ ψ :=
  logCov_comp_cToR2 φ ψ

theorem logCovRd_pushTest (φ ψ : LQGMetric.TestC) :
    HigherDimLQGMetric.logCovRd (pushTest φ) (pushTest ψ) = LQGMetric.logCov φ ψ := by
  rw [← logCov_pullTest, pullTest_pushTest, pullTest_pushTest]

/-- `φ ↦ φ ∘ e` on mean-zero test functions. -/
def pull0 (φ : HigherDimLQGMetric.TestRd0 2) : LQGMetric.TestC0 :=
  ⟨pullTest φ.1, by rw [integral_pullTest]; exact φ.2⟩

/-- `ψ ↦ ψ ∘ e⁻¹` on mean-zero test functions. -/
def push0 (ψ : LQGMetric.TestC0) : HigherDimLQGMetric.TestRd0 2 :=
  ⟨pushTest ψ.1, by rw [integral_pushTest]; exact ψ.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A whole-plane GFF on `ℂ`, transported by `T`, is a whole-space LGF on `ℝ²`. -/
theorem isWholeSpaceLGF_toR2 {h : Ω → LQGMetric.DistC} (hh : LQGMetric.IsWholePlaneGFF h P) :
    HigherDimLQGMetric.IsWholeSpaceLGF (fun ω => toR2 (h ω)) P where
  measurable := measurable_toR2.comp hh.measurable
  gaussian := hh.gaussian.comp_right pull0
  centered := fun φ => hh.centered (pull0 φ)
  covariance_eq := fun φ ψ => (hh.covariance_eq (pull0 φ) (pull0 ψ)).trans (logCov_pullTest φ.1 ψ.1)

/-- A whole-space LGF on `ℝ²`, transported by `T⁻¹`, is a whole-plane GFF on `ℂ`. -/
theorem isWholePlaneGFF_ofR2 {g : Ω → HigherDimLQGMetric.DistRd 2}
    (hg : HigherDimLQGMetric.IsWholeSpaceLGF g P) : LQGMetric.IsWholePlaneGFF (fun ω => ofR2 (g ω)) P where
  measurable := measurable_ofR2.comp hg.measurable
  gaussian := hg.gaussian.comp_right push0
  centered := fun ψ => hg.centered (push0 ψ)
  covariance_eq := fun φ ψ => (hg.covariance_eq (push0 φ) (push0 ψ)).trans (logCovRd_pushTest φ.1 ψ.1)

/-- **Item (a).** `h` is a whole-plane GFF iff `T ∘ h` is a whole-space LGF on `ℝ²`. -/
theorem isWholePlaneGFF_iff_toR2 {h : Ω → LQGMetric.DistC} :
    LQGMetric.IsWholePlaneGFF h P ↔ HigherDimLQGMetric.IsWholeSpaceLGF (fun ω => toR2 (h ω)) P := by
  refine ⟨isWholeSpaceLGF_toR2, fun hg => ?_⟩
  simpa only [ofR2_toR2] using isWholePlaneGFF_ofR2 hg

/-- `g` is a whole-space LGF on `ℝ²` iff `T⁻¹ ∘ g` is a whole-plane GFF. -/
theorem isWholeSpaceLGF_iff_ofR2 {g : Ω → HigherDimLQGMetric.DistRd 2} :
    HigherDimLQGMetric.IsWholeSpaceLGF g P ↔ LQGMetric.IsWholePlaneGFF (fun ω => ofR2 (g ω)) P := by
  refine ⟨isWholePlaneGFF_ofR2, fun hh => ?_⟩
  simpa only [toR2_ofR2] using isWholeSpaceLGF_toR2 hh

theorem measurable_comp_eSymmCM : Measurable fun f : C(ℂ, ℝ) => f.comp eSymmCM :=
  (ContinuousMap.continuous_precomp eSymmCM).measurable

theorem measurable_comp_eCM : Measurable fun f : C(Rd 2, ℝ) => f.comp eCM :=
  (ContinuousMap.continuous_precomp eCM).measurable

/-- A whole-plane GFF plus a continuous function, transported by `T`, is a whole-space LGF plus a continuous
function. -/
theorem isLGFPlusCont_toR2 {h : Ω → LQGMetric.DistC} (hh : LQGMetric.IsGFFPlusCont h P) :
    HigherDimLQGMetric.IsLGFPlusCont (fun ω => toR2 (h ω)) P := by
  obtain ⟨hm, f, hf, hgff⟩ := hh
  refine ⟨measurable_toR2.comp hm, fun ω => (f ω).comp eSymmCM, measurable_comp_eSymmCM.comp hf, ?_⟩
  have e : (fun ω => toR2 (h ω) - HigherDimLQGMetric.ofCont ((f ω).comp eSymmCM)) =
      fun ω => toR2 (h ω - LQGMetric.ofCont (f ω)) := by
    funext ω
    rw [toR2_sub, toR2_ofCont]
  rw [e]
  exact isWholeSpaceLGF_toR2 hgff

/-- A whole-space LGF plus a continuous function on `ℝ²`, transported by `T⁻¹`, is a whole-plane GFF plus a
continuous function. -/
theorem isGFFPlusCont_ofR2 {g : Ω → HigherDimLQGMetric.DistRd 2} (hg : HigherDimLQGMetric.IsLGFPlusCont g P) :
    LQGMetric.IsGFFPlusCont (fun ω => ofR2 (g ω)) P := by
  obtain ⟨hm, f, hf, hlgf⟩ := hg
  refine ⟨measurable_ofR2.comp hm, fun ω => (f ω).comp eCM, measurable_comp_eCM.comp hf, ?_⟩
  have e : (fun ω => ofR2 (g ω) - LQGMetric.ofCont ((f ω).comp eCM)) =
      fun ω => ofR2 (g ω - HigherDimLQGMetric.ofCont (f ω)) := by
    funext ω
    rw [ofR2_sub, ofR2_ofCont]
  rw [e]
  exact isWholePlaneGFF_ofR2 hlgf

/-- **Item (a), "plus continuous" version.** -/
theorem isGFFPlusCont_iff_toR2 {h : Ω → LQGMetric.DistC} :
    LQGMetric.IsGFFPlusCont h P ↔ HigherDimLQGMetric.IsLGFPlusCont (fun ω => toR2 (h ω)) P := by
  refine ⟨isLGFPlusCont_toR2, fun hg => ?_⟩
  simpa only [ofR2_toR2] using isGFFPlusCont_ofR2 hg

theorem isLGFPlusCont_iff_ofR2 {g : Ω → HigherDimLQGMetric.DistRd 2} :
    HigherDimLQGMetric.IsLGFPlusCont g P ↔ LQGMetric.IsGFFPlusCont (fun ω => ofR2 (g ω)) P := by
  refine ⟨isGFFPlusCont_ofR2, fun hh => ?_⟩
  simpa only [toR2_ofR2] using isLGFPlusCont_toR2 hh

end ConformalDimension.Planar
