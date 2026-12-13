import LocalMeasureNonexistence.Defs.Basic
import GMCTilings.GMC.Insert

/-!
# DIST: domain/affine compatibility of distributions (packet P-LM-DIST)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (`.txt` l. 65–72: covariance (3) on domains, the field
`h ∘ f + Q log r` on `Ũ`; l. 315: the exact identity (13) `Φ(e^{-1}x) + Q log e^{-1} = Φ_T(x)`; l. 383–386: translation
covariance on `ℝ^d ∖ {z}`). Off-frontier infrastructure (no graph node; plan `planning/PACKETS-LM.md` §5.3), shared by
CONE, CENTRE, ADM-PHI and ROOTLAW.

* `restrictOn_distAffine_restrictTo` (probe headline, byte-identical): the field in (3) for a restricted whole-space
  distribution is the restriction of `g(r·+a) + c`.
* `affineComp_logIns_of_one_le`: `log(1/|rx|) = log(1/|x|) − log r` as distributions, for `1 ≤ d`. The probe headline
  `affineComp_logIns` (no hypothesis on `d`) is FALSE for `d = 0` (`Rd 0` is one point of volume 1, where
  `logIns Q 0 ≡ 0`); refutation in `planning/drafts/P-LM-DIST/Scratch.lean` (`not_affineComp_logIns_dim0`). See the
  report `planning/reports/P-LM-DIST.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Infra

variable {d : ℕ}

/-- A constant, restricted to an open set `U`, is `Distribution.ofFun U (fun _ => c)` (the form used in (3)). -/
theorem restrictTo_const_eq_ofFun (U : TopologicalSpace.Opens (Rd d)) (c : ℝ) :
    restrictTo U (ofCont (ContinuousMap.const (Rd d) c)) = Distribution.ofFun U (fun _ => c) volume ⊤ := by
  ext φ
  rw [restrictTo_ofCont_apply, Distribution.ofFun_apply ((locallyIntegrable_const c).locallyIntegrableOn _)]
  simp

/-- DIST (B0.5; LM l. 65–72, (3)): the field `h ∘ f + c` on `Ũ` of covariance (3), for `h = g|_U` the restriction of a
whole-space distribution and `f(x) = r x + a`, is the restriction to `Ũ` of `g(r·+a) + c`. -/
theorem restrictOn_distAffine_restrictTo {U Ũ : TopologicalSpace.Opens (Rd d)} {r : ℝ} (hr : 0 < r) (a : Rd d)
    (hf : ∀ x ∈ Ũ, r • x + a ∈ U) (g : DistRd d) (c : ℝ) :
    restrictOn (V := Ũ) (U := preOpens r a U) hf (distAffine hr.ne' a (restrictTo U g)) +
        Distribution.ofFun Ũ (fun _ => c) volume ⊤ =
      restrictTo Ũ (addConst (affineComp r a g) c) := by
  rw [← restrictTo_affineComp hr.ne' a U g,
    show restrictOn hf (restrictTo (preOpens r a U) (affineComp r a g)) = restrictTo Ũ (affineComp r a g) from
      restrictOn_restrictTo hf _,
    addConst, addFun, restrictTo_add, restrictTo_const_eq_ofFun]

/-- DIST (B0.5; LM l. 315, (13)): dilation of the logarithmic insertion, `log(1/|rx|) = log(1/|x|) − log r`, in every
dimension `d ≥ 1` (the identity holds off `{0}`, a null set iff `d ≥ 1`). The probe headline `affineComp_logIns` is this
statement without `1 ≤ d`, false for `d = 0`. -/
theorem affineComp_logIns_of_one_le (hd : 1 ≤ d) (Q : ℝ) {r : ℝ} (hr : 0 < r) :
    affineComp r 0 (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))) =
      addConst (GMCTilings.distOfFun (GMCTilings.logIns Q (0 : Rd d))) (-(Q * Real.log r)) := by
  have hf := GMCTilings.locallyIntegrable_logIns hd Q (0 : Rd d)
  ext φ
  rw [affineComp_apply, GMCTilings.distOfFun_apply hf, integral_testAffinePull_mul φ hr 0, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d hr.ne'), one_mul, addConst_apply, GMCTilings.distOfFun_apply hf,
    ← integral_const_mul]
  have hi : Integrable (fun x => φ x * GMCTilings.logIns Q (0 : Rd d) x) := by
    simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  rw [← integral_add hi ((integrable_testOn φ).const_mul _)]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ x ∂(volume : Measure (Rd d)), x ≠ 0 := by
    rw [ae_iff]; simpa using GMCTilings.ae_ne_of_singleton hd (0 : Rd d)
  filter_upwards [h0] with x hx
  simp only [GMCTilings.logIns, sub_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [Real.log_mul hr.ne' (norm_ne_zero_iff.2 hx)]
  ring

end LocalMeasureNonexistence.Infra
