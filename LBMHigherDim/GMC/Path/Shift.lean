import LBMHigherDim.GMC.Path.CameronMartin
import LBMHigherDim.Field.FieldClass

/-!
# The canonical GMC of a Cameron–Martin shift (blueprint L1, proof of Prop L1.13 (4), Theorem L1.7 (vi))

On the canonical space `(DistRd d, normLGFLaw d)`, for a test function `m` and `u_m = ∫ K(·, y) m(y) dy`:
* `ae_addFun_kernelPotC`: an almost sure property of `g` holds almost surely for `g + u_m` (the law of `g + u_m` is the
  tilted law `e^{(g,m) − v/2} normLGFLaw d`, absolutely continuous; `IsCovField.map_withDensity_tilt`);
* **`ae_canonGMC_addFun_kernelPotC`**: `Ψ_α(g + u_m) = e^{α u_m} Ψ_α(g)` a.s., given (N1) `CanonIsGMCOfInput d α`.
  Both sides are a.s. limits of the same spherical-average approximations along a common subsequence: the right side by
  FIELD's `isGMCOf_gmcAddFun` (Lemma L0.6(b)), the left side by (N1) for `g` transported to `g + u_m`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Transport of almost sure properties to the Cameron–Martin shift** `g + u_m`. -/
theorem ae_addFun_kernelPotC (hd : 2 ≤ d) (m : TestRd d) {p : DistRd d → Prop} (hp : ∀ᵐ g ∂(normLGFLaw d), p g) :
    ∀ᵐ g ∂(normLGFLaw d), p (addFun g (kernelPotC d m)) := by
  have hQ : GMCTilings.IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) :=
    GMCTilings.IsNormalizedLGF.isCovField hd (normLGFLaw_spec d hd).2.1
  have hmap := hQ.map_withDensity_tilt hd m
  rw [Measure.map_id] at hmap
  have hsh : AEMeasurable (fun g : DistRd d => addFun g (kernelPotC d m)) (normLGFLaw d) :=
    (measurable_addFun_const _).aemeasurable
  refine ae_of_ae_map hsh ?_
  rw [show (fun g : DistRd d => addFun g (kernelPotC d m)) = fun ω => addFun (id ω) (kernelPotC d m) from rfl, ← hmap]
  exact (withDensity_absolutelyContinuous _ _).ae_le hp

/-- The spherical-average approximation `∫ ψ ε^{α²/2} e^{α g_ε}` of Definition L0.5. -/
noncomputable def sphApproxOf (α : ℝ) (ψ : Rd d → ℝ) (ε : ℝ) (g : DistRd d) : ℝ :=
  ∫ x, ψ x * (ε ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg g ε x))

/-- One test function: a.s. `∫ ψ dΨ_α(g + f) = ∫ ψ e^{αf} dΨ_α(g)` for `f = u_m`. -/
theorem ae_integral_canonGMC_addFun_kernelPotC (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α) (m : TestRd d)
    {ψ : Rd d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∀ᵐ g ∂(normLGFLaw d), ∫ x, ψ x ∂(canonGMC α (addFun g (kernelPotC d m))) =
      ∫ x, ψ x ∂(gmcAddFun α g (kernelPotC d m)) := by
  have := (normLGFLaw_spec d hd).1
  have hN := (normLGFLaw_spec d hd).2.1
  set u := kernelPotC d m
  -- the shifted approximations converge to `∫ ψ e^{αu} dΨ_α(g)`
  have hR := isGMCOf_gmcAddFun hd hin hN (f := fun _ => u) (by
    exact (u.continuous.measurable.comp measurable_snd)) ψ hψ hψc (subset_univ _)
  obtain ⟨ns, hns, haeR⟩ := hR.exists_seq_tendsto_ae'
  -- the unshifted approximations converge to `∫ ψ dΨ_α(g)`, along a subsequence of `ns`
  have hL := (hin hN ψ hψ hψc (subset_univ _)).comp hns
  obtain ⟨ms, hms, haeL⟩ := hL.exists_seq_tendsto_ae
  -- transport the latter to the shifted field
  have haeL' := ae_addFun_kernelPotC hd m haeL
  filter_upwards [haeR, haeL'] with g hgR hgL
  refine tendsto_nhds_unique hgL ?_
  exact hgR.comp hms.tendsto_atTop

/-- **`Ψ_α(g + u_m) = e^{α u_m} Ψ_α(g)` almost surely** (Theorem L1.7 (vi) for the Cameron–Martin direction `u_m`). -/
theorem ae_canonGMC_addFun_kernelPotC (hd : 2 ≤ d) {α : ℝ} (hin : CanonIsGMCOfInput.{0} d α) (m : TestRd d) :
    ∀ᵐ g ∂(normLGFLaw d), canonGMC α (addFun g (kernelPotC d m)) = gmcAddFun α g (kernelPotC d m) := by
  have hall : ∀ᵐ g ∂(normLGFLaw d), ∀ n k, ∫ x, GMCTilings.vagueFam d n k x ∂(canonGMC α (addFun g (kernelPotC d m))) =
      ∫ x, GMCTilings.vagueFam d n k x ∂(gmcAddFun α g (kernelPotC d m)) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    exact ae_integral_canonGMC_addFun_kernelPotC hd hin m (GMCTilings.continuous_vagueFam n k)
      (GMCTilings.hasCompactSupport_vagueFam n k)
  filter_upwards [hall] with g hg
  have := isLocallyFiniteMeasure_canonGMC hd α (addFun g (kernelPotC d m))
  have := isLocallyFiniteMeasure_canonGMC hd α g
  have : IsLocallyFiniteMeasure (gmcAddFun α g (kernelPotC d m)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (Real.continuous_exp.comp (continuous_const.mul (kernelPotC d m).continuous))
  exact ext_of_integral_vagueFam_eq hg

end LBMHigherDim
