import LBMHigherDim.Sphere.Holder
import LBMHigherDim.Field.SphLaw
import Mathlib

/-!
# Components of `RadialLawInput d` for slice L5 (blueprint L4, Corollary L4.17(a),(b), Lemma L4.8(f), Remark L4.18)

* `ae_sublinear_sphPath_even`: a.s. `S^x` is sublinear, every even `d ≥ 2` (`d = 2` through `sphPath_law_two'`);
* `ae_derivVec_flow` (Cor. L4.17(a)): a.s., for all `s` and `r ≥ 0` simultaneously,
  `𝐒_{s+r} = e^{rA} Ξ♭(W)_s + Ξ♭(θ_s W)_r` with `W = 𝒲(S)` and `θ_s W = futAt s W` (the increments after `s`),
  `𝐒_s = Ξ♭(W)_s`, and `S_{s+r} − S_s = ∫_s^{s+r} S′`;
* `exists_driving_markov` (Cor. L4.17(b)): an a.s.-equal version `W` of `𝒲(S)` is a two-sided Brownian motion whose past
  increments `pastAt s W` are independent of its future increments `futAt s W`, for every `s ∈ ℝ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Real Set Matrix

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Lemma L4.8(f)**, every even `d ≥ 2`: a.s. `S^x` is sublinear. -/
theorem ae_sublinear_sphPath_even (hd : Even d) (hd2 : 2 ≤ d) {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P)
    (x : Rd d) : ∀ᵐ ω ∂P, GMCTilings.Sublinear (sphPath (h ω) x) := by
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · obtain ⟨hS, hlaw⟩ := sphPath_law_two' hh x
    have := GMCTilings.isBMPath_id.ae_sublinear
    simp only [id] at this
    rw [← Copy.twoSidedWienerLaw_eq, ← hlaw, ae_map_iff hS GMCTilings.measurableSet_sublinear] at this
    exact this
  · exact ae_sublinear_sphPath (by omega) hh x

/-- **Corollary L4.17(a)** (pathwise flow, all times at once). -/
theorem ae_derivVec_flow (hd : Even d) (hd4 : 4 ≤ d) {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    ∀ᵐ ω ∂P, (∀ s, derivVec d (sphPath (h ω) x) s = xiFlat d (drivingPath d (sphPath (h ω) x)) s) ∧
      (∀ s r, 0 ≤ r → derivVec d (sphPath (h ω) x) (s + r) =
        NormedSpace.exp (r • matA d) *ᵥ xiFlat d (drivingPath d (sphPath (h ω) x)) s +
          xiFlat d (GMCTilings.Forgetting.futAt s (drivingPath d (sphPath (h ω) x))) r) ∧
      (∀ s r, sphPath (h ω) x (s + r) - sphPath (h ω) x s =
        ∫ u in s..(s + r), derivVec d (sphPath (h ω) x) u ⟨0, by have := (cD_spec hd hd4).2; omega⟩) := by
  obtain ⟨W, hW, hgood⟩ := exists_drivingBM_sphPath hd hd4 hh x
  filter_upwards [hgood] with ω hω
  have hdr : drivingPath d (sphPath (h ω) x) = W ω := by rw [hω.1]; exact drivingPath_maPath hd hd4 hω.2.2 hω.2.1
  have hc1 := (cD_spec hd hd4).2
  rw [hdr]
  refine ⟨fun s => by rw [hω.1]; exact derivVec_maPath hd hd4 hω.2.2 s, fun s r hr => ?_, fun s r => ?_⟩
  · rw [hω.1, derivVec_maPath hd hd4 hω.2.2, ← xiFlat_add_sub_exp hd hd4 hω.2.2 s hr]
    abel
  · have hcd : ContDiff ℝ (cD d) (sphPath (h ω) x) := by
      rw [hω.1, coe_maPath hd4 hω.2.2]; exact contDiff_Sd hd hd4 (W ω).continuous hω.2.2
    have hdiff : Differentiable ℝ (sphPath (h ω) x) :=
      hcd.differentiable (by exact_mod_cast (show cD d ≠ 0 by omega))
    have hcont : Continuous (deriv (sphPath (h ω) x)) :=
      hcd.continuous_deriv (by exact_mod_cast (show 1 ≤ cD d from hc1))
    have e : ∀ u, derivVec d (sphPath (h ω) x) u ⟨0, by omega⟩ = deriv (sphPath (h ω) x) u := fun u => by
      simp [derivVec, iteratedDeriv_one]
    simp_rw [e]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (hdiff u).hasDerivAt)
      (hcont.intervalIntegrable _ _)]

/-- **Corollary L4.17(b)** (simple Markov property of the driver): an a.s.-equal version of `𝒲(S)` is a two-sided Brownian
motion whose past and future increments at any time `s` are independent. -/
theorem exists_driving_markov (hd : Even d) (hd4 : 4 ≤ d) {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (x : Rd d) :
    ∃ W : Ω → C(ℝ, ℝ), Copy.IsBMPath W P ∧ (∀ᵐ ω ∂P, W ω = drivingPath d (sphPath (h ω) x)) ∧
      ∀ s : ℝ, IndepFun (fun ω => pastAt s (W ω)) (fun ω => GMCTilings.Forgetting.futAt s (W ω)) P := by
  obtain ⟨W, hW, hgood⟩ := exists_drivingBM_sphPath hd hd4 hh x
  refine ⟨W, (Copy.isBMPath_iff W P).2 hW, hgood.mono fun ω hω => ?_, fun s => indepFun_pastAt_futAt hW s⟩
  rw [hω.1]; exact (drivingPath_maPath hd hd4 hω.2.2 hω.2.1).symm

end LBMHigherDim
