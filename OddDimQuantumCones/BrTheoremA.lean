import GMCTilings.Field.RadialLaw
import GMCTilings.Cone.Spherical
import LBMHigherDim.Field.SphPath
import LBMHigherDim.Frozen.CopyIsBMPath
import LBMHigherDim.Frozen.CopyQd
import HigherDimLQGMetric.Frozen.NormLGFLawSpec

/-!
# Proof of Theorem A

The radial process `S_t = h_{e^{-t}}(0)` and the moving average `∫_0^∞ q_d(u) (B_{t-u} - B_{-u}) du` have the same law, (2.3).
The equality of the laws is `GMCTilings.map_twoSidedWienerLaw_maPath`; its proof compares the two variance functions through an
ordinary differential equation and does not use the Fourier transform of Lemma 4.1. The oddness of `d` is not used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace OddDimQuantumCones.Br

open HigherDimLQGMetric

/-- **Theorem A, (2.3)**: both processes have measurable continuous versions with the law `lgfRadialLaw d`, and the integral
converges absolutely for almost every path. -/
theorem theoremA (d : ℕ) (_hodd : Odd d) (hd : 2 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {B : Ω' → C(ℝ, ℝ)}
    (hB : LBMHigherDim.Copy.IsBMPath B P') :
    ∃ (X : Ω → C(ℝ, ℝ)) (Y : Ω' → C(ℝ, ℝ)), Measurable X ∧ Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, X ω t = sphereAvg (h ω) (Real.exp (-t)) 0) ∧
      (∀ᵐ ω ∂P', ∀ t : ℝ,
        MeasureTheory.IntegrableOn (fun u => LBMHigherDim.Copy.qd d u * (B ω (t - u) - B ω (-u))) (Set.Ioi 0) ∧
          Y ω t = ∫ u in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d u * (B ω (t - u) - B ω (-u))) ∧
      P.map X = GMCTilings.lgfRadialLaw d ∧ P'.map Y = GMCTilings.lgfRadialLaw d := by
  have hd3 : 3 ≤ d := hd
  have hB' : GMCTilings.IsBMPath B P' := ⟨hB.measurable, hB.gaussian, hB.centered, hB.zero, hB.covariance_eq⟩
  obtain ⟨X, hXm, hX⟩ := GMCTilings.lgf_exists_radial_version (by omega) hh.1
  refine ⟨X, fun ω => GMCTilings.maPath d (B ω), hXm, (GMCTilings.measurable_maPath d).comp hB.measurable, ?_, ?_,
    ?_, GMCTilings.map_maPath_eq_lgfRadialLaw hd3 hB'⟩
  · filter_upwards [hX] with ω hω using hω.1
  · filter_upwards [hB'.ae_polyGrowth] with ω hω t
    exact ⟨GMCTilings.integrableOn_Sd hd3 (B ω).continuous hω t, GMCTilings.maPath_apply hd3 hω t⟩
  · have hlaw : P.map h = normLGFLaw d := hh.map_eq_normLGFLaw (by omega)
    have hrad : AEMeasurable (GMCTilings.radialPath (d := d)) (P.map h) := by
      rw [hlaw]; exact GMCTilings.Cone.aemeasurable_radialPath (by omega)
    rw [Measure.map_congr (show X =ᵐ[P] fun ω => GMCTilings.radialPath (h ω) by
      filter_upwards [hX] with ω hω using hω.2.symm), GMCTilings.lgfRadialLaw, ← hlaw,
      AEMeasurable.map_map_of_aemeasurable hrad hh.1.measurable.aemeasurable]
    rfl

end OddDimQuantumCones.Br
