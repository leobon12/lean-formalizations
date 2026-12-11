import PositiveQMetric.S14.Inputs
import PositiveQMetric.S14.Transport
import PositiveQMetric.S13.Unconditional
import PositiveQMetric.S13.CrossingLaw

/-!
# `DInverseCrossingInput` for a strong competitor from §13.1

Proposition 13.8's lower D-crossing bound (paper text lines 3156–3162) uses
"for strong D its inverse crossing moments" — Lemma 13.2, landed with no inputs
as `S13.lemma13_2_unconditional`. This file transports the strong metric to the
cubical carrier `Fin d → ℝ` (`LSCMetric.toFin`), identifies the closed-annulus
crossing `annulusCross` with §13's `cross` (`annulusCross_toFin`), and proves
`DInverseCrossingInput` for `sᴰ_r(z) = r^{ξQ} e^{ξ h_r(z)}` on the white-noise
space carrying the source field of §13.1 (`dInverseCrossingInput_strong`).

For a canonical D the same input is owed by Theorem 11.1(2) (PR-SV-10,
`S11InverseCrossingLFPP`) through §§12.1–12.4; it is not discharged here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (lsph linfDist)

namespace PositiveQMetric.S14

/-- An lsc metric on `Space d` read in the coordinates `Fin d → ℝ`. -/
def LSCMetric.toFin {d : ℕ} (M : LSCMetric (Space d)) : LSCMetric (Fin d → ℝ) :=
  ⟨fun p => M (coordEquiv d p.1, coordEquiv d p.2),
    ⟨fun _ => M.2.1.1 _, fun _ _ h => (coordEquiv d).injective (M.2.1.2.1 _ _ h),
      fun _ _ => M.2.1.2.2.1 _ _, fun _ _ _ => M.2.1.2.2.2 _ _ _⟩,
    M.2.2.comp ((continuous_coordEquiv d).prodMap (continuous_coordEquiv d))⟩

theorem LSCMetric.toFin_apply {d : ℕ} (M : LSCMetric (Space d)) (x y : Fin d → ℝ) :
    (LSCMetric.toFin M).toExtMetric (x, y) = M.toExtMetric (coordEquiv d x, coordEquiv d y) :=
  rfl

theorem mem_lsph_iff {d : ℕ} (c : Space d) {r : ℝ} (hr : 0 < r) (u : Space d) :
    u ∈ lsph c r ↔ ‖(coordEquiv d).symm u - (coordEquiv d).symm c‖ = r := by
  rw [← S13.level_linfDist_eq_lsph c hr]
  rfl

/-- The closed-annulus crossing on the cubical carrier is §13's `cross`. -/
theorem annulusCross_toFin {d : ℕ} (M : LSCMetric (Space d)) (z : Fin d → ℝ) {r : ℝ}
    (hr : 0 < r) :
    annulusCross (LSCMetric.toFin M).toExtMetric z r =
      S13.cross M.toExtMetric (coordEquiv d z) r (2 * r) := by
  have h2r : 0 < 2 * r := by positivity
  apply le_antisymm
  · refine le_iInf₂ fun x' hx' => le_iInf₂ fun y' hy' => ?_
    have hx := (mem_lsph_iff _ hr x').mp hx'
    have hy := (mem_lsph_iff _ h2r y').mp hy'
    exact (iInf₂_le ((coordEquiv d).symm x') hx).trans
      (iInf₂_le ((coordEquiv d).symm y') hy)
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    have hx' : coordEquiv d x ∈ lsph (coordEquiv d z) r := (mem_lsph_iff _ hr _).mpr hx
    have hy' : coordEquiv d y ∈ lsph (coordEquiv d z) (2 * r) := (mem_lsph_iff _ h2r _).mpr hy
    exact (iInf₂_le (coordEquiv d x) hx').trans (iInf₂_le (coordEquiv d y) hy')

/-- `DInverseCrossingInput` for a strong competitor, discharged by Lemma 13.2
(§13.1, no inputs). On the white-noise space, `lemma13_2_unconditional` supplies
the field `h`; the unit is `sᴰ_r(z) = r^{ξQ} e^{ξ h_r(z)}`. -/
theorem dInverseCrossingInput_strong (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : S13.StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) :
    ∃ h : Ω → Distribution p.d, HigherDimLQGMetric.IsNormalizedLGF h P ∧
      DInverseCrossingInput P (fun ω => LSCMetric.toFin (D (h ω)))
        (fun z r ω => r ^ (p.ξ.1 * Q) *
          Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv p.d z))) := by
  obtain ⟨h, F, hh, -, -, h15, -⟩ :=
    S13.lemma13_2_unconditional p D hD hQ hc P W hW K
  refine ⟨h, hh, ?_⟩
  obtain ⟨C, hC, hmom⟩ := (h15 1 2 one_pos one_lt_two).1 1 one_pos
  refine ⟨C, hC, fun z r hr => ⟨?_, ?_⟩⟩
  · have hcross : Measurable (fun ω => S13.cross (D (h ω)).toExtMetric (coordEquiv p.d z) r
        (2 * r)) :=
      (S13.measurable_cross_rule p D hD.borel _ r (2 * r)).comp hh.1.measurable
    have hunit : Measurable (fun ω => ENNReal.ofReal (r ^ (p.ξ.1 * Q) *
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv p.d z)))) :=
      ENNReal.measurable_ofReal.comp
        (MinkowskiContent.Moments.measurable_sNorm hh.1.measurable p.ξ.1 Q r _)
    refine (hunit.div hcross).aemeasurable.congr (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [annulusCross_toFin _ z hr]
    rfl
  · have h1 := hmom ⟨r, hr⟩ (coordEquiv p.d z)
    simp only [one_mul, ENNReal.rpow_one] at h1
    refine le_trans (le_of_eq ?_) h1
    refine lintegral_congr fun ω => ?_
    dsimp only
    rw [annulusCross_toFin _ z hr]
    rfl

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.annulusCross_toFin
#print axioms PositiveQMetric.S14.dInverseCrossingInput_strong
