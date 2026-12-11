import MinkowskiContent.Scale.Moments
import MinkowskiContent.Boundary.Cubes

/-!
# The full-cube diameter moment for the fine field (closing MB-1's input `FullCubeMoment`)

Packet MB-1 proved its covering moments from the hypothesis `FullCubeMoment`; packet MA-4 proved the moment bound
`Boundary.exists_lintegral_diamIn_cube_le`. Since `cubeDiam D a s = diamIn D (tripleCube a s) (cube a s)` by definition, the
latter is literally a proof of the former for `G = D ∘ fieldX`.
-/

open MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd IsWhiteNoise)

namespace MinkowskiContent.Scale

/-- **Full-cube diameter moment for the fine field** (blueprint B §2.3, provided by blueprint A5.4 = packet MA-4). -/
theorem fullCubeMoment_fieldX {d : ℕ} [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {q : ℝ} (hq : 0 < q)
    (hq' : q < 2 * Q / ξ) (hχ : (d : ℝ) < MinkowskiContent.Coarse.chi ξ Q q) :
    FullCubeMoment (fun ω => D (MinkowskiContent.Field.fieldX P W ω)) P q (MinkowskiContent.Coarse.chi ξ Q q) :=
  MinkowskiContent.Boundary.exists_lintegral_diamIn_cube_le hd hξ hD hW hq hq' hχ

end MinkowskiContent.Scale
