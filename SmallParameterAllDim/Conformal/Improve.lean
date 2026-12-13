import SmallParameterAllDim.Conformal.Improve.Iterate
import SmallParameterAllDim.Conformal.Improve.Step

/-!
# The improvement step and its iteration: the one-sided conformal comparison (packet C14; [C] Prop 4.6)

Source: `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf` ([C]), §4.3, Lemma 4.5 and
Proposition 4.6 (pp. 13–14); blueprint `blueprint/C.md`, entries "Lemma 4.5 (local geodesics)" and
"Proposition 4.6 (one-sided conformal comparison)"; packet C14 of `planning/reports/SV-C.md` §3. Planar model:
`SmallGammaGeodesics.CC.ConfImprove`, `confCovLE_of_biLip_improve` (`SmallGammaGeodesics/Core/Interfaces.lean:226,244`)
and `confImprove_of_goodAnnulus_strong` (`SmallGammaGeodesics/CC/Improve.lean:263`).

As in the planar library (its ruling G21), [C]'s optimal constant `C* = inf{C : E ≤ C D_U a.s.}` (4.14) is replaced by
an iteration `C ↦ C′(C) = 1 + δ + θ (C − 1 − δ)`, `θ = M/(M+1)`, started from C12's a.s. bound; this avoids the
measurability of `{E ≤ C D_U on U × U}` for real `C`.

* `MobImprove d ξ Q D` (**the improvement step**, [C] Prop 4.6 proof with the current bound `C` in place of `C*`):
  there is `θ ∈ [0, 1)` such that for every `δ > 0`, `C ≥ 1 + δ`, every map of the class and every coupling, the a.s.
  bound `E ≤ C · D_h(·,·;V)` on `V` gives the a.s. bound `E ≤ (1 + δ + θ (C − 1 − δ)) · D_h(·,·;V)`.
* `MobCovLE d ξ Q D` (**[C] Proposition 4.6**, coupled form): a.s. `E ≤ D_h(·,·;V)` on `V`.
* `mobCovLE_of_biLip_improve : MobBiLipLE d ξ Q D → MobImprove d ξ Q D → MobCovLE d ξ Q D` (the iteration).
* `mobImprove_of_cover`: the good-annulus coverings (C13's `mobGoodAnnulus_cover` form, one `α ∈ (1/2, 1)`) plus
  properness (`ConformalDimension.strong_proper`) give `MobImprove` (deterministic core `local_improve_det`,
  `le_mul_internal_of_local` in `Improve/Det.lean`).
* `mobImprove_of_smallScale`, `mobImprove_holds`, `mobCovLE_of_smallScale`, **`mobCovLE_holds`** (every `d ≥ 2`,
  `ξ ∈ subcritSet d`, every strong assignment at `(ξ, distExp d ξ)`), and the `d ≥ 3` forms `…_of_three`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 4. [C] Proposition 4.6 -/

/-- **[C] Proposition 4.6 from the one-sided small-scale comparison** (any `Q > √(2d)`): C12's
`mobBiLipLE_of_smallScale` and the improvement step, iterated. -/
theorem mobCovLE_of_smallScale (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 < ξ) (hQ : Real.sqrt (2 * d) < Q)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D) (hS : MobSmallScaleLE d ξ Q D) :
    MobCovLE d ξ Q D :=
  mobCovLE_of_biLip_improve (mobBiLipLE_of_smallScale hd hξ hD hS) (mobImprove_of_smallScale hd hξ hQ hD hS)

/-- **[C] Proposition 4.6 (one-sided conformal comparison), every `d ≥ 2`**: for `ξ ∈ subcritSet d` and every strong
assignment `D` at `(ξ, distExp d ξ)`, for every map of the class `IsMobNbhd ϕ σ W V` and every coupling,
a.s. `D_{h̄+f}(ϕ z, ϕ w; ϕ(V)) ≤ D_h(z, w; V)` for all `z, w ∈ V`. -/
theorem mobCovLE_holds (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ HigherDimLQGContinuity.subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    MobCovLE d ξ (distExp d ξ) D :=
  mobCovLE_of_biLip_improve (mobBiLipLE_holds hd hξ hD) (mobImprove_holds hd hξ hD)

/-- the same in the `d ≥ 3` form of the hypotheses (`0 < ξ`, `√(2d) < distExp d ξ`) -/
theorem mobCovLE_holds_of_three (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    MobCovLE d ξ (distExp d ξ) D :=
  mobCovLE_holds (by omega) ⟨hξ, hgap⟩ hD

end SmallParameterAllDim.Mob

end
