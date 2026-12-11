import GMCTilings.Frozen.CadlagPath
import GMCTilings.Frozen.CadlagPathInstCoeFun
import GMCTilings.Frozen.Cutoff
import GMCTilings.Frozen.TimeDistortion
import GMCTilings.Frozen.CutDist
import GMCTilings.Frozen.LevelDist
import GMCTilings.Frozen.TimeDistortionRefl
import GMCTilings.Frozen.TimeDistortionSymm
import GMCTilings.Frozen.TimeDistortionTrans
import GMCTilings.Frozen.LevelDistSelf
import GMCTilings.Frozen.LevelDistLeSymm
import GMCTilings.Frozen.LevelDistTriangle
import GMCTilings.Frozen.CadlagPathInstPseudoEMetricSpace
import GMCTilings.Frozen.CadlagPathInstMeasurableSpace
import GMCTilings.Frozen.CadlagPathInstBorelSpace
import GMCTilings.Frozen.ToCadlag
import GMCTilings.Frozen.StepFun
import GMCTilings.Frozen.IsCadlagStepFun
import GMCTilings.Frozen.StepPath
import GMCTilings.Frozen.StepWalkLaw
import GMCTilings.Frozen.AnnealedStepLaw
import GMCTilings.Prototype.Walk
import ParameterizedWalk.Frozen.PathSpaceInstPseudoEMetricSpace

/-!
# Thin module: `Prototype/Skorokhod`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `CadlagPath`, `instCoeFunCadlagPathForallNNRealEuc`, `cutoff`, `timeDistortion`, `cutDist`, `levelDist`, `timeDistortion_refl`, `timeDistortion_symm`, `timeDistortion_trans`, `levelDist_self`, `levelDist_le_symm`, `levelDist_triangle`, `CadlagPath.instPseudoEMetricSpace`, `CadlagPath.instMeasurableSpace`, `CadlagPath.instBorelSpace`, `toCadlag`, `stepFun`, `isCadlag_stepFun`, `stepPath`, `stepWalkLaw`, `annealedStepLaw`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

lemma cutoff_nonneg (k : ℕ) (t : ℝ≥0) : 0 ≤ cutoff k t := le_max_left _ _

lemma cutoff_le_one (k : ℕ) (t : ℝ≥0) : cutoff k t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cutoff_eq_zero {k : ℕ} {t : ℝ≥0} (ht : (k : ℝ) + 1 ≤ t) : cutoff k t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The truncated window distance of two càdlàg paths; on continuous paths it is `ParameterizedWalk.PathSpace.windowDist`. -/
noncomputable def cadlagWindowDist (k : ℕ) (x y : CadlagPath d) : ℝ≥0∞ :=
  min 1 (⨆ (t : ℝ≥0) (_ : t ≤ k), edist (x t) (y t))

/-- **Ruling G12's lemma**: `d_J1 ≤ d_lu` for all càdlàg paths, by the identity time change. With the largest traversed edge, it carries
(1.4), (1.5) to the step paths. -/
theorem edist_le_tsum_cadlagWindowDist (x y : CadlagPath d) :
    edist x y ≤ ∑' k : ℕ, 2⁻¹ ^ (k + 1) * cadlagWindowDist (k + 1) x y := by
  change ∑' k : ℕ, 2⁻¹ ^ (k + 1) * levelDist k x y ≤ _
  refine ENNReal.tsum_le_tsum fun k => ?_
  gcongr
  refine (iInf_le _ (OrderIso.refl ℝ≥0)).trans (max_le (by simp [timeDistortion_refl]) ?_)
  refine iSup_le fun t => ?_
  simp only [OrderIso.refl_apply, cadlagWindowDist]
  refine min_le_min le_rfl ?_
  by_cases ht : (t : ℝ) ≤ (k : ℝ) + 1
  · have htk : t ≤ ((k + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact ht
    refine le_trans ?_ (le_iSup₂_of_le t htk le_rfl)
    rw [edist_smul₀ (cutoff k t)]
    have h1 : ‖cutoff k t‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (cutoff_nonneg k t)]
      exact_mod_cast cutoff_le_one k t
    calc (‖cutoff k t‖₊ : ℝ≥0∞) * edist (x t) (y t) ≤ 1 * edist (x t) (y t) := by
          gcongr
          exact_mod_cast h1
      _ = edist (x t) (y t) := one_mul _
  · rw [not_le] at ht
    have h0 : cutoff k t = 0 := cutoff_eq_zero ht.le
    simp [h0]

/-- The inclusion is 1-Lipschitz from the local uniform metric of `ParameterizedWalk.PathSpace` to the `J1` metric. -/
theorem edist_toCadlag_le (f g : PathSpace d) : edist (toCadlag f) (toCadlag g) ≤ edist f g :=
  edist_le_tsum_cadlagWindowDist _ _

end GMCTilings
