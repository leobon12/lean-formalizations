import LBMHigherDim.ConeLBM.Palm.Section
import GMCTilings.Rerooting.Transport

/-!
# The transport step of Theorem E (blueprint L6, Lemma L6.16 and Corollary L6.15)

* GMCTilings' `rerootX_rerootX` (`ρ_V ∘ ρ_U = ρ_{U+V}` exactly) and `measurable_rerootX_uncurry` (Lemma L6.2 (a));
* `map_rerootX_suspension_of_transport` (**Lemma L6.16**, GMCTilings' `map_eq_of_transport`): if `J(x, U) = (ρ_U x, −U)`
  preserves `𝕄 ⊗ Leb` for the suspension `𝕄 = κ ∫ (a_τ)_# C dτ` (Corollary L6.15, first sentence), then every `ρ_U`
  preserves `𝕄`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings.Rerooting BouRabeeGwynne
open HigherDimLFPP (Rd)

variable {d : ℕ}

instance sFinite_suspension {E : Type*} [MeasurableSpace E] (κ : ℝ≥0∞) (C : Measure E) [SFinite C] (a : ℝ → E → E) :
    SFinite (suspension κ C a) := by
  unfold suspension
  infer_instance

/-- **Lemma L6.16** for the rerooting flow (GMCTilings' `map_eq_of_transport`): the `J`-invariance of `𝕄 ⊗ Leb` gives the
`ρ_U`-invariance of `𝕄` for every `U`. -/
theorem map_rerootX_suspension_of_transport {Q : ℝ} {κ : ℝ≥0∞} {C : Measure (DistRd d × PathR d)} [SFinite C]
    (hJ : ((suspension κ C (flowX Q)).prod volume).map (fun p : (DistRd d × PathR d) × ℝ => (rerootX p.2 p.1, -p.2)) =
      (suspension κ C (flowX Q)).prod volume) (U : ℝ) :
    (suspension κ C (flowX Q)).map (rerootX U) = suspension κ C (flowX Q) :=
  map_eq_of_transport (T := fun U x => rerootX U x) measurable_rerootX_uncurry hJ
    (fun U V => Eventually.of_forall fun x => rerootX_rerootX U V x) U

end LBMHigherDim
