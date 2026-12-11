import MinkowskiContent.Transfer.Rational
import MinkowskiContent.Endgame.Dyadic
import LBMHigherDim.GMC.Canon
import LBMHigherDim.GMC.Path.RootedExp
import HigherDimLQGMetric.Determ.Grid

/-!
# Law transfer (packet MA-8): the Borel good set of fields

Blueprint A §A14.5 step (2). For a metric assignment `D`, parameters `γ, ξ` and a constant `c`, the **good set**
`goodFieldSet D γ ξ c ⊆ 𝒟'(ℝ^d)` consists of the distributions `g` such that

* `ε^{γ/ξ} N_ε(A; D_g) → c · canonGMC γ g (A)` through all positive radii, for every finite union `A` of closed dyadic
  cubes (`HasContent`), and
* every dyadic hyperplane `{x_i = m 2^{-j}}` is `canonGMC γ g`-null.

It is Borel (`measurableSet_goodFieldSet`): the dyadic unions are indexed by the countable set `ℕ × Finset (Fin d → ℤ)`,
content is Borel by `measurableSet_hasContent` (rational radii), and `g ↦ canonGMC γ g (B)` is Borel (LBM
`measurable_canonGMC_apply`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Transfer

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open MinkowskiContent.Endgame (HasContent IsDyadicUnion dyCube dyPlane measurableSet_dyCube)

variable {d : ℕ}

/-- The dyadic hyperplanes are Borel. -/
theorem measurableSet_dyPlane (i : Fin d) (j : ℕ) (m : ℤ) : MeasurableSet (dyPlane i j m) :=
  measurableSet_eq_fun (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable measurable_const

/-- The dyadic hyperplanes are Lebesgue-null (HigherDimLQGMetric's `determ_volume_coord_eq_zero`). -/
theorem volume_dyPlane (i : Fin d) (j : ℕ) (m : ℤ) : (volume : Measure (Rd d)) (dyPlane i j m) = 0 :=
  determ_volume_coord_eq_zero i _

/-- **The good set of fields** (blueprint A14.5 (2)): `D_g` has covering content `c · canonGMC γ g` (exponent `γ/ξ`) on
every finite union of closed dyadic cubes, and the dyadic hyperplanes are `canonGMC γ g`-null. -/
def goodFieldSet (D : DistRd d → ContMetric d) (γ ξ c : ℝ) : Set (DistRd d) :=
  {g | (∀ A : Set (Rd d), IsDyadicUnion A → HasContent (D g) (γ / ξ) c (LBMHigherDim.canonGMC γ g) A) ∧
    ∀ (i : Fin d) (j : ℕ) (m : ℤ), LBMHigherDim.canonGMC γ g (dyPlane i j m) = 0}

/-- **The good set is Borel** (blueprint A14.5 (2)). -/
theorem measurableSet_goodFieldSet {D : DistRd d → ContMetric d} (hD : Measurable D) {γ ξ : ℝ}
    (hΔ : 0 ≤ γ / ξ) (c : ℝ) : MeasurableSet (goodFieldSet D γ ξ c) := by
  have h1 : {g : DistRd d | ∀ A : Set (Rd d), IsDyadicUnion A →
      HasContent (D g) (γ / ξ) c (LBMHigherDim.canonGMC γ g) A} =
      ⋂ (j : ℕ) (S : Finset (Fin d → ℤ)),
        {g | HasContent (D g) (γ / ξ) c (LBMHigherDim.canonGMC γ g) (⋃ k ∈ S, dyCube j k)} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h j S => h _ ⟨j, S, rfl⟩, ?_⟩
    rintro h A ⟨j, S, rfl⟩
    exact h j S
  have h2 : {g : DistRd d | ∀ (i : Fin d) (j : ℕ) (m : ℤ), LBMHigherDim.canonGMC γ g (dyPlane i j m) = 0} =
      ⋂ (i : Fin d) (j : ℕ) (m : ℤ), {g | LBMHigherDim.canonGMC γ g (dyPlane i j m) = 0} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
  rw [goodFieldSet, ofPred_and, h1, h2]
  refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun S => ?_).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun m =>
      LBMHigherDim.measurable_canonGMC_apply γ (measurableSet_dyPlane i j m) (measurableSet_singleton 0))
  exact measurableSet_hasContent hD hΔ c _
    (LBMHigherDim.measurable_canonGMC_apply γ (Finset.measurableSet_biUnion S fun k _ => measurableSet_dyCube j k))

end MinkowskiContent.Transfer
