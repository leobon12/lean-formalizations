import AllChargeCovariance.StatementCheckField
import PositiveQMetric.Field.ExponentBounds
import PositiveQMetric.S11.LFPPScaling
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Sphere.Scaling
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The exponent in the plane, part 1: from `ℝ²` to `ℂ`

`iso : ℂ ≃ ℝ²`; `toC g` is the distribution `g ∘ iso` on `ℂ`. It carries the whole-space field to the whole-plane field and commutes with similarities and constants.
The files `Statement*.lean` are not imported.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open scoped Distributions ENNReal

namespace AlmostSureLFPP.Exq

/-- `x + iy ↦ (x, y)`. -/
def iso : ℂ ≃ₗᵢ[ℝ] Space 2 := Complex.orthonormalBasisOneI.repr

def pushOn (K : Compacts ℂ) : 𝓓^{⊤}_{K}(ℂ, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K.map iso iso.continuous}(Space 2, ℝ) where
  toFun f := ⟨fun y => f (iso.symm y), f.contDiff.comp iso.symm.contDiff, fun y hy => f.zero_on_compl fun h => hy ⟨_, h, iso.apply_symm_apply y⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_pushOn (K : Compacts ℂ) : Continuous (pushOn K) := by
  refine (ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ K).continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ (Space 2) ℝ ⊤ _) _ (.of_real fun i => ⟨{i}, 1, fun f => ?_⟩)
  rw [Finset.sup_singleton, one_mul]
  refine ((pushOn K f).seminorm_le_iff ℝ (apply_nonneg _ _) i).2 fun _ x _ => ?_
  have h := iso.symm.norm_iteratedFDeriv_comp_right (𝕜 := ℝ) (f : ℂ → ℝ) x i
  exact (le_of_eq h).trans (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)

/-- `χ ↦ χ ∘ iso⁻¹` on test functions. -/
def push : LQGMetric.TestC →L[ℝ] Test 2 :=
  TestFunction.mkCLM ℝ (fun f => ⟨fun y => f (iso.symm y), f.contDiff.comp iso.symm.contDiff, f.hasCompactSupport.comp_homeomorph iso.symm.toHomeomorph, subset_univ _⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun K _ => (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (Ω := (⊤ : Opens (Space 2))) (K := K.map iso iso.continuous) (subset_univ _)).continuous.comp (continuous_pushOn K))

/-- `g ∘ iso`, the distribution on `ℂ` which corresponds to `g`. -/
def toC (g : Distribution 2) : LQGMetric.DistC := g.comp push

theorem push_apply (χ : LQGMetric.TestC) (y : Space 2) : push χ y = χ (iso.symm y) := rfl

theorem toC_apply (g : Distribution 2) (χ : LQGMetric.TestC) : toC g χ = g (push χ) := rfl

theorem integral_iso (f : Space 2 → ℝ) : ∫ z : ℂ, f (iso z) = ∫ x, f x :=
  iso.measurePreserving.integral_comp iso.toHomeomorph.measurableEmbedding f

theorem integral_push (χ : LQGMetric.TestC) : ∫ y, push χ y = ∫ x, χ x := by
  rw [← integral_iso]; simp only [push_apply, iso.symm_apply_apply]

theorem isWholePlaneGFF_toC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution 2} (hh : HigherDimLQGMetric.IsWholeSpaceLGF h P) :
    LQGMetric.IsWholePlaneGFF (fun ω => toC (h ω)) P := by
  have hh' := (AllChargeCovariance.ST.isWholeSpaceField_iff_LGF _ _).2 hh
  refine (AllChargeCovariance.ST.isWholeSpaceField_iff_GFF _ _).1 ?_
  let T : {χ : 𝓓((⊤ : Opens ℂ), ℝ) // ∫ z, χ z = 0} → {χ : 𝓓((⊤ : Opens (Space 2)), ℝ) // ∫ z, χ z = 0} := fun χ => ⟨push χ.1, (integral_push χ.1).trans χ.2⟩
  refine ⟨AllChargeCovariance.ST.measurable_cylinder_iff.2 fun χ => AllChargeCovariance.ST.measurable_cylinder_iff.1 hh'.measurable (push χ), hh'.gaussian.comp_right T, fun χ => hh'.centered (T χ),
    fun χ χ' => (hh'.covariance_eq (T χ) (T χ')).trans ?_⟩
  rw [← integral_iso]
  congr 1; funext x
  rw [← integral_iso]
  congr 1; funext y
  change χ.1 (iso.symm (iso x)) * (-Real.log ‖iso x - iso y‖) * χ'.1 (iso.symm (iso y)) = _
  rw [iso.symm_apply_apply, iso.symm_apply_apply, ← map_sub, iso.norm_map]

/-- `toC` commutes with similarities. -/
theorem toC_affineComp {r : ℝ} (hr : 0 < r) (z : ℂ) (g : Distribution 2) :
    toC (HigherDimLQGMetric.affineComp r (iso z) g) = LQGMetric.affineComp r z (toC g) := by
  refine DFunLike.ext _ _ fun χ => ?_
  rw [toC_apply, HigherDimLQGMetric.affineComp_apply, LQGMetric.GFFInv.affineComp_apply, toC_apply]
  congr 2
  refine TestFunction.ext fun x => ?_
  rw [HigherDimLQGMetric.testAffinePull_apply hr.ne', push_apply, push_apply, LQGMetric.testAffinePull_apply _ _ hr.ne']
  congr 1
  rw [map_smul, map_sub, iso.symm_apply_apply]
  simp [div_eq_inv_mul]

/-- `toC` commutes with constants. -/
theorem toC_addConst (g : Distribution 2) (c : ℝ) : toC (HigherDimLQGMetric.addConst g c) = LQGMetric.addConst (toC g) c := by
  refine DFunLike.ext _ _ fun χ => ?_
  rw [toC_apply, HigherDimLQGMetric.addConst_apply, integral_push]
  rw [LQGMetric.GFFInv.addConst_apply, toC_apply]; ring

end AlmostSureLFPP.Exq
