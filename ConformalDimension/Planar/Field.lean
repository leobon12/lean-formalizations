import ConformalDimension.Planar.Test
import HigherDimLFPP.TwoD.Plane
import HigherDimLQGMetric.Field.Basic
import HigherDimLQGMetric.Field.Measurable
import HigherDimLQGMetric.Field.Affine
import LQGMetric.Statement.GFF
import LQGMetric.Field.Measurable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Transport of distributions from `ℂ` to `ℝ²` (packet PD4, blueprint D §3.4 items 1–3, 5)

With `e = HigherDimLFPP.cToR2 : ℂ ≃ₗᵢ[ℝ] ℝ²`, `z ↦ (Re z, Im z)`:

* `pullTest : 𝓓(ℝ²) → 𝓓(ℂ)`, `φ ↦ φ ∘ e`, and `pushTest : 𝓓(ℂ) → 𝓓(ℝ²)`, `ψ ↦ ψ ∘ e⁻¹` (mutually inverse);
* `toR2 : 𝒟'(ℂ) → 𝒟'(ℝ²)` (the map `T` of the blueprint), `⟨T h, φ⟩ = ⟨h, φ ∘ e⟩`, and its inverse
  `ofR2`, `⟨T⁻¹ g, ψ⟩ = ⟨g, ψ ∘ e⁻¹⟩`; both measurable (`distEquiv : 𝒟'(ℂ) ≃ᵐ 𝒟'(ℝ²)`);
* on an open `U ⊆ ℝ²`: `opensC U = e⁻¹ U` and `ofR2On U : 𝒟'(U) → 𝒟'(e⁻¹ U)`, with
  `restrictTo (e⁻¹U) (T⁻¹ g) = ofR2On U (restrictTo U g)` (`restrictTo_ofR2`);
* `e` preserves Lebesgue measure (`measurePreserving_cToR2`), hence `∫ G ∘ e = ∫ G` (`integral_comp_cToR2`),
  `T (ofCont f) = ofCont (f ∘ e⁻¹)`, `T⁻¹ (ofCont f) = ofCont (f ∘ e)`, and `T⁻¹` commutes with `addFun`, `addConst`
  and `affineComp` (`ofR2_affineComp`: `T⁻¹ (g(r · + z)) = (T⁻¹ g)(r · + e⁻¹ z)`, both with the factor `r⁻²`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions

namespace ConformalDimension.Planar

open HigherDimLFPP (Rd cToR2 cToR2Meas)

/-! ### Test functions -/

/-- `φ ↦ φ ∘ e`, `𝓓(ℝ²) → 𝓓(ℂ)`. -/
def pullTest : HigherDimLQGMetric.TestRd 2 →L[ℝ] LQGMetric.TestC :=
  testComp cToR2.toContinuousLinearEquiv (fun _ _ => trivial)

/-- `ψ ↦ ψ ∘ e⁻¹`, `𝓓(ℂ) → 𝓓(ℝ²)`. -/
def pushTest : LQGMetric.TestC →L[ℝ] HigherDimLQGMetric.TestRd 2 :=
  testComp cToR2.symm.toContinuousLinearEquiv (fun _ _ => trivial)

theorem pullTest_apply (φ : HigherDimLQGMetric.TestRd 2) (z : ℂ) : pullTest φ z = φ (cToR2 z) := rfl

theorem pushTest_apply (ψ : LQGMetric.TestC) (x : Rd 2) : pushTest ψ x = ψ (cToR2.symm x) := rfl

theorem pullTest_pushTest (ψ : LQGMetric.TestC) : pullTest (pushTest ψ) = ψ :=
  TestFunction.ext fun z => by rw [pullTest_apply, pushTest_apply, LinearIsometryEquiv.symm_apply_apply]

theorem pushTest_pullTest (φ : HigherDimLQGMetric.TestRd 2) : pushTest (pullTest φ) = φ :=
  TestFunction.ext fun x => by rw [pushTest_apply, pullTest_apply, LinearIsometryEquiv.apply_symm_apply]

/-! ### Distributions -/

/-- **The transport `T : 𝒟'(ℂ) → 𝒟'(ℝ²)`**: `⟨T h, φ⟩ = ⟨h, φ ∘ e⟩`. -/
def toR2 (h : LQGMetric.DistC) : HigherDimLQGMetric.DistRd 2 := h.comp pullTest

/-- **Its inverse `T⁻¹ : 𝒟'(ℝ²) → 𝒟'(ℂ)`**: `⟨T⁻¹ g, ψ⟩ = ⟨g, ψ ∘ e⁻¹⟩`. -/
def ofR2 (g : HigherDimLQGMetric.DistRd 2) : LQGMetric.DistC := g.comp pushTest

theorem toR2_apply (h : LQGMetric.DistC) (φ : HigherDimLQGMetric.TestRd 2) : toR2 h φ = h (pullTest φ) :=
  rfl

theorem ofR2_apply (g : HigherDimLQGMetric.DistRd 2) (ψ : LQGMetric.TestC) : ofR2 g ψ = g (pushTest ψ) :=
  rfl

@[simp]
theorem ofR2_toR2 (h : LQGMetric.DistC) : ofR2 (toR2 h) = h := by
  ext ψ
  rw [ofR2_apply, toR2_apply, pullTest_pushTest]

@[simp]
theorem toR2_ofR2 (g : HigherDimLQGMetric.DistRd 2) : toR2 (ofR2 g) = g := by
  ext φ
  rw [toR2_apply, ofR2_apply, pushTest_pullTest]

theorem toR2_sub (h k : LQGMetric.DistC) : toR2 (h - k) = toR2 h - toR2 k := by
  ext φ
  simp only [toR2_apply, sub_apply]

theorem ofR2_add (g k : HigherDimLQGMetric.DistRd 2) : ofR2 (g + k) = ofR2 g + ofR2 k := by
  ext ψ
  simp only [ofR2_apply, add_apply]

theorem ofR2_sub (g k : HigherDimLQGMetric.DistRd 2) : ofR2 (g - k) = ofR2 g - ofR2 k := by
  ext ψ
  simp only [ofR2_apply, sub_apply]

theorem measurable_toR2 : Measurable toR2 :=
  HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => LQGMetric.measurable_distOn_apply (pullTest φ)

theorem measurable_ofR2 : Measurable ofR2 :=
  LQGMetric.measurable_distOn_iff.2 fun ψ => HigherDimLQGMetric.measurable_distOn_apply (pushTest ψ)

/-- `T` as a measurable equivalence `𝒟'(ℂ) ≃ᵐ 𝒟'(ℝ²)`. -/
def distEquiv : LQGMetric.DistC ≃ᵐ HigherDimLQGMetric.DistRd 2 where
  toFun := toR2
  invFun := ofR2
  left_inv := ofR2_toR2
  right_inv := toR2_ofR2
  measurable_toFun := measurable_toR2
  measurable_invFun := measurable_ofR2

theorem coe_distEquiv : (distEquiv : LQGMetric.DistC → HigherDimLQGMetric.DistRd 2) = toR2 := rfl

theorem coe_distEquiv_symm : (distEquiv.symm : HigherDimLQGMetric.DistRd 2 → LQGMetric.DistC) = ofR2 := rfl

/-! ### Open sets and restriction -/

/-- `e⁻¹ U ⊆ ℂ` for an open `U ⊆ ℝ²`. -/
def opensC (U : Opens (Rd 2)) : Opens ℂ := ⟨cToR2 ⁻¹' (U : Set (Rd 2)), U.isOpen.preimage cToR2.continuous⟩

@[simp]
theorem mem_opensC {U : Opens (Rd 2)} {z : ℂ} : z ∈ opensC U ↔ cToR2 z ∈ U := Iff.rfl

theorem coe_opensC (U : Opens (Rd 2)) : (opensC U : Set ℂ) = cToR2 ⁻¹' (U : Set (Rd 2)) := rfl

theorem symm_preimage_opensC_subset (U : Opens (Rd 2)) :
    cToR2.symm.toContinuousLinearEquiv ⁻¹' (opensC U : Set ℂ) ⊆ (U : Set (Rd 2)) := fun x hx => by
  have : cToR2 (cToR2.symm x) ∈ U := hx
  rwa [LinearIsometryEquiv.apply_symm_apply] at this

/-- `ψ ↦ ψ ∘ e⁻¹`, `𝓓(e⁻¹ U) → 𝓓(U)`. -/
def pushOn (U : Opens (Rd 2)) : LQGMetric.TestOn (opensC U) →L[ℝ] HigherDimLQGMetric.TestOn U :=
  testComp cToR2.symm.toContinuousLinearEquiv (symm_preimage_opensC_subset U)

theorem pushOn_apply (U : Opens (Rd 2)) (ψ : LQGMetric.TestOn (opensC U)) (x : Rd 2) :
    pushOn U ψ x = ψ (cToR2.symm x) := rfl

/-- `T⁻¹` on `𝒟'(U)`: `𝒟'(U) → 𝒟'(e⁻¹ U)`, `⟨k, ψ⟩ ↦ ⟨k, ψ ∘ e⁻¹⟩`. -/
def ofR2On (U : Opens (Rd 2)) (k : HigherDimLQGMetric.DistOn U) : LQGMetric.DistOn (opensC U) :=
  k.comp (pushOn U)

theorem measurable_ofR2On (U : Opens (Rd 2)) : Measurable (ofR2On U) :=
  LQGMetric.measurable_distOn_iff.2 fun ψ => HigherDimLQGMetric.measurable_distOn_apply (pushOn U ψ)

/-- Restriction commutes with the transport: `(T⁻¹ g)|_{e⁻¹ U} = T⁻¹_U (g|_U)`. -/
theorem restrictTo_ofR2 (U : Opens (Rd 2)) (g : HigherDimLQGMetric.DistRd 2) :
    LQGMetric.restrictTo (opensC U) (ofR2 g) = ofR2On U (HigherDimLQGMetric.restrictTo U g) := by
  ext ψ
  show g (pushTest (TestFunction.monoCLM ℝ ψ)) = g (HigherDimLQGMetric.testIncl U (pushOn U ψ))
  congr 1
  refine TestFunction.ext fun x => ?_
  rw [HigherDimLQGMetric.testIncl_apply, pushOn_apply, pushTest_apply, TestFunction.monoCLM_apply,
    ite_eq_left ⟨le_rfl, le_top⟩]

/-! ### Lebesgue measure -/

theorem measurePreserving_cToR2 : MeasurePreserving cToR2 volume volume :=
  Complex.orthonormalBasisOneI.measurePreserving_repr

theorem measurableEmbedding_cToR2 : MeasurableEmbedding cToR2 :=
  cToR2Meas.measurableEmbedding

/-- Change of variables `x = e z`: `∫_ℂ G(e z) dz = ∫_{ℝ²} G(x) dx`. -/
theorem integral_comp_cToR2 (G : Rd 2 → ℝ) : ∫ z : ℂ, G (cToR2 z) = ∫ x, G x :=
  measurePreserving_cToR2.integral_comp measurableEmbedding_cToR2 G

/-- Change of variables `z = e⁻¹ x`: `∫_{ℝ²} G(e⁻¹ x) dx = ∫_ℂ G(z) dz`. -/
theorem integral_comp_cToR2_symm (G : ℂ → ℝ) : ∫ x : Rd 2, G (cToR2.symm x) = ∫ z, G z := by
  rw [← integral_comp_cToR2]
  simp only [LinearIsometryEquiv.symm_apply_apply]

theorem integral_pullTest (φ : HigherDimLQGMetric.TestRd 2) : ∫ z, pullTest φ z = ∫ x, φ x :=
  integral_comp_cToR2 φ

theorem integral_pushTest (ψ : LQGMetric.TestC) : ∫ x, pushTest ψ x = ∫ z, ψ z :=
  integral_comp_cToR2_symm ψ

/-! ### Continuous functions, `addFun`, `addConst`, `affineComp` -/

/-- `e` as a continuous map. -/
def eCM : C(ℂ, Rd 2) := ⟨cToR2, cToR2.continuous⟩

/-- `e⁻¹` as a continuous map. -/
def eSymmCM : C(Rd 2, ℂ) := ⟨cToR2.symm, cToR2.symm.continuous⟩

@[simp]
theorem eCM_apply (z : ℂ) : eCM z = cToR2 z := rfl

@[simp]
theorem eSymmCM_apply (x : Rd 2) : eSymmCM x = cToR2.symm x := rfl

/-- `T (ofCont f) = ofCont (f ∘ e⁻¹)`. -/
theorem toR2_ofCont (f : C(ℂ, ℝ)) : toR2 (LQGMetric.ofCont f) = HigherDimLQGMetric.ofCont (f.comp eSymmCM) := by
  ext φ
  rw [toR2_apply, LQGMetric.ofCont_apply, HigherDimLQGMetric.ofCont_apply,
    ← integral_comp_cToR2 (fun x => φ x * (f.comp eSymmCM) x)]
  simp only [pullTest_apply, ContinuousMap.comp_apply, eSymmCM_apply, LinearIsometryEquiv.symm_apply_apply]

/-- `T⁻¹ (ofCont f) = ofCont (f ∘ e)`. -/
theorem ofR2_ofCont (f : C(Rd 2, ℝ)) : ofR2 (HigherDimLQGMetric.ofCont f) = LQGMetric.ofCont (f.comp eCM) := by
  ext ψ
  rw [ofR2_apply, LQGMetric.ofCont_apply, HigherDimLQGMetric.ofCont_apply,
    ← integral_comp_cToR2 (fun x => pushTest ψ x * f x)]
  simp only [pushTest_apply, ContinuousMap.comp_apply, eCM_apply, LinearIsometryEquiv.symm_apply_apply]

theorem ofR2_addFun (g : HigherDimLQGMetric.DistRd 2) (f : C(Rd 2, ℝ)) :
    ofR2 (HigherDimLQGMetric.addFun g f) = LQGMetric.addFun (ofR2 g) (f.comp eCM) := by
  rw [HigherDimLQGMetric.addFun, LQGMetric.addFun, ofR2_add, ofR2_ofCont]

theorem ofR2_addConst (g : HigherDimLQGMetric.DistRd 2) (c : ℝ) :
    ofR2 (HigherDimLQGMetric.addConst g c) = LQGMetric.addConst (ofR2 g) c := by
  rw [HigherDimLQGMetric.addConst, ofR2_addFun, LQGMetric.addConst]
  rfl

/-- `e⁻¹ (r⁻¹ (x − z)) = (e⁻¹ x − e⁻¹ z)/r`. -/
theorem cToR2_symm_affMap (r : ℝ) (z x : Rd 2) :
    cToR2.symm (r⁻¹ • (x - z)) = (cToR2.symm x - cToR2.symm z) / (r : ℂ) := by
  rw [LinearIsometryEquiv.map_smul, map_sub, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]

/-- The affine pullbacks correspond: `(ψ ∘ e⁻¹)((· − z)/r) = (ψ((· − e⁻¹z)/r)) ∘ e⁻¹`. -/
theorem testAffinePull_pushTest {r : ℝ} (hr : r ≠ 0) (z : Rd 2) (ψ : LQGMetric.TestC) :
    HigherDimLQGMetric.testAffinePull r z (pushTest ψ) =
      pushTest (LQGMetric.testAffinePull r (cToR2.symm z) ψ) := by
  refine TestFunction.ext fun x => ?_
  rw [HigherDimLQGMetric.testAffinePull_apply hr, pushTest_apply, pushTest_apply,
    LQGMetric.testAffinePull_apply r _ hr, cToR2_symm_affMap]

/-- `T⁻¹ (g(r · + z)) = (T⁻¹ g)(r · + e⁻¹ z)` (both carry the Jacobian factor `r⁻²`). -/
theorem ofR2_affineComp {r : ℝ} (hr : r ≠ 0) (z : Rd 2) (g : HigherDimLQGMetric.DistRd 2) :
    ofR2 (HigherDimLQGMetric.affineComp r z g) = LQGMetric.affineComp r (cToR2.symm z) (ofR2 g) := by
  ext ψ
  rw [ofR2_apply, HigherDimLQGMetric.affineComp_apply, testAffinePull_pushTest hr]
  rfl

end ConformalDimension.Planar
