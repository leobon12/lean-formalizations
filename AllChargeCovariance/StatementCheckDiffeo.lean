import AllChargeCovariance.StatementCheckMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The definition of `ConformalDiffeo` does not ask too much

`ofBijOn`: a map which is smooth on `U`, a bijection `U → V`, and conformal at every point of `U` (derivative a nonzero multiple of an isometry) is a `ConformalDiffeo`. The smoothness of the
inverse is a consequence (inverse function theorem). `ofBijOn_unique`: the values of the inverse on `V` are determined by `φ`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology Function

namespace AllChargeCovariance.ST

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inverse of a smooth conformal bijection is smooth. -/
theorem contDiffOn_invFunOn {U V : Opens E} [Nonempty E] {f : E → E} (hb : BijOn f U V) (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U)
    (hc : ∀ x ∈ U, ConformalAt f x) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (invFunOn f U) V := by
  have := FiniteDimensional.complete ℝ E
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
  obtain ⟨f', hf', hconf⟩ := hc x hx
  let e' : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo f'.toLinearMap hconf.injective).toContinuousLinearEquiv
  have he : HasFDerivAt f (e' : E →L[ℝ] E) x := by
    have h : (e' : E →L[ℝ] E) = f' := by ext v; rfl
    rwa [h]
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x := hs.contDiffAt (U.isOpen.mem_nhds hx)
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f he hn
  have hxs : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source he hn
  have hxt : f x ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target he hn
  have hex : e.symm (f x) = x := e.left_inv hxs
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm (f x) := hf.to_localInverse he hn
  have h2 : invFunOn f U =ᶠ[𝓝 (f x)] e.symm := by
    have hc' : ContinuousAt e.symm (f x) := e.symm.continuousAt hxt
    have h3 : ∀ᶠ z in 𝓝 (f x), e.symm z ∈ U := hc'.eventually (by rw [hex]; exact U.isOpen.mem_nhds hx)
    filter_upwards [h3, e.open_target.mem_nhds hxt] with z hz hzt
    have h4 : f (e.symm z) = z := e.right_inv hzt
    have h5 := hb.injOn.leftInvOn_invFunOn hz
    rwa [h4] at h5
  exact (h1.congr_of_eventuallyEq h2).contDiffWithinAt

/-- **The textbook definition gives a `ConformalDiffeo`**: a smooth bijection `U → V` whose derivative at every point is a nonzero multiple of an isometry. -/
def ofBijOn {U V : Opens E} [Nonempty E] (f : E → E) (hb : BijOn f U V) (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) (hc : ∀ x ∈ U, ConformalAt f x) : ConformalDiffeo U V where
  toFun := f
  invFun := invFunOn f U
  mapsTo := hb.mapsTo
  mapsTo_inv := hb.surjOn.mapsTo_invFunOn
  left_inv := hb.injOn.leftInvOn_invFunOn
  right_inv := hb.surjOn.rightInvOn_invFunOn
  smooth := hs
  smooth_inv := contDiffOn_invFunOn hb hs hc
  conformal := hc

omit [FiniteDimensional ℝ E] in
/-- The inverse is determined on `V`. -/
theorem ofBijOn_unique {U V : Opens E} (φ φ' : ConformalDiffeo U V) (h : ∀ x ∈ U, φ.toFun x = φ'.toFun x) : ∀ y ∈ V, φ.invFun y = φ'.invFun y := fun y hy => by
  have h1 := φ'.left_inv _ (φ.mapsTo_inv hy)
  rw [← h _ (φ.mapsTo_inv hy), φ.right_inv y hy] at h1
  exact h1.symm

end AllChargeCovariance.ST
