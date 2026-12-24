import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.Conformal.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conformal diffeomorphisms and the coordinate change of a field (the paper, page 2)

`E` is `ℝ^d` with the Euclidean norm: `Space d = EuclideanSpace ℝ (Fin d)` for `d ≥ 3`, and `ℂ` for `d = 2`. All definitions are made
once, for both.

| paper | Lean |
|---|---|
| conformal diffeomorphism `φ : U → V` | `φ : ConformalDiffeo U V` |
| `λ_φ(x) = \|det Dφ(x)\|^{1/d}` | `lam φ x` |
| `h ∘ φ` for a distribution `h` on `V`, "composition is distributional" | `compDist φ h`, `⟨h ∘ φ, ψ⟩ = ⟨h, \|det D(φ⁻¹)\| · (ψ ∘ φ⁻¹)⟩` |
| `h ∘ φ + q log λ_φ` in (5) | `confPull q φ h` |
| `h^φ = h ∘ φ⁻¹ + q log λ_{φ⁻¹}` | `confPush q φ h = confPull q φ⁻¹ h` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Function
open scoped Distributions

namespace AllChargeCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A conformal diffeomorphism `φ : U → V`** between open subsets of `ℝ^d`: a smooth bijection with smooth inverse whose derivative at
every point is a nonzero multiple of a linear isometry (Mathlib's `ConformalAt`; `-1` is an isometry, so the multiple may be taken
positive). Nothing is said about orientation: reflections, and in the plane the antiholomorphic maps, are included. `U` and `V` need not be
connected (and may be empty). The maps are functions on the whole space; their values outside `U` and `V` are irrelevant, because all
definitions below use them only on `U` and `V`. The inverse is part of the data only for convenience: it is determined on `V`, and its smoothness
follows from the other clauses (`ST.ofBijOn` in `StatementCheckDiffeo.lean`). -/
structure ConformalDiffeo (U V : Opens E) where
  toFun : E → E
  invFun : E → E
  mapsTo : MapsTo toFun U V
  mapsTo_inv : MapsTo invFun V U
  left_inv : ∀ x ∈ U, invFun (toFun x) = x
  right_inv : ∀ y ∈ V, toFun (invFun y) = y
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun U
  smooth_inv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) invFun V
  conformal : ∀ x ∈ U, ConformalAt toFun x

namespace ConformalDiffeo

variable {U V : Opens E}

/-- `φ x` as a point of `V`, for `x ∈ U`. -/
def pt (φ : ConformalDiffeo U V) (x : U) : V := ⟨φ.toFun x, φ.mapsTo x.2⟩

theorem hasFDerivAt (φ : ConformalDiffeo U V) {x : E} (hx : x ∈ U) : HasFDerivAt φ.toFun (fderiv ℝ φ.toFun x) x :=
  ((φ.smooth.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_inv (φ : ConformalDiffeo U V) {y : E} (hy : y ∈ V) : HasFDerivAt φ.invFun (fderiv ℝ φ.invFun y) y :=
  ((φ.smooth_inv.contDiffAt (V.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

/-- Chain rule for `φ⁻¹ ∘ φ`. -/
theorem fderiv_inv_comp (φ : ConformalDiffeo U V) {x : E} (hx : x ∈ U) :
    (fderiv ℝ φ.invFun (φ.toFun x)).comp (fderiv ℝ φ.toFun x) = ContinuousLinearMap.id ℝ E := by
  have h1 := (φ.hasFDerivAt_inv (φ.mapsTo hx)).comp x (φ.hasFDerivAt hx)
  refine h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq ?_)
  filter_upwards [U.isOpen.mem_nhds hx] with y hy using φ.left_inv y hy

/-- Chain rule for `φ ∘ φ⁻¹`. -/
theorem fderiv_comp_inv (φ : ConformalDiffeo U V) {y : E} (hy : y ∈ V) :
    (fderiv ℝ φ.toFun (φ.invFun y)).comp (fderiv ℝ φ.invFun y) = ContinuousLinearMap.id ℝ E := by
  have h0 : HasFDerivAt φ.toFun (fderiv ℝ φ.toFun (φ.invFun y)) (φ.invFun y) := φ.hasFDerivAt (φ.mapsTo_inv hy)
  refine (h0.comp y (φ.hasFDerivAt_inv hy)).unique ((hasFDerivAt_id y).congr_of_eventuallyEq ?_)
  filter_upwards [V.isOpen.mem_nhds hy] with z hz using φ.right_inv z hz

theorem det_inv_mul (φ : ConformalDiffeo U V) {x : E} (hx : x ∈ U) :
    (fderiv ℝ φ.invFun (φ.toFun x)).det * (fderiv ℝ φ.toFun x).det = 1 := by
  have h := congrArg ContinuousLinearMap.det (φ.fderiv_inv_comp hx)
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h

theorem det_inv_ne_zero (φ : ConformalDiffeo U V) {y : E} (hy : y ∈ V) : (fderiv ℝ φ.invFun y).det ≠ 0 := by
  have h := φ.det_inv_mul (φ.mapsTo_inv hy)
  rw [φ.right_inv y hy] at h
  exact left_ne_zero_of_mul_eq_one h

variable [FiniteDimensional ℝ E]

/-- **The inverse** of a conformal diffeomorphism. -/
def symm (φ : ConformalDiffeo U V) : ConformalDiffeo V U where
  toFun := φ.invFun
  invFun := φ.toFun
  mapsTo := φ.mapsTo_inv
  mapsTo_inv := φ.mapsTo
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  smooth := φ.smooth_inv
  smooth_inv := φ.smooth
  conformal y hy := by
    refine ⟨_, φ.hasFDerivAt_inv hy, ?_⟩
    obtain ⟨c, hc, li, hli⟩ := conformalAt_iff_isConformalMap_fderiv.1 (φ.conformal _ (φ.mapsTo_inv hy))
    let e : E ≃ₗᵢ[ℝ] E := li.toLinearIsometryEquiv rfl
    refine ⟨c⁻¹, inv_ne_zero hc, e.symm.toLinearIsometry, ?_⟩
    ext v
    have h := DFunLike.congr_fun (φ.fderiv_comp_inv hy) v
    rw [hli] at h
    change c • li (fderiv ℝ φ.invFun y v) = v at h
    have h2 : e (fderiv ℝ φ.invFun y v) = c⁻¹ • v := by
      change li (fderiv ℝ φ.invFun y v) = _
      exact (eq_inv_smul_iff₀ hc).2 h
    change fderiv ℝ φ.invFun y v = c⁻¹ • e.symm v
    rw [← map_smul, ← h2, LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem symm_symm (φ : ConformalDiffeo U V) : φ.symm.symm = φ := rfl

/-- **`λ_φ(x) = |det Dφ(x)|^{1/d}`**, page 2; `d = finrank ℝ E`. -/
def lam (φ : ConformalDiffeo U V) (x : E) : ℝ :=
  |(fderiv ℝ φ.toFun x).det| ^ (1 / (Module.finrank ℝ E : ℝ))

/-! ### The transport of test functions -/

theorem _root_.AllChargeCovariance.contDiff_det : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun A : E →L[ℝ] E => A.det := by
  classical
  let b := Module.finBasis ℝ E
  have h : (fun A : E →L[ℝ] E => A.det) = fun A => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, b.repr (A (b i)) (σ i) := by
    funext A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    simp [LinearMap.toMatrix_apply]
  rw [h]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  let L : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun A => b.repr (A (b i)) (σ i)
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }
  exact (LinearMap.toContinuousLinearMap L).contDiff

/-- The Jacobian `|det D(φ⁻¹)|` is smooth on `V`. -/
theorem contDiffOn_jac (φ : ConformalDiffeo U V) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => |(fderiv ℝ φ.invFun y).det|) V := by
  have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => (fderiv ℝ φ.invFun y).det) V :=
    contDiff_det.comp_contDiffOn (φ.smooth_inv.fderiv_of_isOpen V.isOpen (by simp))
  exact fun y hy => (h1 y hy).norm ℝ (φ.det_inv_ne_zero hy)

/-- The function `1_V · |det D(φ⁻¹)| · (g ∘ φ⁻¹)`. -/
def pushFun (φ : ConformalDiffeo U V) (g : E → ℝ) : E → ℝ :=
  (V : Set E).indicator fun y => |(fderiv ℝ φ.invFun y).det| * g (φ.invFun y)

omit [FiniteDimensional ℝ E] in
theorem pushFun_of_mem (φ : ConformalDiffeo U V) (g : E → ℝ) {y : E} (hy : y ∈ V) :
    φ.pushFun g y = |(fderiv ℝ φ.invFun y).det| * g (φ.invFun y) := indicator_of_mem hy _

omit [FiniteDimensional ℝ E] in
theorem pushFun_of_notMem (φ : ConformalDiffeo U V) (g : E → ℝ) {y : E} (hy : y ∉ V) : φ.pushFun g y = 0 :=
  indicator_of_notMem hy _

/-- The compact set `φ(K)`, `K ⊆ U` compact. -/
def imK (φ : ConformalDiffeo U V) (K : Compacts E) (hK : (K : Set E) ⊆ U) : Compacts E :=
  ⟨φ.toFun '' K, K.isCompact.image_of_continuousOn (φ.smooth.continuousOn.mono hK)⟩

omit [FiniteDimensional ℝ E] in
theorem imK_subset (φ : ConformalDiffeo U V) (K : Compacts E) (hK : (K : Set E) ⊆ U) : (φ.imK K hK : Set E) ⊆ V := by
  rintro _ ⟨x, hx, rfl⟩; exact φ.mapsTo (hK hx)

omit [FiniteDimensional ℝ E] in
theorem pushFun_eq_zero (φ : ConformalDiffeo U V) (K : Compacts E) (hK : (K : Set E) ⊆ U) {g : E → ℝ} (hg : ∀ x ∉ K, g x = 0)
    {y : E} (hy : y ∉ (φ.imK K hK : Set E)) : φ.pushFun g y = 0 := by
  by_cases hV : y ∈ V
  · rw [φ.pushFun_of_mem g hV, hg, mul_zero]
    exact fun h => hy ⟨_, h, φ.right_inv y hV⟩
  · exact φ.pushFun_of_notMem g hV

theorem contDiff_pushFun (φ : ConformalDiffeo U V) (K : Compacts E) (hK : (K : Set E) ⊆ U) {g : E → ℝ}
    (hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hg : ∀ x ∉ K, g x = 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ.pushFun g) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ (φ.imK K hK : Set E)
  · have hV := φ.imK_subset K hK hy
    have h := (φ.contDiffOn_jac.mul (hgs.comp_contDiffOn φ.smooth_inv)).contDiffAt (V.isOpen.mem_nhds hV)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [V.isOpen.mem_nhds hV] with z hz using φ.pushFun_of_mem g hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(φ.imK K hK).isCompact.isClosed.isOpen_compl.mem_nhds hy] with z hz using φ.pushFun_eq_zero K hK hg hz

/-- The derivatives of `1_V |det D(φ⁻¹)| (g ∘ φ⁻¹)` on a compact subset of `V` are bounded by those of `g`. -/
theorem pushFun_bound (φ : ConformalDiffeo U V) {A : Set E} (hA : IsCompact A) (hAV : A ⊆ V) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E → ℝ) (S : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → (∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ S) →
      ∀ x ∈ A, ‖iteratedFDeriv ℝ n (φ.pushFun g) x‖ ≤ C * S := by
  have hc : ∀ j : ℕ, ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun j => WithTop.coe_le_coe.2 le_top
  have hu : UniqueDiffOn ℝ (V : Set E) := V.isOpen.uniqueDiffOn
  have hφ := φ.smooth_inv
  have ha := φ.contDiffOn_jac
  choose C₁ hC₁ using fun j : ℕ => hA.exists_bound_of_continuousOn ((hφ.continuousOn_iteratedFDerivWithin (hc j) hu).mono hAV)
  choose C₂ hC₂ using fun j : ℕ => hA.exists_bound_of_continuousOn ((ha.continuousOn_iteratedFDerivWithin (hc j) hu).mono hAV)
  set B := ∑ j ∈ Finset.range (n + 1), (|C₁ j| + |C₂ j|) with hBdef
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hs : ∀ j ≤ n, |C₁ j| + |C₂ j| ≤ B := fun j hj => Finset.single_le_sum (f := fun j => |C₁ j| + |C₂ j|)
    (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hb1 : ∀ j ≤ n, ∀ x ∈ A, ‖iteratedFDerivWithin ℝ j φ.invFun V x‖ ≤ B := fun j hj x hx =>
    (hC₁ j x hx).trans ((le_abs_self _).trans (by linarith [abs_nonneg (C₂ j), hs j hj]))
  have hb2 : ∀ j ≤ n, ∀ x ∈ A, ‖iteratedFDerivWithin ℝ j (fun y => |(fderiv ℝ φ.invFun y).det|) V x‖ ≤ B := fun j hj x hx =>
    (hC₂ j x hx).trans ((le_abs_self _).trans (by linarith [abs_nonneg (C₁ j), hs j hj]))
  have hE : 1 ≤ 1 + B := by linarith
  refine ⟨∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * B * ((n - k).factorial * (1 + B) ^ (n - k)),
    Finset.sum_nonneg fun _ _ => by positivity, fun g S hg hS x hx => ?_⟩
  have hxV : x ∈ V := hAV hx
  have he : iteratedFDeriv ℝ n (φ.pushFun g) x =
      iteratedFDerivWithin ℝ n (fun y => |(fderiv ℝ φ.invFun y).det| * (g ∘ φ.invFun) y) V x := by
    rw [iteratedFDerivWithin_of_isOpen n V.isOpen hxV]
    refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ n)
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy using φ.pushFun_of_mem g hy
  rw [he]
  refine (norm_iteratedFDerivWithin_mul_le ha (hg.comp_contDiffOn hφ) hu hxV (hc n)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have h2 : ‖iteratedFDerivWithin ℝ (n - k) (g ∘ φ.invFun) V x‖ ≤ (n - k).factorial * S * (1 + B) ^ (n - k) := by
    refine norm_iteratedFDerivWithin_comp_le (hg.contDiffOn (s := univ)) hφ (hc _) uniqueDiffOn_univ hu (mapsTo_univ _ _) hxV
      (fun j hj => ?_) fun j hj1 hj => ?_
    · rw [iteratedFDerivWithin_univ]; exact hS j (hj.trans (Nat.sub_le n k)) _
    · refine (hb1 j (hj.trans (Nat.sub_le n k)) x hx).trans ?_
      calc B ≤ (1 + B) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (1 + B) ^ j := pow_le_pow_right₀ hE hj1
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _) x)
  calc _ ≤ (n.choose k : ℝ) * B * ((n - k).factorial * S * (1 + B) ^ (n - k)) := by
        gcongr
        exact hb2 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) x hx
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
theorem pushFun_add (φ : ConformalDiffeo U V) (g₁ g₂ : E → ℝ) (y : E) :
    φ.pushFun (fun x => g₁ x + g₂ x) y = φ.pushFun g₁ y + φ.pushFun g₂ y := by
  by_cases hy : y ∈ V
  · simp only [φ.pushFun_of_mem _ hy]; ring
  · simp only [φ.pushFun_of_notMem _ hy, add_zero]

omit [FiniteDimensional ℝ E] in
theorem pushFun_smul (φ : ConformalDiffeo U V) (c : ℝ) (g : E → ℝ) (y : E) :
    φ.pushFun (fun x => c • g x) y = c • φ.pushFun g y := by
  by_cases hy : y ∈ V
  · simp only [φ.pushFun_of_mem _ hy, smul_eq_mul]; ring
  · simp only [φ.pushFun_of_notMem _ hy, smul_zero]

/-- The transport `𝓓_K → 𝓓_{φ(K)}` is continuous. -/
def pushK (φ : ConformalDiffeo U V) (K : Compacts E) (hK : (K : Set E) ⊆ U) :
    𝓓^{⊤}_{K}(E, ℝ) →L[ℝ] 𝓓^{⊤}_{φ.imK K hK}(E, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f => φ.pushFun f) (fun f g y => φ.pushFun_add f g y) (fun c f y => φ.pushFun_smul c f y)
    (fun f => φ.contDiff_pushFun K hK f.contDiff fun _ hx => f.zero_on_compl hx)
    (fun f _ hy => φ.pushFun_eq_zero K hK (fun _ hx => f.zero_on_compl hx) hy)
    (fun i _ => by
      obtain ⟨C, hC, hb⟩ := φ.pushFun_bound (φ.imK K hK).isCompact (φ.imK_subset K hK) i
      refine ⟨Finset.Iic i, C, hC, fun f x hx => hb f _ f.contDiff (fun j hj y => ?_) x hx⟩
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_def.1 (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) (Finset.mem_Iic.2 hj)) f))

omit [FiniteDimensional ℝ E] in
theorem zero_off (g : 𝓓(U, ℝ)) : ∀ x ∉ (⟨tsupport g, g.hasCompactSupport.isCompact⟩ : Compacts E), g x = 0 :=
  fun _ hx => image_eq_zero_of_notMem_tsupport hx

/-- **The transport of test functions** `ψ ↦ |det D(φ⁻¹)| · (ψ ∘ φ⁻¹)` (zero outside `V`), a continuous linear map `𝓓(U) → 𝓓(V)`. It is the adjoint
of `u ↦ u ∘ φ`, by the change of variables `y = φ(x)`. -/
def pushTest (φ : ConformalDiffeo U V) : 𝓓(U, ℝ) →L[ℝ] 𝓓(V, ℝ) :=
  TestFunction.mkCLM ℝ
    (fun g => (⟨φ.pushFun g, φ.contDiff_pushFun ⟨tsupport g, g.hasCompactSupport.isCompact⟩ g.tsupport_subset g.contDiff (zero_off g),
      HasCompactSupport.intro (φ.imK ⟨tsupport g, g.hasCompactSupport.isCompact⟩ g.tsupport_subset).isCompact
        fun _ hy => φ.pushFun_eq_zero _ g.tsupport_subset (zero_off g) hy,
      (closure_minimal (Function.support_subset_iff'.2 fun _ hy => φ.pushFun_eq_zero _ g.tsupport_subset (zero_off g) hy)
        (φ.imK ⟨tsupport g, g.hasCompactSupport.isCompact⟩ g.tsupport_subset).isCompact.isClosed).trans
        (φ.imK_subset _ g.tsupport_subset)⟩ : 𝓓(V, ℝ)))
    (fun f g => by ext y; exact φ.pushFun_add f g y)
    (fun c f => by ext y; exact φ.pushFun_smul c f y)
    (fun K hK => (TestFunction.ofSupportedInCLM ℝ (φ.imK_subset K hK)).continuous.comp (φ.pushK K hK).continuous)

theorem pushTest_apply (φ : ConformalDiffeo U V) (g : 𝓓(U, ℝ)) (y : E) : φ.pushTest g y = φ.pushFun g y := rfl

end ConformalDiffeo

/-! ### The coordinate change of a field -/

section Field
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {U V : Opens E}

/-- **`h ∘ φ ∈ 𝓓'(U)`** for `h ∈ 𝓓'(V)`: `⟨h ∘ φ, ψ⟩ = ⟨h, |det D(φ⁻¹)| · (ψ ∘ φ⁻¹)⟩`. -/
def compDist (φ : ConformalDiffeo U V) (h : 𝓓'(V, ℝ)) : 𝓓'(U, ℝ) := h.comp φ.pushTest

/-- **`h ∘ φ + q log λ_φ ∈ 𝓓'(U)`** for `h ∈ 𝓓'(V)`, the field of (5). The function `q log λ_φ` is continuous on `U`
(`AllChargeCovariance.ST.continuousOn_log_lam`), so `Distribution.ofFun` is `ψ ↦ ∫ ψ q log λ_φ` and not its default value `0`. -/
def confPull (q : ℝ) (φ : ConformalDiffeo U V) (h : 𝓓'(V, ℝ)) : 𝓓'(U, ℝ) :=
  compDist φ h + Distribution.ofFun U (fun x => q * Real.log (φ.lam x)) volume ⊤

/-- **`h^φ = h ∘ φ⁻¹ + q log λ_{φ⁻¹} ∈ 𝓓'(V)`** for `h ∈ 𝓓'(U)`, page 2. No independent recentering is performed. -/
def confPush (q : ℝ) (φ : ConformalDiffeo U V) (h : 𝓓'(U, ℝ)) : 𝓓'(V, ℝ) := confPull q φ.symm h

end Field
end AllChargeCovariance
