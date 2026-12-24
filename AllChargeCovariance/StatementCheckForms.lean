import AllChargeCovariance.StatementCheckMap
import HigherDimLQGMetric.Frozen.AffineComp
import HigherDimLQGMetric.Frozen.AddConst

/-!
# Tests of the assertion: (5), (6), uniqueness and the countable form follow from (4); similarities give the law (3)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.ST

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem abs_det_isometry (A : E ≃ₗᵢ[ℝ] E) : |(A.toLinearEquiv : E →ₗ[ℝ] E).det| = 1 := by
  rw [← LinearMap.normDet_eq_abs_det]
  exact LinearIsometry.normDet_eq_one A.toLinearIsometry

/-- `λ_I(x) = |x|⁻²`. -/
theorem lam_inversion {V : Opens E} (h0 : (0 : E) ∉ V) {x : E} (hx : x ∈ invOpens V h0) : (inversion V h0).lam x = (‖x‖ ^ 2)⁻¹ := by
  have hx0 : x ≠ 0 := ne_zero_of_inv0_mem h0 hx
  have : Nontrivial E := ⟨x, 0, hx0⟩
  have h := EuclideanGeometry.hasFDerivAt_inversion (R := 1) hx0
  rw [← show (inv0 : E → E) = EuclideanGeometry.inversion 0 1 from funext inv0_eq] at h
  rw [lam_eq_of_fderiv (inversion V h0) (((ℝ ∙ (x - 0))ᗮ).reflection) h.fderiv (abs_det_isometry _), dist_zero_right, one_div, inv_pow,
    abs_of_nonneg (by positivity)]

/-- `q log λ_I = -2 q log |x|`. -/
theorem log_lam_inversion {V : Opens E} (h0 : (0 : E) ∉ V) (q : ℝ) {x : E} (hx : x ∈ invOpens V h0) :
    q * Real.log ((inversion V h0).lam x) = -2 * q * Real.log ‖x‖ := by
  rw [lam_inversion h0 hx, Real.log_inv, Real.log_pow]; push_cast; ring

variable [MeasureSpace E] [BorelSpace E]

/-- The field of (6) is the field of (5) for `φ = I`. -/
theorem confPull_inversion {V : Opens E} (h0 : (0 : E) ∉ V) (q : ℝ) (h : 𝓓'(V, ℝ)) :
    confPull q (inversion V h0) h =
      compDist (inversion V h0) h + Distribution.ofFun (invOpens V h0) (fun x => -2 * q * Real.log ‖x‖) volume ⊤ := by
  rw [confPull]
  congr 1
  refine Distribution.ofFun_congr_ae ((ae_restrict_iff' (invOpens V h0).isOpen.measurableSet).2 (Filter.Eventually.of_forall fun x hx => ?_))
  exact log_lam_inversion h0 q hx

/-- **Everything in `CoordinateChange` follows from three clauses**: existence of the domain metric, admissibility of `h^φ`, and (4). So (5) is an equivalent form of (4), and (6) is a special case. -/
theorem _root_.AllChargeCovariance.CoordinateChange.of_core {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} {q : ℝ}
    (h1 : ∀ {U : Opens E} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)), IsLocallyAdmissible P h →
      ∃ (d : Ω → ExtMetric U) (F : 𝓓'(U, ℝ) → (U × U → ℝ≥0∞)), IsDomainMetric D P h d ∧ Measurable[cylinder U, MeasurableSpace.pi] F ∧
        ∀ᵐ ω ∂P, ∀ p : U × U, d ω p = F (h ω) p)
    (h2 : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)),
      IsLocallyAdmissible P h → IsLocallyAdmissible P fun ω => confPush q φ (h ω))
    (h4 : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)),
      IsLocallyAdmissible P h → ∀ (dU : Ω → ExtMetric U) (dV : Ω → ExtMetric V), IsDomainMetric D P h dU →
        IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV → ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y)) :
    CoordinateChange D q := by
  have h5 : ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(V, ℝ)),
      IsLocallyAdmissible P h → IsLocallyAdmissible P (fun ω => confPull q φ (h ω)) ∧
        ∀ (dU : Ω → ExtMetric U) (dV : Ω → ExtMetric V), IsDomainMetric D P (fun ω => confPull q φ (h ω)) dU →
          IsDomainMetric D P h dV → ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y) := by
    intro U V φ Ω _ P _ h hh
    refine ⟨h2 φ.symm P h hh, fun dU dV hU hV => ?_⟩
    filter_upwards [h4 φ.symm P h hh dV dU hV hU] with ω hω x y
    have e : ∀ x : U, φ.symm.pt (φ.pt x) = x := fun x => Subtype.ext (φ.left_inv x x.2)
    rw [hω, e, e]
  refine ⟨h1, fun P _ h hh d d' hd hd' => ?_, h2, h4, h5, fun {V} h0 Ω _ P _ h hh => ?_, fun φ Ω _ P _ h hh dU dV hU hV => ?_⟩
  · have h6 : (fun ω => confPush q (reflDiffeo _) (h ω)) = h := funext fun ω => confPush_refl q (h ω)
    filter_upwards [h4 (reflDiffeo _) P h hh d d' hd (by rw [h6]; exact hd')] with ω hω
    exact ExtMetric.ext fun p => hω p.1 p.2
  · have h6 := h5 (inversion V h0) P h hh
    simp only [confPull_inversion] at h6
    exact h6
  · exact ae_all_iff.2 fun i => h4 (φ i) P (h i) (hh i) (dU i) (dV i) (hU i) (hV i)

end Inner

/-! ### Isometries and similarities -/

section Whole
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear isometry, for instance a reflection of `ℝ^d` or complex conjugation, is a conformal diffeomorphism. -/
def isoDiffeo (A : E ≃ₗᵢ[ℝ] E) : ConformalDiffeo (⊤ : Opens E) ⊤ where
  toFun := A
  invFun := A.symm
  mapsTo _ _ := mem_univ _
  mapsTo_inv _ _ := mem_univ _
  left_inv x _ := A.symm_apply_apply x
  right_inv x _ := A.apply_symm_apply x
  smooth := A.contDiff.contDiffOn
  smooth_inv := A.symm.contDiff.contDiffOn
  conformal x _ := ⟨_, (A.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt, 1, one_ne_zero, A.toLinearIsometry, by ext; simp⟩

/-- Complex conjugation is admitted for `d = 2`. -/
example : ConformalDiffeo (⊤ : Opens ℂ) ⊤ := isoDiffeo Complex.conjLIE

/-- The similarity `x ↦ r x + z`, `r > 0`. -/
def simDiffeo {r : ℝ} (hr : 0 < r) (z : E) : ConformalDiffeo (⊤ : Opens E) ⊤ where
  toFun x := r • x + z
  invFun y := r⁻¹ • (y + -z)
  mapsTo _ _ := mem_univ _
  mapsTo_inv _ _ := mem_univ _
  left_inv x _ := by simp [smul_smul, hr.ne']
  right_inv x _ := by simp [smul_smul, hr.ne']
  smooth := by fun_prop
  smooth_inv := by fun_prop
  conformal x _ := ⟨_, ((hasFDerivAt_id x).const_smul r).add_const z, r, hr.ne', LinearIsometry.id, rfl⟩

open HigherDimLQGMetric in
/-- **Similarities.** For `φ(x) = r x + z` the field `h ∘ φ + q log λ_φ` is `h(r · + z) + q log r`, so that (5) on `U = V = ℝ^d` is the similarity law (3), i.e. axiom (A4). -/
theorem confPull_sim {d : ℕ} (hd : 0 < d) (q : ℝ) {r : ℝ} (hr : 0 < r) (z : Space d) (h : Distribution d) :
    confPull q (simDiffeo hr z) h = addConst (affineComp r z h) (q * Real.log r) := by
  have : Nontrivial (Space d) := by have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; infer_instance
  have hl : ∀ x, (simDiffeo hr z).lam x = r := fun x => by
    have h1 : HasFDerivAt (fun x : Space d => r • x + z) (r • ContinuousLinearMap.id ℝ (Space d)) x := ((hasFDerivAt_id x).const_smul r).add_const z
    rw [lam_eq_of_fderiv (simDiffeo hr z) (LinearIsometryEquiv.refl ℝ _) h1.fderiv (abs_det_isometry _), abs_of_pos hr]
  have hj : ∀ y, |(fderiv ℝ (simDiffeo hr z).invFun y).det| = (r ^ d)⁻¹ := fun y => by
    have h1 : HasFDerivAt (fun y : Space d => r⁻¹ • (y + -z)) (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)) y :=
      ((hasFDerivAt_id y).add_const (-z)).const_smul r⁻¹
    change |(fderiv ℝ (fun y : Space d => r⁻¹ • (y + -z)) y).det| = _
    rw [h1.fderiv]
    have h2 : (r⁻¹ • ContinuousLinearMap.id ℝ (Space d)).det = r⁻¹ ^ d :=
      (LinearMap.det_smul r⁻¹ (LinearMap.id : Space d →ₗ[ℝ] Space d)).trans (by rw [LinearMap.det_id, mul_one, finrank_euclideanSpace_fin])
    rw [h2, inv_pow, abs_of_pos (by positivity)]
  have hp : ∀ g : Test d, (simDiffeo hr z).pushTest g = (r ^ d)⁻¹ • testAffinePull r z g := fun g => by
    ext y
    rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushFun_of_mem _ _ (mem_univ _), hj]
    simp only [testAffinePull, hr.ne', dite_false]
    rfl
  have hc : (fun x => q * Real.log ((simDiffeo hr z).lam x)) = ⇑(ContinuousMap.const (Space d) (q * Real.log r)) :=
    funext fun x => by rw [hl]; rfl
  rw [confPull, hc]
  change _ = affineComp r z h + Distribution.ofFun ⊤ _ volume ⊤
  congr 1
  ext g
  rw [compDist_apply, hp, map_smul]
  rfl

end Whole
end AllChargeCovariance.ST
