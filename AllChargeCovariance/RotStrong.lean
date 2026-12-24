import AllChargeCovariance.RotField
import AllChargeCovariance.RotMetric
import AllChargeCovariance.StatementCheckMetric

/-!
# Orthogonal covariance of the strong metric, `d ≥ 3`, every sign of the charge

* `isStrongMetric_rotD`: if `D` is strong with parameters `(ψ, q)`, then so is `g ↦ D_{g∘A}(A⁻¹x, A⁻¹y)`, for every linear isometry `A`.
* `ae_orthogonal`: `D_{g∘A}(x, y) = D_g(Ax, Ay)`.

Proof of the second. By uniqueness `D_{g∘A}(A⁻¹x, A⁻¹y) = c · D_g(x, y)`. If `A` is a reflection, then `A² = 1`, and the identity used twice gives `c² = 1`, because some distance is positive and
finite. So `c = 1`. Every linear isometry is a product of reflections, and the identity is stable under products. No invariance of a law and no normalization of the field is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter
open PositiveQMetric LQGMetric.MetricGeometry
open HigherDimLQGMetric (IsLGFPlusCont)
open scoped Distributions ENNReal

namespace AllChargeCovariance.Rot

variable {d : ℕ}

/-- The assignment `g ↦ D_{g∘A}(A⁻¹x, A⁻¹y)`. -/
def rotD (A : Space d ≃ₗᵢ[ℝ] Space d) (D : Distribution d → LSCMetric (Space d)) : Distribution d → LSCMetric (Space d) := fun g => pullM A.symm (D (rot A g))

theorem image_symm (A : Space d ≃ₗᵢ[ℝ] Space d) (U : Opens (Space d)) : A.symm '' (U : Set (Space d)) = (preO A U : Set (Space d)) := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact (isoOn A U).mapsTo_inv hy, fun hx => ⟨A x, hx, A.symm_apply_apply x⟩⟩

theorem isConnected_preO (A : Space d ≃ₗᵢ[ℝ] Space d) {U : Opens (Space d)} (hU : IsConnected (U : Set (Space d))) : IsConnected (preO A U : Set (Space d)) := by
  rw [← image_symm]; exact hU.image _ A.symm.continuous.continuousOn

theorem image_subset_preO (A : Space d ≃ₗᵢ[ℝ] Space d) {K : Set (Space d)} {U : Opens (Space d)} (h : K ⊆ U) : A.symm '' K ⊆ preO A U := by
  rw [← image_symm]; exact image_mono h

section Axioms
variable (A : Space d ≃ₗᵢ[ℝ] Space d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (g : Ω → Distribution d) (hg : IsLGFPlusCont g P)
include hD hg

theorem rotD_length : ∀ᵐ ω ∂P, (rotD A D (g ω)).toExtMetric.IsLength := by
  filter_upwards [hD.strong.length P _ (isLGFPlusCont_rot A hg)] with ω h
  have e : (rotD A D (g ω)).toExtMetric = pullE A.symm (D (rot A (g ω))).toExtMetric := rfl
  rw [e]
  exact isLength_pullE A.symm (M := (D (rot A (g ω))).toExtMetric) h

theorem rotD_locality (U : Opens (Space d)) : ∃ F : HigherDimLQGMetric.DistOn U → (U × U → ℝ≥0∞), Measurable F ∧
    ∀ᵐ ω ∂P, ∀ p : U × U, (rotD A D (g ω)).toExtMetric.internal U p = F (HigherDimLQGMetric.restrictTo U (g ω)) p := by
  obtain ⟨G, hGm, hG⟩ := hD.strong.locality P _ (isLGFPlusCont_rot A hg) (preO A U)
  let j : U → preO A U := fun x => ⟨A.symm x, (isoOn A U).mapsTo_inv x.2⟩
  refine ⟨fun k p => G (compDist (isoOn A U) k) (j p.1, j p.2), measurable_pi_iff.2 fun p => (measurable_pi_apply _).comp (hGm.comp (measurable_compOn A U)), ?_⟩
  filter_upwards [hG] with ω h p
  have h1 := h (j p.1, j p.2)
  have h2 : HigherDimLQGMetric.restrictTo (preO A U) (rot A (g ω)) = compDist (isoOn A U) (HigherDimLQGMetric.restrictTo U (g ω)) := restr_rot A U (g ω)
  rw [h2] at h1
  refine (internal_pullE A.symm (D (rot A (g ω))).toExtMetric U p.1 p.2).trans ?_
  rw [image_symm]
  exact h1

theorem rotD_weyl : ∀ᵐ ω ∂P, ∀ f : C(Space d, ℝ), ∀ x y : Space d,
    rotD A D (HigherDimLQGMetric.addFun (g ω) f) (x, y) = NonposCharge.weyl (rotD A D (g ω)).toExtMetric (fun z => Real.exp (ψ * f z)) (x, y) := by
  filter_upwards [hD.strong.weyl P _ (isLGFPlusCont_rot A hg)] with ω h f x y
  refine Eq.trans ?_ (weyl_pullE A.symm (D (rot A (g ω))).toExtMetric (fun z => Real.exp (ψ * f z)) x y).symm
  have h1 := h (f.comp (cA A)) (A.symm x) (A.symm y)
  rw [← rot_addFun] at h1
  exact h1

theorem rotD_covariance (r : ℝ) (hr : 0 < r) (z : Space d) : ∀ᵐ ω ∂P, ∀ u v : Space d,
    rotD A D (g ω) (r • u + z, r • v + z) = rotD A D (HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r z (g ω)) (q * Real.log r)) (u, v) := by
  filter_upwards [hD.strong.covariance P _ (isLGFPlusCont_rot A hg) r hr (A.symm z)] with ω h u v
  have h1 := rot_affineComp A hr (A.symm z) (g ω)
  rw [A.apply_symm_apply] at h1
  have h2 := h (A.symm u) (A.symm v)
  rw [← h1, ← rot_addConst] at h2
  refine Eq.trans ?_ h2
  change D (rot A (g ω)) (A.symm (r • u + z), A.symm (r • v + z)) = _
  rw [map_add, map_add, map_smul, map_smul]

theorem rotD_ball (U : Opens (Space d)) (hU : IsConnected (U : Set (Space d))) (z₁ z₂ : Space d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : Metric.closedBall z₁ r₁ ⊆ U) (h₂ : Metric.closedBall z₂ r₂ ⊆ U) (hd : Disjoint (Metric.closedBall z₁ r₁) (Metric.closedBall z₂ r₂)) :
    ∀ᵐ ω ∂P, (⨅ x ∈ Metric.closedBall z₁ r₁, ⨅ y ∈ Metric.closedBall z₂ r₂, internalEDist ((rotD A D (g ω)).toExtMetric.pt '' (U : Set (Space d)))
      ((rotD A D (g ω)).toExtMetric.pt x) ((rotD A D (g ω)).toExtMetric.pt y)) < ∞ := by
  have hb : ∀ (z : Space d) (r : ℝ), A.symm '' Metric.closedBall z r = Metric.closedBall (A.symm z) r := fun z r => A.symm.image_closedBall z r
  have h := hD.strong.ball_finite P _ (isLGFPlusCont_rot A hg) (preO A U) (isConnected_preO A hU) (A.symm z₁) (A.symm z₂) r₁ r₂ hr₁ hr₂
    (by rw [← hb]; exact image_subset_preO A h₁) (by rw [← hb]; exact image_subset_preO A h₂)
    (by rw [← hb, ← hb]; exact disjoint_image_of_injective A.symm.injective hd)
  filter_upwards [h] with ω h
  refine (setDist_pullE A.symm (D (rot A (g ω))).toExtMetric U _ _).trans_lt ?_
  rw [image_symm, hb, hb]
  exact h

theorem rotD_continuum (hq : 0 < q) (U : Opens (Space d)) (hU : IsConnected (U : Set (Space d))) (K₁ K₂ : Set (Space d)) (hc₁ : IsCompact K₁) (hc₂ : IsCompact K₂)
    (hn₁ : IsConnected K₁) (hn₂ : IsConnected K₂) (ht₁ : K₁.Nontrivial) (ht₂ : K₂.Nontrivial) (hs₁ : K₁ ⊆ U) (hs₂ : K₂ ⊆ U) (hd : Disjoint K₁ K₂) :
    ∀ᵐ ω ∂P, (⨅ x ∈ K₁, ⨅ y ∈ K₂, intDist (rotD A D (g ω)).toExtMetric U x y) < ∞ := by
  have h := hD.continuum_finite hq P _ (isLGFPlusCont_rot A hg) (preO A U) (isConnected_preO A hU) (A.symm '' K₁) (A.symm '' K₂) (hc₁.image A.symm.continuous)
    (hc₂.image A.symm.continuous) (hn₁.image _ A.symm.continuous.continuousOn) (hn₂.image _ A.symm.continuous.continuousOn) (ht₁.image A.symm.injective) (ht₂.image A.symm.injective)
    (image_subset_preO A hs₁) (image_subset_preO A hs₂) (disjoint_image_of_injective A.symm.injective hd)
  filter_upwards [h] with ω h
  refine (setDist_pullE A.symm (D (rot A (g ω))).toExtMetric U _ _).trans_lt ?_
  rw [image_symm]
  exact h

end Axioms

/-- **The rotated assignment is strong**, with the same parameters; any `ψ` and `q`. -/
theorem isStrongMetric_rotD (A : Space d ≃ₗᵢ[ℝ] Space d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) : IsStrongMetric ψ q (rotD A D) where
  strong :=
    { measurable := (measurable_pullM _).comp (hD.strong.measurable.comp (measurable_rot A))
      length := fun P _ g hg => rotD_length A hD P g hg
      locality := fun P _ g hg => rotD_locality A hD P g hg
      weyl := fun P _ g hg => rotD_weyl A hD P g hg
      covariance := fun P _ g hg => rotD_covariance A hD P g hg
      ball_finite := fun P _ g hg => rotD_ball A hD P g hg }
  continuum_finite := fun hq _ _ P _ g hg => rotD_continuum A hD P g hg hq

/-- Almost surely some distance is positive and finite. -/
theorem ae_exists_pos_finite (hd : 3 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g : Ω → Distribution d) (hg : IsLGFPlusCont g P) : ∀ᵐ ω ∂P, ∃ x y : Space d, D (g ω) (x, y) ≠ 0 ∧ D (g ω) (x, y) ≠ ∞ := by
  have : Nontrivial (Space d) := by have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩; infer_instance
  obtain ⟨e, he⟩ := exists_norm_eq (Space d) (show (0 : ℝ) ≤ 3 by norm_num)
  have hdis : Disjoint (Metric.closedBall (0 : Space d) 1) (Metric.closedBall e 1) := Metric.closedBall_disjoint_closedBall (by rw [dist_zero_left, he]; norm_num)
  have h := hD.strong.ball_finite P g hg ⊤ (by simpa using isConnected_univ) 0 e 1 1 one_pos one_pos (subset_univ _) (subset_univ _) hdis
  filter_upwards [h] with ω h
  simp only [iInf_lt_iff] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine ⟨x, y, fun h0 => ?_, ne_top_of_le_ne_top hxy.ne (edist_le_internalEDist _ ((D (g ω)).toExtMetric.pt x) ((D (g ω)).toExtMetric.pt y))⟩
  have hxe : x = y := ((D (g ω)).toExtMetric.eq_zero_iff x y).1 h0
  exact hdis.le_bot ⟨hx, hxe ▸ hy⟩

/-- `A` leaves `D` covariant: `D_{g∘A}(x, y) = D_g(Ax, Ay)`, for all admissible `g`. -/
def Cov (D : Distribution d → LSCMetric (Space d)) (A : Space d ≃ₗᵢ[ℝ] Space d) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution d), IsLGFPlusCont g P →
    ∀ᵐ ω ∂P, ∀ x y : Space d, D (rot A (g ω)) (x, y) = D (g ω) (A x, A y)

theorem cov_one (D : Distribution d → LSCMetric (Space d)) : Cov D 1 := fun P _ g _ => Eventually.of_forall fun ω x y => by
  have h : rot 1 (g ω) = g ω := rot_refl (g ω)
  rw [h]; rfl

theorem Cov.mul {D : Distribution d → LSCMetric (Space d)} {A B : Space d ≃ₗᵢ[ℝ] Space d} (hA : Cov D A) (hB : Cov D B) : Cov D (A * B) := fun P _ g hg => by
  filter_upwards [hA P g hg, hB P _ (isLGFPlusCont_rot A hg)] with ω h1 h2 x y
  rw [rot_mul, h2, h1]; rfl

/-- An isometry with `A² = 1`: the constant is `1`. -/
theorem cov_of_involution (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D)
    (A : Space d ≃ₗᵢ[ℝ] Space d) (hA : ∀ x, A (A x) = x) : Cov D A := by
  obtain ⟨c, hc, hE⟩ := ST.isStrongMetric_unique hd K hψ hD (isStrongMetric_rotD A hD)
  have hs : ∀ x, A.symm x = A x := fun x => by rw [A.symm_apply_eq, hA]
  have h1 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution d), IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, D (rot A (g ω)) (x, y) = ENNReal.ofReal c * D (g ω) (A x, A y) := fun P _ g hg => by
    filter_upwards [hE P g hg] with ω h x y
    have h2 := h (A x) (A y)
    change D (rot A (g ω)) (A.symm (A x), A.symm (A y)) = _ at h2
    rwa [A.symm_apply_apply, A.symm_apply_apply] at h2
  have hAA : ∀ g : Distribution d, rot A (rot A g) = g := fun g => by
    rw [← rot_mul]
    have h : A * A = 1 := LinearIsometryEquiv.ext hA
    rw [h]; exact rot_refl g
  intro Ω _ P _ g hg
  have hc1 : c = 1 := by
    obtain ⟨ω, ⟨x, y, h0, ht⟩, e1, e2⟩ := ((ae_exists_pos_finite hd hD P g hg).and ((h1 P g hg).and (h1 P _ (isLGFPlusCont_rot A hg)))).exists
    have e3 := e2 x y
    rw [hAA, e1, hA, hA, ← mul_assoc, ← ENNReal.ofReal_mul hc.le] at e3
    have e5 : ENNReal.ofReal (c * c) = 1 := ((ENNReal.mul_left_inj h0 ht (a := 1) (b := ENNReal.ofReal (c * c))).1 (by rw [one_mul]; exact e3)).symm
    have e6 : c * c = 1 := by simpa using e5
    nlinarith
  filter_upwards [h1 P g hg] with ω h x y
  rw [h, hc1, ENNReal.ofReal_one, one_mul]

/-- **Orthogonal covariance**, for every linear isometry (determinant `1` or `-1`). -/
theorem cov_all (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D)
    (A : Space d ≃ₗᵢ[ℝ] Space d) : Cov D A := by
  obtain ⟨l, -, rfl⟩ := A.reflections_generate_dim
  induction l with
  | nil => exact cov_one D
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    exact Cov.mul (cov_of_involution hd K hψ hD _ fun x => Submodule.reflection_reflection _ x) ih

end AllChargeCovariance.Rot
