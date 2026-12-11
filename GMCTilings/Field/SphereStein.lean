import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Sphere.Growth

/-!
# Rotation invariance of the sphere measure and the Stein identity for a coordinate

`unitSphereProb d` is invariant under every linear isometry of `ℝ^d` (cone formula). Differentiating along plane rotations gives,
for `X = u_{i₀}`, the identity `(d-1) E[X g(X)] = E[(1-X²) g'(X)]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Isometry invariance of the uniform sphere measure** (`d ≥ 1`). -/
theorem map_unitSphereProb_isometry (hd : 1 ≤ d) (L : Rd d ≃ₗᵢ[ℝ] Rd d) :
    (unitSphereProb d).map L = unitSphereProb d := by
  have hLm : Measurable L := L.continuous.measurable
  ext A hA
  rw [Measure.map_apply hLm hA, unitSphereProb_apply_eq hd (hLm hA), unitSphereProb_apply_eq hd hA]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • (sphere (0 : Rd d) 1 ∩ L ⁻¹' A) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • (sphere (0 : Rd d) 1 ∩ A)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, y, ⟨hy1, hy2⟩, rfl⟩ := Set.mem_smul.1 hx
      refine Set.mem_preimage.2 (Set.mem_smul.2 ⟨c, hc, L y, ⟨mem_sphere_zero_iff_norm.2 ?_, hy2⟩, ?_⟩)
      · rw [L.norm_map]; exact mem_sphere_zero_iff_norm.1 hy1
      · simp
    · intro hx
      obtain ⟨c, hc, y, ⟨hy1, hy2⟩, hxy⟩ := Set.mem_smul.1 (Set.mem_preimage.1 hx)
      refine Set.mem_smul.2 ⟨c, hc, L.symm y, ⟨mem_sphere_zero_iff_norm.2 ?_, by simpa using hy2⟩, ?_⟩
      · rw [L.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hy1
      · apply L.injective
        rw [map_smul, L.apply_symm_apply]
        exact hxy
  rw [hset]
  exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

theorem integral_comp_isometry (hd : 1 ≤ d) (L : Rd d ≃ₗᵢ[ℝ] Rd d) (f : Rd d → ℝ) :
    ∫ u, f (L u) ∂(unitSphereProb d) = ∫ u, f u ∂(unitSphereProb d) := by
  conv_rhs => rw [← map_unitSphereProb_isometry hd L]
  exact (L.toHomeomorph.measurableEmbedding.integral_map f).symm

/-! ### Plane rotations -/

section Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_sq_add_smul_add_smul {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : ⟪e, w⟫ = 0)
    (u : E) (x y : ℝ) :
    ‖u + x • e + y • w‖ ^ 2 = ‖u‖ ^ 2 + 2 * x * ⟪e, u⟫ + 2 * y * ⟪w, u⟫ + x ^ 2 + y ^ 2 := by
  have h1 : ‖u + x • e‖ ^ 2 = ‖u‖ ^ 2 + 2 * x * ⟪e, u⟫ + x ^ 2 := by
    rw [norm_add_sq_real, norm_smul, inner_smul_right, he, real_inner_comm]
    simp only [mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [norm_add_sq_real, h1, inner_add_left, inner_smul_left, inner_smul_right, inner_smul_right,
    norm_smul, hw, real_inner_comm, hew]
  simp only [mul_one, Real.norm_eq_abs, sq_abs, conj_trivial]
  rw [real_inner_comm w u]
  ring

/-- The rotation by `θ` in the plane of the orthonormal pair `(e, w)`. -/
noncomputable def planeRotLin (e w : E) (θ : ℝ) : E →ₗ[ℝ] E where
  toFun u := u + ((Real.cos θ - 1) * ⟪e, u⟫ - Real.sin θ * ⟪w, u⟫) • e +
    (Real.sin θ * ⟪e, u⟫ + (Real.cos θ - 1) * ⟪w, u⟫) • w
  map_add' u v := by
    simp only [inner_add_right, add_smul, mul_add, sub_eq_add_neg, neg_add]
    abel
  map_smul' c u := by
    simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul]
    congr 2 <;> ring_nf

lemma planeRotLin_apply (e w u : E) (θ : ℝ) :
    planeRotLin e w θ u = u + ((Real.cos θ - 1) * ⟪e, u⟫ - Real.sin θ * ⟪w, u⟫) • e +
      (Real.sin θ * ⟪e, u⟫ + (Real.cos θ - 1) * ⟪w, u⟫) • w := rfl

lemma norm_planeRotLin {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : ⟪e, w⟫ = 0) (θ : ℝ) (u : E) :
    ‖planeRotLin e w θ u‖ = ‖u‖ := by
  have h := norm_sq_add_smul_add_smul he hw hew u
    ((Real.cos θ - 1) * ⟪e, u⟫ - Real.sin θ * ⟪w, u⟫)
    (Real.sin θ * ⟪e, u⟫ + (Real.cos θ - 1) * ⟪w, u⟫)
  rw [planeRotLin_apply]
  have hsq : ‖u + ((Real.cos θ - 1) * ⟪e, u⟫ - Real.sin θ * ⟪w, u⟫) • e +
      (Real.sin θ * ⟪e, u⟫ + (Real.cos θ - 1) * ⟪w, u⟫) • w‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [h]
    have hcs := Real.sin_sq_add_cos_sq θ
    linear_combination (⟪e, u⟫ ^ 2 + ⟪w, u⟫ ^ 2) * hcs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

lemma inner_e_planeRot {e w : E} (he : ‖e‖ = 1) (hew : ⟪e, w⟫ = 0) (θ : ℝ) (u : E) :
    ⟪e, planeRotLin e w θ u⟫ = Real.cos θ * ⟪e, u⟫ - Real.sin θ * ⟪w, u⟫ := by
  rw [planeRotLin_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hew,
    real_inner_self_eq_norm_sq, he]
  ring

lemma inner_w_planeRot {e w : E} (hw : ‖w‖ = 1) (hew : ⟪e, w⟫ = 0) (θ : ℝ) (u : E) :
    ⟪w, planeRotLin e w θ u⟫ = Real.sin θ * ⟪e, u⟫ + Real.cos θ * ⟪w, u⟫ := by
  have hwe : ⟪w, e⟫ = 0 := by rw [real_inner_comm]; exact hew
  rw [planeRotLin_apply, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    hwe, real_inner_self_eq_norm_sq, hw]
  ring

end Rotation

/-- The plane rotation as a linear isometry equivalence of `ℝ^d`. -/
noncomputable def planeRot {e w : Rd d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : ⟪e, w⟫ = 0) (θ : ℝ) :
    Rd d ≃ₗᵢ[ℝ] Rd d :=
  LinearIsometry.toLinearIsometryEquiv ⟨planeRotLin e w θ, norm_planeRotLin he hw hew θ⟩ rfl

lemma planeRot_apply {e w : Rd d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : ⟪e, w⟫ = 0) (θ : ℝ) (u : Rd d) :
    planeRot he hw hew θ u = planeRotLin e w θ u := rfl

/-! ### Stein's identity -/

/-- `∫ a g(a) = ∫ b² g'(a)` for `a = ⟨e,u⟩`, `b = ⟨w,u⟩`, by differentiating the invariance under rotations in the plane `(e, w)`. -/
theorem stein_pair (hd : 1 ≤ d) {e w : Rd d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : ⟪e, w⟫ = 0)
    {g g' : ℝ → ℝ} (hgm : Measurable g) (hgm' : Measurable g') {C : ℝ}
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |g x| ≤ C) (hb' : ∀ x ∈ Icc (-1 : ℝ) 1, |g' x| ≤ C)
    (hder : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x) :
    ∫ u, ⟪e, u⟫ * g ⟪e, u⟫ ∂(unitSphereProb d) = ∫ u, ⟪w, u⟫ ^ 2 * g' ⟪e, u⟫ ∂(unitSphereProb d) := by
  have := isProbabilityMeasure_unitSphereProb hd
  set σ := unitSphereProb d
  -- the coordinates of the rotated point
  let A : ℝ → Rd d → ℝ := fun θ u => Real.cos θ * ⟪e, u⟫ - Real.sin θ * ⟪w, u⟫
  let B : ℝ → Rd d → ℝ := fun θ u => Real.sin θ * ⟪e, u⟫ + Real.cos θ * ⟪w, u⟫
  have hmE : Measurable fun u : Rd d => ⟪e, u⟫ := (continuous_const.inner continuous_id).measurable
  have hmW : Measurable fun u : Rd d => ⟪w, u⟫ := (continuous_const.inner continuous_id).measurable
  have hmA : ∀ θ, Measurable (A θ) := fun θ => (hmE.const_mul _).sub (hmW.const_mul _)
  have hmB : ∀ θ, Measurable (B θ) := fun θ => (hmE.const_mul _).add (hmW.const_mul _)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 (by norm_num))
  -- the sphere bound
  have hs : ∀ᵐ u ∂σ, ∀ θ, A θ u ∈ Icc (-1 : ℝ) 1 ∧ |B θ u| ≤ 1 := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu θ
    have h1 : ‖planeRot he hw hew θ u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hu]
    have h2 : A θ u = ⟪e, planeRot he hw hew θ u⟫ := by
      rw [planeRot_apply, inner_e_planeRot he hew]
    have h3 : B θ u = ⟪w, planeRot he hw hew θ u⟫ := by
      rw [planeRot_apply, inner_w_planeRot hw hew]
    have h4 : |A θ u| ≤ 1 := by
      rw [h2]
      have := abs_real_inner_le_norm e (planeRot he hw hew θ u)
      rwa [he, h1, one_mul] at this
    have h5 : |B θ u| ≤ 1 := by
      rw [h3]
      have := abs_real_inner_le_norm w (planeRot he hw hew θ u)
      rwa [hw, h1, one_mul] at this
    exact ⟨abs_le.1 h4, h5⟩
  let F : ℝ → Rd d → ℝ := fun θ u => B θ u * g (A θ u)
  let F' : ℝ → Rd d → ℝ := fun θ u => A θ u * g (A θ u) + B θ u * (g' (A θ u) * (-B θ u))
  -- `F` has constant integral
  have hconst : ∀ θ, ∫ u, F θ u ∂σ = ∫ u, F 0 u ∂σ := fun θ => by
    have := integral_comp_isometry hd (planeRot he hw hew θ) (F 0)
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [F, A, B, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
    rw [planeRot_apply, inner_e_planeRot he hew, inner_w_planeRot hw hew]
  have hFm : ∀ θ, Measurable (F θ) := fun θ => (hmB θ).mul (hgm.comp (hmA θ))
  have hF'm : ∀ θ, Measurable (F' θ) := fun θ =>
    ((hmA θ).mul (hgm.comp (hmA θ))).add
      ((hmB θ).mul ((hgm'.comp (hmA θ)).mul (hmB θ).neg))
  have hFb : ∀ᵐ u ∂σ, ∀ θ, ‖F θ u‖ ≤ C := by
    filter_upwards [hs] with u hu θ
    obtain ⟨h1, h2⟩ := hu θ
    simp only [F, norm_mul, Real.norm_eq_abs]
    have := hb _ h1
    nlinarith [abs_nonneg (B θ u), abs_nonneg (g (A θ u))]
  have hFint : ∀ θ, Integrable (F θ) σ := fun θ =>
    Integrable.mono' (integrable_const C) (hFm θ).aestronglyMeasurable
      (by filter_upwards [hFb] with u hu using hu θ)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := F) (F' := F')
    (x₀ := (0 : ℝ)) (s := univ) (bound := fun _ => C + C) Filter.univ_mem
    (Eventually.of_forall fun θ => (hFm θ).aestronglyMeasurable) (hFint 0)
    (hF'm 0).aestronglyMeasurable ?_ (integrable_const _) ?_
  · -- the derivative of the constant vanishes
    have h0 : HasDerivAt (fun θ => ∫ u, F θ u ∂σ) 0 0 := by
      have : (fun θ => ∫ u, F θ u ∂σ) = fun _ => ∫ u, F 0 u ∂σ := funext hconst
      rw [this]; exact hasDerivAt_const _ _
    have hzero := key.2.unique h0
    have hF'0 : ∀ u, F' 0 u = ⟪e, u⟫ * g ⟪e, u⟫ - ⟪w, u⟫ ^ 2 * g' ⟪e, u⟫ := fun u => by
      simp only [F', A, B, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
      ring
    have i1 : Integrable (fun u => ⟪e, u⟫ * g ⟪e, u⟫) σ :=
      Integrable.mono' (integrable_const C) (hmE.mul (hgm.comp hmE)).aestronglyMeasurable (by
        filter_upwards [hs] with u hu
        obtain ⟨h1, h2⟩ := hu 0
        have e0 : A 0 u = ⟪e, u⟫ := by simp [A]
        rw [e0] at h1
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have := hb _ h1
        have h3 : |⟪e, u⟫| ≤ 1 := abs_le.2 h1
        nlinarith [abs_nonneg ⟪e, u⟫, abs_nonneg (g ⟪e, u⟫)])
    have i2 : Integrable (fun u => ⟪w, u⟫ ^ 2 * g' ⟪e, u⟫) σ :=
      Integrable.mono' (integrable_const C) ((hmW.pow_const 2).mul (hgm'.comp hmE)).aestronglyMeasurable (by
        filter_upwards [hs] with u hu
        obtain ⟨h1, h2⟩ := hu 0
        have e0 : A 0 u = ⟪e, u⟫ := by simp [A]
        have e1 : B 0 u = ⟪w, u⟫ := by simp [B]
        rw [e0] at h1
        rw [e1] at h2
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
        have := hb' _ h1
        have h3 : |⟪w, u⟫| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h2
        nlinarith [abs_nonneg (g' ⟪e, u⟫), sq_nonneg |⟪w, u⟫|])
    simp_rw [hF'0] at hzero
    rw [integral_sub i1 i2] at hzero
    linarith
  · filter_upwards [hs] with u hu θ _
    obtain ⟨h1, h2⟩ := hu θ
    simp only [F', Real.norm_eq_abs]
    have h3 := hb _ h1
    have h4 := hb' _ h1
    have h5 : |A θ u| ≤ 1 := abs_le.2 h1
    have ha : |A θ u * g (A θ u)| ≤ C := by
      rw [abs_mul]; nlinarith [abs_nonneg (A θ u), abs_nonneg (g (A θ u))]
    have hb2 : |B θ u * (g' (A θ u) * -B θ u)| ≤ C := by
      rw [abs_mul, abs_mul, abs_neg]
      have h6 : |B θ u| * |B θ u| ≤ 1 := by nlinarith [abs_nonneg (B θ u)]
      calc |B θ u| * (|g' (A θ u)| * |B θ u|) = (|B θ u| * |B θ u|) * |g' (A θ u)| := by ring
        _ ≤ 1 * C := mul_le_mul h6 h4 (abs_nonneg _) zero_le_one
        _ = C := one_mul C
    exact (abs_add_le _ _).trans (add_le_add ha hb2)
  · filter_upwards [hs] with u hu θ _
    obtain ⟨h1, -⟩ := hu θ
    have hAd : HasDerivAt (fun θ => A θ u) (-B θ u) θ := by
      have h := ((Real.hasDerivAt_cos θ).mul_const ⟪e, u⟫).sub
        ((Real.hasDerivAt_sin θ).mul_const ⟪w, u⟫)
      have e0 : -B θ u = -Real.sin θ * ⟪e, u⟫ - Real.cos θ * ⟪w, u⟫ := by
        show -(Real.sin θ * ⟪e, u⟫ + Real.cos θ * ⟪w, u⟫) = _
        ring
      rw [e0]; exact h
    have hBd : HasDerivAt (fun θ => B θ u) (A θ u) θ := by
      have h := ((Real.hasDerivAt_sin θ).mul_const ⟪e, u⟫).add
        ((Real.hasDerivAt_cos θ).mul_const ⟪w, u⟫)
      have e0 : A θ u = Real.cos θ * ⟪e, u⟫ + -Real.sin θ * ⟪w, u⟫ := by
        show Real.cos θ * ⟪e, u⟫ - Real.sin θ * ⟪w, u⟫ = _
        ring
      rw [e0]; exact h
    have hg := (hder _ h1).comp θ hAd
    exact hBd.mul hg

/-- The coordinate vector. -/
noncomputable def coordE {d : ℕ} (i : Fin d) : Rd d := EuclideanSpace.single i (1 : ℝ)

lemma norm_coordE (i : Fin d) : ‖coordE i‖ = 1 := by
  simp [coordE]

lemma inner_coordE (i : Fin d) (u : Rd d) : ⟪coordE i, u⟫ = u i := by
  simp [coordE, EuclideanSpace.inner_single_left]

lemma inner_coordE_coordE {i j : Fin d} (h : i ≠ j) : ⟪coordE i, coordE j⟫ = 0 := by
  rw [inner_coordE]; simp [coordE, h.symm]

/-- **Stein's identity for a coordinate of the uniform sphere point**:
`(d-1) E[X g(X)] = E[(1-X²) g'(X)]`, `X = u_{i₀}`. -/
theorem stein_coord (i₀ : Fin d) {g g' : ℝ → ℝ} (hgm : Measurable g) (hgm' : Measurable g') {C : ℝ}
    (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |g x| ≤ C) (hb' : ∀ x ∈ Icc (-1 : ℝ) 1, |g' x| ≤ C)
    (hder : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x) :
    ((d : ℝ) - 1) * ∫ u, u i₀ * g (u i₀) ∂(unitSphereProb d) =
      ∫ u, (1 - u i₀ ^ 2) * g' (u i₀) ∂(unitSphereProb d) := by
  have hd : 1 ≤ d := i₀.pos
  have := isProbabilityMeasure_unitSphereProb hd
  set σ := unitSphereProb d
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 (by norm_num))
  have hmc : ∀ j : Fin d, Measurable fun u : Rd d => u j := fun j => by fun_prop
  have hs : ∀ᵐ u ∂σ, ∀ j : Fin d, u j ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu j
    have := abs_real_inner_le_norm (coordE j) u
    rw [inner_coordE, norm_coordE, hu, one_mul] at this
    exact abs_le.1 this
  have hpair : ∀ j ∈ Finset.univ.erase i₀,
      ∫ u, u i₀ * g (u i₀) ∂σ = ∫ u, u j ^ 2 * g' (u i₀) ∂σ := fun j hj => by
    have hji : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
    have := stein_pair hd (norm_coordE i₀) (norm_coordE j) (inner_coordE_coordE hji) hgm hgm' hb hb' hder
    simpa only [inner_coordE] using this
  have hint : ∀ j : Fin d, Integrable (fun u : Rd d => u j ^ 2 * g' (u i₀)) σ := fun j =>
    Integrable.mono' (integrable_const C) (((hmc j).pow_const 2).mul (hgm'.comp (hmc i₀))).aestronglyMeasurable (by
      filter_upwards [hs] with u hu
      have h1 := hb' _ (hu i₀)
      have h2 : |u j| ≤ 1 := abs_le.2 (hu j)
      have h3 : |u j| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      nlinarith [abs_nonneg (g' (u i₀)), sq_nonneg |u j|])
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hd]
    simp
  have hsum : ((d : ℝ) - 1) * ∫ u, u i₀ * g (u i₀) ∂σ =
      ∑ j ∈ Finset.univ.erase i₀, ∫ u, u j ^ 2 * g' (u i₀) ∂σ := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl hpair
  rw [hsum, ← integral_finsetSum _ fun j _ => hint j]
  refine integral_congr_ae ?_
  filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
  have hn : ∑ j, u j ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [hu] at this
    simpa using this.symm
  have hs2 : ∑ j ∈ Finset.univ.erase i₀, u j ^ 2 = 1 - u i₀ ^ 2 := by
    rw [← hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; ring
  rw [← Finset.sum_mul, hs2]

end GMCTilings
