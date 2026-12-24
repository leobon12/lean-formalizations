import AllChargeCovariance.MoebiusIdentity

/-!
# Liouville's theorem and the Möbius identity in `EuclideanSpace ℝ (Fin d)`, `d ≥ 3`

The hypotheses are explicit: `U` open and (pre)connected, `φ` of class `C⁴` on `U`, and `Dφ(x)` a positive
multiple of a linear isometry at every `x ∈ U`. Injectivity is a conclusion. The factor is written out as `|det Dφ(x)|^(1/d)`; it is
`lam φ x` by `lam_euclidean`.
-/

open scoped RealInnerProductSpace ContDiff Topology
open EuclideanGeometry

namespace AllChargeCovariance.Moebius

/-- `φ` is `C⁴` on `U` and its derivative is a positive multiple of a linear isometry at every point of `U`. -/
def IsConformalOn {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiffOn ℝ 4 φ U ∧ ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
    ∃ O : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), fderiv ℝ φ x = c • O.toContinuousLinearMap

variable {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem IsConformalOn.isConformalMap (h : IsConformalOn U φ) : ∀ x ∈ U, IsConformalMap (fderiv ℝ φ x) :=
  fun x hx => isConformalMap_of_pos_smul (h.2 x hx)

theorem IsConformalOn.isMoebiusOn (hd : 3 ≤ d) (hU : IsOpen U) (hc : IsPreconnected U) (h : IsConformalOn U φ) :
    IsMoebiusOn U φ :=
  liouville (by rwa [finrank_euclideanSpace_fin]) hU hc h.1 h.isConformalMap

/-- The converse: Möbius maps are conformal (any dimension `d ≥ 1`). -/
theorem IsMoebiusOn.isConformalOn (hd : 0 < d) (hU : IsOpen U) (h : IsMoebiusOn U φ) : IsConformalOn U φ := by
  refine ⟨h.contDiffOn.of_le (show ((4 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top), fun x hx => ?_⟩
  obtain ⟨hl, hv⟩ := norm_fderiv_eq_lam (by rwa [finrank_euclideanSpace_fin]) (h.isConformalMap hU hx)
  refine ⟨lam φ x, hl, ⟨((lam φ x)⁻¹ • fderiv ℝ φ x : _ →L[ℝ] _), fun v => ?_⟩, ?_⟩
  · change ‖(lam φ x)⁻¹ • fderiv ℝ φ x v‖ = ‖v‖
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl), inv_mul_cancel_left₀ hl.ne']
  · ext1 v
    exact (smul_inv_smul₀ hl.ne' (fderiv ℝ φ x v)).symm

/-- The inversion with pole `x₀ ∉ U` is conformal on `U`; its factor is `|x - x₀|⁻²` by `lam_inversion`. -/
theorem inversion_isConformalOn (hd : 0 < d) (hU : IsOpen U) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ U) :
    IsConformalOn U (inversion x₀ 1) :=
  IsMoebiusOn.isConformalOn hd hU
    ⟨0, 1, LinearIsometry.id, one_pos, Or.inr ⟨x₀, hx₀, fun x _ => by simp⟩⟩

/-- **Liouville's theorem**, with the inversion written out. -/
theorem liouville_theorem (hd : 3 ≤ d) (hU : IsOpen U) (hc : IsPreconnected U) (h : IsConformalOn U φ) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) (O : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)), 0 < c ∧
      ((∀ x ∈ U, φ x = a + c • O x) ∨
        ∃ x₀ ∉ U, ∀ x ∈ U, φ x = a + c • O (x₀ + (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀))) := by
  obtain ⟨a, c, O, hc, h | ⟨x₀, hx₀, h⟩⟩ := h.isMoebiusOn hd hU hc
  · exact ⟨a, c, O, hc, Or.inl h⟩
  · refine ⟨a, c, O, hc, Or.inr ⟨x₀, hx₀, fun x hx => ?_⟩⟩
    rw [h x hx, inversion, dist_eq_norm, one_div, inv_pow, vsub_eq_sub, vadd_eq_add, add_comm x₀]

/-- **The Möbius identity** `|φ x - φ y|² = λ(x) λ(y) |x - y|²` with `λ = |det Dφ|^(1/d)`. -/
theorem moebius_identity (hd : 3 ≤ d) (hU : IsOpen U) (hc : IsPreconnected U) (h : IsConformalOn U φ) :
    ∀ x ∈ U, ∀ y ∈ U, ‖φ x - φ y‖ ^ 2 =
      |(fderiv ℝ φ x).det| ^ (1 / (d : ℝ)) * |(fderiv ℝ φ y).det| ^ (1 / (d : ℝ)) * ‖x - y‖ ^ 2 := by
  intro x hx y hy
  rw [← lam_euclidean, ← lam_euclidean]
  exact (h.isMoebiusOn hd hU hc).norm_sub_sq (by rw [finrank_euclideanSpace_fin]; omega) hU hx hy

/-- Consequences: `φ` is smooth and injective on `U`, `λ > 0`, `λ` and `log λ` are smooth, the image is open. -/
theorem conformal_consequences (hd : 3 ≤ d) (hU : IsOpen U) (hc : IsPreconnected U) (h : IsConformalOn U φ) :
    ContDiffOn ℝ ∞ φ U ∧ Set.InjOn φ U ∧ (∀ x ∈ U, 0 < lam φ x) ∧ ContDiffOn ℝ ∞ (lam φ) U ∧
      ContDiffOn ℝ ∞ (fun x => Real.log (lam φ x)) U ∧ IsOpen (φ '' U) := by
  have hd0 : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [finrank_euclideanSpace_fin]; omega
  have hd3 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rwa [finrank_euclideanSpace_fin]
  have hM := h.isMoebiusOn hd hU hc
  have hinj := hM.injOn hd0 hU
  exact ⟨hM.contDiffOn, hinj, fun x hx => (norm_fderiv_eq_lam hd0 (h.isConformalMap x hx)).1,
    contDiffOn_lam hd0 hU hM.contDiffOn (by simp) h.isConformalMap,
    contDiffOn_log_lam hd0 hU hM.contDiffOn (by simp) h.isConformalMap,
    (hM.leftInverse hd3 hU hc hinj.leftInvOn_invFunOn).1⟩

/-- The inverse of `φ` is again conformal (and smooth, and Möbius) on the image, with factor `1/λ`. -/
theorem inverse_conformal (hd : 3 ≤ d) (hU : IsOpen U) (hc : IsPreconnected U) (h : IsConformalOn U φ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg : Set.LeftInvOn g φ U) :
    ContDiffOn ℝ ∞ g (φ '' U) ∧ IsMoebiusOn (φ '' U) g ∧ IsConformalOn (φ '' U) g ∧
      ∀ x ∈ U, lam g (φ x) = (lam φ x)⁻¹ := by
  have hd0 : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [finrank_euclideanSpace_fin]; omega
  have hd3 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rwa [finrank_euclideanSpace_fin]
  obtain ⟨hO, hM⟩ := (h.isMoebiusOn hd hU hc).leftInverse hd3 hU hc hg
  exact ⟨hM.contDiffOn, hM, hM.isConformalOn (by omega) hO,
    fun x hx => (leftInverse_conformal hd0 hU (by simp) h.1 h.isConformalMap hg hx).2.2.2⟩

/-- Compositions of conformal maps are conformal, and the factors multiply. -/
theorem comp_conformal (hU : IsOpen U) {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (h : IsConformalOn U φ) (hg : IsConformalOn V g)
    (hUV : Set.MapsTo φ U V) :
    IsConformalOn U (g ∘ φ) ∧ ∀ x ∈ U, lam (g ∘ φ) x = lam g (φ x) * lam φ x := by
  have h1 : ∀ x ∈ U, DifferentiableAt ℝ φ x := fun x hx =>
    (h.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h2 : ∀ x ∈ U, DifferentiableAt ℝ g (φ x) := fun x hx =>
    (hg.1.contDiffAt (hV.mem_nhds (hUV hx))).differentiableAt (by simp)
  refine ⟨⟨hg.1.comp h.1 hUV, fun x hx => ?_⟩, fun x hx => lam_comp (h2 x hx) (h1 x hx)⟩
  obtain ⟨c, hc, O, hO⟩ := h.2 x hx
  obtain ⟨c', hc', O', hO'⟩ := hg.2 _ (hUV hx)
  refine ⟨c' * c, mul_pos hc' hc, O'.comp O, ?_⟩
  rw [fderiv_comp x (h2 x hx) (h1 x hx), hO, hO']
  ext1 v
  simp [smul_smul, mul_comm c c']

end AllChargeCovariance.Moebius
