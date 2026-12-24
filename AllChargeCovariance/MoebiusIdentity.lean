import AllChargeCovariance.MoebiusFactor

/-!
# The Möbius identity `|φ x - φ y|² = λ(x) λ(y) |x - y|²` and its consequences

The identity, injectivity, smoothness of `φ` and of `log λ`, the inverse map and the inversion itself.
The final statements in `EuclideanSpace ℝ (Fin d)` are in `MoebiusFinal`.
-/

open scoped RealInnerProductSpace ContDiff Topology
open EuclideanGeometry

namespace AllChargeCovariance.Moebius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of a similarity after an inversion multiplies norms by `c / |x - x₀|²`. -/
theorem fderiv_moebius {U : Set E} (hU : IsOpen U) {φ : E → E} {a x₀ : E} {c : ℝ} {O : E →ₗᵢ[ℝ] E} (hc : 0 < c)
    (hφ : ∀ x ∈ U, φ x = a + c • O (inversion x₀ 1 x)) {x : E} (hx : x ∈ U) (hne : x ≠ x₀) :
    DifferentiableAt ℝ φ x ∧ ∀ v, ‖fderiv ℝ φ x v‖ = c / dist x x₀ ^ 2 * ‖v‖ := by
  have h1 := (((O.toContinuousLinearMap.hasFDerivAt (x := inversion x₀ 1 x)).comp x
    (hasFDerivAt_inversion (R := 1) hne)).const_smul c).const_add a
  have h2 := h1.congr_of_eventuallyEq
    (show φ =ᶠ[𝓝 x] _ from by filter_upwards [hU.mem_nhds hx] with y hy using hφ y hy)
  refine ⟨h2.differentiableAt, fun v => ?_⟩
  rw [h2.fderiv]
  simp [norm_smul, abs_of_pos hc]
  ring

/-- The derivative of a similarity multiplies norms by `c`. -/
theorem fderiv_similarity {U : Set E} (hU : IsOpen U) {φ : E → E} {a : E} {c : ℝ} {O : E →ₗᵢ[ℝ] E} (hc : 0 < c)
    (hφ : ∀ x ∈ U, φ x = a + c • O x) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ φ x ∧ ∀ v, ‖fderiv ℝ φ x v‖ = c * ‖v‖ := by
  have h1 := ((O.toContinuousLinearMap.hasFDerivAt (x := x)).const_smul c).const_add a
  have h2 := h1.congr_of_eventuallyEq
    (show φ =ᶠ[𝓝 x] _ from by filter_upwards [hU.mem_nhds hx] with y hy using hφ y hy)
  refine ⟨h2.differentiableAt, fun v => ?_⟩
  rw [h2.fderiv]
  simp [norm_smul, abs_of_pos hc]

theorem IsMoebiusOn.isConformalMap {U : Set E} {φ : E → E} (h : IsMoebiusOn U φ) (hU : IsOpen U) {x : E}
    (hx : x ∈ U) : IsConformalMap (fderiv ℝ φ x) := by
  rw [isConformalMap_iff_norm]
  obtain ⟨a, c, O, hc, h | ⟨x₀, hx₀, h⟩⟩ := h
  · exact ⟨c, hc, (fderiv_similarity hU hc h hx).2⟩
  · have hne : x ≠ x₀ := fun h0 => hx₀ (h0 ▸ hx)
    have := dist_pos.2 hne
    exact ⟨_, by positivity, (fderiv_moebius hU hc h hx hne).2⟩

/-- Möbius maps are smooth. -/
theorem IsMoebiusOn.contDiffOn {U : Set E} {φ : E → E} (h : IsMoebiusOn U φ) : ContDiffOn ℝ ∞ φ U := by
  obtain ⟨a, c, O, hc, h | ⟨x₀, hx₀, h⟩⟩ := h
  · exact ContDiffOn.congr (contDiffOn_const.add (O.contDiff.contDiffOn.const_smul c)) h
  · refine ContDiffOn.congr (contDiffOn_const.add ((O.contDiff.comp_contDiffOn ?_).const_smul c)) h
    exact ContDiffOn.inversion (n := ⊤) contDiffOn_const contDiffOn_const contDiffOn_id
      fun x hx h0 => hx₀ (h0 ▸ hx)

variable [FiniteDimensional ℝ E]

/-- **The Möbius identity.** -/
theorem IsMoebiusOn.norm_sub_sq {U : Set E} {φ : E → E} (h : IsMoebiusOn U φ) (hd : 0 < Module.finrank ℝ E)
    (hU : IsOpen U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖φ x - φ y‖ ^ 2 = lam φ x * lam φ y * ‖x - y‖ ^ 2 := by
  obtain ⟨a, c, O, hc, h | ⟨x₀, hx₀, h⟩⟩ := h
  · rw [lam_eq_of_norm hd hc (fderiv_similarity hU hc h hx).2,
      lam_eq_of_norm hd hc (fderiv_similarity hU hc h hy).2, h x hx, h y hy, add_sub_add_left_eq_sub,
      ← smul_sub, ← map_sub, norm_smul, O.norm_map, Real.norm_eq_abs, abs_of_pos hc]
    ring
  · have hxe : x ≠ x₀ := fun h0 => hx₀ (h0 ▸ hx)
    have hye : y ≠ x₀ := fun h0 => hx₀ (h0 ▸ hy)
    have h1 := dist_pos.2 hxe
    have h2 := dist_pos.2 hye
    rw [lam_eq_of_norm hd (by positivity) (fderiv_moebius hU hc h hx hxe).2,
      lam_eq_of_norm hd (by positivity) (fderiv_moebius hU hc h hy hye).2, h x hx, h y hy,
      add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, O.norm_map, Real.norm_eq_abs, abs_of_pos hc,
      ← dist_eq_norm, dist_inversion_inversion hxe hye, ← dist_eq_norm]
    field_simp

theorem IsMoebiusOn.injOn {U : Set E} {φ : E → E} (h : IsMoebiusOn U φ) (hd : 0 < Module.finrank ℝ E)
    (hU : IsOpen U) : Set.InjOn φ U := by
  intro x hx y hy hxy
  have h1 := h.norm_sub_sq hd hU hx hy
  have h2 := (norm_fderiv_eq_lam hd (h.isConformalMap hU hx)).1
  have h3 := (norm_fderiv_eq_lam hd (h.isConformalMap hU hy)).1
  rw [hxy, sub_self, norm_zero] at h1
  have h4 : ‖x - y‖ ^ 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : lam φ x * lam φ y * ‖x - y‖ ^ 2 = 0)).resolve_left (mul_pos h2 h3).ne'
    rw [← h1]; norm_num
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))

/-- The inversion `x ↦ x₀ + (x - x₀)/|x - x₀|²` is conformal away from its pole, with `λ(x) = |x - x₀|⁻²`. -/
theorem lam_inversion (hd : 0 < Module.finrank ℝ E) {x x₀ : E} (hx : x ≠ x₀) :
    IsConformalMap (fderiv ℝ (inversion x₀ 1) x) ∧ lam (inversion x₀ 1) x = (‖x - x₀‖ ^ 2)⁻¹ := by
  have h1 := (fderiv_moebius (U := {x₀}ᶜ) isOpen_compl_singleton (φ := inversion x₀ 1) (a := 0) (c := 1)
    (O := LinearIsometry.id) one_pos (fun y _ => by simp) hx hx).2
  have h2 := dist_pos.2 hx
  refine ⟨(isConformalMap_iff_norm _).2 ⟨_, by positivity, h1⟩, ?_⟩
  rw [lam_eq_of_norm hd (by positivity) h1, one_div, dist_eq_norm]

/-- A left inverse `g` on `U` of a smooth map with conformal derivative: at `φ x` it is as smooth as `φ`, conformal, with factor `1/λ`. -/
theorem leftInverse_conformal (hd : 0 < Module.finrank ℝ E) {U : Set E} (hU : IsOpen U) {φ g : E → E} {n : ℕ∞ω}
    (hn : n ≠ 0) (hφ : ContDiffOn ℝ n φ U) (hconf : ∀ x ∈ U, IsConformalMap (fderiv ℝ φ x))
    (hg : Set.LeftInvOn g φ U) {x : E} (hx : x ∈ U) :
    φ '' U ∈ 𝓝 (φ x) ∧ ContDiffAt ℝ n g (φ x) ∧ IsConformalMap (fderiv ℝ g (φ x)) ∧
      lam g (φ x) = (lam φ x)⁻¹ := by
  have hφx : ContDiffAt ℝ n φ x := hφ.contDiffAt (hU.mem_nhds hx)
  obtain ⟨hl, hv⟩ := norm_fderiv_eq_lam hd (hconf x hx)
  let A : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ x : E →ₗ[ℝ] E)
    (hconf x hx).injective).toContinuousLinearEquiv
  have hA : (A : E →L[ℝ] E) = fderiv ℝ φ x := by ext v; rfl
  have hd1 : HasFDerivAt φ (A : E →L[ℝ] E) x := by
    rw [hA]; exact (hφx.differentiableAt hn).hasFDerivAt
  have hs := hφx.hasStrictFDerivAt' hd1 hn
  have hev : ∀ᶠ y in 𝓝 x, g (φ y) = y := by filter_upwards [hU.mem_nhds hx] with y hy using hg hy
  have h1 := (hs.to_local_left_inverse hev).hasFDerivAt.fderiv
  have h2 : ∀ w, ‖fderiv ℝ g (φ x) w‖ = (lam φ x)⁻¹ * ‖w‖ := by
    intro w
    have h3 : ‖w‖ = lam φ x * ‖A.symm w‖ := by
      rw [← hv, ← hA]
      exact congrArg norm (A.apply_symm_apply w).symm
    rw [h1, h3, inv_mul_cancel_left₀ hl.ne']
    rfl
  refine ⟨?_, ?_, (isConformalMap_iff_norm _).2 ⟨_, inv_pos.2 hl, h2⟩, lam_eq_of_norm hd (inv_pos.2 hl) h2⟩
  · rw [← hs.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hU.mem_nhds hx)
  · exact (hφx.to_localInverse hd1 hn).congr_of_eventuallyEq (hs.localInverse_unique hev)

/-- The inverse of a Möbius map is a Möbius map on the (open) image. -/
theorem IsMoebiusOn.leftInverse {U : Set E} {φ g : E → E} (h : IsMoebiusOn U φ) (hd : 3 ≤ Module.finrank ℝ E)
    (hU : IsOpen U) (hc : IsPreconnected U) (hg : Set.LeftInvOn g φ U) :
    IsOpen (φ '' U) ∧ IsMoebiusOn (φ '' U) g := by
  have key := fun x (hx : x ∈ U) => leftInverse_conformal (by omega) hU (n := ∞) (by simp) h.contDiffOn
    (fun x hx => h.isConformalMap hU hx) hg hx
  have hO : IsOpen (φ '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).1
  refine ⟨hO, liouville hd hO (hc.image _ h.contDiffOn.continuousOn) ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ((key x hx).2.1.of_le (show ((4 : ℕ∞) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).2.2.1

end AllChargeCovariance.Moebius
