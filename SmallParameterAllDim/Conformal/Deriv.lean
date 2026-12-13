import SmallParameterAllDim.Conformal.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.Conformal.InnerProduct
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The conformal derivative of maps in the Möbius class (packet C1 of `blueprint/C.md`)

[C] (`source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`), Lemma 3.1, p. 8, identity (3.2):
`|ψx − ψy| = |x − y| (J_ψ(x) J_ψ(y))^{1/(2d)}`. The class `IsMobNbhd ϕ σ W V` (`Conformal/Defs.lean`) takes this identity,
in the squared form `‖ϕ x − ϕ y‖² = σ x σ y ‖x − y‖²` on `W`, as its definition. This file derives from it, using only the
distance identity, the smoothness fields and `σ > 0`:

* `IsMobNbhd.fderiv_conformal` — `‖Dϕ(x) v‖ = σ(x) ‖v‖` for `x ∈ W` and every `v`;
* `IsMobNbhd.exists_linearIsometryEquiv` / `isConformalMap_fderiv` / `conformalAt` — `Dϕ(x) = σ(x) • O` with `O ∈ O(d)`,
  so `Dϕ(x)` is a conformal linear map in Mathlib's sense;
* `IsMobNbhd.abs_det_fderiv` — `|det Dϕ(x)| = σ(x)^d` (the Jacobian `J_ϕ = σ^d` of [C] (1.7));
* `IsMobNbhd.injOn`, `IsMobNbhd.isOpen_image` (inverse function theorem), and `IsMobNbhd.inverse` — for any left inverse
  `ψ` of `ϕ` on `W`, `IsMobNbhd ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V)` (`σ_ψ = 1/σ∘ψ` on the image);
* `mobZoom ϕ z r u = r⁻¹ (ϕ(z + r u) − ϕ z)` ([C] (3.13)) and `IsMobNbhd.tendstoUniformlyOn_mobZoom` — along any
  `zs → z ∈ W`, `rs → 0` (`rs ≠ 0`), the zooms converge to `Dϕ(z)` uniformly on bounded sets;
  `IsMobNbhd.zoom_limit_similarity` packages the limit as the similarity `u ↦ σ(z) • O u`;
  `IsMobNbhd.tendstoUniformlyOn_zoomScale` (the zoomed scale `σ(zs i + rs i ·) → σ(z)`), `IsMobNbhd.zoom` (a zoom is again
  in the class, for C5), and `IsMobNbhd.mobZoom_mobZoom_leftInverse` / `tendstoLocallyUniformly_mobZoom_leftInverse`
  (the zooms of `ψ` at `ϕ(zs i)` are right inverses converging to `Dϕ(z)⁻¹` — the `hinv`/`hφ` inputs of C8's
  `internal_limsup_le`);
* `IsMobNbhd.hasStrictFDerivAt_leftInverse`, `fderiv_leftInverse_apply`, `fderiv_apply_fderiv_leftInverse` —
  `Dψ(ϕ x) = Dϕ(x)⁻¹`.

[C] p. 10 says the zooms converge "smoothly"; only the uniform convergence of the maps, their inverses and their scales is
used downstream (C8 needs `C⁰`; the test pullback needs the scale), so `C^k` convergence is not proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SmallParameterAllDim.Mob

open HigherDimLFPP (Rd)

variable {d : ℕ} {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}

namespace IsMobNbhd

theorem contDiffAt (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ x :=
  h.contDiffOn_map.contDiffAt (h.isOpen_W.mem_nhds hx)

theorem hasStrictFDerivAt (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    HasStrictFDerivAt ϕ (fderiv ℝ ϕ x) x :=
  (h.contDiffAt hx).hasStrictFDerivAt (by simp)

theorem hasFDerivAt (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    HasFDerivAt ϕ (fderiv ℝ ϕ x) x :=
  (h.hasStrictFDerivAt hx).hasFDerivAt

theorem continuousAt_scale (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) : ContinuousAt σ x :=
  (h.contDiffOn_scale.contDiffAt (h.isOpen_W.mem_nhds hx)).continuousAt

/-- **The derivative is `σ` times an isometry** ([C] (3.2) differentiated at `y = x`): for `x ∈ W` and every `v`,
`‖Dϕ(x) v‖ = σ(x) ‖v‖`. Proof: along `t ↦ x + t v`, `‖t⁻¹(ϕ(x + tv) − ϕ x)‖² = σ(x + tv) σ(x) ‖v‖²` for small `t ≠ 0`;
the left side tends to `‖Dϕ(x) v‖²`, the right side to `σ(x)² ‖v‖²`. -/
theorem fderiv_conformal (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) (v : Rd d) :
    ‖fderiv ℝ ϕ x v‖ = σ x * ‖v‖ := by
  set L := fderiv ℝ ϕ x
  set f : ℝ → Rd d := fun t => ϕ (x + t • v)
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf : HasDerivAt f (L v) 0 := by
    have h0 : HasFDerivAt ϕ L (x + (0 : ℝ) • v) := by simpa using h.hasFDerivAt hx
    exact h0.comp_hasDerivAt (0 : ℝ) hline
  have hslope : Tendsto (slope f 0) (𝓝[≠] 0) (𝓝 (L v)) := hasDerivAt_iff_tendsto_slope.1 hf
  have hlim1 : Tendsto (fun t => ‖slope f 0 t‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖L v‖ ^ 2)) :=
    (hslope.norm).pow 2
  have hcont : ContinuousAt (fun t : ℝ => σ (x + t • v)) 0 := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := hline.continuousAt
    exact ContinuousAt.comp_of_eq (h.continuousAt_scale hx) hc (by simp)
  have hlim2 : Tendsto (fun t : ℝ => σ (x + t • v) * σ x * ‖v‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (σ x * σ x * ‖v‖ ^ 2)) := by
    have : Tendsto (fun t : ℝ => σ (x + t • v)) (𝓝[≠] 0) (𝓝 (σ x)) := by
      have := hcont.tendsto
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (this.mul_const _).mul_const _
  have hmemW : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ W := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := hline.continuousAt
    have hW : W ∈ 𝓝 (x + (0 : ℝ) • v) := by simpa using h.isOpen_W.mem_nhds hx
    exact hc hW
  have heq : (fun t => ‖slope f 0 t‖ ^ 2) =ᶠ[𝓝[≠] 0] fun t => σ (x + t • v) * σ x * ‖v‖ ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hmemW, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have hd := h.dist_sq _ ht x hx
    simp only [slope_def_module, sub_zero, f, zero_smul, add_zero, norm_smul, mul_pow, hd,
      add_sub_cancel_left, Real.norm_eq_abs, sq_abs, inv_pow]
    field_simp
  have := tendsto_nhds_unique hlim1 (hlim2.congr' heq.symm)
  have hσ : 0 < σ x := h.scale_pos x hx
  have hsq : ‖L v‖ ^ 2 = (σ x * ‖v‖) ^ 2 := by rw [this]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- The derivative preserves inner products up to `σ(x)²`. -/
theorem inner_fderiv (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) (u v : Rd d) :
    ⟪fderiv ℝ ϕ x u, fderiv ℝ ϕ x v⟫ = σ x ^ 2 * ⟪u, v⟫ := by
  have key : ∀ w, ‖fderiv ℝ ϕ x w‖ ^ 2 = σ x ^ 2 * ‖w‖ ^ 2 := fun w => by
    rw [h.fderiv_conformal hx, mul_pow]
  have h1 := key (u + v)
  have h2 := key (u - v)
  rw [map_add, norm_add_sq_real, norm_add_sq_real] at h1
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real] at h2
  rw [key u, key v] at h1 h2
  nlinarith

/-- **`Dϕ(x) = σ(x) • O` with `O` a linear isometry equivalence** (an element of `O(d)`). -/
theorem exists_linearIsometryEquiv (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    ∃ O : Rd d ≃ₗᵢ[ℝ] Rd d, fderiv ℝ ϕ x = σ x • O.toLinearIsometry.toContinuousLinearMap := by
  have hσ : σ x ≠ 0 := (h.scale_pos x hx).ne'
  let O₀ : Rd d →ₗᵢ[ℝ] Rd d :=
    { toLinearMap := (σ x)⁻¹ • ((fderiv ℝ ϕ x : Rd d →L[ℝ] Rd d) : Rd d →ₗ[ℝ] Rd d)
      norm_map' := fun v => by
        simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, norm_smul,
          h.fderiv_conformal hx, Real.norm_eq_abs, abs_inv, abs_of_pos (h.scale_pos x hx)]
        field_simp }
  refine ⟨O₀.toLinearIsometryEquiv rfl, ?_⟩
  ext1 v
  simp [O₀, smul_smul, mul_inv_cancel₀ hσ]

/-- `Dϕ(x)` is a conformal linear map (Mathlib's `IsConformalMap`). -/
theorem isConformalMap_fderiv (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    IsConformalMap (fderiv ℝ ϕ x) := by
  obtain ⟨O, hO⟩ := h.exists_linearIsometryEquiv hx
  exact ⟨σ x, (h.scale_pos x hx).ne', O.toLinearIsometry, hO⟩

/-- `ϕ` is conformal at every point of `W` (Mathlib's `ConformalAt`). -/
theorem conformalAt (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) : ConformalAt ϕ x :=
  ⟨_, h.hasFDerivAt hx, h.isConformalMap_fderiv hx⟩

/-- **The Jacobian is `σ^d`**: `|det Dϕ(x)| = σ(x)^d` ([C] (1.7): `J_ϕ = σ^d`). -/
theorem abs_det_fderiv (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    |(fderiv ℝ ϕ x).det| = σ x ^ d := by
  obtain ⟨O, hO⟩ := h.exists_linearIsometryEquiv hx
  rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det, hO]
  have : ((σ x • O.toLinearIsometry.toContinuousLinearMap : Rd d →L[ℝ] Rd d) : Rd d →ₗ[ℝ] Rd d) =
      σ x • O.toLinearIsometry.toLinearMap := rfl
  rw [this, LinearMap.normDet_smul, LinearIsometry.normDet_eq_one, finrank_euclideanSpace_fin,
    Real.norm_of_nonneg (h.scale_pos x hx).le, mul_one]

/-- the derivative is injective -/
theorem injective_fderiv (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    Function.Injective (fderiv ℝ ϕ x) := by
  intro u v huv
  have h1 : ‖fderiv ℝ ϕ x (u - v)‖ = 0 := by rw [map_sub, huv, sub_self, norm_zero]
  rw [h.fderiv_conformal hx] at h1
  have := (mul_eq_zero.1 h1).resolve_left (h.scale_pos x hx).ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **The derivative as a continuous linear equivalence** `E` with `⇑E = Dϕ(x)`. -/
theorem exists_fderiv_equiv (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) :
    ∃ E : Rd d ≃L[ℝ] Rd d, (E : Rd d →L[ℝ] Rd d) = fderiv ℝ ϕ x := by
  let E₀ : Rd d ≃ₗ[ℝ] Rd d :=
    LinearEquiv.ofInjectiveEndo ((fderiv ℝ ϕ x : Rd d →L[ℝ] Rd d) : Rd d →ₗ[ℝ] Rd d)
      (h.injective_fderiv hx)
  refine ⟨E₀.toContinuousLinearEquiv, ?_⟩
  ext1 v
  rfl

/-- `ϕ` is injective on `W` (the distance identity with `σ > 0`). -/
theorem injOn (h : IsMobNbhd ϕ σ W V) : InjOn ϕ W := by
  intro x hx y hy hxy
  have hd := h.dist_sq x hx y hy
  rw [hxy, sub_self, norm_zero, zero_pow two_ne_zero] at hd
  have hσ : σ x * σ y ≠ 0 := (mul_pos (h.scale_pos x hx) (h.scale_pos y hy)).ne'
  have : ‖x - y‖ ^ 2 = 0 := by
    rcases mul_eq_zero.1 hd.symm with h1 | h1
    · exact absurd h1 hσ
    · exact h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- `ϕ` maps a neighbourhood of `x ∈ W` onto a neighbourhood of `ϕ x` (inverse function theorem). -/
theorem map_nhds_eq (h : IsMobNbhd ϕ σ W V) {x : Rd d} (hx : x ∈ W) : map ϕ (𝓝 x) = 𝓝 (ϕ x) := by
  obtain ⟨E, hE⟩ := h.exists_fderiv_equiv hx
  have hs : HasStrictFDerivAt ϕ (E : Rd d →L[ℝ] Rd d) x := by rw [hE]; exact h.hasStrictFDerivAt hx
  exact hs.map_nhds_eq_of_equiv

/-- **Open images**: `ϕ` maps open subsets of `W` to open sets. -/
theorem isOpen_image (h : IsMobNbhd ϕ σ W V) {U : Set (Rd d)} (hU : IsOpen U) (hUW : U ⊆ W) :
    IsOpen (ϕ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  rw [← h.map_nhds_eq (hUW hxU)]
  exact image_mem_map (hU.mem_nhds hxU)

/-- `ϕ '' closure V` is compact. -/
theorem isCompact_image_closure (h : IsMobNbhd ϕ σ W V) : IsCompact (ϕ '' closure V) :=
  h.isBounded_V.isCompact_closure.image_of_continuousOn
    (h.contDiffOn_map.continuousOn.mono h.closure_subset)

/-- a left inverse on `W` exists (`Function.invFunOn`) -/
theorem exists_leftInverse (h : IsMobNbhd ϕ σ W V) : ∃ ψ : Rd d → Rd d, ∀ x ∈ W, ψ (ϕ x) = x :=
  ⟨Function.invFunOn ϕ W, fun _ hx => h.injOn.leftInvOn_invFunOn hx⟩

/-- **Smoothness of a left inverse** on `ϕ '' W` (inverse function theorem, `C^∞` case). -/
theorem contDiffOn_leftInverse (h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d}
    (hψ : ∀ x ∈ W, ψ (ϕ x) = x) : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (ϕ '' W) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨E, hE⟩ := h.exists_fderiv_equiv hx
  have hf := h.contDiffAt hx
  have hf' : HasFDerivAt ϕ (E : Rd d →L[ℝ] Rd d) x := by rw [hE]; exact h.hasFDerivAt hx
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hloc := hf.to_localInverse hf' hn
  have hg : ∀ᶠ x' in 𝓝 x, ψ (ϕ x') = x' :=
    Filter.mem_of_superset (h.isOpen_W.mem_nhds hx) fun x' hx' => hψ x' hx'
  have huniq := (hf.hasStrictFDerivAt' hf' hn).localInverse_unique hg
  exact (hloc.congr_of_eventuallyEq huniq).contDiffWithinAt

/-- **The inverse map is in the class** with `σ_ψ = 1/σ∘ψ` on the image (SV-C §L; [C] (3.2) is symmetric in `ϕ ↔ ψ`):
for any left inverse `ψ` of `ϕ` on `W`, `IsMobNbhd ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V)`. -/
theorem inverse (h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x) :
    IsMobNbhd ψ (fun y => (σ (ψ y))⁻¹) (ϕ '' W) (ϕ '' V) where
  isOpen_W := h.isOpen_image h.isOpen_W subset_rfl
  isOpen_V := h.isOpen_image h.isOpen_V (subset_closure.trans h.closure_subset)
  isBounded_V := h.isCompact_image_closure.isBounded.subset (image_mono subset_closure)
  closure_subset :=
    (closure_minimal (image_mono subset_closure) h.isCompact_image_closure.isClosed).trans
      (image_mono h.closure_subset)
  contDiffOn_map := h.contDiffOn_leftInverse hψ
  contDiffOn_scale := by
    have hmaps : MapsTo ψ (ϕ '' W) W := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hψ x hx]; exact hx
    refine (h.contDiffOn_scale.comp (h.contDiffOn_leftInverse hψ) hmaps).inv ?_
    intro y hy
    exact (h.scale_pos _ (hmaps hy)).ne'
  scale_pos := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hψ x hx]
    exact inv_pos.2 (h.scale_pos x hx)
  dist_sq := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hψ x hx, hψ y hy, h.dist_sq x hx y hy]
    have := h.scale_pos x hx
    have := h.scale_pos y hy
    field_simp

/-- the left inverse maps `ϕ '' V` back onto `V` -/
theorem image_leftInverse (h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x) :
    ψ '' (ϕ '' V) = V := by
  rw [image_image]
  conv_rhs => rw [← image_id V]
  exact image_congr fun x hx => hψ x (h.closure_subset (subset_closure hx))

/-- the left inverse is also a right inverse on `ϕ '' W` -/
theorem leftInverse_rightInv (_h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    {y : Rd d} (hy : y ∈ ϕ '' W) : ϕ (ψ y) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hψ x hx]

/-- **Derivative of the inverse**: for a left inverse `ψ` on `W` and `x ∈ W`, `ψ` is strictly differentiable at `ϕ x`
with derivative `E⁻¹`, where `E` is `Dϕ(x)` as a continuous linear equivalence. -/
theorem hasStrictFDerivAt_leftInverse (h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    {x : Rd d} (hx : x ∈ W) {E : Rd d ≃L[ℝ] Rd d} (hE : (E : Rd d →L[ℝ] Rd d) = fderiv ℝ ϕ x) :
    HasStrictFDerivAt ψ (E.symm : Rd d →L[ℝ] Rd d) (ϕ x) := by
  have hs : HasStrictFDerivAt ϕ (E : Rd d →L[ℝ] Rd d) x := by rw [hE]; exact h.hasStrictFDerivAt hx
  exact hs.to_local_left_inverse
    (Filter.mem_of_superset (h.isOpen_W.mem_nhds hx) fun x' hx' => hψ x' hx')

/-- `Dψ(ϕ x) ∘ Dϕ(x) = id` -/
theorem fderiv_leftInverse_apply (h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    {x : Rd d} (hx : x ∈ W) (v : Rd d) : fderiv ℝ ψ (ϕ x) (fderiv ℝ ϕ x v) = v := by
  obtain ⟨E, hE⟩ := h.exists_fderiv_equiv hx
  rw [(h.hasStrictFDerivAt_leftInverse hψ hx hE).hasFDerivAt.fderiv, ← hE]
  simp

/-- `Dϕ(x) ∘ Dψ(ϕ x) = id` -/
theorem fderiv_apply_fderiv_leftInverse (h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d}
    (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {x : Rd d} (hx : x ∈ W) (w : Rd d) :
    fderiv ℝ ϕ x (fderiv ℝ ψ (ϕ x) w) = w := by
  obtain ⟨E, hE⟩ := h.exists_fderiv_equiv hx
  rw [(h.hasStrictFDerivAt_leftInverse hψ hx hE).hasFDerivAt.fderiv, ← hE]
  simp

end IsMobNbhd

/-! ## Zooms ([C] (3.13)) -/

/-- **The zoom of `ϕ` at `z` and scale `r`** ([C] (3.13), p. 10): `ϕ_{z,r}(u) = r⁻¹ (ϕ(z + r u) − ϕ z)`. -/
def mobZoom (ϕ : Rd d → Rd d) (z : Rd d) (r : ℝ) (u : Rd d) : Rd d := r⁻¹ • (ϕ (z + r • u) - ϕ z)

namespace IsMobNbhd

/-- **The zoom limit** ([C] p. 10 after (3.13)): along any `zs → z ∈ W` and `rs → 0` with `rs ≠ 0`, the zooms
`ϕ_{zs i, rs i}` converge to `Dϕ(z)` uniformly on every bounded set. Only the strict differentiability of `ϕ` at `z` is
used. -/
theorem tendstoUniformlyOn_mobZoom (h : IsMobNbhd ϕ σ W V) {z : Rd d} (hz : z ∈ W) {ι : Type*} {l : Filter ι}
    {zs : ι → Rd d} {rs : ι → ℝ} (hzs : Tendsto zs l (𝓝 z)) (hrs : Tendsto rs l (𝓝[≠] 0))
    {K : Set (Rd d)} (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn (fun i => mobZoom ϕ (zs i) (rs i)) (fderiv ℝ ϕ z) l K := by
  set L := fderiv ℝ ϕ z
  obtain ⟨M, hM0, hKM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ K, ‖u‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.exists_norm_le
    exact ⟨max M 1, by positivity, fun u hu => (hM u hu).trans (le_max_left _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set c : ℝ := ε / (2 * M)
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hδb⟩ :=
    Metric.eventually_nhds_iff.1 ((h.hasStrictFDerivAt hz).isLittleO.bound hc)
  have hr0 : ∀ᶠ i in l, rs i ≠ 0 := hrs (self_mem_nhdsWithin)
  have hr1 : ∀ᶠ i in l, |rs i| < δ / (2 * M) := by
    have : Tendsto rs l (𝓝 0) := hrs.mono_right nhdsWithin_le_nhds
    have := this (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < δ / (2 * M)))
    filter_upwards [this] with i hi
    simpa [Real.dist_eq] using hi
  have hz1 : ∀ᶠ i in l, dist (zs i) z < δ / 2 := hzs (Metric.ball_mem_nhds z (by positivity))
  filter_upwards [hr0, hr1, hz1] with i hi0 hi1 hi2 u hu
  set r := rs i
  have hrpos : 0 < |r| := abs_pos.2 hi0
  have hu' := hKM u hu
  have hp : dist (zs i + r • u, zs i) (z, z) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by linarith⟩
    calc dist (zs i + r • u) z ≤ dist (zs i + r • u) (zs i) + dist (zs i) z := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by
          refine add_lt_add_of_le_of_lt ?_ hi2
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          calc |r| * ‖u‖ ≤ (δ / (2 * M)) * M := mul_le_mul hi1.le hu' (norm_nonneg _) (by positivity)
            _ = δ / 2 := by field_simp
      _ = δ := by ring
  have hb := hδb hp
  simp only [add_sub_cancel_left] at hb
  rw [dist_eq_norm, mobZoom]
  have hrw : L u - r⁻¹ • (ϕ (zs i + r • u) - ϕ (zs i)) =
      -(r⁻¹ • (ϕ (zs i + r • u) - ϕ (zs i) - L (r • u))) := by
    rw [map_smul]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hi0, one_smul]
    abel
  rw [hrw, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs]
  calc |r|⁻¹ * ‖ϕ (zs i + r • u) - ϕ (zs i) - L (r • u)‖ ≤ |r|⁻¹ * (c * ‖r • u‖) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]; field_simp
    _ ≤ c * M := mul_le_mul_of_nonneg_left hu' hc.le
    _ = ε / 2 := by simp only [c]; field_simp
    _ < ε := by linarith

/-- **The zoom limit is a similarity** ([C] p. 10: "`ϕ_{z,r} → Dϕ(z)`, a similarity"): there is `O ∈ O(d)` such that the
zooms converge to `u ↦ σ(z) • O u` uniformly on bounded sets, along any `zs → z`, `rs → 0`, `rs ≠ 0`. -/
theorem zoom_limit_similarity (h : IsMobNbhd ϕ σ W V) {z : Rd d} (hz : z ∈ W) :
    ∃ O : Rd d ≃ₗᵢ[ℝ] Rd d, ∀ {ι : Type*} {l : Filter ι} {zs : ι → Rd d} {rs : ι → ℝ},
      Tendsto zs l (𝓝 z) → Tendsto rs l (𝓝[≠] 0) → ∀ {K : Set (Rd d)}, Bornology.IsBounded K →
        TendstoUniformlyOn (fun i => mobZoom ϕ (zs i) (rs i)) (fun u => σ z • O u) l K := by
  obtain ⟨O, hO⟩ := h.exists_linearIsometryEquiv hz
  refine ⟨O, ?_⟩
  intro ι l zs rs hzs hrs K hK
  have hfun : (fun u => σ z • O u) = ⇑(σ z • O.toLinearIsometry.toContinuousLinearMap) := by
    ext1 u; rfl
  rw [hfun, ← hO]
  exact h.tendstoUniformlyOn_mobZoom hz hzs hrs hK

/-- locally uniform form of the zoom limit (all of `ℝ^d`) -/
theorem tendstoLocallyUniformly_mobZoom (h : IsMobNbhd ϕ σ W V) {z : Rd d} (hz : z ∈ W) {ι : Type*}
    {l : Filter ι} {zs : ι → Rd d} {rs : ι → ℝ} (hzs : Tendsto zs l (𝓝 z)) (hrs : Tendsto rs l (𝓝[≠] 0)) :
    TendstoLocallyUniformly (fun i => mobZoom ϕ (zs i) (rs i)) (fderiv ℝ ϕ z) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  exact h.tendstoUniformlyOn_mobZoom hz hzs hrs hK.isBounded

/-- the zoom of `ϕ` at `z` is the conjugate of `ϕ` by the affine map `u ↦ z + r u` -/
theorem mobZoom_eq (z : Rd d) (r : ℝ) (u : Rd d) :
    mobZoom ϕ z r u = r⁻¹ • (ϕ (z + r • u) - ϕ z) := rfl

/-- **Zooms stay in the class** ([C] (3.13); used by C5 `IsMobCoupling.zoom`): for `r ≠ 0`, the zoom `ϕ_{z,r}` is in
the class on the zoomed sets `{u | z + r u ∈ W}`, `{u | z + r u ∈ V}`, with scale `u ↦ σ(z + r u)`. -/
theorem zoom (h : IsMobNbhd ϕ σ W V) (z : Rd d) {r : ℝ} (hr : r ≠ 0) :
    IsMobNbhd (mobZoom ϕ z r) (fun u => σ (z + r • u)) ((fun u => z + r • u) ⁻¹' W)
      ((fun u => z + r • u) ⁻¹' V) := by
  let A : Rd d ≃ₜ Rd d := (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft z)
  have hA : ∀ u, A u = z + r • u := fun _ => rfl
  have hAfun : (fun u => z + r • u) = ⇑A := funext fun u => (hA u).symm
  have hAd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : Rd d => z + r • u) :=
    contDiff_const.add (contDiff_id.const_smul r)
  have hmaps : MapsTo (fun u => z + r • u) ((fun u => z + r • u) ⁻¹' W) W := fun _ hu => hu
  refine
    { isOpen_W := h.isOpen_W.preimage hAd.continuous
      isOpen_V := h.isOpen_V.preimage hAd.continuous
      isBounded_V := ?_
      closure_subset := ?_
      contDiffOn_map := ?_
      contDiffOn_scale := h.contDiffOn_scale.comp hAd.contDiffOn hmaps
      scale_pos := fun u hu => h.scale_pos _ hu
      dist_sq := ?_ }
  · obtain ⟨R, hR⟩ := h.isBounded_V.exists_norm_le
    rw [isBounded_iff_forall_norm_le]
    refine ⟨|r|⁻¹ * (R + ‖z‖), fun u hu => ?_⟩
    have h1 := hR _ hu
    have h2 : ‖r • u‖ ≤ ‖z + r • u‖ + ‖z‖ := by
      calc ‖r • u‖ = ‖(z + r • u) - z‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖z + r • u‖ + ‖z‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h2
    have hr' : 0 < |r| := abs_pos.2 hr
    rw [le_inv_mul_iff₀ hr']
    linarith
  · rw [hAfun, ← A.preimage_closure]
    exact preimage_mono h.closure_subset
  · have : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ϕ (z + r • u)) ((fun u => z + r • u) ⁻¹' W) :=
      h.contDiffOn_map.comp hAd.contDiffOn hmaps
    exact (this.sub contDiffOn_const).const_smul r⁻¹
  · intro u hu v hv
    have hd := h.dist_sq _ hu _ hv
    simp only [mobZoom]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, mul_pow, hd,
      show z + r • u - (z + r • v) = r • (u - v) by rw [add_sub_add_left_eq_sub, smul_sub],
      norm_smul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inv_pow]
    field_simp

/-- **Inverse zooms are right inverses**: with `ψ` a left inverse of `ϕ` on `W`, `ψ_{ϕ z, r}` is a right inverse of
`ϕ_{z,r}` at every `w` with `ϕ z + r w ∈ ϕ '' W` (the zoomed image domain). -/
theorem mobZoom_mobZoom_leftInverse (_h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x)
    {z : Rd d} (hz : z ∈ W) {r : ℝ} (hr : r ≠ 0) {w : Rd d} (hw : ϕ z + r • w ∈ ϕ '' W) :
    mobZoom ϕ z r (mobZoom ψ (ϕ z) r w) = w := by
  obtain ⟨y, hy, hyw⟩ := hw
  have h1 : ψ (ϕ z + r • w) = y := by rw [← hyw, hψ y hy]
  simp only [mobZoom, hψ z hz, h1, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel, hyw,
    add_sub_cancel_left, inv_mul_cancel₀ hr]

/-- **Inverse zooms converge to the inverse similarity**: along `zs → z ∈ W`, `rs → 0` (`rs ≠ 0`), the zooms
`ψ_{ϕ(zs i), rs i}` of a left inverse converge locally uniformly to `Dϕ(z)⁻¹` (with C8's `internal_limsup_le`, this
gives its `hinv`/`hφ` hypotheses for `S = Dϕ(z)`). -/
theorem tendstoLocallyUniformly_mobZoom_leftInverse (h : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d}
    (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {z : Rd d} (hz : z ∈ W) {E : Rd d ≃L[ℝ] Rd d}
    (hE : (E : Rd d →L[ℝ] Rd d) = fderiv ℝ ϕ z) {ι : Type*} {l : Filter ι} {zs : ι → Rd d} {rs : ι → ℝ}
    (hzs : Tendsto zs l (𝓝 z)) (hrs : Tendsto rs l (𝓝[≠] 0)) :
    TendstoLocallyUniformly (fun i => mobZoom ψ (ϕ (zs i)) (rs i)) E.symm l := by
  have hcont : Tendsto (fun i => ϕ (zs i)) l (𝓝 (ϕ z)) :=
    ((h.contDiffAt hz).continuousAt.tendsto).comp hzs
  have := (h.inverse hψ).tendstoLocallyUniformly_mobZoom (mem_image_of_mem ϕ hz) hcont hrs
  rwa [(h.hasStrictFDerivAt_leftInverse hψ hz hE).hasFDerivAt.fderiv] at this

/-- **The zoomed scale converges to a constant**: along `zs → z ∈ W`, `rs → 0`, the scales `u ↦ σ(zs i + rs i u)` of the
zooms (`IsMobNbhd.zoom`) converge to `σ(z)` uniformly on bounded sets. With `tendstoUniformlyOn_mobZoom` this is the
convergence of zooms that [C] Cor 3.5 (p. 10) and Lemma 3.1 use (the test pullback `1_W σ^d (g∘ϕ)` of each zoom). -/
theorem tendstoUniformlyOn_zoomScale (h : IsMobNbhd ϕ σ W V) {z : Rd d} (hz : z ∈ W) {ι : Type*}
    {l : Filter ι} {zs : ι → Rd d} {rs : ι → ℝ} (hzs : Tendsto zs l (𝓝 z)) (hrs : Tendsto rs l (𝓝 0))
    {K : Set (Rd d)} (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn (fun i u => σ (zs i + rs i • u)) (fun _ => σ z) l K := by
  obtain ⟨M, hM0, hKM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ K, ‖u‖ ≤ M := by
    obtain ⟨M, hM⟩ := hK.exists_norm_le
    exact ⟨max M 1, by positivity, fun u hu => (hM u hu).trans (le_max_left _ _)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 (h.continuousAt_scale hz) ε hε
  have hr1 : ∀ᶠ i in l, |rs i| < δ / (2 * M) := by
    have := hrs (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < δ / (2 * M)))
    filter_upwards [this] with i hi
    simpa [Real.dist_eq] using hi
  have hz1 : ∀ᶠ i in l, dist (zs i) z < δ / 2 := hzs (Metric.ball_mem_nhds z (by positivity))
  filter_upwards [hr1, hz1] with i hi1 hi2 u hu
  rw [dist_comm]
  apply hδb
  calc dist (zs i + rs i • u) z ≤ dist (zs i + rs i • u) (zs i) + dist (zs i) z := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := by
        refine add_lt_add_of_le_of_lt ?_ hi2
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc |rs i| * ‖u‖ ≤ (δ / (2 * M)) * M := mul_le_mul hi1.le (hKM u hu) (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp
    _ = δ := by ring

end IsMobNbhd

end SmallParameterAllDim.Mob
