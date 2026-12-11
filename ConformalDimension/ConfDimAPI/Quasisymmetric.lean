import ConformalDimension.ConfDimAPI.Distortion
import ConformalDimension.Frozen.MetricOnPt
import ConformalDimension.Frozen.MetricOnInstMetricSpace
import ConformalDimension.Frozen.IsQuasisymmetric
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Quasisymmetric maps (blueprint D, Lemmas 1.5 and 1.7)

API for the frozen `ConformalDimension.IsQuasisymmetric` ([CD] l. 46–50):

* **Lemma 1.5**: surjective isometries are quasisymmetric (`η = id`), in particular the identity
  (`isQuasisymmetric_id`) and the identity onto the metric of `X` itself (`MetricOn.ofDist`,
  `isQuasisymmetric_ofDist_pt`);
* **Lemma 1.7(a)**: composition (`IsQuasisymmetric.comp`, distortion `η₂ ∘ η₁`) and inverse
  (`IsQuasisymmetric.of_leftInverse`, distortion `t ↦ 1/η⁻¹(1/t)`);
* **Lemma 1.7(b)**: surjective bi-Lipschitz maps are quasisymmetric (distortion `t ↦ max(K₁K₂, 1) t`);
* the interface used by part A (PA-5): a homeomorphism with the real ratio bound
  `dist(f x, f y)/dist(f x, f z) ≤ C · max(t^α, t^β)`, `t = dist(x, y)/dist(x, z)`, is quasisymmetric
  (`isQuasisymmetric_of_dist_div_le`);
* pulling back a metric along an injective map (`MetricOn.comap`), used for the invariance of `confDim`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped NNReal

namespace ConformalDimension

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-! ### Basic projections -/

/-- `0 < nndist x y` for `x ≠ y` in a metric space. -/
theorem nndist_pos_of_ne {W : Type*} [MetricSpace W] {x y : W} (h : x ≠ y) : 0 < nndist x y := by
  rw [← NNReal.coe_pos, coe_nndist]
  exact dist_pos.2 h

theorem IsQuasisymmetric.isHomeomorph {f : X → Y} (hf : IsQuasisymmetric f) : IsHomeomorph f := hf.1

theorem IsQuasisymmetric.injective {f : X → Y} (hf : IsQuasisymmetric f) : Function.Injective f :=
  hf.1.injective

theorem IsQuasisymmetric.surjective {f : X → Y} (hf : IsQuasisymmetric f) : Function.Surjective f :=
  hf.1.surjective

theorem IsQuasisymmetric.continuous {f : X → Y} (hf : IsQuasisymmetric f) : Continuous f := hf.1.continuous

/-- Quasisymmetry from a real ratio bound by a monotone distortion. -/
theorem isQuasisymmetric_of_le {f : X → Y} (hf : IsHomeomorph f) (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : Monotone η)
    (h : ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
      dist (f x) (f y) / dist (f x) (f z) ≤ (η (nndist x y / nndist x z) : ℝ)) :
    IsQuasisymmetric f :=
  ⟨hf, η, hη, fun x y z hxy hxz hyz => by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, coe_nndist, coe_nndist]
    exact h x y z hxy hxz hyz⟩

/-! ### Lemma 1.5: isometries and the identity -/

/-- **Lemma 1.5 (isometries).** A surjective isometry is quasisymmetric, with `η = id`. -/
theorem isQuasisymmetric_of_isometry {f : X → Y} (hf : Isometry f) (hs : Function.Surjective f) :
    IsQuasisymmetric f := by
  refine ⟨(hf.isEmbedding.toHomeomorphOfSurjective hs).isHomeomorph, Homeomorph.refl _, monotone_id,
    fun x y z _ _ _ => ?_⟩
  rw [hf.nndist_eq, hf.nndist_eq]
  exact le_rfl

/-- **Lemma 1.5.** The identity of a metric space is quasisymmetric. -/
theorem isQuasisymmetric_id : IsQuasisymmetric (id : X → X) :=
  isQuasisymmetric_of_isometry isometry_id Function.surjective_id

/-- The metric of a metric space `X`, as a `MetricOn X` (blueprint D, Lemma 1.5: "δ = dist_X"). -/
def MetricOn.ofDist (X : Type*) [MetricSpace X] : MetricOn X where
  toFun := dist
  self_eq_zero := dist_self
  eq_of_eq_zero _ _ h := dist_eq_zero.1 h
  symm := dist_comm
  triangle := dist_triangle

theorem MetricOn.ofDist_toFun (X : Type*) [MetricSpace X] : (MetricOn.ofDist X).toFun = dist := rfl

/-- The identity `X → (X, dist_X)` is an isometry. -/
theorem isometry_ofDist_pt : Isometry (MetricOn.ofDist X).pt := Isometry.of_dist_eq fun _ _ => rfl

theorem surjective_pt {X : Type*} (δ : MetricOn X) : Function.Surjective δ.pt := fun y => ⟨y, rfl⟩

theorem injective_pt {X : Type*} (δ : MetricOn X) : Function.Injective δ.pt := fun _ _ h => h

/-- **Lemma 1.5.** The identity `X → (X, dist_X)` is quasisymmetric (`η = id`). -/
theorem isQuasisymmetric_ofDist_pt : IsQuasisymmetric (MetricOn.ofDist X).pt :=
  isQuasisymmetric_of_isometry isometry_ofDist_pt (surjective_pt _)

/-! ### Lemma 1.7(a): composition and inverse -/

/-- **Lemma 1.7(a) (composition).** If `f` is `η₁`-quasisymmetric and `g` is `η₂`-quasisymmetric then `g ∘ f` is
`η₂ ∘ η₁`-quasisymmetric. -/
theorem IsQuasisymmetric.comp {g : Y → Z} {f : X → Y} (hg : IsQuasisymmetric g) (hf : IsQuasisymmetric f) :
    IsQuasisymmetric (g ∘ f) := by
  obtain ⟨hgh, η₂, hη₂, hg'⟩ := hg
  obtain ⟨hfh, η₁, hη₁, hf'⟩ := hf
  refine ⟨hgh.comp hfh, η₁.trans η₂, hη₂.comp hη₁, fun x y z hxy hxz hyz => ?_⟩
  have hi := hfh.injective
  calc nndist (g (f x)) (g (f y)) / nndist (g (f x)) (g (f z))
      ≤ η₂ (nndist (f x) (f y) / nndist (f x) (f z)) := hg' _ _ _ (hi.ne hxy) (hi.ne hxz) (hi.ne hyz)
    _ ≤ η₂ (η₁ (nndist x y / nndist x z)) := hη₂ (hf' x y z hxy hxz hyz)

/-- **Lemma 1.7(a) (inverse).** If `f` is `η`-quasisymmetric and `g` is a left inverse of `f` (hence its inverse,
`f` being bijective), then `g` is quasisymmetric, with distortion `t ↦ 1/η⁻¹(1/t)` (`invDistortion`). -/
theorem IsQuasisymmetric.of_leftInverse {f : X → Y} {g : Y → X} (hf : IsQuasisymmetric f)
    (hgf : Function.LeftInverse g f) : IsQuasisymmetric g := by
  obtain ⟨hfh, η, hη, hf'⟩ := hf
  have hfg : Function.RightInverse g f := hgf.rightInverse_of_surjective hfh.surjective
  have hgi : Function.Injective g := hfg.injective
  have hgeq : g = (hfh.homeomorph f).symm := by
    funext y
    obtain ⟨x, rfl⟩ := hfh.surjective y
    rw [hgf x]
    exact ((hfh.homeomorph f).symm_apply_apply x).symm
  have hgh : IsHomeomorph g := hgeq ▸ (hfh.homeomorph f).symm.isHomeomorph
  refine ⟨hgh, invDistortion η hη, monotone_invDistortion η hη, fun x y z hxy hxz hyz => ?_⟩
  -- the quasisymmetry of `f` at the triple `(g x, g z, g y)`
  have h1 := hf' (g x) (g z) (g y) (hgi.ne hxz) (hgi.ne hxy) (hgi.ne hyz.symm)
  rw [hfg x, hfg y, hfg z] at h1
  set u := nndist (g x) (g y) / nndist (g x) (g z) with hu
  set t := nndist x y / nndist x z with ht
  have hu0 : 0 < u := div_pos (nndist_pos_of_ne (hgi.ne hxy)) (nndist_pos_of_ne (hgi.ne hxz))
  have ht0 : 0 < t := div_pos (nndist_pos_of_ne hxy) (nndist_pos_of_ne hxz)
  have hti : t⁻¹ = nndist x z / nndist x y := by rw [ht, inv_div]
  have hui : u⁻¹ = nndist (g x) (g z) / nndist (g x) (g y) := by rw [hu, inv_div]
  rw [← hti, ← hui] at h1
  -- `η⁻¹(1/t) ≤ 1/u`
  have h2 : η.symm t⁻¹ ≤ u⁻¹ := by
    have := monotone_symm_of_monotone hη h1
    rwa [Homeomorph.symm_apply_apply] at this
  have h3 : 0 < η.symm t⁻¹ := pos_of_monotone (η := η.symm) (monotone_symm_of_monotone hη) (inv_pos.2 ht0)
  rw [invDistortion_apply]
  exact (le_inv_comm₀ h3 hu0).1 h2

/-! ### Lemma 1.7(b): bi-Lipschitz maps -/

/-- **Lemma 1.7(b).** A surjective map `f` with `K₂⁻¹ d(x, y) ≤ d(f x, f y) ≤ K₁ d(x, y)` is quasisymmetric, with
distortion `t ↦ max(K₁ K₂, 1) · t`. -/
theorem isQuasisymmetric_of_lipschitzWith_antilipschitzWith {f : X → Y} {K₁ K₂ : ℝ≥0}
    (h₁ : LipschitzWith K₁ f) (h₂ : AntilipschitzWith K₂ f) (hs : Function.Surjective f) :
    IsQuasisymmetric f := by
  have hemb := (h₂.isUniformEmbedding h₁.uniformContinuous).isEmbedding
  have hc : max (K₁ * K₂) 1 ≠ 0 := (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  refine ⟨(hemb.toHomeomorphOfSurjective hs).isHomeomorph, linearDistortion _ hc,
    monotone_linearDistortion _ hc, fun x y z _ hxz _ => ?_⟩
  have hfxz : 0 < nndist (f x) (f z) := nndist_pos_of_ne (h₂.injective.ne hxz)
  have hxz' : 0 < nndist x z := nndist_pos_of_ne hxz
  rw [linearDistortion_apply, div_le_iff₀ hfxz]
  calc nndist (f x) (f y) ≤ K₁ * nndist x y := h₁.nndist_le x y
    _ = K₁ * ((nndist x y / nndist x z) * nndist x z) := by rw [div_mul_cancel₀ _ hxz'.ne']
    _ ≤ K₁ * ((nndist x y / nndist x z) * (K₂ * nndist (f x) (f z))) := by
        gcongr
        exact h₂.le_mul_nndist x z
    _ = K₁ * K₂ * (nndist x y / nndist x z) * nndist (f x) (f z) := by ring
    _ ≤ max (K₁ * K₂) 1 * (nndist x y / nndist x z) * nndist (f x) (f z) := by
        gcongr
        exact le_max_left _ _

/-- **Lemma 1.7(b) for two metrics on one set.** If `δ' ≤ K δ` and `δ ≤ K δ'`, the identity `(X, δ) → (X, δ')` is
quasisymmetric. -/
theorem MetricOn.isQuasisymmetric_id_of_le_mul {W : Type*} (δ δ' : MetricOn W) {K : ℝ}
    (h₁ : ∀ x y, δ'.toFun x y ≤ K * δ.toFun x y) (h₂ : ∀ x y, δ.toFun x y ≤ K * δ'.toFun x y) :
    IsQuasisymmetric (fun x : δ.Space => (δ'.pt x : δ'.Space)) :=
  isQuasisymmetric_of_lipschitzWith_antilipschitzWith (K₁ := K.toNNReal) (K₂ := K.toNNReal)
    (LipschitzWith.of_dist_le_mul fun x y => (h₁ x y).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (dist_nonneg (x := x) (y := y))))
    (AntilipschitzWith.of_le_mul_dist fun x y => (h₂ x y).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K)
        (dist_nonneg (x := (δ'.pt x : δ'.Space)) (y := δ'.pt y))))
    (fun y => ⟨y, rfl⟩)

/-! ### Real power bounds (interface for part A) -/

/-- A homeomorphism satisfying, for all pairwise distinct `x, y, z`, the real bound
`d(f x, f y)/d(f x, f z) ≤ C · max(t^α, t^β)` with `t = d(x, y)/d(x, z)`, `C, α, β > 0`, is quasisymmetric
(distortion `powDistortion`, Lemma 1.6). -/
theorem isQuasisymmetric_of_dist_div_le {f : X → Y} (hf : IsHomeomorph f) {C α β : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hβ : 0 < β)
    (h : ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z →
      dist (f x) (f y) / dist (f x) (f z) ≤ C * max ((dist x y / dist x z) ^ α) ((dist x y / dist x z) ^ β)) :
    IsQuasisymmetric f := by
  refine isQuasisymmetric_of_le hf (powDistortion C.toNNReal α β (Real.toNNReal_pos.2 hC) hα hβ)
    (monotone_powDistortion _ _ _ _ _ _) fun x y z hxy hxz hyz => ?_
  rw [coe_powDistortion, Real.coe_toNNReal C hC.le, NNReal.coe_div, coe_nndist, coe_nndist]
  exact h x y z hxy hxz hyz

/-! ### Pulling back a metric -/

/-- The pull-back `δ(e ·, e ·)` of a metric `δ` on `Y` along an injective map `e : X → Y`. -/
def MetricOn.comap {X Y : Type*} (δ : MetricOn Y) (e : X → Y) (he : Function.Injective e) : MetricOn X where
  toFun x x' := δ.toFun (e x) (e x')
  self_eq_zero x := δ.self_eq_zero (e x)
  eq_of_eq_zero _ _ h := he (δ.eq_of_eq_zero _ _ h)
  symm _ _ := δ.symm _ _
  triangle _ _ _ := δ.triangle _ _ _

theorem MetricOn.comap_toFun {X Y : Type*} (δ : MetricOn Y) (e : X → Y) (he : Function.Injective e) (x x' : X) :
    (δ.comap e he).toFun x x' = δ.toFun (e x) (e x') := rfl

/-- `e : (X, δ ∘ e) → (Y, δ)` is an isometry. -/
theorem isometry_comap {X Y : Type*} (δ : MetricOn Y) (e : X → Y) (he : Function.Injective e) :
    Isometry (fun x : (δ.comap e he).Space => δ.pt (e x)) :=
  Isometry.of_dist_eq fun _ _ => rfl

end ConformalDimension
