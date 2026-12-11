import ConformalDimension.ConfDimAPI.Quasisymmetric
import ConformalDimension.Frozen.ConfDim
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The ordinary conformal dimension: bounds and invariance (blueprint D, Lemmas 1.5, 1.8, 1.9)

For the frozen `ConformalDimension.confDim` ([CD] (1.1)):

* `confDim_le_dimH_of_isQuasisymmetric` (the infimum), `le_confDim_iff`;
* **Lemma 1.5**: `confDim X ≤ dim_H X` (`confDim_le_dimH`);
* **Lemma 1.8**: `confDim` is invariant under quasisymmetric homeomorphisms (`confDim_eq_of_isQuasisymmetric`), hence
  (a) under surjective isometries (`confDim_eq_of_isometry`, `confDim_congr`), (b) under similarities
  `d(e x, e y) = c d(x, y)` (`confDim_eq_of_dist_eq_mul`), (c) under surjective bi-Lipschitz maps
  (`confDim_eq_of_lipschitzWith_antilipschitzWith`);
* **Lemma 1.9**: if `id : X → (X, δ)` is quasisymmetric and `H^p_δ(X) = 0` then `confDim X ≤ p`
  (`confDim_le_of_hausdorffMeasure_eq_zero`).

Proof of the invariance (blueprint D, Lemma 1.8): for a metric `δ` on `Y` admissible for `Y`, the pull-back
`δ' = δ(e ·, e ·)` on `X` makes `e : (X, δ') → (Y, δ)` a surjective isometry `E`; the identity `X → (X, δ')` is
`E⁻¹ ∘ id_{(Y,δ)} ∘ e`, quasisymmetric by Lemma 1.7, and `dim_H (X, δ') = dim_H (Y, δ)`; so `confDim X ≤ confDim Y`.
The reverse inequality uses the inverse of `e` (Lemma 1.7(a), inverse).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-! ### The infimum -/

/-- Every admissible metric bounds `confDim` from above. -/
theorem confDim_le_dimH_of_isQuasisymmetric (δ : MetricOn X) (hδ : IsQuasisymmetric δ.pt) :
    confDim X ≤ dimH (univ : Set δ.Space) :=
  iInf₂_le δ hδ

/-- Lower bounds for `confDim`: `a ≤ confDim X` iff `a ≤ dim_H (X, δ)` for every admissible `δ`. -/
theorem le_confDim_iff {a : ℝ≥0∞} :
    a ≤ confDim X ↔ ∀ δ : MetricOn X, IsQuasisymmetric δ.pt → a ≤ dimH (univ : Set δ.Space) :=
  le_iInf₂_iff

/-- Surjective isometries preserve the Hausdorff dimension of the whole space. -/
theorem dimH_univ_eq_of_isometry {f : X → Y} (hf : Isometry f) (hs : Function.Surjective f) :
    dimH (univ : Set X) = dimH (univ : Set Y) := by
  rw [← hf.dimH_image, image_univ_of_surjective hs]

/-- **Lemma 1.5.** `Cdim X ≤ dim_H X` (the identity onto the metric of `X` is admissible). -/
theorem confDim_le_dimH : confDim X ≤ dimH (univ : Set X) :=
  (confDim_le_dimH_of_isQuasisymmetric _ isQuasisymmetric_ofDist_pt).trans_eq
    (dimH_univ_eq_of_isometry isometry_ofDist_pt (surjective_pt _)).symm

/-! ### Lemma 1.8: invariance -/

/-- **Lemma 1.8 (one inequality).** If `e : X → Y` is quasisymmetric then `confDim X ≤ confDim Y`. -/
theorem confDim_le_of_isQuasisymmetric {e : X → Y} (he : IsQuasisymmetric e) : confDim X ≤ confDim Y := by
  refine le_iInf₂ fun δ hδ => ?_
  set δ' : MetricOn X := δ.comap e he.injective with hδ'
  set E : δ'.Space → δ.Space := fun x => δ.pt (e x) with hEdef
  have hE : Isometry E := isometry_comap δ e he.injective
  have hEs : Function.Surjective E := fun y => by
    obtain ⟨x, hx⟩ := he.surjective y
    exact ⟨x, hx⟩
  have hEb : Function.Bijective E := ⟨hE.injective, hEs⟩
  set g : δ.Space → δ'.Space := Function.surjInv hEs with hg
  have hgE : Function.LeftInverse g E := Function.leftInverse_surjInv hEb
  have hgQ : IsQuasisymmetric g := (isQuasisymmetric_of_isometry hE hEs).of_leftInverse hgE
  have hpt : δ'.pt = g ∘ (δ.pt ∘ e) := by
    funext x
    exact (hgE x).symm
  have hQ : IsQuasisymmetric δ'.pt := hpt ▸ hgQ.comp (hδ.comp he)
  calc confDim X ≤ dimH (univ : Set δ'.Space) := confDim_le_dimH_of_isQuasisymmetric δ' hQ
    _ = dimH (univ : Set δ.Space) := dimH_univ_eq_of_isometry hE hEs

/-- **Lemma 1.8.** The conformal dimension is invariant under quasisymmetric homeomorphisms. -/
theorem confDim_eq_of_isQuasisymmetric {e : X → Y} (he : IsQuasisymmetric e) : confDim X = confDim Y :=
  le_antisymm (confDim_le_of_isQuasisymmetric he)
    (confDim_le_of_isQuasisymmetric (he.of_leftInverse (Function.leftInverse_surjInv he.isHomeomorph.bijective)))

/-- **Lemma 1.8(a).** The conformal dimension is invariant under surjective isometries. -/
theorem confDim_eq_of_isometry {e : X → Y} (he : Isometry e) (hs : Function.Surjective e) :
    confDim X = confDim Y :=
  confDim_eq_of_isQuasisymmetric (isQuasisymmetric_of_isometry he hs)

/-- **Lemma 1.8(a)**, bundled: isometric metric spaces have the same conformal dimension. -/
theorem confDim_congr (e : X ≃ᵢ Y) : confDim X = confDim Y :=
  confDim_eq_of_isometry e.isometry e.surjective

/-- **Lemma 1.8(c).** The conformal dimension is invariant under surjective bi-Lipschitz maps. -/
theorem confDim_eq_of_lipschitzWith_antilipschitzWith {e : X → Y} {K₁ K₂ : ℝ≥0} (h₁ : LipschitzWith K₁ e)
    (h₂ : AntilipschitzWith K₂ e) (hs : Function.Surjective e) : confDim X = confDim Y :=
  confDim_eq_of_isQuasisymmetric (isQuasisymmetric_of_lipschitzWith_antilipschitzWith h₁ h₂ hs)

/-- **Lemma 1.8(b).** The conformal dimension is invariant under surjective similarities
`d(e x, e y) = c d(x, y)`, `c > 0` (e.g. `Cdim(X, cD) = Cdim(X, D)`). -/
theorem confDim_eq_of_dist_eq_mul {e : X → Y} {c : ℝ} (hc : 0 < c) (h : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hs : Function.Surjective e) : confDim X = confDim Y := by
  refine confDim_eq_of_lipschitzWith_antilipschitzWith (K₁ := c.toNNReal) (K₂ := c⁻¹.toNNReal)
    (LipschitzWith.of_dist_le_mul fun x y => ?_) (AntilipschitzWith.of_le_mul_dist fun x y => ?_) hs
  · rw [h, Real.coe_toNNReal c hc.le]
  · rw [h, Real.coe_toNNReal _ (inv_nonneg.2 hc.le), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- **Lemma 1.8(c) for two metrics on one set.** If `δ' ≤ K δ` and `δ ≤ K δ'` then
`Cdim(X, δ) = Cdim(X, δ')`. -/
theorem confDim_eq_of_le_mul_metricOn {W : Type*} (δ δ' : MetricOn W) {K : ℝ}
    (h₁ : ∀ x y, δ'.toFun x y ≤ K * δ.toFun x y) (h₂ : ∀ x y, δ.toFun x y ≤ K * δ'.toFun x y) :
    confDim δ.Space = confDim δ'.Space :=
  confDim_eq_of_isQuasisymmetric (MetricOn.isQuasisymmetric_id_of_le_mul δ δ' h₁ h₂)

/-! ### Lemma 1.9: the upper bound by a Hausdorff-null admissible metric -/

/-- **Lemma 1.9.** If `id : X → (X, δ)` is quasisymmetric and `H^p_δ(X) = 0` (`p ≥ 0`), then `Cdim X ≤ p`. -/
theorem confDim_le_of_hausdorffMeasure_eq_zero (δ : MetricOn X) (hδ : IsQuasisymmetric δ.pt) {p : ℝ}
    (hp : 0 ≤ p) (h : μH[p] (univ : Set δ.Space) = 0) : confDim X ≤ ENNReal.ofReal p := by
  refine (confDim_le_dimH_of_isQuasisymmetric δ hδ).trans ?_
  have hne : μH[(p.toNNReal : ℝ)] (univ : Set δ.Space) ≠ ∞ := by
    rw [Real.coe_toNNReal p hp, h]
    exact ENNReal.zero_ne_top
  exact dimH_le_of_hausdorffMeasure_ne_top hne

end ConformalDimension
