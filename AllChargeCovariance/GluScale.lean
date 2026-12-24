import AllChargeCovariance.PlaneInternal
import PositiveQMetric.S01.Scaling

/-!
# Comparison of internal distances up to a factor (no probability)

* `intDist_scale`: `(c · D)(x, y; S) = c · D(x, y; S)`.
* `intDist_le_mul`: a comparison `D'(e x, e z) ≤ c · D(x, z; S)` on `S` passes to the internal distances of every subset of `S`.
* `intDist_le_mul_of_len`: a comparison of distances with lengths of paths in `S` gives one of internal distances on `S`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal
open PositiveQMetric LQGMetric.MetricGeometry

namespace AllChargeCovariance.Glu

variable {α β : Type*}

theorem intDist_scale (D : ExtMetric α) {c : ℝ} (hc : 0 < c) (S : Set α) (x y : α) :
    intDist (D.scale c hc) S x y = ENNReal.ofReal c * intDist D S x y := by
  by_cases h : x ∈ S ∧ y ∈ S
  · exact D.internal_scale c hc S (⟨x, h.1⟩, ⟨y, h.2⟩)
  · have h1 : ∀ D' : ExtMetric α, intDist D' S x y = ∞ := fun D' => by_contra fun hne => h (Plane.mem_of_intDist_ne_top D' hne)
    rw [h1, h1, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']

theorem intDist_le_mul {D : ExtMetric α} {D' : ExtMetric β} {S T : Set α} {T' : Set β} (hTS : T ⊆ S) (e : α → β) (he : MapsTo e T T') {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ S, ∀ z ∈ S, D' (e x, e z) ≤ ENNReal.ofReal c * intDist D S x z) (x y : α) :
    intDist D' T' (e x) (e y) ≤ ENNReal.ofReal c * intDist D T x y := by
  rw [← intDist_scale D hc]
  exact Plane.intDist_le_of_intDist_le hTS e he (fun x hx z hz => by rw [intDist_scale]; exact h x hx z hz) x y

theorem intDist_le_mul_of_len {D D' : ExtMetric α} {S : Set α} {c : ℝ} (hc : 0 < c)
    (h : ∀ (P : ℝ → α) (a b : ℝ), D.IsCurve P a b → D.len P a b ≠ ∞ → MapsTo P (Icc a b) S → D' (P a, P b) ≤ ENNReal.ofReal c * D.len P a b) (x y : α) :
    intDist D' S x y ≤ ENNReal.ofReal c * intDist D S x y := by
  refine intDist_le_mul (S := S) Subset.rfl id (mapsTo_id S) hc (fun x _ z _ => ?_) x y
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [← ENNReal.inv_mul_le_iff hc0 ENNReal.ofReal_ne_top]
  refine Plane.le_intDist D fun P hP hS h0 h1 hL => ?_
  rw [ENNReal.inv_mul_le_iff hc0 ENNReal.ofReal_ne_top, ← h0, ← h1]
  exact h P 0 1 hP hL hS

end AllChargeCovariance.Glu
