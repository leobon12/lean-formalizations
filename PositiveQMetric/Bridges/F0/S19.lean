import PositiveQMetric.S19.Inputs
import PositiveQMetric.Bridges.F0.Common
import HigherDimLQGMetric.Field.Affine

/-!
# F-0's part of the §13.10 weak-class inputs: the exact coordinate changes (2.7)

`S19RescaledWeakClassInput` and `S19TranslatedWeakClassInput` (`S19/Inputs.lean`) combine three
producers: Proposition 13.11 (PR-SV-15), the bounded normalizer ratios `r a_{ε/r}/a_ε` of
Theorem 11.1 (U7 / XR-F01), and the exact LFPP coordinate change (2.7) of §2. This file supplies
the last one, in the forms in which S19 consumes it; the first two stay with their owners.

* `S19LFPPCoordinateChangeInput_holds`: the predicate `S19LFPPCoordinateChangeInput p`
  (`D_h^ε(rx, ry; rU) = r D^{ε/r}_{h(r·)}(x, y; U)`), for every parameter set. PR-SV-19's
  uncommitted `S19/LFPPCoordinate.lean` proves the same predicate independently.
* `rescaled_lfppDistanceIn`, `rescaled_normalizedLFPP`: the prelimit form of the rescaled
  assignment `E^[r]_g(x,y) = E_{g(·/r)}(rx, ry)` of `S19RescaledWeakClassInput`:
  `a_ε^{-1} D^ε_{g(·/r)}(rx, ry) = (r a_{ε/r}/a_ε) · a_{ε/r}^{-1} D^{ε/r}_g(x, y)`.
  The transformed prelimit metric is the deterministic positive ratio times the normalized
  prelimit metric of the *same* field at the cutoff `ε/r`.
* `translated_lfppDistanceIn`, `translated_normalizedLFPP`: the prelimit form of the
  recentred assignment `E^{(z)}_g(x,y) = E_{g(·−z)}(x+z, y+z)` of `S19TranslatedWeakClassInput`,
  with the same normalizer: `a_ε^{-1} D^ε_{g(·−z)}(x+z, y+z) = a_ε^{-1} D^ε_g(x, y)`.

All identities are pathwise (every field, every pair, `∞` included).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise

namespace PositiveQMetric.Bridges

open HigherDimLQGMetric

section Distances

variable {d : ℕ}

theorem addConst_zero' (h : Distribution d) : addConst h 0 = h := by
  ext φ
  rw [addConst_apply, zero_mul, add_zero]

/-- (2.7) at the origin, constant-free: `D_h^ε(rx, ry; rU) = r D^{ε/r}_{h(r·)}(x, y; U)`. -/
theorem lfppDistanceIn_dilate (ξ : ℝ) (ρ : Mollifier d) (ε r : Scale) (h : Distribution d)
    (U : Set (Space d)) (x y : Space d) :
    lfppDistanceIn ξ ρ ε h (r.1 • U) (r.1 • x) (r.1 • y) =
      ENNReal.ofReal r.1 * lfppDistanceIn ξ ρ (divScaleF ε r) (affineComp r.1 0 h) U x y := by
  have hc := lfppDistanceIn_affine ξ ρ ε r h 0 0 U x y
  simp only [zero_add, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one, neg_zero,
    addConst_zero'] at hc
  rw [Set.image_smul] at hc
  exact hc

/-- The rescaled field `g(·/r)`: `D^ε_{g(·/r)}(rx, ry; rU) = r D^{ε/r}_g(x, y; U)`. -/
theorem rescaled_lfppDistanceIn (ξ : ℝ) (ρ : Mollifier d) (ε r : Scale) (g : Distribution d)
    (U : Set (Space d)) (x y : Space d) :
    lfppDistanceIn ξ ρ ε (affineComp r.1⁻¹ 0 g) (r.1 • U) (r.1 • x) (r.1 • y) =
      ENNReal.ofReal r.1 * lfppDistanceIn ξ ρ (divScaleF ε r) g U x y := by
  rw [lfppDistanceIn_dilate, affineComp_affineComp, inv_mul_cancel₀ r.2.ne', smul_zero,
    add_zero, affineComp_one_zero]

/-- The recentred field `g(·−z)`: `D^ε_{g(·−z)}(z+x, z+y; z+U) = D^ε_g(x, y; U)`. -/
theorem translated_lfppDistanceIn (ξ : ℝ) (ρ : Mollifier d) (ε : Scale) (z : Space d)
    (g : Distribution d) (U : Set (Space d)) (x y : Space d) :
    lfppDistanceIn ξ ρ ε (affineComp 1 (-z) g) ((fun u => z + u) '' U) (z + x) (z + y) =
      lfppDistanceIn ξ ρ ε g U x y := by
  have hc := lfppDistanceIn_affine ξ ρ ε ⟨1, one_pos⟩ (affineComp 1 (-z) g) z 0 U x y
  have h1 : divScaleF ε ⟨1, one_pos⟩ = ε := Subtype.ext (div_one _)
  simp only [one_smul, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, neg_zero,
    addConst_zero', h1] at hc
  rw [hc, affineComp_one_affineComp_one, add_neg_cancel, affineComp_one_zero]

end Distances

section Normalized

open Assembly

/-- `S19LFPPCoordinateChangeInput` holds for every parameter set (U7 at `z = 0`). -/
theorem S19LFPPCoordinateChangeInput_holds (p : Parameters) : S19LFPPCoordinateChangeInput p :=
  fun r ε h U x y => lfppDistanceIn_dilate p.ξ.1 p.ρ ε r h U x y

theorem a_pos' (p : Parameters) (ε : Scale) : 0 < a p ε :=
  internalPointMedian_pos ⟨p.d, p.dimension⟩ p.ξ.1 p.ρ ε

/-- The prelimit form of `S19RescaledWeakClassInput`'s transformed assignment:
`a_ε^{-1} D^ε_{g(·/r)}(rx, ry) = (r a_{ε/r}/a_ε) · a_{ε/r}^{-1} D^{ε/r}_g(x, y)`. -/
theorem rescaled_normalizedLFPP (p : Parameters) (r ε : Scale) (g : Distribution p.d)
    (x y : Space p.d) :
    normalizedLFPP p ε (affineComp r.1⁻¹ 0 g) (r.1 • x, r.1 • y) =
      ENNReal.ofReal (r.1 * a p (divScaleF ε r) / a p ε) *
        normalizedLFPP p (divScaleF ε r) g (x, y) := by
  have hA := a_pos' p ε
  have hA' := a_pos' p (divScaleF ε r)
  have hl := rescaled_lfppDistanceIn p.ξ.1 p.ρ ε r g univ x y
  rw [Set.smul_set_univ₀ r.2.ne'] at hl
  unfold normalizedLFPP lfppDistance
  rw [hl, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg r.2.le hA'.le) hA.le)]
  congr 2
  field_simp

/-- The constrained version, for any constraint `U`. -/
theorem rescaled_normalized_lfppDistanceIn (p : Parameters) (r ε : Scale) (g : Distribution p.d)
    (U : Set (Space p.d)) (x y : Space p.d) :
    ENNReal.ofReal (a p ε)⁻¹ *
        lfppDistanceIn p.ξ.1 p.ρ ε (affineComp r.1⁻¹ 0 g) (r.1 • U) (r.1 • x) (r.1 • y) =
      ENNReal.ofReal (r.1 * a p (divScaleF ε r) / a p ε) *
        (ENNReal.ofReal (a p (divScaleF ε r))⁻¹ *
          lfppDistanceIn p.ξ.1 p.ρ (divScaleF ε r) g U x y) := by
  have hA := a_pos' p ε
  have hA' := a_pos' p (divScaleF ε r)
  rw [rescaled_lfppDistanceIn, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg r.2.le hA'.le) hA.le)]
  congr 2
  field_simp

/-- The prelimit form of `S19TranslatedWeakClassInput`'s recentred assignment, with the same
normalizer: `a_ε^{-1} D^ε_{g(·−z)}(x+z, y+z) = a_ε^{-1} D^ε_g(x, y)`. -/
theorem translated_normalizedLFPP (p : Parameters) (ε : Scale) (z : Space p.d)
    (g : Distribution p.d) (x y : Space p.d) :
    normalizedLFPP p ε (affineComp 1 (-z) g) (x + z, y + z) = normalizedLFPP p ε g (x, y) := by
  unfold normalizedLFPP lfppDistance
  have hU : (fun u => z + u) '' (univ : Set (Space p.d)) = univ := by
    rw [image_univ]
    exact range_eq_univ.mpr fun w => ⟨w - z, by abel⟩
  have h := translated_lfppDistanceIn p.ξ.1 p.ρ ε z g univ x y
  rw [hU, add_comm z x, add_comm z y] at h
  rw [h]

end Normalized

end PositiveQMetric.Bridges
