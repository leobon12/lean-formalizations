import ConformalDimension.Covariant.Construction

/-!
# Consequences of a covariant version (blueprint D, Proposition 2.6, items 2–4; packet PD3)

For ANY covariant version `L` of a strong assignment `D` (`hL : IsCovariantVersion d ξ Q D L`; parts B and C take such an
`L` as a hypothesis), with its good set `hL.goodSet` (chosen from the existential):
* the exact covariance as an identity of continuous metrics (`IsCovariantVersion.eq_dilate`), its form (1.3)
  (`apply_coord`), additive constants (`apply_addConst`), and invariance of the good set in both directions
  (`dilate_mem_iff`);
* **item 4**: internal metrics, `L_{g(t·)+b}(x, y; U) = t^{-ξQ} e^{ξb} L_g(tx, ty; tU)` for `g ∈ G` (`internal_dilate`);
  for an LGF-plus-continuous `h`, a.s. `L_h(·, ·; U) = D_h(·, ·; U)` for all `U` (`ae_internal_eq`), hence locality
  (`locality`), and a.s. simultaneously for all `t > 0`, `b`, `U`, the dilated internal metrics in terms of `D_h`
  (`ae_internal_dilate`);
* axioms (I), (II), (IV) for `L` at LGF-plus-continuous inputs (`ae_isLength`, `locality`, `coord`, `ae_translation`);
* the length-metric property along orbits (`isLength_dilate_iff`) and a.s. at all dilations of an LGF-plus-continuous
  input (`ae_isLength_dilate`);
* a.s. simultaneously in `t > 0` and `b`: `L_{h(t·)+b}(x, y) = t^{-ξQ} e^{ξb} D_h(tx, ty)` (`ae_apply_dilate`);
* the Weyl rule for measurable random continuous `f` (`ae_weylScale`) and at randomly dilated fields
  (`ae_weylScale_dilate`: a.s. for all `t > 0`, `b`, `L_{(h+f)(t·)+b} = e^{ξ f(t·)}·L_{h(t·)+b}`;
  `ae_weylScale_dilate_random`: for measurable random `t > 0` and a measurable random continuous `φ`, a.s. for all `b`,
  `L_{h(t·)+b+φ} = e^{ξφ}·L_{h(t·)+b}`).
The simultaneous-in-`f` Weyl rule for `L` itself is not claimed (blueprint D, remark after Proposition 2.6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace ConformalDimension.Covariant

open MeasureTheory Set Filter
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open scoped ENNReal

namespace IsCovariantVersion

variable {d : ℕ} {ξ Q : ℝ} {D L : DistRd d → ContMetric d}

/-- The good set of a covariant version (chosen from the existential in `IsCovariantVersion`). -/
def goodSet (hL : IsCovariantVersion d ξ Q D L) : Set (DistRd d) := hL.2.2.choose

theorem measurable (hL : IsCovariantVersion d ξ Q D L) : Measurable L := hL.1

theorem ae_eq (hL : IsCovariantVersion d ξ Q D L) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, L (h ω) = D (h ω) :=
  hL.2.1 P h hh

theorem measurableSet_goodSet (hL : IsCovariantVersion d ξ Q D L) : MeasurableSet hL.goodSet :=
  hL.2.2.choose_spec.1

theorem ae_mem_goodSet (hL : IsCovariantVersion d ξ Q D L) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, h ω ∈ hL.goodSet :=
  hL.2.2.choose_spec.2.1 P h hh

/-- Item 3 in one statement: a.s. `h ∈ G` and `L_h = D_h`. -/
theorem ae_mem_goodSet_and_eq (hL : IsCovariantVersion d ξ Q D L) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, h ω ∈ hL.goodSet ∧ L (h ω) = D (h ω) :=
  (hL.ae_mem_goodSet P hh).and (hL.ae_eq P hh)

theorem dilate_mem (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) {t : ℝ}
    (ht : 0 < t) (b : ℝ) : addConst (affineComp t 0 g) b ∈ hL.goodSet :=
  (hL.2.2.choose_spec.2.2 g hg t ht b).1

/-- **Item 2** (exact covariance on `G`). -/
theorem apply_dilate (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) {t : ℝ}
    (ht : 0 < t) (b : ℝ) (x y : Rd d) :
    (L (addConst (affineComp t 0 g) b)).1 (x, y) =
      t ^ (-(ξ * Q)) * Real.exp (ξ * b) * (L g).1 (t • x, t • y) :=
  (hL.2.2.choose_spec.2.2 g hg t ht b).2 x y

/-- The exact covariance as an identity of continuous metrics: `L_{g(t·)+b} = t^{-ξQ} e^{ξb} L_g(t·, t·)`. -/
theorem eq_dilate (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) {t : ℝ}
    (ht : 0 < t) (b : ℝ) :
    L (addConst (affineComp t 0 g) b) =
      ((L g).affine t ht.ne' 0).smul (t ^ (-(ξ * Q)) * Real.exp (ξ * b)) (covFactor_pos ξ Q ht b) := by
  apply Subtype.ext
  ext ⟨x, y⟩
  change (L (addConst (affineComp t 0 g) b)).1 (x, y) = _
  rw [hL.apply_dilate hg ht b x y, ContMetric.smul_apply, ContMetric.affine_apply]
  simp only [add_zero]

/-- **(1.3)**: `L_g(tx, ty) = L_{g(t·) + Q log t}(x, y)` on `G`. -/
theorem apply_coord (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) {t : ℝ}
    (ht : 0 < t) (x y : Rd d) :
    (L g).1 (t • x, t • y) = (L (addConst (affineComp t 0 g) (Q * Real.log t))).1 (x, y) := by
  rw [hL.apply_dilate hg ht, Real.rpow_def_of_pos ht, ← Real.exp_add,
    show Real.log t * -(ξ * Q) + ξ * (Q * Real.log t) = 0 by ring, Real.exp_zero, one_mul]

/-- Additive constants on `G`: `L_{g+b} = e^{ξb} L_g`. -/
theorem apply_addConst (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) (b : ℝ)
    (x y : Rd d) : (L (addConst g b)).1 (x, y) = Real.exp (ξ * b) * (L g).1 (x, y) := by
  have h := hL.apply_dilate hg one_pos b x y
  rwa [affineComp_one_zero, Real.one_rpow, one_mul, one_smul, one_smul] at h

theorem addConst_mem (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) (b : ℝ) :
    addConst g b ∈ hL.goodSet := by
  simpa only [affineComp_one_zero] using hL.dilate_mem hg one_pos b

/-- `G` is invariant in both directions. -/
theorem dilate_mem_iff (hL : IsCovariantVersion d ξ Q D L) (g : DistRd d) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    addConst (affineComp t 0 g) b ∈ hL.goodSet ↔ g ∈ hL.goodSet := by
  refine ⟨fun h => ?_, fun hg => hL.dilate_mem hg ht b⟩
  simpa only [undilate g ht b] using hL.dilate_mem h (inv_pos.mpr ht) (-b)

/-! ### Item 4: internal metrics -/

/-- **Item 4**: `L_{g(t·)+b}(x, y; U) = t^{-ξQ} e^{ξb} L_g(tx, ty; tU)` for `g ∈ G` (any set `U`). -/
theorem internal_dilate (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) {t : ℝ}
    (ht : 0 < t) (b : ℝ) (U : Set (Rd d)) (x y : Rd d) :
    (L (addConst (affineComp t 0 g) b)).internal U x y =
      ENNReal.ofReal (t ^ (-(ξ * Q)) * Real.exp (ξ * b)) *
        (L g).internal ((fun u => t • u) '' U) (t • x) (t • y) := by
  rw [hL.eq_dilate hg ht b, ContMetric.internal_smul, ContMetric.internal_affine]
  simp only [add_zero]

/-- For an LGF-plus-continuous input, a.s. the internal metrics of `L_h` and `D_h` agree on every set. -/
theorem ae_internal_eq (hL : IsCovariantVersion d ξ Q D L) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ (U : Set (Rd d)) (z w : Rd d), (L (h ω)).internal U z w = (D (h ω)).internal U z w := by
  filter_upwards [hL.ae_eq P hh] with ω hω U z w
  rw [hω]

/-- **Item 4, locality** (axiom (II) for `L`): `L_h(·, ·; U)` is a.s. a measurable function of `h|_U`. -/
theorem locality (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) (U : TopologicalSpace.Opens (Rd d)) :
    ∃ F : DistOn U → (Rd d → Rd d → ℝ≥0∞), Measurable F ∧
      ∀ᵐ ω ∂P, ∀ z ∈ U, ∀ w ∈ U, (L (h ω)).internal U z w = F (restrictTo U (h ω)) z w := by
  obtain ⟨F, hFm, hF⟩ := hD.locality P h hh U
  refine ⟨F, hFm, ?_⟩
  filter_upwards [hF, hL.ae_eq P hh] with ω hω heq z hz w hw
  rw [heq]
  exact hω z hz w hw

/-- A.s., simultaneously for all `t > 0`, `b` and sets `U`:
`L_{h(t·)+b}(x, y; U) = t^{-ξQ} e^{ξb} D_h(tx, ty; tU)`. -/
theorem ae_internal_dilate (hL : IsCovariantVersion d ξ Q D L) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ (b : ℝ) (U : Set (Rd d)) (x y : Rd d),
      (L (addConst (affineComp t 0 (h ω)) b)).internal U x y =
        ENNReal.ofReal (t ^ (-(ξ * Q)) * Real.exp (ξ * b)) *
          (D (h ω)).internal ((fun u => t • u) '' U) (t • x) (t • y) := by
  filter_upwards [hL.ae_mem_goodSet_and_eq P hh] with ω hω t ht b U x y
  rw [hL.internal_dilate hω.1 ht b, hω.2]

/-! ### Simultaneous dilations in terms of `D` -/

/-- A.s., simultaneously for all `t > 0` and `b`: `L_{h(t·)+b}(x, y) = t^{-ξQ} e^{ξb} D_h(tx, ty)`. -/
theorem ae_apply_dilate (hL : IsCovariantVersion d ξ Q D L) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ (b : ℝ) (x y : Rd d),
      (L (addConst (affineComp t 0 (h ω)) b)).1 (x, y) =
        t ^ (-(ξ * Q)) * Real.exp (ξ * b) * (D (h ω)).1 (t • x, t • y) := by
  filter_upwards [hL.ae_mem_goodSet_and_eq P hh] with ω hω t ht b x y
  rw [hL.apply_dilate hω.1 ht b, hω.2]

/-- Axiom (IV) for `L` (fixed `r > 0`, `z`): a.s. `L_h(ru + z, rv + z) = L_{h(r·+z) + Q log r}(u, v)`. -/
theorem coord (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {r : ℝ} (hr : 0 < r) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ u v : Rd d, (L (h ω)).1 (r • u + z, r • v + z) =
      (L (addConst (affineComp r z (h ω)) (Q * Real.log r))).1 (u, v) := by
  have hk : IsLGFPlusCont (fun ω => addConst (affineComp r z (h ω)) (Q * Real.log r)) P :=
    (s8c_lgfPlusCont_affine hh hr z).addConst measurable_const
  filter_upwards [hD.coord P h hh r hr z, hL.ae_eq P hh, hL.ae_eq P hk] with ω hω h1 h2 u v
  rw [h1, h2]
  exact hω u v

/-- Translations (axiom (IV) with `r = 1`): for fixed `z`, a.s. `L_{h(·+z)}(u, v) = L_h(u + z, v + z)`. -/
theorem ae_translation (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) (z : Rd d) :
    ∀ᵐ ω ∂P, ∀ u v : Rd d, (L (affineComp 1 z (h ω))).1 (u, v) = (L (h ω)).1 (u + z, v + z) := by
  filter_upwards [hL.coord hD P hh one_pos z] with ω hω u v
  have h1 := hω u v
  rwa [one_smul, one_smul, Real.log_one, mul_zero, addConst_zero, eq_comm] at h1

/-! ### The length property along orbits -/

/-- For `g ∈ G`, the length property of `L_g` transfers to `L_{g(t·)+b}`. -/
theorem isLength_dilate (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet) {t : ℝ}
    (ht : 0 < t) (b : ℝ) (hlen : (L g).IsLength) : (L (addConst (affineComp t 0 g) b)).IsLength := by
  rw [hL.eq_dilate hg ht b]
  exact ContMetric.isLength_smul _ (ContMetric.isLength_affine ht.ne' 0 hlen)

/-- For `g ∈ G`, `L_{g(t·)+b}` is a length metric iff `L_g` is. -/
theorem isLength_dilate_iff (hL : IsCovariantVersion d ξ Q D L) {g : DistRd d} (hg : g ∈ hL.goodSet)
    {t : ℝ} (ht : 0 < t) (b : ℝ) : (L (addConst (affineComp t 0 g) b)).IsLength ↔ (L g).IsLength := by
  refine ⟨fun h => ?_, hL.isLength_dilate hg ht b⟩
  have h' := hL.isLength_dilate (hL.dilate_mem hg ht b) (inv_pos.mpr ht) (-b) h
  rwa [undilate g ht b] at h'

/-- For an LGF-plus-continuous input, a.s. `L_h` is a length metric (axiom (I) for `L`). -/
theorem ae_isLength (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) : ∀ᵐ ω ∂P, (L (h ω)).IsLength := by
  filter_upwards [hD.length P h hh, hL.ae_eq P hh] with ω hω heq
  rw [heq]
  exact hω

/-- A.s., simultaneously for all `t > 0` and `b`, `L_{h(t·)+b}` is a length metric. -/
theorem ae_isLength_dilate (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ b : ℝ, (L (addConst (affineComp t 0 (h ω)) b)).IsLength := by
  filter_upwards [hL.ae_isLength hD P hh, hL.ae_mem_goodSet P hh] with ω hlen hg t ht b
  exact hL.isLength_dilate hg ht b hlen

/-! ### The Weyl rule for measurable random continuous functions, and at randomly dilated fields -/

/-- **Item 3, Weyl rule**: for a measurable random continuous `f` (possibly dependent on `h`), a.s.
`L_{h+f} = e^{ξf}·L_h`. -/
theorem ae_weylScale (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {f : Ω → C(Rd d, ℝ)} (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ z w : Rd d,
      weylScale ξ (f ω) (L (h ω)) z w = ENNReal.ofReal ((L (addFun (h ω) (f ω))).1 (z, w)) := by
  filter_upwards [hD.weyl P h hh, hL.ae_eq P hh, hL.ae_eq P (hh.addFun hf)] with ω hw h1 h2 z w
  rw [h1, h2]
  exact hw (f ω) z w

/-- **Weyl rule at randomly dilated fields**: for a measurable random continuous `f`, a.s., simultaneously for all
`t > 0` and `b`, `L_{(h+f)(t·)+b} = e^{ξ f(t·)}·L_{h(t·)+b}` (random `t`, `b` may be substituted). -/
theorem ae_weylScale_dilate (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {f : Ω → C(Rd d, ℝ)} (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → ∀ (b : ℝ) (z w : Rd d),
      weylScale ξ ((f ω).comp (affinePt t 0)) (L (addConst (affineComp t 0 (h ω)) b)) z w =
        ENNReal.ofReal ((L (addConst (affineComp t 0 (addFun (h ω) (f ω))) b)).1 (z, w)) := by
  filter_upwards [hL.ae_weylScale hD P hh hf, hL.ae_mem_goodSet P hh,
    hL.ae_mem_goodSet P (hh.addFun hf)] with ω hw hg hgf t ht b z w
  have hcomp : (f ω).comp (affinePt t 0) = (f ω).comp (ContMetric.affineMap t 0) := rfl
  rw [hL.eq_dilate hg ht b, hL.eq_dilate hgf ht b, hcomp, weylScale_smul, weylScale_affine,
    ContMetric.smul_apply, ContMetric.affine_apply, ContMetric.affineMap_apply,
    ContMetric.affineMap_apply, hw, ENNReal.ofReal_mul (covFactor_pos ξ Q ht b).le]

/-- The function `φ(·/t)`: measurable in `ω` for measurable `φ` and `t`. -/
theorem measurable_comp_affinePt_inv {Ω : Type} [MeasurableSpace Ω] {φ : Ω → C(Rd d, ℝ)}
    (hφ : Measurable φ) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun ω => (φ ω).comp (affinePt (t ω)⁻¹ 0) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  simp only [ContinuousMap.comp_apply, affinePt_apply, add_zero]
  exact (continuous_eval.measurable : Measurable fun q : C(Rd d, ℝ) × Rd d => q.1 q.2).comp
    (hφ.prodMk (ht.inv.smul_const x))

/-- **Weyl rule at randomly dilated fields, general form**: for a measurable random scale `t > 0` and a measurable
random continuous `φ`, a.s., for all `b`, `L_{h(t·)+b+φ} = e^{ξφ}·L_{h(t·)+b}`. -/
theorem ae_weylScale_dilate_random (hL : IsCovariantVersion d ξ Q D L) (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) {t : Ω → ℝ} (htm : Measurable t) (ht : ∀ ω, 0 < t ω)
    {φ : Ω → C(Rd d, ℝ)} (hφ : Measurable φ) :
    ∀ᵐ ω ∂P, ∀ (b : ℝ) (z w : Rd d),
      weylScale ξ (φ ω) (L (addConst (affineComp (t ω) 0 (h ω)) b)) z w =
        ENNReal.ofReal ((L (addFun (addConst (affineComp (t ω) 0 (h ω)) b) (φ ω))).1 (z, w)) := by
  filter_upwards [hL.ae_weylScale_dilate hD P hh (measurable_comp_affinePt_inv hφ htm)] with ω hω b z w
  have hcomp : ((φ ω).comp (affinePt (t ω)⁻¹ 0)).comp (affinePt (t ω) 0) = φ ω := by
    ext x
    simp only [ContinuousMap.comp_apply, affinePt_apply, add_zero, smul_smul,
      inv_mul_cancel₀ (ht ω).ne', one_smul]
  have h1 := hω (t ω) (ht ω) b z w
  rwa [hcomp, affineComp_addFun (ht ω), hcomp, ← addFun_addConst] at h1

end IsCovariantVersion

/-! ### The constructed version -/

variable {d : ℕ} {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- **Proposition 2.6** for the constructed version: items 1–3 (`isCovariantVersion_covVersion`) and item 4 (internal
metrics on the good set `goodSet ξ Q D`). -/
theorem covVersion_internal_dilate {g : DistRd d} (hg : g ∈ goodSet ξ Q D) {t : ℝ} (ht : 0 < t) (b : ℝ)
    (U : Set (Rd d)) (x y : Rd d) :
    (covVersion ξ Q D (addConst (affineComp t 0 g) b)).internal U x y =
      ENNReal.ofReal (t ^ (-(ξ * Q)) * Real.exp (ξ * b)) *
        (covVersion ξ Q D g).internal ((fun u => t • u) '' U) (t • x) (t • y) := by
  rw [(covVersion_dilate hg ht b).2, ContMetric.internal_smul, ContMetric.internal_affine]
  simp only [add_zero]

end ConformalDimension.Covariant
