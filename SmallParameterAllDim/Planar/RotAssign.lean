import HigherDimLQGContinuity.Rotation.Field
import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Metric.WeylBasic
import HigherDimLQGMetric.Field.Affine
import HigherDimLQGMetric.Field.LGFPlusCont
import ConformalDimension.Planar.Metric
import ConformalDimension.Planar.Test

/-!
# The rotated assignment is strong again (packet PR-RT2, item 2; every `d`)

For a linear isometry `O` of `ℝ^d` (rotation or reflection) and an assignment `E : 𝒟'(ℝ^d) → ContMetric d`, the
**rotated assignment** is `(rotAssign O E)_g(x, y) := E_{g∘O}(O⁻¹x, O⁻¹y)`, with `g∘O = HigherDimLQGContinuity.rotDistRd
O g`. `isStrongExpMetric_rotAssign`: if `E` satisfies `IsStrongExpMetric d ξ Q`, so does `rotAssign O E`, for every `d`,
`ξ`, `Q`. Axiom by axiom (for `g` an LGF plus a continuous function, `g∘O` is one too, `isLGFPlusCont_rotDistRd`):

* measurability: composition of measurable maps;
* (I) length: `x ↦ O⁻¹x` is an isometry `(ℝ^d, rotAssign O E g) → (ℝ^d, E (g∘O))` (`isoComp`);
* (II) locality at `U`: `E`'s at `O⁻¹U` for the field `g∘O`, with `(g∘O)|_{O⁻¹U} = (g|_U)∘O` (`restrictTo_rotDistRd`)
  and the internal metric transported by the isometry (`internal_metricComp`);
* (III) Weyl scaling at `f`: `E`'s at `f∘O`, with `e^{ξf}·D(O⁻¹·, O⁻¹·) = (e^{ξ f∘O}·D)(O⁻¹·, O⁻¹·)`
  (`weylScale_metricComp`) and `(g + f)∘O = g∘O + f∘O` (`rotDistRd_addFun`);
* (IV) coordinate change at `(r, z)`: `E`'s at `(r, O⁻¹z)`, with `O⁻¹(r u + z) = r O⁻¹u + O⁻¹z` and
  `(g(r·+z) + c)∘O = (g∘O)(r·+O⁻¹z) + c` (`rotDistRd_affineComp`, `rotDistRd_addConst`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace SmallParameterAllDim.Planar

open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open HigherDimLQGContinuity (rotDistRd testRotPull rotDistRd_apply testRotPull_apply measurable_rotDistRd
  isWholeSpaceLGF_rotDistRd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-! ### Metrics composed with a linear isometry -/

/-- `O` as a continuous map. -/
def isoCM (O : Rd d ≃ₗᵢ[ℝ] Rd d) : C(Rd d, Rd d) := ⟨O, O.continuous⟩

@[simp]
theorem isoCM_apply (O : Rd d ≃ₗᵢ[ℝ] Rd d) (x : Rd d) : isoCM O x = O x := rfl

/-- `O × O`. -/
def pairMap (O : Rd d ≃ₗᵢ[ℝ] Rd d) : C(Rd d × Rd d, Rd d × Rd d) :=
  ⟨fun p => (O p.1, O p.2), by fun_prop⟩

theorem isContinuousMetric_comp_pairMap (O : Rd d ≃ₗᵢ[ℝ] Rd d) (D : ContMetric d) :
    IsContinuousMetric (D.1.comp (pairMap O)) where
  self_eq_zero x := D.2.self_eq_zero _
  eq_of_eq_zero _ _ h := O.injective (D.2.eq_of_eq_zero _ _ h)
  symm x y := D.2.symm _ _
  triangle x y z := D.2.triangle _ _ _
  euclidean_of_small x ε hε := by
    obtain ⟨δ, hδ, h⟩ := D.2.euclidean_of_small (O x) ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have := h (O y) hy
    rwa [← map_sub, O.norm_map] at this

/-- `D(O ·, O ·)`. -/
def metricComp (O : Rd d ≃ₗᵢ[ℝ] Rd d) (D : ContMetric d) : ContMetric d :=
  ⟨D.1.comp (pairMap O), isContinuousMetric_comp_pairMap O D⟩

theorem metricComp_apply (O : Rd d ≃ₗᵢ[ℝ] Rd d) (D : ContMetric d) (x y : Rd d) :
    (metricComp O D).1 (x, y) = D.1 (O x, O y) := rfl

theorem measurable_metricComp (O : Rd d ≃ₗᵢ[ℝ] Rd d) : Measurable (metricComp (d := d) O) :=
  Measurable.subtype_mk
    ((ContinuousMap.continuous_precomp (pairMap O)).measurable.comp measurable_subtype_coe)

theorem edist_metricComp_pt (O : Rd d ≃ₗᵢ[ℝ] Rd d) (D : ContMetric d) (x y : Rd d) :
    edist ((metricComp O D).pt x) ((metricComp O D).pt y) = edist (D.pt (O x)) (D.pt (O y)) := by
  rw [ContMetric.edist_pt, ContMetric.edist_pt, metricComp_apply]

/-- `O` is an isometry `(ℝ^d, D(O·, O·)) → (ℝ^d, D)`. -/
def isoComp (O : Rd d ≃ₗᵢ[ℝ] Rd d) (D : ContMetric d) : (metricComp O D).Space ≃ᵢ D.Space where
  toFun x := (O x : Rd d)
  invFun y := (O.symm y : Rd d)
  left_inv x := O.symm_apply_apply x
  right_inv y := O.apply_symm_apply y
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

theorem isLength_metricComp {O : Rd d ≃ₗᵢ[ℝ] Rd d} {D : ContMetric d} (hD : D.IsLength) :
    (metricComp O D).IsLength :=
  ConformalDimension.Planar.isLengthSpace_of_isometryEquiv (isoComp O D).symm hD

/-- Internal metrics: `D(O·, O·)(x, y; U) = D(O x, O y; O U)`, `O U = O⁻¹⁻¹ U`. -/
theorem internal_metricComp (O : Rd d ≃ₗᵢ[ℝ] Rd d) (D : ContMetric d) (U : Set (Rd d)) (x y : Rd d) :
    (metricComp O D).internal U x y = D.internal (O.symm ⁻¹' U) (O x) (O y) := by
  have key := internalEDist_image_of_edist_eq (isoComp O D).toEquiv one_ne_zero ENNReal.one_ne_top
    (fun a b => by rw [one_mul]; exact (isoComp O D).edist_eq a b) ((metricComp O D).pt '' U)
    ((metricComp O D).pt x) ((metricComp O D).pt y)
  rw [one_mul] at key
  have hset : (isoComp O D).toEquiv '' ((metricComp O D).pt '' U) = D.pt '' (O.symm ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨O z, ?_, rfl⟩
      show O.symm (O z) ∈ U
      rwa [O.symm_apply_apply]
    · rintro ⟨y', hy', rfl⟩
      refine ⟨(metricComp O D).pt (O.symm y'), ⟨O.symm y', hy', rfl⟩, ?_⟩
      show D.pt (O (O.symm y')) = D.pt y'
      rw [O.apply_symm_apply]
  rw [hset] at key
  exact key.symm

/-- Weyl scaling: `(e^{ξ f}·D(O·, O·))(u, v) = (e^{ξ f∘O⁻¹}·D)(O u, O v)`. -/
theorem weylScale_metricComp (ξ : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (f : C(Rd d, ℝ)) (D : ContMetric d)
    (u v : Rd d) :
    weylScale ξ f (metricComp O D) u v = weylScale ξ (f.comp (isoCM O.symm)) D (O u) (O v) := by
  apply le_antisymm
  · refine le_weylScale fun L P hL _ hu h0 h1 => ?_
    have hu' : HasUnitSpeedOn ((metricComp O D).pt ∘ fun t => O.symm (P t)) (Icc 0 L) :=
      ConformalDimension.Planar.hasUnitSpeedOn_of_edist_eq (fun s t => by
        show edist ((metricComp O D).pt (O.symm (P s))) ((metricComp O D).pt (O.symm (P t))) =
          edist (D.pt (P s)) (D.pt (P t))
        rw [edist_metricComp_pt, O.apply_symm_apply, O.apply_symm_apply]) hu
    refine (weylScale_le hL (continuousOn_of_hasUnitSpeedOn hu') hu'
      (by rw [h0, O.symm_apply_apply]) (by rw [h1, O.symm_apply_apply])).trans_eq ?_
    rfl
  · refine le_weylScale fun L P hL _ hu h0 h1 => ?_
    have hu' : HasUnitSpeedOn (D.pt ∘ fun t => O (P t)) (Icc 0 L) :=
      ConformalDimension.Planar.hasUnitSpeedOn_of_edist_eq
        (fun s t => (edist_metricComp_pt O D (P s) (P t)).symm) hu
    refine (weylScale_le hL (continuousOn_of_hasUnitSpeedOn hu') hu'
      (by rw [h0]) (by rw [h1])).trans_eq ?_
    simp only [ContinuousMap.comp_apply, isoCM_apply, O.symm_apply_apply]

/-! ### Rotation of distributions: field operations -/

theorem rotDistRd_add (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g k : DistRd d) :
    rotDistRd O (g + k) = rotDistRd O g + rotDistRd O k := by
  ext φ
  rfl

theorem rotDistRd_sub (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g k : DistRd d) :
    rotDistRd O (g - k) = rotDistRd O g - rotDistRd O k := by
  ext φ
  rfl

/-- `(ofCont f)∘O = ofCont (f∘O)` (Lebesgue measure is `O`-invariant). -/
theorem rotDistRd_ofCont (O : Rd d ≃ₗᵢ[ℝ] Rd d) (f : C(Rd d, ℝ)) :
    rotDistRd O (ofCont f) = ofCont (f.comp (isoCM O)) := by
  ext φ
  rw [rotDistRd_apply, ofCont_apply, ofCont_apply]
  simp only [testRotPull_apply, ContinuousMap.comp_apply, isoCM_apply]
  rw [← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding]
  simp only [O.symm_apply_apply]

theorem rotDistRd_addFun (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g : DistRd d) (f : C(Rd d, ℝ)) :
    rotDistRd O (addFun g f) = addFun (rotDistRd O g) (f.comp (isoCM O)) := by
  rw [addFun, addFun, rotDistRd_add, rotDistRd_ofCont]

theorem rotDistRd_addConst (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g : DistRd d) (c : ℝ) :
    rotDistRd O (addConst g c) = addConst (rotDistRd O g) c := by
  rw [addConst, addConst, rotDistRd_addFun]
  rfl

/-- `(g(r·+z))∘O = (g∘O)(r·+O⁻¹z)`. -/
theorem rotDistRd_affineComp (O : Rd d ≃ₗᵢ[ℝ] Rd d) {r : ℝ} (hr : r ≠ 0) (z : Rd d) (g : DistRd d) :
    rotDistRd O (affineComp r z g) = affineComp r (O.symm z) (rotDistRd O g) := by
  ext φ
  have key : testAffinePull r z (testRotPull O φ) = testRotPull O (testAffinePull r (O.symm z) φ) := by
    refine TestFunction.ext fun x => ?_
    rw [testAffinePull_apply hr, testRotPull_apply, testRotPull_apply, testAffinePull_apply hr, map_smul,
      map_sub]
  show (r ^ d)⁻¹ • g (testAffinePull r z (testRotPull O φ)) =
    (r ^ d)⁻¹ • g (testRotPull O (testAffinePull r (O.symm z) φ))
  rw [key]

theorem rotDistRd_rotDistRd (A B : Rd d ≃ₗᵢ[ℝ] Rd d) (g : DistRd d) :
    rotDistRd A (rotDistRd B g) = rotDistRd (A.trans B) g := by
  ext φ
  show g (testRotPull B (testRotPull A φ)) = g (testRotPull (A.trans B) φ)
  congr 1

theorem measurable_comp_isoCM (O : Rd d ≃ₗᵢ[ℝ] Rd d) : Measurable fun f : C(Rd d, ℝ) => f.comp (isoCM O) :=
  (ContinuousMap.continuous_precomp (isoCM O)).measurable

/-- An LGF plus a continuous function, composed with `O`, is again one. -/
theorem isLGFPlusCont_rotDistRd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    (hh : IsLGFPlusCont h P) (O : Rd d ≃ₗᵢ[ℝ] Rd d) : IsLGFPlusCont (fun ω => rotDistRd O (h ω)) P := by
  obtain ⟨hm, f, hf, hlgf⟩ := hh
  refine ⟨(measurable_rotDistRd O).comp hm, fun ω => (f ω).comp (isoCM O),
    (measurable_comp_isoCM O).comp hf, ?_⟩
  have e : (fun ω => rotDistRd O (h ω) - ofCont ((f ω).comp (isoCM O))) =
      fun ω => rotDistRd O (h ω - ofCont (f ω)) := by
    funext ω
    rw [rotDistRd_sub, rotDistRd_ofCont]
  rw [e]
  exact isWholeSpaceLGF_rotDistRd hlgf O

/-! ### Restriction -/

/-- `O⁻¹ U`. -/
def opensPre (O : Rd d ≃ₗᵢ[ℝ] Rd d) (U : Opens (Rd d)) : Opens (Rd d) :=
  ⟨O ⁻¹' (U : Set (Rd d)), U.isOpen.preimage O.continuous⟩

@[simp]
theorem mem_opensPre {O : Rd d ≃ₗᵢ[ℝ] Rd d} {U : Opens (Rd d)} {x : Rd d} : x ∈ opensPre O U ↔ O x ∈ U :=
  Iff.rfl

theorem symm_preimage_opensPre_subset (O : Rd d ≃ₗᵢ[ℝ] Rd d) (U : Opens (Rd d)) :
    O.symm.toContinuousLinearEquiv ⁻¹' (opensPre O U : Set (Rd d)) ⊆ (U : Set (Rd d)) := fun x hx => by
  have h : O (O.symm x) ∈ U := hx
  rwa [O.apply_symm_apply] at h

/-- `φ ↦ φ ∘ O⁻¹`, `𝓓(O⁻¹U) → 𝓓(U)`. -/
def rotTestOn (O : Rd d ≃ₗᵢ[ℝ] Rd d) (U : Opens (Rd d)) : TestOn (opensPre O U) →L[ℝ] TestOn U :=
  ConformalDimension.Planar.testComp O.symm.toContinuousLinearEquiv (symm_preimage_opensPre_subset O U)

/-- `k ↦ k∘O`, `𝒟'(U) → 𝒟'(O⁻¹U)`. -/
def rotDistOn (O : Rd d ≃ₗᵢ[ℝ] Rd d) (U : Opens (Rd d)) (k : DistOn U) : DistOn (opensPre O U) :=
  k.comp (rotTestOn O U)

theorem measurable_rotDistOn (O : Rd d ≃ₗᵢ[ℝ] Rd d) (U : Opens (Rd d)) : Measurable (rotDistOn O U) :=
  measurable_distOn_iff.2 fun φ => measurable_distOn_apply (rotTestOn O U φ)

/-- `(g∘O)|_{O⁻¹U} = (g|_U)∘O`. -/
theorem restrictTo_rotDistRd (O : Rd d ≃ₗᵢ[ℝ] Rd d) (U : Opens (Rd d)) (g : DistRd d) :
    restrictTo (opensPre O U) (rotDistRd O g) = rotDistOn O U (restrictTo U g) := by
  ext φ
  show g (testRotPull O (testIncl (opensPre O U) φ)) = g (testIncl U (rotTestOn O U φ))
  congr 1
  refine TestFunction.ext fun x => ?_
  rw [testRotPull_apply, testIncl_apply, testIncl_apply]
  rfl

/-! ### The rotated assignment -/

/-- **The rotated assignment** `(rotAssign O E)_g(x, y) = E_{g∘O}(O⁻¹x, O⁻¹y)`. -/
def rotAssign (O : Rd d ≃ₗᵢ[ℝ] Rd d) (E : DistRd d → ContMetric d) : DistRd d → ContMetric d :=
  fun g => metricComp O.symm (E (rotDistRd O g))

theorem rotAssign_apply (O : Rd d ≃ₗᵢ[ℝ] Rd d) (E : DistRd d → ContMetric d) (g : DistRd d) (x y : Rd d) :
    (rotAssign O E g).1 (x, y) = (E (rotDistRd O g)).1 (O.symm x, O.symm y) := rfl

/-- **The rotated assignment is strong again**, in every dimension and at every `(ξ, Q)`. -/
theorem isStrongExpMetric_rotAssign {ξ Q : ℝ} {E : DistRd d → ContMetric d} (hE : IsStrongExpMetric d ξ Q E)
    (O : Rd d ≃ₗᵢ[ℝ] Rd d) : IsStrongExpMetric d ξ Q (rotAssign O E) where
  measurable := (measurable_metricComp O.symm).comp (hE.measurable.comp (measurable_rotDistRd O))
  length := by
    intro Ω _ P _ h hh
    filter_upwards [hE.length P _ (isLGFPlusCont_rotDistRd hh O)] with ω hω
    exact isLength_metricComp hω
  locality := by
    intro Ω _ P _ h hh U
    obtain ⟨F, hF, hae⟩ := hE.locality P _ (isLGFPlusCont_rotDistRd hh O) (opensPre O U)
    refine ⟨fun k x y => F (rotDistOn O U k) (O.symm x) (O.symm y), ?_, ?_⟩
    · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
        ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hF)).comp (measurable_rotDistOn O U)
    · filter_upwards [hae] with ω hω
      intro x hx y hy
      have hx' : O.symm x ∈ opensPre O U := by rw [mem_opensPre, O.apply_symm_apply]; exact hx
      have hy' : O.symm y ∈ opensPre O U := by rw [mem_opensPre, O.apply_symm_apply]; exact hy
      have key := hω (O.symm x) hx' (O.symm y) hy'
      rw [restrictTo_rotDistRd] at key
      show (metricComp O.symm (E (rotDistRd O (h ω)))).internal U x y = _
      rw [internal_metricComp, LinearIsometryEquiv.symm_symm]
      exact key
  weyl := by
    intro Ω _ P _ h hh
    filter_upwards [hE.weyl P _ (isLGFPlusCont_rotDistRd hh O)] with ω hω
    intro f x y
    show weylScale ξ f (metricComp O.symm (E (rotDistRd O (h ω)))) x y = _
    rw [weylScale_metricComp, LinearIsometryEquiv.symm_symm, hω, ← rotDistRd_addFun]
    rfl
  coord := by
    intro Ω _ P _ h hh r hr z
    filter_upwards [hE.coord P _ (isLGFPlusCont_rotDistRd hh O) r hr (O.symm z)] with ω hω
    intro u v
    rw [rotAssign_apply, rotAssign_apply, map_add, map_add, map_smul, map_smul, hω,
      rotDistRd_addConst, rotDistRd_affineComp O hr.ne']

end SmallParameterAllDim.Planar
