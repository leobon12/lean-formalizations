import SmallParameterAllDim.Conformal.Coupling
import SmallParameterAllDim.Covariance.OrthogonalHigh

/-!
# The similarity-pulled field `h ∘ S⁻¹` and internal similarity covariance (packet C9, part 1)

Source: website note [C] (`source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`), proof of
Proposition 3.4 (p. 9–10): the comparison field `g = H ∘ S⁻¹` of (3.5) and the identity (3.9)
`D_{H∘S⁻¹ − Q log r}(Su, Sv; SW) = D_H(u, v; W)` ("by the similarity axiom and locality").

For a similarity `S x = λ • O x` (`λ > 0`, `O` a linear isometry):
* `simS λ O` is the map, `isMobNbhd_simS`: it is in the Möbius class with constant scale `λ` on `W = univ`;
* `simPull λ O g = λ^d · g ∘ S` is its pullback of test functions (`isMobPull_simPull`, `integral_simPull`);
* `simInvField λ O h = h ∘ S⁻¹` (as `affineComp λ⁻¹ 0 (rotDistRd O.symm h)`), with `simInvField λ O h g = h (simPull λ O g)`
  (`simInvField_apply`), again a whole-space LGF (`isWholeSpaceLGF_simInvField`);
* `SimCovRd d ξ Q D` is the pathwise similarity covariance of G (1.1)(iii) / F (1.5) as a property of an assignment; it
  holds for `d ≥ 3` at `Q = distExp d ξ` (`simCovRd_of_three`, from `SmallParameterAllDim.ae_similarity_eq`);
* **`ae_internal_simInvField`**: under `SimCovRd`, a.s., for all sets `U` and points `x, y`,
  `D_{h∘S⁻¹}(S x, S y; S U) = λ^{ξ Q} D_h(x, y; U)` — the identity (3.9) with the constant `−Q log λ` written as the
  factor `λ^{ξQ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## 1. The similarity and its pullback -/

/-- the similarity `x ↦ λ • O x` -/
def simS (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (x : Rd d) : Rd d := lam • O x

theorem simS_apply (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (x : Rd d) : simS lam O x = lam • O x := rfl

/-- the inverse similarity `y ↦ λ⁻¹ • O⁻¹ y` -/
def simSInv (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (y : Rd d) : Rd d := lam⁻¹ • O.symm y

theorem simSInv_simS {lam : ℝ} (hlam : lam ≠ 0) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (x : Rd d) :
    simSInv lam O (simS lam O x) = x := by
  simp only [simSInv, simS, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hlam,
    one_smul]

theorem simS_simSInv {lam : ℝ} (hlam : lam ≠ 0) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (y : Rd d) :
    simS lam O (simSInv lam O y) = y := by
  simp only [simSInv, simS, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hlam,
    one_smul]

theorem norm_simS_sub {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (x y : Rd d) :
    ‖simS lam O x - simS lam O y‖ = lam * ‖x - y‖ := by
  rw [simS, simS, ← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_pos hlam]

theorem continuous_simS (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) : Continuous (simS (d := d) lam O) :=
  show Continuous fun x => lam • O x from O.continuous.const_smul lam

theorem continuous_simSInv (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) : Continuous (simSInv (d := d) lam O) :=
  show Continuous fun y => lam⁻¹ • O.symm y from O.symm.continuous.const_smul lam⁻¹

/-- the similarity as an equivalence -/
def simSEquiv {lam : ℝ} (hlam : lam ≠ 0) (O : Rd d ≃ₗᵢ[ℝ] Rd d) : Rd d ≃ Rd d where
  toFun := simS lam O
  invFun := simSInv lam O
  left_inv := simSInv_simS hlam O
  right_inv := simS_simSInv hlam O

/-- **The similarity is in the Möbius class** (constant scale `λ`, `W = univ`). -/
theorem isMobNbhd_simS {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {V : Set (Rd d)} (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) : IsMobNbhd (simS lam O) (fun _ => lam) univ V where
  isOpen_W := isOpen_univ
  isOpen_V := hV
  isBounded_V := hVb
  closure_subset := subset_univ _
  contDiffOn_map := show ContDiffOn ℝ _ (fun x => lam • O x) univ from
    (O.toContinuousLinearEquiv.contDiff.const_smul lam).contDiffOn
  contDiffOn_scale := contDiffOn_const
  scale_pos := fun _ _ => hlam
  dist_sq := fun x _ y _ => by rw [norm_simS_sub hlam O, mul_pow]; ring

/-- the pullback `λ^d · g ∘ S` of a test function by the similarity -/
def simPull (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g : TestRd d) : TestRd d :=
  (lam ^ d) • HigherDimLQGContinuity.testRotPull O.symm (testAffinePull lam⁻¹ 0 g)

theorem simPull_apply {lam : ℝ} (hlam : lam ≠ 0) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g : TestRd d) (x : Rd d) :
    simPull lam O g x = lam ^ d * g (simS lam O x) := by
  simp only [simPull, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    HigherDimLQGContinuity.testRotPull_apply, LinearIsometryEquiv.symm_symm,
    testAffinePull_apply (inv_ne_zero hlam), inv_inv, sub_zero, simS]

theorem isMobPull_simPull {lam : ℝ} (hlam : lam ≠ 0) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g : TestRd d) :
    IsMobPull (simS lam O) (fun _ => lam) univ g (simPull lam O g) := fun x => by
  rw [indicator_of_mem (mem_univ x), simPull_apply hlam]

theorem integral_simPull {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (g : TestRd d) :
    ∫ x, simPull lam O g x = ∫ x, g x := by
  have hV : IsMobNbhd (simS lam O) (fun _ => lam) univ (∅ : Set (Rd d)) :=
    isMobNbhd_simS hlam O isOpen_empty Bornology.isBounded_empty
  have himg : simS lam O '' univ = univ := by
    rw [image_univ, range_eq_univ]
    exact fun y => ⟨simSInv lam O y, simS_simSInv hlam.ne' O y⟩
  exact (isMobPull_simPull hlam.ne' O g).integral_eq hV (by rw [himg]; exact subset_univ _)

theorem tsupport_simPull_subset {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {g : TestRd d}
    {T : Set (Rd d)} (hg : tsupport (g : Rd d → ℝ) ⊆ T) :
    tsupport (simPull lam O g : Rd d → ℝ) ⊆ simSInv lam O '' T := by
  have hc : IsClosed (simSInv lam O '' tsupport (g : Rd d → ℝ)) := by
    have hcomp : IsCompact (simSInv lam O '' tsupport (g : Rd d → ℝ)) :=
      g.hasCompactSupport.isCompact.image (continuous_simSInv lam O)
    exact hcomp.isClosed
  refine (closure_minimal (fun x hx' => ?_) hc).trans (image_mono hg)
  by_contra hx
  apply hx'
  rw [simPull_apply hlam.ne']
  have : g (simS lam O x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hx ⟨simS lam O x, h, simSInv_simS hlam.ne' O x⟩
  rw [this, mul_zero]

/-! ## 2. The field `h ∘ S⁻¹` -/

/-- **`h ∘ S⁻¹`** for `S = λ • O`: the distribution `y ↦ h(λ⁻¹ O⁻¹ y)`. -/
def simInvField (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) : DistRd d :=
  affineComp lam⁻¹ 0 (HigherDimLQGContinuity.rotDistRd O.symm h)

/-- `⟨h ∘ S⁻¹, g⟩ = ⟨h, λ^d g ∘ S⟩`. -/
theorem simInvField_apply (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) (g : TestRd d) :
    simInvField lam O h g = h (simPull lam O g) := by
  rw [simInvField, affineComp_apply, HigherDimLQGContinuity.rotDistRd_apply, simPull, map_smul, smul_eq_mul,
    inv_pow, inv_inv]

theorem measurable_simInvField (lam : ℝ) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    Measurable (simInvField (d := d) lam O) :=
  Measurable.affineComp (HigherDimLQGContinuity.measurable_rotDistRd O.symm) _ _

theorem isWholeSpaceLGF_simInvField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    IsWholeSpaceLGF (fun ω => simInvField lam O (h ω)) P :=
  (HigherDimLQGContinuity.isWholeSpaceLGF_rotDistRd hh O.symm).affineComp (inv_pos.2 hlam) 0

/-- `∫ φ ∘ O⁻¹ = ∫ φ` -/
theorem integral_testRotPull' (O : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd d) :
    ∫ x, HigherDimLQGContinuity.testRotPull O φ x = ∫ x, φ x := by
  simp only [HigherDimLQGContinuity.testRotPull_apply]
  exact O.symm.measurePreserving.integral_comp O.symm.toHomeomorph.measurableEmbedding fun x => φ x

theorem rotDistRd_addConst (O : Rd d ≃ₗᵢ[ℝ] Rd d) (k : DistRd d) (c : ℝ) :
    HigherDimLQGContinuity.rotDistRd O (addConst k c) = addConst (HigherDimLQGContinuity.rotDistRd O k) c := by
  ext φ
  rw [HigherDimLQGContinuity.rotDistRd_apply, addConst_apply, addConst_apply,
    HigherDimLQGContinuity.rotDistRd_apply, integral_testRotPull']

theorem rotDistRd_rotDistRd_symm (O : Rd d ≃ₗᵢ[ℝ] Rd d) (k : DistRd d) :
    HigherDimLQGContinuity.rotDistRd O (HigherDimLQGContinuity.rotDistRd O.symm k) = k := by
  ext φ
  rw [HigherDimLQGContinuity.rotDistRd_apply, HigherDimLQGContinuity.rotDistRd_apply]
  congr 1
  ext x
  simp only [HigherDimLQGContinuity.testRotPull_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.symm_apply_apply]

/-- `simField 0 λ O (h ∘ S⁻¹) = h + c` (the similarity undoes itself up to the recentring constant). -/
theorem simField_simInvField {lam : ℝ} (hlam : lam ≠ 0) (O : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) :
    SmallParameterAllDim.simField 0 lam O (simInvField lam O h) =
      addConst h (-sphereAvg (simInvField lam O h) lam 0) := by
  rw [SmallParameterAllDim.simField, simInvField, affineComp_affineComp, inv_mul_cancel₀ hlam, smul_zero,
    zero_add, affineComp_one_zero, rotDistRd_addConst, rotDistRd_rotDistRd_symm]

/-! ## 3. Similarity covariance -/

/-- **Pathwise similarity covariance** of an assignment (G (1.1)(iii), F (1.5)): for every whole-space LGF on every
probability space, fixed `z`, `r > 0` and orthogonal `O`, a.s. for all `x, y`,
`D_h(z + r O x, z + r O y) = r^{ξQ} e^{ξ h_r(z)} D_{h^{z,r,O}}(x, y)`. -/
def SimCovRd (d : ℕ) (ξ Q : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsWholeSpaceLGF h P → ∀ (z : Rd d) {r : ℝ}, 0 < r → ∀ O : Rd d ≃ₗᵢ[ℝ] Rd d,
      ∀ᵐ ω ∂P, ∀ x y : Rd d, (D (h ω)).1 (z + r • O x, z + r • O y) =
        r ^ (ξ * Q) * Real.exp (ξ * sphereAvg (h ω) r z) *
          (D (SmallParameterAllDim.simField z r O (h ω))).1 (x, y)

/-- `SimCovRd` holds for every strong assignment at `Q = distExp d ξ` in `d ≥ 3` (PR-ROT3). -/
theorem simCovRd_of_three (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hgap : Real.sqrt (2 * d) < distExp d ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) : SimCovRd d ξ (distExp d ξ) D :=
  fun P _ _ hh z _ hr O => SmallParameterAllDim.ae_similarity_eq hd hξ hgap hD P hh z hr O

variable {ξ Q : ℝ} {D : DistRd d → ContMetric d}

/-- **Similarity covariance of `h ∘ S⁻¹`**: a.s., for all `x, y`, `D_{h∘S⁻¹}(S x, S y) = λ^{ξQ} D_h(x, y)`. -/
theorem ae_dist_simInvField (hD : IsStrongExpMetric d ξ Q D) (hsim : SimCovRd d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P)
    {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d,
      (D (simInvField lam O (h ω))).1 (simS lam O x, simS lam O y) = lam ^ (ξ * Q) * (D (h ω)).1 (x, y) := by
  filter_upwards [hsim P (isWholeSpaceLGF_simInvField hh hlam O) 0 hlam O, hD.ae_apply_addFun_const hh.isLGFPlusCont]
    with ω h1 h2 x y
  have e := h1 x y
  rw [zero_add, zero_add, simField_simInvField hlam.ne', ← addFun_const, h2] at e
  rw [simS, simS, e]
  have : Real.exp (ξ * sphereAvg (simInvField lam O (h ω)) lam 0) *
      Real.exp (ξ * -sphereAvg (simInvField lam O (h ω)) lam 0) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination (lam ^ (ξ * Q) * (D (h ω)).1 (x, y)) * this

/-- **(3.9) in internal form**: a.s., for every set `U` and all `x, y`,
`D_{h∘S⁻¹}(S x, S y; S U) = λ^{ξQ} D_h(x, y; U)`. -/
theorem ae_internal_simInvField (hD : IsStrongExpMetric d ξ Q D) (hsim : SimCovRd d ξ Q D) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P)
    {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) :
    ∀ᵐ ω ∂P, ∀ (U : Set (Rd d)) (x y : Rd d),
      (D (simInvField lam O (h ω))).internal (simS lam O '' U) (simS lam O x) (simS lam O y) =
        ENNReal.ofReal (lam ^ (ξ * Q)) * (D (h ω)).internal U x y := by
  filter_upwards [ae_dist_simInvField hD hsim hh hlam O] with ω hω U x y
  set X := D (h ω)
  set Y := D (simInvField lam O (h ω))
  have hk : 0 < lam ^ (ξ * Q) := Real.rpow_pos_of_pos hlam _
  let e : X.Space ≃ Y.Space := simSEquiv hlam.ne' O
  have he : ∀ a b : X.Space, edist (e a) (e b) = ENNReal.ofReal (lam ^ (ξ * Q)) * edist a b := fun a b => by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hk.le]
    congr 1
    exact hω a b
  have hk0 : ENNReal.ofReal (lam ^ (ξ * Q)) ≠ 0 := (ENNReal.ofReal_pos.2 hk).ne'
  have h' := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq e hk0 ENNReal.ofReal_ne_top he
    (X.pt '' U) x y
  unfold ContMetric.internal
  have hs : Y.pt '' (simS lam O '' U) = e '' (X.pt '' U) := by
    rw [image_image, image_image]
    rfl
  rw [hs]
  exact h'

end SmallParameterAllDim.Mob
