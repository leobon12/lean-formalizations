import PositiveQMetric.S21.UnitDecouple
import PositiveQMetric.S21.TemplateTransport
import PositiveQMetric.S13.CrossingLaw
import PositiveQMetric.S14.B_Scaling

/-!
# T21-R4: `S21ChainCoreMoments` for the canonical rule (I15 input R4)

`S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M'` (`S21/UnitDecouple.lean`) asks, for every `R > 0` and
every centre `c`, for retained variables dominating the chain cores
`s21ChainCore (Ecan g) (cappedConstraint 0 R) c (ρR/128) κc C u k` — S15's intrinsic core excess
`localCoreExcess` of the clipped annulus `(cbox c (64 r_k) \ obox c r_k) ∩ K_{0,R}`,
`r_k = (ρR/128)·64^{-k}`, normalized by the unit `s_{r_k}(c)` — with one moment bound `M'` of order
`2(3 pH ℓ + 1)` for every `R`, `c`, `k` (and, in IF-15's use, every `ρ > 0`).

This is (13.1)'s moment clause for the canonical limit metric on a family of **clipped**
annular templates. Nothing in the library proves (13.1)'s moments for the limit metric
(S15's `AnnulusCoreMomentsInput` is itself an open input). This file proves the whole
uniformity in the scale, the centre, the depth `k` and `ρ` from **exact covariance**, and
leaves (13.1) at the unit scale as one named hypothesis:

* `t21r4_localCoreExcess_equiv`: the core excess is invariant under a homeomorphism of space
  (arm codes, speed bounds, constrained distances and code lengths are transported);
* `t21r4_core_ae_eq`: for a strong rule, almost surely the clipped core at scale `r` and centre
  `c` equals the unit-scale clipped core `t21r4UnitCore` of the recentred field
  `g ↦ g(c + r·) − h_r(c)` (Definition 1.1(iv) through `S13.ae_strong_similarity`, internal
  metrics through `S14.internal_image_of_dist_eq`, homogeneity `localCoreExcess_const_mul`,
  `localCoreExcess_unit_mul`); the recentred field has the pinned law
  (`IsNormalizedLGF.map_affineComp_sub_sphereAvg`);
* `T21UnitClippedCoreMoments`: the named hypothesis — (13.1)'s moment clause at the unit
  annulus `cbox 0 64 \ obox 0 1` clipped by every capped constraint `cappedConstraint z R`;
* `t21r4_chainCoreMoments`, `t21r4_chainCoreMoments_canonical`: the target, in the form IF-15's
  `I15S21SublevelD3` / `I15S21Sublevel` consume it (the bound `M'` is chosen after `C`, `κc`,
  `δ₀`, `ℓ`, `pH` and before `ρ`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-! ## Transport of the core excess by a homeomorphism -/

section Transport

variable {d : ℕ}

/-- Push a curve code forward by a homeomorphism of space. -/
def t21r4CodeEquiv (φ : Space d ≃ₜ Space d) : CurveCode d ≃ CurveCode d where
  toFun P := (ContinuousMap.mk φ φ.continuous).comp P
  invFun P := (ContinuousMap.mk φ.symm φ.symm.continuous).comp P
  left_inv P := ContinuousMap.ext fun t => by simp
  right_inv P := ContinuousMap.ext fun t => by simp

theorem t21r4CodeEquiv_apply (φ : Space d ≃ₜ Space d) (P : CurveCode d) (t : Set.Icc (0 : ℝ) 1) :
    t21r4CodeEquiv φ P t = φ (P t) := rfl

/-- A.2's constrained speed infimum is transported by an equivalence of space. -/
theorem t21r4_constrainedSpeedInf_equiv (φ : Space d ≃ Space d) (ρ : Space d → Space d → ℝ≥0∞)
    (K : Set (Space d)) (x y : Space d) :
    Appendix.constrainedSpeedInf ρ (φ '' K) (φ x) (φ y) =
      Appendix.constrainedSpeedInf (fun a b => ρ (φ a) (φ b)) K x y := by
  unfold Appendix.constrainedSpeedInf
  refine iInf_congr fun c => ?_
  let e : (unitInterval → K) ≃ (unitInterval → φ '' K) :=
    Equiv.arrowCongr (Equiv.refl _) (φ.image K)
  refine (e.iInf_congr fun P => ?_).symm
  have he : ∀ t, ((e P t : φ '' K) : Space d) = φ (P t) := fun t => rfl
  simp only [he, φ.injective.eq_iff]

/-- Arm codes are transported. -/
theorem t21r4_isArmCode_equiv (φ : Space d ≃ₜ Space d) (K hole outer : Set (Space d))
    (P : CurveCode d) :
    IsArmCode (φ '' K) (φ '' hole) (φ '' outer) (t21r4CodeEquiv φ P) ↔
      IsArmCode K hole outer P := by
  simp only [IsArmCode, t21r4CodeEquiv_apply, φ.injective.mem_set_image]

/-- Speed bounds are transported. -/
theorem t21r4_isLipCode_equiv (φ : Space d ≃ₜ Space d) (ρ : Space d → Space d → ℝ≥0∞) (M : ℕ)
    (P : CurveCode d) :
    IsLipCode ρ M (t21r4CodeEquiv φ P) ↔ IsLipCode (fun a b => ρ (φ a) (φ b)) M P := Iff.rfl

/-- Code lengths are transported. -/
theorem t21r4_codeLen_equiv (φ : Space d ≃ₜ Space d) (ρ : Space d → Space d → ℝ≥0∞)
    (P : CurveCode d) :
    codeLen ρ (t21r4CodeEquiv φ P) = codeLen (fun a b => ρ (φ a) (φ b)) P := rfl

/-- Constrained code distances are transported. -/
theorem t21r4_codeSetDist_equiv (φ : Space d ≃ₜ Space d) (ρ : Space d → Space d → ℝ≥0∞)
    (K : Set (Space d)) (P Q : CurveCode d) :
    codeSetDist ρ (φ '' K) (t21r4CodeEquiv φ P) (t21r4CodeEquiv φ Q) =
      codeSetDist (fun a b => ρ (φ a) (φ b)) K P Q := by
  unfold codeSetDist
  refine iInf_congr fun uv => ?_
  exact t21r4_constrainedSpeedInf_equiv φ.toEquiv ρ K (P uv.1) (Q uv.2)

/-- **The intrinsic core excess is invariant under a homeomorphism of space.** -/
theorem t21r4_localCoreExcess_equiv (φ : Space d ≃ₜ Space d) (ρ : Space d → Space d → ℝ≥0∞)
    (K hole outer : Set (Space d)) (ε s : ℝ) :
    localCoreExcess ρ (φ '' K) (φ '' hole) (φ '' outer) ε s =
      localCoreExcess (fun a b => ρ (φ a) (φ b)) K hole outer ε s := by
  unfold localCoreExcess
  let e : (CurveCode d × CurveCode d) × ℕ ≃ (CurveCode d × CurveCode d) × ℕ :=
    Equiv.prodCongr (Equiv.prodCongr (t21r4CodeEquiv φ) (t21r4CodeEquiv φ)) (Equiv.refl ℕ)
  refine (e.iSup_congr fun x => ?_).symm
  refine iSup_congr_Prop ?_ fun _ => ?_
  · change IsArmCode (φ '' K) (φ '' hole) (φ '' outer) (t21r4CodeEquiv φ x.1.1) ∧
        IsArmCode (φ '' K) (φ '' hole) (φ '' outer) (t21r4CodeEquiv φ x.1.2) ∧
        IsLipCode ρ x.2 (t21r4CodeEquiv φ x.1.1) ∧ IsLipCode ρ x.2 (t21r4CodeEquiv φ x.1.2) ↔ _
    rw [t21r4_isArmCode_equiv, t21r4_isArmCode_equiv, t21r4_isLipCode_equiv,
      t21r4_isLipCode_equiv]
    rfl
  · change coreExcessValue ρ (φ '' K) ε s (t21r4CodeEquiv φ x.1.1) (t21r4CodeEquiv φ x.1.2) = _
    unfold coreExcessValue
    rw [t21r4_codeSetDist_equiv, t21r4_codeLen_equiv, t21r4_codeLen_equiv]

end Transport

/-! ## The dilation `x ↦ c + r x` and the chain regions -/

section Dilation

variable {d : ℕ}

/-- The dilation `x ↦ z + r x` as a homeomorphism (`s21Dilation` with continuity). -/
def t21r4Dil (r : Scale) (z : Space d) : Space d ≃ₜ Space d where
  toEquiv := s21Dilation r z
  continuous_toFun := show Continuous fun x : Space d => z + r.1 • x by fun_prop
  continuous_invFun := show Continuous fun y : Space d => r.1⁻¹ • (y - z) by fun_prop

theorem t21r4Dil_apply (r : Scale) (z x : Space d) : t21r4Dil r z x = z + r.1 • x := rfl

theorem t21r4Dil_zero (r : Scale) (z : Space d) : t21r4Dil r z 0 = z := by
  simp [t21r4Dil_apply]

theorem t21r4Dil_coord (r : Scale) (z x w : Space d) (i : Fin d) :
    t21r4Dil r z x i - t21r4Dil r z w i = r.1 * (x i - w i) := by
  simp only [t21r4Dil_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem t21r4_dil_image_cbox (r : Scale) (z w : Space d) (t : ℝ) :
    t21r4Dil r z '' HigherDimLFPP.DGZ.cbox w t =
      HigherDimLFPP.DGZ.cbox (t21r4Dil r z w) (r.1 * t) := by
  ext y
  obtain ⟨x, rfl⟩ := (t21r4Dil r z).surjective y
  rw [(t21r4Dil r z).injective.mem_set_image]
  simp only [HigherDimLFPP.DGZ.cbox, mem_ofPred_eq, t21r4Dil_coord, abs_mul, abs_of_pos r.2]
  constructor
  · intro h i; exact mul_le_mul_of_nonneg_left (h i) r.2.le
  · intro h i; exact le_of_mul_le_mul_left (h i) r.2

theorem t21r4_dil_image_obox (r : Scale) (z w : Space d) (t : ℝ) :
    t21r4Dil r z '' HigherDimLFPP.DGZ.obox w t =
      HigherDimLFPP.DGZ.obox (t21r4Dil r z w) (r.1 * t) := by
  ext y
  obtain ⟨x, rfl⟩ := (t21r4Dil r z).surjective y
  rw [(t21r4Dil r z).injective.mem_set_image]
  simp only [HigherDimLFPP.DGZ.obox, mem_ofPred_eq, t21r4Dil_coord, abs_mul, abs_of_pos r.2]
  constructor
  · intro h i; exact mul_lt_mul_of_pos_left (h i) r.2
  · intro h i; exact lt_of_mul_lt_mul_left (h i) r.2.le

theorem t21r4_dil_image_capped (r : Scale) (z w : Space d) (R : ℝ) :
    t21r4Dil r z '' cappedConstraint w R = cappedConstraint (t21r4Dil r z w) (r.1 * R) := by
  ext y
  obtain ⟨x, rfl⟩ := (t21r4Dil r z).surjective y
  rw [(t21r4Dil r z).injective.mem_set_image]
  have hsub : t21r4Dil r z x - t21r4Dil r z w = r.1 • (x - w) := s21_dilation_sub r z x w
  simp only [cappedConstraint, mem_ofPred_eq, hsub, s21_cubicalRadius_smul r.2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left h1 r.2.le; linarith
    · have := mul_le_mul_of_nonneg_left h2 r.2.le; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ r.2; linarith
    · refine le_of_mul_le_mul_left ?_ r.2; linarith

end Dilation

/-! ## The unit-scale clipped core and the named hypothesis -/

/-- The unit annulus `cbox 0 64 \ obox 0 1` clipped by the capped constraint `K_{z,R}`. -/
def t21r4UnitRegion {d : ℕ} (z : Space d) (R : ℝ) : Set (Space d) :=
  (HigherDimLFPP.DGZ.cbox (0 : Space d) 64 \ HigherDimLFPP.DGZ.obox (0 : Space d) 1) ∩
    cappedConstraint z R

/-- The unit-scale clipped core: S15's intrinsic core excess of the clipped unit annulus
(internal metric of the region itself, hole `cbox 0 1`, outer box `obox 0 64`, unit `1`). -/
def t21r4UnitCore (p : Parameters) (E : Rule p) (z : Space p.d) (R ε : ℝ)
    (h : Distribution p.d) : ℝ≥0∞ :=
  localCoreExcess (localRho (E h).toExtMetric (t21r4UnitRegion z R)) (t21r4UnitRegion z R)
    (HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1) (HigherDimLFPP.DGZ.obox (0 : Space p.d) 64) ε 1

/-- **(13.1)'s moment clause at the unit scale, for every clipped template** (the named
hypothesis of T21-R4). For every relative coefficient `ε > 0` and every order `q > 0` there is one
finite bound `M` such that for every capped constraint `K_{z,R}` (`R > 0`) the unit-scale clipped
core is dominated almost surely by an a.e.-measurable variable whose `q`-th moment is at most `M`.
By exact covariance this is equivalent to the same statement at every scale and centre with the
unit `s_r(c)` (`t21r4_core_ae_eq`). -/
def T21UnitClippedCoreMoments (p : Parameters) (E : Rule p) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 0 < q → ∃ M : ℝ≥0∞, M < ⊤ ∧
    ∀ (z : Space p.d) (R : ℝ), 0 < R → ∃ Y : Distribution p.d → ℝ≥0∞,
      AEMeasurable Y (normLGFLaw p.d) ∧
      (∀ᵐ h ∂normLGFLaw p.d, t21r4UnitCore p E z R ε h ≤ Y h) ∧
      ∫⁻ h, Y h ^ q ∂normLGFLaw p.d ≤ M

/-- The named input for every canonical strong rule. -/
def T21R4Input (p : Parameters) : Prop :=
  ∀ E : Rule p, Canonical p E → Strong p E → T21UnitClippedCoreMoments p E

/-! ## Exact covariance of the clipped chain cores -/

/-- The recentred dilated field `g ↦ g(c + r·) − h_r(c)`. -/
def t21r4Recentre {d : ℕ} (r : Scale) (c : Space d) (h : Distribution d) : Distribution d :=
  addConst (affineComp r.1 c h) (-sphereAvg h r.1 c)

theorem t21r4_recentre_measurable_map (p : Parameters) (r : Scale) (c : Space p.d) :
    Measurable (t21r4Recentre (d := p.d) r c) ∧
      (normLGFLaw p.d).map (t21r4Recentre r c) = normLGFLaw p.d := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  refine ⟨(hnorm.1.measurable.affineComp r.1 c).addConst
    ((measurable_sphereAvg_left r.1 c).comp hnorm.1.measurable).neg, ?_⟩
  have := hnorm.map_affineComp_sub_sphereAvg hd2 r.2 c
  unfold t21r4Recentre
  simpa [Measure.map_id] using this

/-- **Exact covariance of the clipped core.** For a strong rule, almost surely the core of the
clipped annulus `(cbox c (64 r) \ obox c r) ∩ K_{0,R}` normalized by `s_r(c)` equals the unit-scale
clipped core of the recentred field, with clip `K_{z',R/r}`, `z' = (c + r·)⁻¹(0)`. -/
theorem t21r4_core_ae_eq (p : Parameters) (E : Rule p) (hS : Strong p E) (r : Scale)
    (c : Space p.d) (R ε : ℝ) :
    ∀ᵐ h ∂normLGFLaw p.d,
      localCoreExcess
          (localRho (E h).toExtMetric ((HigherDimLFPP.DGZ.cbox c (64 * r.1) \
            HigherDimLFPP.DGZ.obox c r.1) ∩ cappedConstraint 0 R))
          ((HigherDimLFPP.DGZ.cbox c (64 * r.1) \ HigherDimLFPP.DGZ.obox c r.1) ∩
            cappedConstraint 0 R)
          (HigherDimLFPP.DGZ.cbox c r.1) (HigherDimLFPP.DGZ.obox c (64 * r.1)) ε
          (s21Unit p r.1 c h) =
        t21r4UnitCore p E ((t21r4Dil r c).symm 0) (R / r.1) ε (t21r4Recentre r c h) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hsim := S13.ae_strong_similarity p E hS.2.1 (Q p) (normLGFLaw p.d) id hnorm r c
    (hS.2.2 (normLGFLaw p.d) id hplus r c)
  filter_upwards [hsim] with h hh
  set φ := t21r4Dil r c with hφ
  set σ : ℝ := r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r.1 c) with hσdef
  have hσ : 0 < σ := mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _)
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hunit : s21Unit p r.1 c h = 1 * σ := by
    rw [one_mul, hσdef]; unfold s21Unit; rw [abs_of_pos r.2]
  set z' : Space p.d := φ.symm 0 with hz'
  set K' : Set (Space p.d) := t21r4UnitRegion z' (R / r.1) with hK'
  -- the sets are images of the unit-scale sets
  have hφ0 : φ 0 = c := t21r4Dil_zero r c
  have hφz : φ z' = 0 := φ.apply_symm_apply 0
  have hK : (HigherDimLFPP.DGZ.cbox c (64 * r.1) \ HigherDimLFPP.DGZ.obox c r.1) ∩
      cappedConstraint 0 R = φ '' K' := by
    rw [hK', t21r4UnitRegion, image_inter φ.injective, image_sdiff φ.injective,
      t21r4_dil_image_cbox, t21r4_dil_image_obox, t21r4_dil_image_capped, hφ0, hφz,
      mul_comm r.1 64, mul_one, mul_div_cancel₀ R r.2.ne']
  have hhole : HigherDimLFPP.DGZ.cbox c r.1 = φ '' HigherDimLFPP.DGZ.cbox (0 : Space p.d) 1 := by
    rw [t21r4_dil_image_cbox, hφ0, mul_one]
  have houter : HigherDimLFPP.DGZ.obox c (64 * r.1) =
      φ '' HigherDimLFPP.DGZ.obox (0 : Space p.d) 64 := by
    rw [t21r4_dil_image_obox, hφ0, mul_comm]
  -- the internal metric of the image region
  have he : ∀ x y, E h (φ.toEquiv x, φ.toEquiv y) =
      ENNReal.ofReal σ * E (t21r4Recentre r c h) (x, y) := fun x y => hh x y
  have hrho : (fun a b => localRho (E h).toExtMetric (φ '' K') (φ a) (φ b)) =
      fun a b => ENNReal.ofReal σ * localRho (E (t21r4Recentre r c h)).toExtMetric K' a b := by
    funext a b
    exact S14.internal_image_of_dist_eq (E (t21r4Recentre r c h)) (E h) φ.toEquiv hσ0
      ENNReal.ofReal_ne_top he K' a b
  rw [hK, hhole, houter, t21r4_localCoreExcess_equiv, hrho,
    localCoreExcess_const_mul _ hσ0 ENNReal.ofReal_ne_top, hunit,
    localCoreExcess_unit_mul _ _ _ _ _ one_pos hσ, ← mul_assoc,
    ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one, one_mul]
  rfl

/-! ## The target -/

/-- **T21-R4, from the unit-scale clipped (13.1) moments.** For a strong rule `E` whose unit-scale
clipped cores have (13.1)'s moments, for every `C > 0`, `κc > 0`, `δ₀`, `ℓ` and `pH ≥ 0` there is
one finite `M'` with `S21ChainCoreMoments p E C κc δ₀ ρ ℓ pH M'` for every `ρ > 0`. The retained
cores are the hypothesis' variables composed with the recentring map. -/
theorem t21r4_chainCoreMoments (p : Parameters) (E : Rule p) (hS : Strong p E)
    (hY : T21UnitClippedCoreMoments p E) {C κc : ℝ} (hC : 0 < C) (hκc : 0 < κc) (δ₀ : ℝ)
    (ℓ : ℕ) {pH : ℝ} (hpH : 0 ≤ pH) :
    ∃ M' : ℝ≥0∞, M' < ⊤ ∧ ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p E C κc δ₀ ρ ℓ pH M' := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d with hμ
  set m : ℝ := 2 * (pH * (ℓ : ℝ) * 3 + 1) with hmdef
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hm1 : 1 ≤ m := by
    have : 0 ≤ pH * (ℓ : ℝ) * 3 := by positivity
    linarith
  obtain ⟨M, hMtop, hM⟩ := hY (κc / C) (div_pos hκc hC) m (by linarith)
  refine ⟨2 ^ (m - 1) * (M + ENNReal.ofReal δ₀ ^ m), ?_, ?_⟩
  · refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by norm_num)) ?_
    exact ENNReal.add_lt_top.mpr ⟨hMtop,
      ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top⟩
  intro ρ hρ R hR c
  have hr : ∀ k : ℕ, 0 < ρ * R / 128 * 64⁻¹ ^ k := fun k => by positivity
  choose Y hYm hYdom hYmom using fun k : ℕ =>
    hM ((t21r4Dil ⟨_, hr k⟩ c).symm 0) (R / (ρ * R / 128 * 64⁻¹ ^ k)) (div_pos hR (hr k))
  refine ⟨fun k h => (hYm k).mk (Y k) (t21r4Recentre ⟨_, hr k⟩ c h), fun k => ?_, fun k => ?_⟩
  · -- domination
    obtain ⟨hg, hmap⟩ := t21r4_recentre_measurable_map p ⟨_, hr k⟩ c
    have h1 := t21r4_core_ae_eq p E hS ⟨_, hr k⟩ c R (κc / C)
    have h2' : ∀ᵐ h' ∂μ, t21r4UnitCore p E ((t21r4Dil ⟨_, hr k⟩ c).symm 0)
        (R / (ρ * R / 128 * 64⁻¹ ^ k)) (κc / C) h' ≤ (hYm k).mk (Y k) h' := by
      filter_upwards [hYdom k, (hYm k).ae_eq_mk] with h' hle heq
      rw [← heq]; exact hle
    have h2 := (MeasurePreserving.mk hg hmap).quasiMeasurePreserving.ae h2'
    filter_upwards [h1, h2] with h e1 e2
    unfold s21ChainCore
    refine le_of_eq_of_le ?_ e2
    exact e1
  · -- the moment
    obtain ⟨hg, hmap⟩ := t21r4_recentre_measurable_map p ⟨_, hr k⟩ c
    set Z := (hYm k).mk (Y k) with hZ
    have hZm : Measurable Z := (hYm k).measurable_mk
    have hZmom : ∫⁻ y, Z y ^ m ∂μ ≤ M := by
      refine le_trans (le_of_eq ?_) (hYmom k)
      refine lintegral_congr_ae ?_
      filter_upwards [(hYm k).ae_eq_mk] with y hy
      rw [hZ, ← hy]
    have hF : Measurable fun y => (Z y + ENNReal.ofReal δ₀) ^ m :=
      (hZm.add measurable_const).pow_const m
    calc ∫⁻ h, (Z (t21r4Recentre ⟨_, hr k⟩ c h) + ENNReal.ofReal δ₀) ^ m ∂μ
        = ∫⁻ y, (Z y + ENNReal.ofReal δ₀) ^ m ∂(μ.map (t21r4Recentre ⟨_, hr k⟩ c)) :=
          (lintegral_map hF hg).symm
      _ = ∫⁻ y, (Z y + ENNReal.ofReal δ₀) ^ m ∂μ := by rw [hmap]
      _ ≤ ∫⁻ y, 2 ^ (m - 1) * (Z y ^ m + ENNReal.ofReal δ₀ ^ m) ∂μ :=
          lintegral_mono fun y => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hm1
      _ = 2 ^ (m - 1) * (∫⁻ y, Z y ^ m ∂μ + ENNReal.ofReal δ₀ ^ m) := by
          rw [lintegral_const_mul _ (show Measurable fun y => Z y ^ m + ENNReal.ofReal δ₀ ^ m from
              (hZm.pow_const m).add measurable_const),
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 2 ^ (m - 1) * (M + ENNReal.ofReal δ₀ ^ m) := by gcongr

/-- **T21-R4 in IF-15's form**: for every canonical strong rule, from the named input
`T21R4Input p`, the retained core moments `∀ ρ > 0, S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M'`
hold with one finite `M'`, chosen after `C, κc, δ₀, ℓ, pH`. -/
theorem t21r4_chainCoreMoments_canonical (p : Parameters) (hin : T21R4Input p) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan →
      ∀ {C κc : ℝ}, 0 < C → 0 < κc → ∀ (δ₀ : ℝ) (ℓ : ℕ) {pH : ℝ}, 0 ≤ pH →
        ∃ M' : ℝ≥0∞, M' < ⊤ ∧ ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M' :=
  fun Ecan hCan hS _ _ hC hκc δ₀ ℓ _ hpH =>
    t21r4_chainCoreMoments p Ecan hS (hin Ecan hCan hS) hC hκc δ₀ ℓ hpH

/-! ## The converse: the hypothesis asks no more than the target -/

/-- **Converse at one chain level.** If `S21ChainCoreMoments p E C κc δ₀ ρ ℓ pH M'` holds, then for
every `R > 0`, centre `c` and depth `k` the unit-scale clipped core with the corresponding clip
`K_{z',R/r_k}` (`z' = (c + r_k·)⁻¹(0)`) has `∫⁻ (core)^m ≤ M'`, `m = 2(3 pH ℓ + 1)` (lower integral;
no measurability is assumed). -/
theorem t21r4_unitMoment_of_chainCoreMoments (p : Parameters) (E : Rule p) (hS : Strong p E)
    {C κc δ₀ ρ pH : ℝ} {ℓ : ℕ} {M' : ℝ≥0∞} (hρ : 0 < ρ) (hpH : 0 ≤ pH)
    (hmom : S21ChainCoreMoments p E C κc δ₀ ρ ℓ pH M') {R : ℝ} (hR : 0 < R) (c : Space p.d)
    (k : ℕ) :
    ∫⁻ h, t21r4UnitCore p E ((t21r4Dil ⟨ρ * R / 128 * 64⁻¹ ^ k, by positivity⟩ c).symm 0)
        (R / (ρ * R / 128 * 64⁻¹ ^ k)) (κc / C) h ^ (2 * (pH * (ℓ : ℝ) * 3 + 1))
        ∂normLGFLaw p.d ≤ M' := by
  have hm0 : 0 ≤ 2 * (pH * (ℓ : ℝ) * 3 + 1) := by
    have : 0 ≤ pH * (ℓ : ℝ) * 3 := by positivity
    linarith
  obtain ⟨Yret, hdom, hM⟩ := hmom R hR c
  set r : Scale := ⟨ρ * R / 128 * 64⁻¹ ^ k, by positivity⟩ with hrdef
  obtain ⟨hg, hmap⟩ := t21r4_recentre_measurable_map p r c
  have h1 := t21r4_core_ae_eq p E hS r c R (κc / C)
  calc ∫⁻ h, t21r4UnitCore p E ((t21r4Dil r c).symm 0) (R / r.1) (κc / C) h ^
          (2 * (pH * (ℓ : ℝ) * 3 + 1)) ∂normLGFLaw p.d
      = ∫⁻ h, t21r4UnitCore p E ((t21r4Dil r c).symm 0) (R / r.1) (κc / C) h ^
          (2 * (pH * (ℓ : ℝ) * 3 + 1)) ∂(normLGFLaw p.d).map (t21r4Recentre r c) := by
        rw [hmap]
    _ ≤ ∫⁻ h, t21r4UnitCore p E ((t21r4Dil r c).symm 0) (R / r.1) (κc / C)
          (t21r4Recentre r c h) ^ (2 * (pH * (ℓ : ℝ) * 3 + 1)) ∂normLGFLaw p.d :=
        lintegral_map_le _ hg.aemeasurable
    _ ≤ ∫⁻ h, (Yret k h + ENNReal.ofReal δ₀) ^ (2 * (pH * (ℓ : ℝ) * 3 + 1)) ∂normLGFLaw p.d := by
        refine lintegral_mono_ae ?_
        filter_upwards [h1, hdom k] with h e1 e2
        refine ENNReal.rpow_le_rpow ?_ hm0
        rw [← e1]
        exact le_trans e2 le_self_add
    _ ≤ M' := hM k

/-- **Converse for the whole clip family.** If the retained core moments hold with `M'` for every
`ρ > 0`, then every unit-scale clipped core (every `z`, every `R > 0`) has `∫⁻ (core)^m ≤ M'`. So
`T21UnitClippedCoreMoments` at `ε = κc/C`, order `m` (with the core itself, when it is
a.e.-measurable) is also **necessary** for the target: the reduction loses nothing. -/
theorem t21r4_unitMoment_all_of_chainCoreMoments (p : Parameters) (E : Rule p) (hS : Strong p E)
    {C κc δ₀ pH : ℝ} {ℓ : ℕ} {M' : ℝ≥0∞} (hpH : 0 ≤ pH)
    (hmom : ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p E C κc δ₀ ρ ℓ pH M') (z : Space p.d) {R : ℝ}
    (hR : 0 < R) :
    ∫⁻ h, t21r4UnitCore p E z R (κc / C) h ^ (2 * (pH * (ℓ : ℝ) * 3 + 1)) ∂normLGFLaw p.d ≤ M' := by
  -- realize the clip `(z, R)` at depth `0`, top radius `ρ·1/128 = 1/R`, centre `-(1/R)·z`
  have hρ : 0 < 128 / R := by positivity
  have h := t21r4_unitMoment_of_chainCoreMoments p E hS hρ hpH (hmom _ hρ) one_pos
    (-((1 / R) • z)) 0
  have hr : (128 / R) * 1 / 128 * (64 : ℝ)⁻¹ ^ 0 = 1 / R := by
    field_simp
  have hz : (t21r4Dil ⟨(128 / R) * 1 / 128 * (64 : ℝ)⁻¹ ^ 0, by positivity⟩
      (-((1 / R) • z))).symm 0 = z := by
    apply (t21r4Dil _ _).injective
    rw [Homeomorph.apply_symm_apply, t21r4Dil_apply]
    simp only [hr]
    rw [one_div, neg_add_cancel]
  have hR' : 1 / ((128 / R) * 1 / 128 * (64 : ℝ)⁻¹ ^ 0) = R := by
    rw [hr]; field_simp
  rw [hz, hR'] at h
  exact h

end PositiveQMetric

#print axioms PositiveQMetric.t21r4_constrainedSpeedInf_equiv
#print axioms PositiveQMetric.t21r4_localCoreExcess_equiv
#print axioms PositiveQMetric.t21r4_dil_image_cbox
#print axioms PositiveQMetric.t21r4_dil_image_obox
#print axioms PositiveQMetric.t21r4_dil_image_capped
#print axioms PositiveQMetric.t21r4_recentre_measurable_map
#print axioms PositiveQMetric.t21r4_core_ae_eq
#print axioms PositiveQMetric.t21r4_chainCoreMoments
#print axioms PositiveQMetric.t21r4_chainCoreMoments_canonical
#print axioms PositiveQMetric.t21r4_unitMoment_of_chainCoreMoments
#print axioms PositiveQMetric.t21r4_unitMoment_all_of_chainCoreMoments
