import SmallParameterAllDim.Conformal.Deriv
import SmallParameterAllDim.Planar.Main
import SmallParameterAllDim.Planar.Reverse
import SmallGammaGeodesics.CC.Master
import SmallGammaGeodesics.CC.MasterLE
import ConformalDimension.Planar.GFF
import HigherDimLQGMetric.Metric.ContMetric
import HigherDimLQGMetric.Field.LGFPlusCont
import Mathlib.Analysis.Complex.Conformal

/-!
# The conformal identity in `d = 2` for the every-dimension predicate (packet PR-C17, ruling D17)

AUD-C0 (`planning/audits/AUD-C0.md`, finding M1) found that no packet proves `MobCovRd 2`, while G's Props 9.1–9.2
(G p. 27, "Fix d ≥ 2") consume (1.3) in every `d ≥ 2`. This file proves

* `SmallParameterAllDim.Mob.mobCovRd_two` — for `0 < γ < 2`, `ξ = ξ_γ` and every `E` with
  `IsStrongExpMetric 2 ξ (distExp 2 ξ) E`: `MobCovRd 2 ξ (distExp 2 ξ) E`.

Route (AUD-C0 M1):
1. `E` comes from a strong γ-LQG metric `untransport E` of Gwynne–Miller (`Planar.isStrongLQGMetric_untransport`,
   `distExp_two_xiGamma`), and SmallGammaGeodesics proves the planar coupled covariance
   `CC.ConfCov γ (untransport E)` for holomorphic injective maps (`masterCCStrong_of_masterCCLE masterCCLE_holds`).
2. The class `IsMobNbhd` in `d = 2` contains orientation-reversing maps. `ori ϕ x = Im(conj a · b)` with
   `a = Dϕ(x) e(1)`, `b = Dϕ(x) e(i)` (the determinant of `Dϕ(x)` in complex coordinates) is continuous and nonzero on
   `W` (`Dϕ(x)` is conformal: complex-linear, `ori = |a|²`, or conjugate-linear, `ori = −|a|²`), so
   `W₊ = {ori > 0}`, `W₋ = {ori < 0}` are open and split `W`.
3. On `W₊` the map `e⁻¹ ∘ ϕ ∘ e` is holomorphic with `|ϕ'| = σ`; pullbacks, couplings, the GFF law and internal
   metrics transport through `e = cToR2` (`mobCovAt_pos`).
4. On `W₋`, `ϕ ∘ R` (`R` the reflection `e ∘ conj ∘ e⁻¹`) has `ori > 0`; the coupling of `h ∘ R` follows from that of `h`,
   and `Planar.planar_orthogonal` (pathwise orthogonal covariance, reflections included) carries the identity back
   (`mobCovAt_neg`).
5. Across `V₊ = V ∩ W₊` and `V₋ = V ∩ W₋` both sides are `⊤` (`internal_union_cross`); inside each part the internal
   metric of `V` is that of the part (`internal_union_left`), and likewise on the image side.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd cToR2)
open LQGMetric.MetricGeometry (internalEDist internalEDist_anti internalEDist_le_pathLength)

/-! ## 1. Internal metrics of a disjoint union of open sets -/

section Glue

variable {d : ℕ}

/-- A path inside `A ∪ B` (`A`, `B` disjoint open) that starts in `A` stays in `A`. -/
theorem path_mem_left (D : ContMetric d) {A B : Set (Rd d)} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) {x y : Rd d} (hx : x ∈ A) (γ : Path (D.pt x) (D.pt y))
    (hγ : ∀ t, γ t ∈ D.pt '' (A ∪ B)) (t : unitInterval) : γ t ∈ D.pt '' A := by
  have hinj : Function.Injective D.pt := fun a b h => h
  have hsub : range γ ⊆ D.pt '' A ∪ D.pt '' B := by
    rintro _ ⟨s, rfl⟩
    rw [← image_union]
    exact hγ s
  have hdisj : Disjoint (D.pt '' A) (D.pt '' B) := (disjoint_image_iff hinj).2 hAB
  have hne : (range γ ∩ D.pt '' A).Nonempty := ⟨γ 0, mem_range_self 0, by rw [γ.source]; exact mem_image_of_mem _ hx⟩
  exact IsPreconnected.subset_left_of_subset_union (D.isOpen_image_pt hA) (D.isOpen_image_pt hB) hdisj hsub hne
    (isPreconnected_range γ.continuous) (mem_range_self t)

/-- Inside one of two disjoint open parts, the internal metric of the union is that of the part. -/
theorem internal_union_left (D : ContMetric d) {A B : Set (Rd d)} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) {x y : Rd d} (hx : x ∈ A) :
    D.internal (A ∪ B) x y = D.internal A x y := by
  unfold ContMetric.internal
  refine le_antisymm (internalEDist_anti (image_mono subset_union_left) _ _) ?_
  exact le_iInf fun γ => internalEDist_le_pathLength γ.1 (path_mem_left D hA hB hAB hx γ.1 γ.2)

/-- Across two disjoint open parts, the internal metric of the union is `⊤`. -/
theorem internal_union_cross (D : ContMetric d) {A B : Set (Rd d)} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) {x y : Rd d} (hx : x ∈ A) (hy : y ∈ B) :
    D.internal (A ∪ B) x y = ⊤ := by
  unfold ContMetric.internal internalEDist
  refine eq_top_iff.2 (le_iInf fun γ => ?_)
  exfalso
  have h1 := path_mem_left D hA hB hAB hx γ.1 γ.2 1
  rw [γ.1.target] at h1
  obtain ⟨a, ha, hay⟩ := h1
  exact hAB.ne_of_mem ha hy hay

end Glue

/-! ## 2. Orientation in complex coordinates -/

section Orientation

/-- **The orientation of `Dϕ(x)`** in complex coordinates: `Im(conj a · b)` with `a = e⁻¹(Dϕ(x) e(1))`,
`b = e⁻¹(Dϕ(x) e(i))`, `e = cToR2` (this is the determinant of `Dϕ(x)`). -/
def ori (ϕ : Rd 2 → Rd 2) (x : Rd 2) : ℝ :=
  (conj (cToR2.symm (fderiv ℝ ϕ x (cToR2 1))) * cToR2.symm (fderiv ℝ ϕ x (cToR2 Complex.I))).im

/-- A conformal `ℝ`-linear map of `ℂ` is complex-linear with `Im(conj (L 1) · L i) > 0`, or has `Im(conj (L 1) · L i) < 0`
(conjugate-linear). -/
theorem conformal_cases {L : ℂ →L[ℝ] ℂ} (hL : IsConformalMap L) :
    (0 < (conj (L 1) * L Complex.I).im ∧ ∃ map : ℂ →L[ℂ] ℂ, map.restrictScalars ℝ = L) ∨
      (conj (L 1) * L Complex.I).im < 0 := by
  have hne : L 1 ≠ 0 := fun h => one_ne_zero (hL.injective (h.trans (map_zero L).symm))
  rcases (isConformalMap_iff_is_complex_or_conj_linear.1 hL).1 with ⟨map, hmap⟩ | ⟨map, hmap⟩
  · left
    have hL' : ∀ z, L z = map z := fun z => by rw [← hmap]; rfl
    have hI : L Complex.I = Complex.I * L 1 := by
      rw [hL', hL', ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    refine ⟨?_, map, hmap⟩
    have hpos := Complex.normSq_pos.2 hne
    rw [Complex.normSq_apply] at hpos
    rw [hI]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    nlinarith
  · right
    have hL' : ∀ z, L z = map (conj z) := fun z => by
      have := congrArg (fun F : ℂ →L[ℝ] ℂ => F (conj z)) hmap
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_conj] at this
      exact this.symm
    have hI : L Complex.I = -(Complex.I * L 1) := by
      rw [hL', hL', Complex.conj_I, map_one, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, map_neg]
    have hpos := Complex.normSq_pos.2 hne
    rw [Complex.normSq_apply] at hpos
    rw [hI]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.neg_im, Complex.neg_re]
    nlinarith

variable {ϕ : Rd 2 → Rd 2} {σ : Rd 2 → ℝ} {W V : Set (Rd 2)}

/-- `ori ϕ` is continuous on `W`. -/
theorem continuousOn_ori (hϕ : IsMobNbhd ϕ σ W V) : ContinuousOn (ori ϕ) W := by
  have hD : ContinuousOn (fun x => fderiv ℝ ϕ x) W :=
    hϕ.contDiffOn_map.continuousOn_fderiv_of_isOpen hϕ.isOpen_W (by simp)
  have h1 : ContinuousOn (fun x => cToR2.symm (fderiv ℝ ϕ x (cToR2 1))) W :=
    cToR2.symm.continuous.comp_continuousOn (hD.clm_apply continuousOn_const)
  have h2 : ContinuousOn (fun x => cToR2.symm (fderiv ℝ ϕ x (cToR2 Complex.I))) W :=
    cToR2.symm.continuous.comp_continuousOn (hD.clm_apply continuousOn_const)
  exact Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn h1).mul h2)

end Orientation

/-! ## 3. The orientation-preserving case: transport to `ℂ` and SmallGammaGeodesics' `ConfCov` -/

section Holo

open ConformalDimension.Planar (ofR2 toR2_ofR2 pushTest pushTest_apply eCM eCM_apply eSymmCM_apply
  isWholePlaneGFF_ofR2 measurable_comp_eCM integral_comp_cToR2 integral_comp_cToR2_symm)

variable {ϕ : Rd 2 → Rd 2} {σ : Rd 2 → ℝ} {W V : Set (Rd 2)}

/-- `ϕ` in complex coordinates: `e⁻¹ ∘ ϕ ∘ e : ℂ → ℂ`. -/
def toC (ϕ : Rd 2 → Rd 2) (z : ℂ) : ℂ := cToR2.symm (ϕ (cToR2 z))

/-- the real derivative of `toC ϕ` at `z`: `e⁻¹ ∘ Dϕ(e z) ∘ e` -/
def derivC (ϕ : Rd 2 → Rd 2) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (cToR2.symm.toContinuousLinearEquiv : Rd 2 →L[ℝ] ℂ).comp
    ((fderiv ℝ ϕ (cToR2 z)).comp (cToR2.toContinuousLinearEquiv : ℂ →L[ℝ] Rd 2))

theorem derivC_apply (ϕ : Rd 2 → Rd 2) (z v : ℂ) :
    derivC ϕ z v = cToR2.symm (fderiv ℝ ϕ (cToR2 z) (cToR2 v)) := rfl

theorem hasFDerivAt_toC (hϕ : IsMobNbhd ϕ σ W V) {z : ℂ} (hz : cToR2 z ∈ W) :
    HasFDerivAt (toC ϕ) (derivC ϕ z) z :=
  (cToR2.symm.toContinuousLinearEquiv.hasFDerivAt).comp z
    ((hϕ.hasFDerivAt hz).comp z cToR2.toContinuousLinearEquiv.hasFDerivAt)

theorem isConformalMap_derivC (hϕ : IsMobNbhd ϕ σ W V) {z : ℂ} (hz : cToR2 z ∈ W) :
    IsConformalMap (derivC ϕ z) :=
  cToR2.symm.toLinearIsometry.isConformalMap.comp
    ((hϕ.isConformalMap_fderiv hz).comp cToR2.toLinearIsometry.isConformalMap)

theorem ori_eq (ϕ : Rd 2 → Rd 2) (z : ℂ) :
    ori ϕ (cToR2 z) = (conj (derivC ϕ z 1) * derivC ϕ z Complex.I).im := rfl

/-- `ori ϕ ≠ 0` on `W`. -/
theorem ori_ne_zero (hϕ : IsMobNbhd ϕ σ W V) {x : Rd 2} (hx : x ∈ W) : ori ϕ x ≠ 0 := by
  have hx' : cToR2 (cToR2.symm x) ∈ W := by rwa [LinearIsometryEquiv.apply_symm_apply]
  have h := conformal_cases (isConformalMap_derivC hϕ hx')
  rw [← ori_eq, LinearIsometryEquiv.apply_symm_apply] at h
  rcases h with ⟨h, -⟩ | h
  · exact h.ne'
  · exact h.ne

/-- Where `ori ϕ > 0`, `toC ϕ` is holomorphic with `|(toC ϕ)'| = σ`. -/
theorem holo_of_ori_pos (hϕ : IsMobNbhd ϕ σ W V) {z : ℂ} (hz : cToR2 z ∈ W) (hpos : 0 < ori ϕ (cToR2 z)) :
    DifferentiableAt ℂ (toC ϕ) z ∧ ‖deriv (toC ϕ) z‖ = σ (cToR2 z) := by
  rcases conformal_cases (isConformalMap_derivC hϕ hz) with ⟨-, map, hmap⟩ | hneg
  · have hF : HasFDerivAt (toC ϕ) map z := hasFDerivAt_of_restrictScalars ℝ (hasFDerivAt_toC hϕ hz) hmap
    refine ⟨hF.differentiableAt, ?_⟩
    rw [hF.hasDerivAt.deriv]
    have : map 1 = derivC ϕ z 1 := by rw [← hmap]; rfl
    rw [this, derivC_apply, LinearIsometryEquiv.norm_map, hϕ.fderiv_conformal hz, LinearIsometryEquiv.norm_map,
      norm_one, mul_one]
  · rw [ori_eq] at hpos
    exact absurd hpos (not_lt.2 hneg.le)

/-- The holomorphic class of SmallGammaGeodesics. -/
theorem isConfNbhd_toC (hϕ : IsMobNbhd ϕ σ W V) (hpos : ∀ x ∈ W, 0 < ori ϕ x) :
    SmallGammaGeodesics.CC.IsConfNbhd (toC ϕ) (cToR2 ⁻¹' W) (cToR2 ⁻¹' V) where
  isOpen_W := hϕ.isOpen_W.preimage cToR2.continuous
  isOpen_V := hϕ.isOpen_V.preimage cToR2.continuous
  isBounded_V := cToR2.antilipschitz.isBounded_preimage hϕ.isBounded_V
  closure_subset := (cToR2.continuous.closure_preimage_subset V).trans (preimage_mono hϕ.closure_subset)
  differentiableOn := fun _z hz => (holo_of_ori_pos hϕ hz (hpos _ hz)).1.differentiableWithinAt
  injOn := fun _a ha _b hb hab => cToR2.injective (hϕ.injOn ha hb (cToR2.symm.injective hab))

/-- `|(toC ϕ)'(e⁻¹ x)| = σ x` on `W`. -/
theorem norm_deriv_toC (hϕ : IsMobNbhd ϕ σ W V) (hpos : ∀ x ∈ W, 0 < ori ϕ x) {x : Rd 2} (hx : x ∈ W) :
    ‖deriv (toC ϕ) (cToR2.symm x)‖ = σ x := by
  have hx' : cToR2 (cToR2.symm x) ∈ W := by rwa [LinearIsometryEquiv.apply_symm_apply]
  rw [(holo_of_ori_pos hϕ hx' (hpos _ hx')).2, LinearIsometryEquiv.apply_symm_apply]

theorem symm_mem_preimage_iff {x : Rd 2} {S : Set (Rd 2)} : cToR2.symm x ∈ cToR2 ⁻¹' S ↔ x ∈ S := by
  rw [mem_preimage, LinearIsometryEquiv.apply_symm_apply]

/-- **The coupling transports**: a Möbius coupling on `ℝ²` is a conformal coupling of SmallGammaGeodesics on `ℂ`. -/
theorem isConfCoupling_toC (hϕ : IsMobNbhd ϕ σ W V) (hpos : ∀ x ∈ W, 0 < ori ϕ x) {γ Q : ℝ}
    (hQ : Q = LQGMetric.Q γ) {h hbar : DistRd 2} {f : C(Rd 2, ℝ)}
    (hc : IsMobCoupling Q ϕ σ W V h hbar f) :
    SmallGammaGeodesics.CC.IsConfCoupling γ (toC ϕ) (cToR2 ⁻¹' W) (cToR2 ⁻¹' V) (ofR2 h) (ofR2 hbar)
      (f.comp eCM) := by
  intro g τg hg hτ
  have hpull : IsMobPull ϕ σ W (pushTest g) (pushTest τg) := by
    intro x
    rw [pushTest_apply, hτ]
    by_cases hx : x ∈ W
    · rw [indicator_of_mem (symm_mem_preimage_iff.2 hx), indicator_of_mem hx, norm_deriv_toC hϕ hpos hx,
        pushTest_apply]
      simp only [toC, LinearIsometryEquiv.apply_symm_apply]
    · rw [indicator_of_notMem (mt symm_mem_preimage_iff.1 hx), indicator_of_notMem hx]
  have hsupp : tsupport (pushTest g : Rd 2 → ℝ) ⊆ ϕ '' V := by
    have : (pushTest g : Rd 2 → ℝ) = (g : ℂ → ℝ) ∘ cToR2.symm.toHomeomorph := rfl
    rw [this, tsupport_comp_eq_preimage]
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hg hy
    refine ⟨cToR2 z, hz, ?_⟩
    have := congrArg cToR2 hzy
    simpa [toC] using this
  have key := hc (pushTest g) (pushTest τg) hsupp hpull
  have e2 : ∫ x, Real.log ‖deriv (toC ϕ) x‖ * τg x = ∫ x, Real.log (σ x) * pushTest τg x := by
    refine (integral_comp_cToR2_symm (fun z => Real.log ‖deriv (toC ϕ) z‖ * τg z)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Real.log ‖deriv (toC ϕ) (cToR2.symm x)‖ * τg (cToR2.symm x) = Real.log (σ x) * τg (cToR2.symm x)
    by_cases hx : x ∈ W
    · rw [norm_deriv_toC hϕ hpos hx]
    · have : τg (cToR2.symm x) = 0 := by
        rw [hτ, indicator_of_notMem (mt symm_mem_preimage_iff.1 hx)]
      rw [this, mul_zero, mul_zero]
  have e3 : ∫ y, (f.comp eCM) y * g y = ∫ y, f y * pushTest g y := by
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
      (integral_comp_cToR2 (fun x => f x * pushTest g x))
    simp [eCM_apply, pushTest_apply]
  rw [e2, e3, ← hQ]
  exact key

/-- Internal metrics through `M⁻¹`: `M(x, y; U) = (M⁻¹ M)(e⁻¹ x, e⁻¹ y; e⁻¹ U)`. -/
theorem internal_ofR2Metric (M : ContMetric 2) (U : Set (Rd 2)) (x y : Rd 2) :
    M.internal U x y = (Planar.ofR2Metric M).internal (cToR2 ⁻¹' U) (cToR2.symm x) (cToR2.symm y) := by
  have := ConformalDimension.Planar.internal_toR2Metric (Planar.ofR2Metric M) U x y
  rwa [Planar.toR2Metric_ofR2Metric] at this

theorem image_toC (ϕ : Rd 2 → Rd 2) (V : Set (Rd 2)) : toC ϕ '' (cToR2 ⁻¹' V) = cToR2 ⁻¹' (ϕ '' V) := by
  ext u
  simp only [mem_image, mem_preimage, toC]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨cToR2 z, hz, by rw [LinearIsometryEquiv.apply_symm_apply]⟩
  · rintro ⟨x, hx, hxu⟩
    refine ⟨cToR2.symm x, by rwa [LinearIsometryEquiv.apply_symm_apply], ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply, hxu, LinearIsometryEquiv.symm_apply_apply]

end Holo

/-- **The conclusion of `MobCovRd` for one map** (`MobCovRd d ξ Q D ↔ ∀ ϕ σ W V, IsMobNbhd ϕ σ W V →
MobCovAt Q D ϕ σ W V`, by definition). -/
def MobCovAt {d : ℕ} (Q : ℝ) (D : DistRd d → ContMetric d) (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)) :
    Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h hbar : Ω → DistRd d) (f : Ω → C(Rd d, ℝ)),
    IsWholeSpaceLGF h P → IsWholeSpaceLGF hbar P → Measurable f →
    (∀ᵐ ω ∂P, IsMobCoupling Q ϕ σ W V (h ω) (hbar ω) (f ω)) →
    ∀ᵐ ω ∂P, ∀ z ∈ V, ∀ w ∈ V,
      (D (h ω)).internal V z w = mobMetric D ϕ V (hbar ω) (f ω) z w

theorem mobCovRd_iff_mobCovAt {d : ℕ} {ξ Q : ℝ} {D : DistRd d → ContMetric d} :
    MobCovRd d ξ Q D ↔ ∀ (ϕ : Rd d → Rd d) (σ : Rd d → ℝ) (W V : Set (Rd d)), IsMobNbhd ϕ σ W V →
      MobCovAt Q D ϕ σ W V :=
  Iff.rfl

section HoloMain

open ConformalDimension.Planar (ofR2 toR2_ofR2 eCM eCM_apply eSymmCM_apply isWholePlaneGFF_ofR2
  measurable_comp_eCM)

variable {ϕ : Rd 2 → Rd 2} {σ : Rd 2 → ℝ} {W V : Set (Rd 2)}

/-- **The orientation-preserving case** (holomorphic in complex coordinates): SmallGammaGeodesics' `ConfCov` for the
strong γ-LQG metric `untransport E`, transported to `ℝ²`. -/
theorem mobCovAt_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {E : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E)
    (hϕ : IsMobNbhd ϕ σ W V) (hpos : ∀ x ∈ W, 0 < ori ϕ x) :
    MobCovAt (distExp 2 (LQGMetric.xiGamma γ)) E ϕ σ W V := by
  have hQ : distExp 2 (LQGMetric.xiGamma γ) = 2 / γ + γ / 2 := distExp_two_xiGamma γ hγ0 hγ2
  have hD : LQGMetric.IsStrongLQGMetric γ (Planar.untransport E) :=
    Planar.isStrongLQGMetric_untransport rfl (hQ ▸ hE)
  have hCC := SmallGammaGeodesics.CC.masterCCStrong_of_masterCCLE SmallGammaGeodesics.CC.masterCCLE_holds
    γ hγ0 hγ2 _ hD
  intro Ω _ P _ h hbar f hh hhb hf hc
  have key := hCC (toC ϕ) _ _ (isConfNbhd_toC hϕ hpos) P (fun ω => ofR2 (h ω)) (fun ω => ofR2 (hbar ω))
    (fun ω => (f ω).comp eCM) (isWholePlaneGFF_ofR2 hh) (isWholePlaneGFF_ofR2 hhb)
    (measurable_comp_eCM.comp hf)
    (by filter_upwards [hc] with ω hω using isConfCoupling_toC hϕ hpos hQ hω)
  filter_upwards [key] with ω hω z hz w hw
  have h1 := hω _ (symm_mem_preimage_iff.2 hz) _ (symm_mem_preimage_iff.2 hw)
  unfold SmallGammaGeodesics.CC.confMetric at h1
  unfold mobMetric
  rw [internal_ofR2Metric, internal_ofR2Metric]
  have hsym : ∀ u, toC ϕ (cToR2.symm u) = cToR2.symm (ϕ u) := fun u => by
    simp only [toC, LinearIsometryEquiv.apply_symm_apply]
  rw [image_toC, hsym, hsym] at h1
  have hL : Planar.untransport E (ofR2 (h ω)) = Planar.ofR2Metric (E (h ω)) := by
    rw [Planar.untransport, toR2_ofR2]
  have hcomp : ((f ω).comp eCM).comp ConformalDimension.Planar.eSymmCM = f ω :=
    ContinuousMap.ext fun x => by simp [eCM_apply, eSymmCM_apply]
  have hR : Planar.untransport E (LQGMetric.addFun (ofR2 (hbar ω)) ((f ω).comp eCM)) =
      Planar.ofR2Metric (E (addFun (hbar ω) (f ω))) := by
    rw [Planar.untransport, Planar.toR2_addFun, toR2_ofR2, hcomp]
  rw [hL, hR] at h1
  exact h1

end HoloMain

/-! ## 4. Restriction to a sub-domain -/

section Restrict

variable {d : ℕ} {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}

/-- The class restricts to smaller domains. -/
theorem IsMobNbhd.restrict (hϕ : IsMobNbhd ϕ σ W V) {W' V' : Set (Rd d)} (hW' : IsOpen W') (hW'W : W' ⊆ W)
    (hV' : IsOpen V') (hV'V : V' ⊆ V) (hcl : closure V' ⊆ W') : IsMobNbhd ϕ σ W' V' where
  isOpen_W := hW'
  isOpen_V := hV'
  isBounded_V := hϕ.isBounded_V.subset hV'V
  closure_subset := hcl
  contDiffOn_map := hϕ.contDiffOn_map.mono hW'W
  contDiffOn_scale := hϕ.contDiffOn_scale.mono hW'W
  scale_pos := fun x hx => hϕ.scale_pos x (hW'W hx)
  dist_sq := fun x hx y hy => hϕ.dist_sq x (hW'W hx) y (hW'W hy)

/-- Couplings restrict to smaller domains (the pullbacks agree, by injectivity of `ϕ` on `W`). -/
theorem IsMobCoupling.restrict {Q : ℝ} {h hbar : DistRd d} {f : C(Rd d, ℝ)} (hϕ : IsMobNbhd ϕ σ W V)
    {W' V' : Set (Rd d)} (hW'W : W' ⊆ W) (hV'W' : V' ⊆ W') (hV'V : V' ⊆ V)
    (hc : IsMobCoupling Q ϕ σ W V h hbar f) : IsMobCoupling Q ϕ σ W' V' h hbar f := by
  intro g τg hg hτ
  refine hc g τg (hg.trans (image_mono hV'V)) fun x => ?_
  rw [hτ x]
  by_cases hxW' : x ∈ W'
  · rw [indicator_of_mem hxW', indicator_of_mem (hW'W hxW')]
  · rw [indicator_of_notMem hxW']
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW]
      have : g (ϕ x) = 0 := by
        by_contra hne
        obtain ⟨v, hv, hvx⟩ := hg (subset_tsupport _ hne)
        exact hxW' (hϕ.injOn (hW'W (hV'W' hv)) hxW hvx ▸ hV'W' hv)
      rw [this, mul_zero]
    · rw [indicator_of_notMem hxW]

end Restrict

/-! ## 5. The orientation-reversing case: a reflection and planar orthogonal covariance -/

section Reflect

/-- The reflection `R = e ∘ conj ∘ e⁻¹` of `ℝ²`. -/
def refl : Rd 2 ≃ₗᵢ[ℝ] Rd 2 := cToR2.symm.trans (Complex.conjLIE.trans cToR2)

theorem refl_apply (x : Rd 2) : refl x = cToR2 (conj (cToR2.symm x)) := rfl

theorem refl_refl (x : Rd 2) : refl (refl x) = x := by
  simp [refl_apply]

theorem refl_symm_apply (x : Rd 2) : refl.symm x = refl x := by
  rw [LinearIsometryEquiv.symm_apply_eq, refl_refl]

variable {ϕ : Rd 2 → Rd 2} {σ : Rd 2 → ℝ} {W V : Set (Rd 2)}

/-- `ϕ ∘ R` is in the class on `R⁻¹ W`, `R⁻¹ V`. -/
theorem IsMobNbhd.reflect (hϕ : IsMobNbhd ϕ σ W V) :
    IsMobNbhd (fun x => ϕ (refl x)) (fun x => σ (refl x)) (refl ⁻¹' W) (refl ⁻¹' V) where
  isOpen_W := hϕ.isOpen_W.preimage refl.continuous
  isOpen_V := hϕ.isOpen_V.preimage refl.continuous
  isBounded_V := refl.antilipschitz.isBounded_preimage hϕ.isBounded_V
  closure_subset := (refl.continuous.closure_preimage_subset V).trans (preimage_mono hϕ.closure_subset)
  contDiffOn_map := hϕ.contDiffOn_map.comp refl.contDiff.contDiffOn (fun _ hx => hx)
  contDiffOn_scale := hϕ.contDiffOn_scale.comp refl.contDiff.contDiffOn (fun _ hx => hx)
  scale_pos := fun x hx => hϕ.scale_pos _ hx
  dist_sq := fun x hx y hy => by
    rw [hϕ.dist_sq _ hx _ hy, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The reflection reverses the orientation. -/
theorem ori_reflect (ϕ : Rd 2 → Rd 2) (x : Rd 2) : ori (fun y => ϕ (refl y)) x = -ori ϕ (refl x) := by
  have hD : fderiv ℝ (fun y => ϕ (refl y)) x =
      (fderiv ℝ ϕ (refl x)).comp (refl.toContinuousLinearEquiv : Rd 2 →L[ℝ] Rd 2) :=
    refl.toContinuousLinearEquiv.comp_right_fderiv (f := ϕ)
  have h1 : refl (cToR2 1) = cToR2 1 := by simp [refl_apply]
  have hI : refl (cToR2 Complex.I) = -cToR2 Complex.I := by simp [refl_apply]
  have h1' : (refl.toContinuousLinearEquiv : Rd 2 →L[ℝ] Rd 2) (cToR2 1) = cToR2 1 := h1
  have hI' : (refl.toContinuousLinearEquiv : Rd 2 →L[ℝ] Rd 2) (cToR2 Complex.I) = -cToR2 Complex.I := hI
  unfold ori
  rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1', hI', map_neg, map_neg, mul_neg,
    Complex.neg_im]

/-- The coupling of `h` for `ϕ` is a coupling of `h ∘ R` for `ϕ ∘ R`. -/
theorem IsMobCoupling.reflect {Q : ℝ} {h hbar : DistRd 2} {f : C(Rd 2, ℝ)}
    (hc : IsMobCoupling Q ϕ σ W V h hbar f) :
    IsMobCoupling Q (fun x => ϕ (refl x)) (fun x => σ (refl x)) (refl ⁻¹' W) (refl ⁻¹' V)
      (HigherDimLQGContinuity.rotDistRd refl h) hbar f := by
  intro g τg hg hτ
  have himg : (fun x => ϕ (refl x)) '' (refl ⁻¹' V) = ϕ '' V := by
    rw [← image_image (g := ϕ), image_preimage_eq V refl.surjective]
  have hpull : IsMobPull ϕ σ W g (HigherDimLQGContinuity.testRotPull refl τg) := by
    intro y
    rw [HigherDimLQGContinuity.testRotPull_apply, hτ]
    by_cases hy : y ∈ W
    · have hy' : refl.symm y ∈ refl ⁻¹' W := by rw [mem_preimage, LinearIsometryEquiv.apply_symm_apply]; exact hy
      rw [indicator_of_mem hy', indicator_of_mem hy]
      simp only [LinearIsometryEquiv.apply_symm_apply]
    · have hy' : refl.symm y ∉ refl ⁻¹' W := by rw [mem_preimage, LinearIsometryEquiv.apply_symm_apply]; exact hy
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  have key := hc g _ (himg ▸ hg) hpull
  have hint : ∫ x, Real.log (σ (refl x)) * τg x =
      ∫ y, Real.log (σ y) * HigherDimLQGContinuity.testRotPull refl τg y := by
    have := refl.measurePreserving.integral_comp refl.toHomeomorph.measurableEmbedding
      (fun y => Real.log (σ y) * HigherDimLQGContinuity.testRotPull refl τg y)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [HigherDimLQGContinuity.testRotPull_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hint]
  exact key

theorem image_reflect (ϕ : Rd 2 → Rd 2) (V : Set (Rd 2)) : (fun x => ϕ (refl x)) '' (refl ⁻¹' V) = ϕ '' V := by
  rw [← image_image (g := ϕ), image_preimage_eq V refl.surjective]

/-- **The orientation-reversing case**: reduce to `ϕ ∘ R` (`mobCovAt_pos`) and undo `R` by planar orthogonal
covariance (`Planar.planar_orthogonal`, reflections included). -/
theorem mobCovAt_neg {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {E : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E)
    (hϕ : IsMobNbhd ϕ σ W V) (hneg : ∀ x ∈ W, ori ϕ x < 0) :
    MobCovAt (distExp 2 (LQGMetric.xiGamma γ)) E ϕ σ W V := by
  intro Ω _ P _ h hbar f hh hhb hf hc
  have hposR : ∀ x ∈ refl ⁻¹' W, 0 < ori (fun y => ϕ (refl y)) x := fun x hx => by
    rw [ori_reflect]
    linarith [hneg _ hx]
  have A := mobCovAt_pos hγ0 hγ2 hE hϕ.reflect hposR P (fun ω => HigherDimLQGContinuity.rotDistRd refl (h ω))
    hbar f (HigherDimLQGContinuity.isWholeSpaceLGF_rotDistRd hh refl) hhb hf
    (by filter_upwards [hc] with ω hω using hω.reflect)
  have B := Planar.planar_orthogonal hγ0 hγ2 hE refl P h hh.isLGFPlusCont
  filter_upwards [A, B] with ω hA hB z hz w hw
  have hEq : E (HigherDimLQGContinuity.rotDistRd refl (h ω)) = Planar.metricComp refl (E (h ω)) :=
    Subtype.ext (ContinuousMap.ext fun p => hB p.1 p.2)
  have hz' : refl z ∈ refl ⁻¹' V := by rw [mem_preimage, refl_refl]; exact hz
  have hw' : refl w ∈ refl ⁻¹' V := by rw [mem_preimage, refl_refl]; exact hw
  have h1 := hA (refl z) hz' (refl w) hw'
  have hpre : refl.symm ⁻¹' (refl ⁻¹' V) = V := by
    ext y
    simp only [mem_preimage, LinearIsometryEquiv.apply_symm_apply]
  rw [hEq, Planar.internal_metricComp, hpre, refl_refl, refl_refl] at h1
  unfold mobMetric at h1 ⊢
  rw [image_reflect] at h1
  simp only [refl_refl] at h1
  exact h1

end Reflect

/-! ## 6. The main theorem -/

/-- **The conformal identity (1.3) of G in `d = 2`** (AUD-C0 M1, packet C17): for `0 < γ < 2`, `ξ = ξ_γ`, every `E` with
`IsStrongExpMetric 2 ξ (distExp 2 ξ) E` satisfies the coupled whole-space Möbius covariance `MobCovRd 2 ξ (distExp 2 ξ) E`,
for every map of the class `IsMobNbhd` (orientation-preserving and orientation-reversing parts alike). -/
theorem mobCovRd_two {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {E : DistRd 2 → ContMetric 2}
    (hE : IsStrongExpMetric 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E) :
    MobCovRd 2 (LQGMetric.xiGamma γ) (distExp 2 (LQGMetric.xiGamma γ)) E := by
  intro ϕ σ W V hϕ Ω _ P _ h hbar f hh hhb hf hc
  set Wp := W ∩ ori ϕ ⁻¹' Ioi 0 with hWp_def
  set Wn := W ∩ ori ϕ ⁻¹' Iio 0 with hWn_def
  have hWp : IsOpen Wp := (continuousOn_ori hϕ).isOpen_inter_preimage hϕ.isOpen_W isOpen_Ioi
  have hWn : IsOpen Wn := (continuousOn_ori hϕ).isOpen_inter_preimage hϕ.isOpen_W isOpen_Iio
  have hWpn : Disjoint Wp Wn := by
    rw [disjoint_left]
    rintro x ⟨-, hx1⟩ ⟨-, hx2⟩
    exact lt_asymm (show (0 : ℝ) < ori ϕ x from hx1) hx2
  set Vp := V ∩ Wp with hVp_def
  set Vn := V ∩ Wn with hVn_def
  have hVW : V ⊆ W := subset_closure.trans hϕ.closure_subset
  have hVp : IsOpen Vp := hϕ.isOpen_V.inter hWp
  have hVn : IsOpen Vn := hϕ.isOpen_V.inter hWn
  have hVpn : Disjoint Vp Vn := hWpn.mono inter_subset_right inter_subset_right
  have hV : V = Vp ∪ Vn := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => h.1) (fun h => h.1)⟩
    rcases (ori_ne_zero hϕ (hVW hx)).lt_or_gt with h | h
    · exact Or.inr ⟨hx, hVW hx, h⟩
    · exact Or.inl ⟨hx, hVW hx, h⟩
  -- closures of the parts stay in the parts of `W`
  have hcl : ∀ {A B : Set (Rd 2)}, A ⊆ W → IsOpen B → Disjoint A B → W ⊆ A ∪ B → ∀ {S : Set (Rd 2)}, S ⊆ V →
      S ⊆ A → closure S ⊆ A := by
    intro A B _ hB hAB hWAB S hSV hSA x hx
    have hxW : x ∈ W := hϕ.closure_subset (closure_mono hSV hx)
    rcases hWAB hxW with h | h
    · exact h
    · exact absurd h (Set.disjoint_left.1 ((hAB.mono_left hSA).closure_left hB) hx)
  have hWsplit : W ⊆ Wp ∪ Wn := by
    intro x hx
    rcases (ori_ne_zero hϕ hx).lt_or_gt with h | h
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl ⟨hx, h⟩
  have hclp : closure Vp ⊆ Wp :=
    hcl inter_subset_left hWn hWpn hWsplit inter_subset_left inter_subset_right
  have hcln : closure Vn ⊆ Wn :=
    hcl inter_subset_left hWp hWpn.symm (by rw [union_comm]; exact hWsplit) inter_subset_left inter_subset_right
  have hϕp : IsMobNbhd ϕ σ Wp Vp := hϕ.restrict hWp inter_subset_left hVp inter_subset_left hclp
  have hϕn : IsMobNbhd ϕ σ Wn Vn := hϕ.restrict hWn inter_subset_left hVn inter_subset_left hcln
  have A := mobCovAt_pos hγ0 hγ2 hE hϕp (fun x hx => hx.2) P h hbar f hh hhb hf
    (by filter_upwards [hc] with ω hω using
      hω.restrict hϕ inter_subset_left inter_subset_right inter_subset_left)
  have B := mobCovAt_neg hγ0 hγ2 hE hϕn (fun x hx => hx.2) P h hbar f hh hhb hf
    (by filter_upwards [hc] with ω hω using
      hω.restrict hϕ inter_subset_left inter_subset_right inter_subset_left)
  -- the image side
  have hIp : IsOpen (ϕ '' Vp) := hϕ.isOpen_image hVp (inter_subset_left.trans hVW)
  have hIn : IsOpen (ϕ '' Vn) := hϕ.isOpen_image hVn (inter_subset_left.trans hVW)
  have hIpn : Disjoint (ϕ '' Vp) (ϕ '' Vn) := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hϕ.injOn (hVW hb.1) (hVW ha.1) hab
    exact Set.disjoint_left.1 hVpn ha (this ▸ hb)
  have hImg : ϕ '' V = ϕ '' Vp ∪ ϕ '' Vn := by rw [← image_union, ← hV]
  filter_upwards [A, B] with ω hA hB z hz w hw
  unfold mobMetric at hA hB ⊢
  rw [hImg]
  conv_lhs => rw [hV]
  rw [hV] at hz hw
  rcases hz with hz | hz <;> rcases hw with hw | hw
  · rw [internal_union_left _ hVp hVn hVpn hz, internal_union_left _ hIp hIn hIpn (mem_image_of_mem ϕ hz)]
    exact hA z hz w hw
  · rw [internal_union_cross _ hVp hVn hVpn hz hw,
      internal_union_cross _ hIp hIn hIpn (mem_image_of_mem ϕ hz) (mem_image_of_mem ϕ hw)]
  · rw [union_comm, union_comm (ϕ '' Vp), internal_union_cross _ hVn hVp hVpn.symm hz hw,
      internal_union_cross _ hIn hIp hIpn.symm (mem_image_of_mem ϕ hz) (mem_image_of_mem ϕ hw)]
  · rw [union_comm, union_comm (ϕ '' Vp), internal_union_left _ hVn hVp hVpn.symm hz,
      internal_union_left _ hIn hIp hIpn.symm (mem_image_of_mem ϕ hz)]
    exact hB z hz w hw

end SmallParameterAllDim.Mob
