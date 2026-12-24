import AllChargeCovariance.PulFun
import AllChargeCovariance.PulRep

/-!
# Zoom and swap (and the two directions of a representation)

* `compDiffeo`: the composite of two conformal diffeomorphisms.
* `zoom_rep`: a field which represents the zoomed field in the chart `φ'` gives, moved by a similarity, one which represents the field in the chart `φ`.
* `isPullMet_zoom`, `isPullMet_swap`: the clauses of `PullTheory`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal

namespace AllChargeCovariance.Pul

attribute [local instance] cylinder

variable {d : ℕ}

/-- The composite `χ ∘ φ`. -/
def compDiffeo {U V W : Opens (Space d)} (φ : ConformalDiffeo U V) (χ : ConformalDiffeo V W) : ConformalDiffeo U W where
  toFun := χ.toFun ∘ φ.toFun
  invFun := φ.invFun ∘ χ.invFun
  mapsTo := χ.mapsTo.comp φ.mapsTo
  mapsTo_inv := φ.mapsTo_inv.comp χ.mapsTo_inv
  left_inv x hx := by rw [Function.comp_apply, Function.comp_apply, χ.left_inv _ (φ.mapsTo hx), φ.left_inv x hx]
  right_inv y hy := by rw [Function.comp_apply, Function.comp_apply, φ.right_inv _ (χ.mapsTo_inv hy), χ.right_inv y hy]
  smooth := χ.smooth.comp φ.smooth φ.mapsTo
  smooth_inv := φ.smooth_inv.comp χ.smooth_inv χ.mapsTo_inv
  conformal x hx := (χ.conformal _ (φ.mapsTo hx)).comp x (φ.conformal x hx)

/-- Two ways through a commutative square pull a field back in the same way. -/
theorem confPull_square (q : ℝ) {M M₁ M₂ M₃ M₄ : Opens (Space d)} (a : ConformalDiffeo M M₁) (b : ConformalDiffeo M₁ M₂) (a' : ConformalDiffeo M M₃) (b' : ConformalDiffeo M₃ M₄)
    (h : ∀ x ∈ M, b.toFun (a.toFun x) = b'.toFun (a'.toFun x)) (k : Distribution d) :
    confPull q a (confPull q b (restr M₂ k)) = confPull q a' (confPull q b' (restr M₄ k)) := by
  rw [confPull_comp q a b (compDiffeo a b) fun _ _ => rfl, confPull_comp q a' b' (compDiffeo a' b') fun _ _ => rfl]
  exact confPull_congr q _ _ h k

theorem injOn_of_sub {U V : Opens (Space d)} (φ : ConformalDiffeo U V) {W : Set (Space d)} (hWU : W ⊆ U) : InjOn φ.toFun W := fun x hx y hy e => by
  rw [← φ.left_inv x (hWU hx), ← φ.left_inv y (hWU hy), e]

section Zoom
variable {U V U' V' : Opens (Space d)}

/-- **The fields of the zoom.** `A : ℝ^d → ℝ^d` and `S` are global, `φ ∘ A = S ∘ φ'` on `U'`; `g` represents `T^φ` near `A(W')` if `g ∘ S + q log λ_S` represents `(T∘A + q log λ_A)^φ'` near `W'`. -/
theorem zoom_rep (q : ℝ) (φ : ConformalDiffeo U V) (φ' : ConformalDiffeo U' V') (A S : ConformalDiffeo (⊤ : Opens (Space d)) ⊤)
    (h : ∀ x ∈ U', A.toFun x ∈ U ∧ φ.toFun (A.toFun x) = S.toFun (φ'.toFun x)) {N' : Opens (Space d)} (hN' : N' ≤ U') (T g : Distribution d)
    (hr : restr (Glu.img φ' N') (confPull q S g) = restr (Glu.img φ' N') (confPush q φ' (restr U' (confPull q A T)))) :
    restr (Glu.img φ (Glu.img A N')) g = restr (Glu.img φ (Glu.img A N')) (confPush q φ (restr U T)) := by
  have hAN : ∀ x ∈ N', A.toFun x ∈ Glu.img A N' := fun x hx => Glu.mem_img A le_top hx
  have hN : Glu.img A N' ≤ U := by
    rintro y ⟨-, hy⟩
    have h1 := (h _ (hN' hy)).1
    rwa [A.right_inv y (mem_univ _)] at h1
  refine (rep_iff q φ hN T g).2 (confPull_injective q (Glu.res A N' le_top) ?_)
  have h1 := (rep_iff q φ' hN' _ _).1 hr
  rw [← confPull_restr q A le_top le_top (Glu.res A N' le_top) (fun _ _ => rfl) T, h1,
    confPull_restr q S le_top le_top (Glu.res S (Glu.img φ' N') le_top) (fun _ _ => rfl) g]
  exact confPull_square q _ _ _ _ (fun x hx => ((h x (hN' hx)).2).symm) g

variable (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ (setCharge K ψ) D)
include hd hψ hD

/-- (e) -/
theorem isPullMet_zoom (φ : ConformalDiffeo U V) (φ' : ConformalDiffeo U' V') (z b : Space d) (r s : PosReal) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (h : ∀ x ∈ U', z + (r : ℝ) • x ∈ U ∧ φ.toFun (z + (r : ℝ) • x) = b + (s : ℝ) • O (φ'.toFun x)) {W : Set (Space d)} (hWU : W ⊆ U)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d) (M : Ω → ExtMetric (Space d)) (hM : IsPullMet D (setCharge K ψ) φ W P η M) :
    IsPullMet D (setCharge K ψ) φ' ((fun x => z + (r : ℝ) • x) ⁻¹' W) P (fun ω => addConst (affineComp (r : ℝ) z (η ω)) (setCharge K ψ * Real.log r)) fun ω => affMet 1 r z (M ω) := by
  intro N' hWN' hN' Ω' _ P' π g' hg'
  have hP' : IsProbabilityMeasure P' := Plane.isProb_of_mp hg'.mp
  let q := setCharge K ψ
  let A := Rot.simDiffeo r.2 (LinearIsometryEquiv.refl ℝ (Space d)) z
  let S := Rot.simDiffeo s.2 O b
  let S' := Rot.simDiffeo (inv_pos.2 s.2) O.symm (-((s : ℝ)⁻¹ • O.symm b))
  have hA : ∀ x, A.toFun x = z + (r : ℝ) • x := fun x => add_comm _ _
  have hS : ∀ x, S.toFun x = b + (s : ℝ) • O x := fun x => add_comm _ _
  have hS' : ∀ k : Distribution d, confPush q S k = confPull q S' k := fun k => by
    have h1 := confPull_congr q S.symm S' (fun x _ => by
      change O.symm ((s : ℝ)⁻¹ • (x - b)) = (s : ℝ)⁻¹ • O.symm x + -((s : ℝ)⁻¹ • O.symm b)
      rw [map_smul, map_sub, smul_sub, sub_eq_add_neg]) k
    rwa [restr_self] at h1
  have hSg : ∀ ω, confPull q S (confPush q S (g' ω)) = g' ω := fun ω => confPull_confPush q S _
  have hga : IsAdmissible (E := Space d) (fun ω => confPush q S (g' ω)) P' := by
    simp only [hS']
    exact Rot.isAdmissible_confPull_sim (by omega) q _ _ _ hg'.adm
  have hAT : ∀ T : Distribution d, confPull q A T = addConst (affineComp (r : ℝ) z T) (q * Real.log r) := fun T => by
    rw [← ST.confPull_sim (by omega) q r.2 z T]
    have h1 := confPull_congr q A (ST.simDiffeo r.2 z) (fun _ _ => rfl) T
    rwa [restr_self] at h1
  have hsq : ∀ x ∈ U', A.toFun x ∈ U ∧ φ.toFun (A.toFun x) = S.toFun (φ'.toFun x) := fun x hx => by rw [hA, hS]; exact h x hx
  have hN : Glu.img A N' ≤ U := by
    rintro y ⟨-, hy⟩
    have h1 := (hsq _ (hN' hy)).1
    rwa [A.right_inv y (mem_univ _)] at h1
  have hWN : W ⊆ Glu.img A N' := fun y hy => ⟨mem_univ _, hWN' (by
    change z + (r : ℝ) • A.invFun y ∈ W
    rw [← hA, A.right_inv y (mem_univ _)]; exact hy)⟩
  have hrep : IsRep q φ (Glu.img A N') P η P' π fun ω => confPush q S (g' ω) := ⟨hg'.mp, hga, by
    filter_upwards [hg'.eq] with ω hω
    refine zoom_rep q φ φ' A S hsq hN' _ _ ?_
    rw [hSg, hAT]; exact hω⟩
  filter_upwards [hM _ hWN hN P' π _ hrep, Rot.similarity_covariance hd K hψ hD s.2 O b P' _ hga] with ω h1 h2
  rw [h1]
  refine affMet_pull (T := S.toFun) (injOn_of_sub φ hWU) (fun x y e => ?_) z r (fun x hx => ?_) fun u v => ?_
  · rw [← S.left_inv x (mem_univ _), ← S.left_inv y (mem_univ _), e]
  · rw [hS]; exact (h x (hN' (hWN' hx))).2
  · have h3 := h2 u v
    rw [show confPull (setCharge K ψ) (Rot.simDiffeo s.2 O b) (confPush q S (g' ω)) = g' ω from hSg ω] at h3
    exact h3

end Zoom

/-- **Swap.** -/
theorem isPullMet_swap {q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : Plane.NiceRule (E := Space d) D) {U V : Opens (Space d)} (φ : ConformalDiffeo U V) {W : Set (Space d)}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : Ω → Distribution d) (hη : IsAdmissible (E := Space d) η P)
    (N : Opens (Space d)) (hN : N ≤ U) (_ : W ⊆ N) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → Ω) (g' : Ω' → Distribution d) (hg' : IsRep q φ N P η P' π g') :
    IsPullMet D q (Glu.res φ N hN).symm (φ.toFun '' W) P' g' fun ω' => pull φ.invFun (φ.toFun '' W) (D (η (π ω'))).toExtMetric := by
  intro N₂ hWN₂ hN₂ Ω₂ _ P₂ π₂ g₂ hg₂
  have hP₂ : IsProbabilityMeasure P₂ := Plane.isProb_of_mp (hg'.mp.comp hg₂.mp)
  have ha : IsAdmissible (E := Space d) (fun ω => η (π (π₂ ω))) P₂ := ST.IsAdmissible.comp (hg'.mp.comp hg₂.mp) hη
  have he : ∀ᵐ ω ∂P₂, restr (Glu.img (Glu.res φ N hN).symm N₂) (η (π (π₂ ω))) = restr (Glu.img (Glu.res φ N hN).symm N₂) (g₂ ω) := by
    filter_upwards [hg₂.eq, hg₂.mp.quasiMeasurePreserving.ae hg'.eq] with ω h1 h2
    rw [h1, h2, Glu.restr_confPush q φ hN, ST.confPush_symm_confPush, ST.restr_restr hN le_top, ST.restr_restr (Glu.img_le _ N₂) le_top]
  filter_upwards [hD.loc' P₂ _ _ ha hg₂.adm _ he] with ω h1
  refine pull_congr _ _ fun x y => h1 _ ?_ x y
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact Glu.mem_img (Glu.res φ N hN).symm hN₂ (hWN₂ (mem_image_of_mem _ hx))

end AllChargeCovariance.Pul
