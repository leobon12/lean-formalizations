import AllChargeCovariance.AdmLaw
import AllChargeCovariance.StatementDefs

/-!
# `h^φ` is locally admissible, `d ≥ 3`, part 3

`admissible`: the clause `admissible` of `CoordinateChange`, for every real `q`, every pair of open sets and every conformal diffeomorphism. Near a point of `V` the map `φ⁻¹` is
restricted to a small ball `B`; `exists_coupling` gives the whole-space field, and the continuous function is `c + f ∘ φ⁻¹ + q log λ_{φ⁻¹}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric
open scoped Distributions

namespace AllChargeCovariance.Adm

attribute [local instance] cylinder

variable {d : ℕ} {U V : Opens (Space d)}

theorem integrable_test_mul {B : Opens (Space d)} (ψ : 𝓓(B, ℝ)) {F : Space d → ℝ} (hF : ContinuousOn F B) : Integrable fun x => ψ x * F x := by
  have h := (ψ.continuous.continuousOn.mul (hF.mono ψ.tsupport_subset)).integrableOn_compact (μ := volume) ψ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun v hv => ?_).1 h
  exact subset_tsupport _ (left_ne_zero_of_mul hv)

/-- A test function on a ball with integral one. -/
theorem exists_test_one {B : Opens (Space d)} {y : Space d} {r : ℝ} (hr : 0 < r) (hB : Metric.closedBall y r ⊆ (B : Set (Space d))) :
    ∃ ρ : 𝓓(B, ℝ), ∫ x, ρ x = 1 := by
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, (b.tsupport_normed_eq (μ := volume)).trans_subset hB⟩, b.integral_normed⟩

/-- The part of `U` which `φ` maps to `B`. -/
def preB (φ : ConformalDiffeo U V) (B : Opens (Space d)) : Opens (Space d) :=
  ⟨U ∩ φ.toFun ⁻¹' B, φ.smooth.continuousOn.isOpen_inter_preimage U.isOpen B.isOpen⟩

/-- `φ⁻¹` restricted to `B ⊆ V`. -/
def invOn (φ : ConformalDiffeo U V) {B : Opens (Space d)} (hB : B ≤ V) : ConformalDiffeo B (preB φ B) where
  toFun := φ.invFun
  invFun := φ.toFun
  mapsTo y hy := ⟨φ.mapsTo_inv (hB hy), by change φ.toFun (φ.invFun y) ∈ B; rw [φ.right_inv y (hB hy)]; exact hy⟩
  mapsTo_inv _ hx := hx.2
  left_inv y hy := φ.right_inv y (hB hy)
  right_inv x hx := φ.left_inv x hx.1
  smooth := φ.smooth_inv.mono hB
  smooth_inv := φ.smooth.mono fun _ hx => hx.1
  conformal y hy := φ.symm.conformal y (hB hy)

theorem push_invOn (φ : ConformalDiffeo U V) {B : Opens (Space d)} (hB : B ≤ V) (ψ : 𝓓(B, ℝ)) :
    φ.symm.pushTest (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B) (Ω₂ := V) ψ) =
      TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := preB φ B) (Ω₂ := U) ((invOn φ hB).pushTest ψ) := by
  have hU : preB φ B ≤ U := fun _ hx => hx.1
  ext y
  rw [ST.coe_mono hU, ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushTest_apply]
  by_cases hy : y ∈ U
  · rw [ConformalDiffeo.pushFun_of_mem _ _ hy, ST.coe_mono hB]
    by_cases hyB : φ.toFun y ∈ B
    · rw [ConformalDiffeo.pushFun_of_mem _ _ (show y ∈ preB φ B from ⟨hy, hyB⟩)]; rfl
    · rw [ConformalDiffeo.pushFun_of_notMem _ _ fun h : y ∈ preB φ B => hyB h.2]
      change _ * ψ (φ.toFun y) = 0
      rw [test_zero ψ hyB, mul_zero]
  · rw [ConformalDiffeo.pushFun_of_notMem _ _ hy, ConformalDiffeo.pushFun_of_notMem _ _ fun h : y ∈ preB φ B => hy h.1]

/-- `h^φ` on `B`, tested with `ψ`. -/
theorem restr_confPush_apply (q : ℝ) (φ : ConformalDiffeo U V) {B : Opens (Space d)} (hB : B ≤ V) (h : 𝓓'(U, ℝ)) (ψ : 𝓓(B, ℝ)) :
    restr B (confPush q φ h) ψ = restr (preB φ B) h ((invOn φ hB).pushTest ψ) + ∫ x, ψ x * (q * Real.log (φ.symm.lam x)) := by
  change confPull q φ.symm h (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B) (Ω₂ := V) ψ) = _
  rw [ST.confPull_apply, push_invOn φ hB, ST.coe_mono hB]
  rfl

theorem isAdmissible_of_field {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → 𝓓'((⊤ : Opens (Space d)), ℝ)} (hg : IsWholeSpaceField g P) :
    IsAdmissible g P := by
  refine ⟨hg.measurable, fun _ => 0, measurable_const, ?_⟩
  have h : Distribution.ofFun ⊤ ((0 : C(Space d, ℝ)) : Space d → ℝ) volume ⊤ = (0 : 𝓓'((⊤ : Opens (Space d)), ℝ)) := by
    rw [ContinuousMap.coe_zero]; exact Distribution.ofFun_zero
  simpa only [h, sub_zero] using hg

/-- **`h^φ` is locally admissible**, `d ≥ 3`, for every real `q`: the clause `admissible` of `CoordinateChange`. -/
theorem admissible (hd : 3 ≤ d) (q : ℝ) {U V : Opens (Space d)} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)) (hh : IsLocallyAdmissible P h) : IsLocallyAdmissible P fun ω => confPush q φ (h ω) := by
  have hmeas : Measurable fun ω => confPush q φ (h ω) := by
    refine ST.measurable_cylinder_iff.2 fun ψ => ?_
    simp only [confPush, ST.confPull_apply]
    exact (ST.measurable_cylinder_iff.1 hh.1 _).add_const _
  refine ST.isLocallyAdmissible_of_local hmeas fun y hy => ?_
  obtain ⟨W, hxW, hWU, Ω', _, P', π, g, hπ, ⟨hg, f, hf, H⟩, he⟩ := hh.2 _ (φ.mapsTo_inv hy)
  have hP' : IsProbabilityMeasure P' := ⟨by rw [← hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet |>.trans measure_univ, preimage_univ]⟩
  -- a ball `B ∋ y` in `V` with `φ⁻¹(B) ⊆ W`
  let V' : Opens (Space d) := ⟨V ∩ φ.invFun ⁻¹' W, φ.smooth_inv.continuousOn.isOpen_inter_preimage V.isOpen W.isOpen⟩
  obtain ⟨r, hr, hrV⟩ := ST.exists_ball (U := V') (x := y) ⟨hy, hxW⟩
  let B : Opens (Space d) := ⟨Metric.ball y r, Metric.isOpen_ball⟩
  have hBV' : B ≤ V' := Metric.ball_subset_closedBall.trans hrV
  have hBV : B ≤ V := fun x hx => (hBV' hx).1
  have hBc : IsPreconnected (B : Set (Space d)) := (convex_ball y r).isPreconnected
  let U' := preB φ B
  have hU'W : U' ≤ W := fun x hx => by
    have h1 : φ.invFun (φ.toFun x) ∈ W := (hBV' hx.2).2
    rwa [φ.left_inv x hx.1] at h1
  let θ : ConformalDiffeo B U' := invOn φ hBV
  obtain ⟨ρ, hρ⟩ := exists_test_one (B := B) (y := y) (half_pos hr) (Metric.closedBall_subset_ball (half_lt_self hr))
  obtain ⟨Q, hQ, hfst, hG, hc⟩ := exists_coupling hd hBc θ hρ H
  let g₀ : Ω' → 𝓓'((⊤ : Opens (Space d)), ℝ) := fun ω => g ω - Distribution.ofFun ⊤ (f ω) volume ⊤
  let c : Ω' × 𝓓'((⊤ : Opens (Space d)), ℝ) → ℝ := fun p => compDist θ (restr U' (g₀ p.1)) ρ - restr B p.2 ρ
  have hcm : Measurable c :=
    (ST.measurable_cylinder_iff.1 ((measurable_compDist θ).comp ((ST.measurable_restr U' H.measurable).comp measurable_fst)) ρ).sub
      (ST.measurable_cylinder_iff.1 (ST.measurable_restr B measurable_snd) ρ)
  have hLc : ContinuousOn (fun x => q * Real.log (φ.symm.lam x)) B := (ST.continuousOn_log_lam q φ.symm).mono hBV
  have hθc : ContinuousOn θ.toFun B := θ.smooth.continuousOn
  let θB : C(B, Space d) := ⟨fun x => θ.toFun x, continuousOn_iff_continuous_domRestrict.1 hθc⟩
  let L : C(B, ℝ) := ⟨fun x => q * Real.log (φ.symm.lam x), continuousOn_iff_continuous_domRestrict.1 hLc⟩
  let F : Ω' × 𝓓'((⊤ : Opens (Space d)), ℝ) → C(B, ℝ) := fun p => ContinuousMap.const B (c p) + (f p.1).comp θB + L
  have : LocallyCompactSpace B := B.isOpen.locallyCompactSpace
  have hFm : Measurable F := by
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    exact (hcm.add ((ContinuousMap.measurable_eval (θB x)).comp (hf.comp measurable_fst))).add_const _
  refine ⟨B, Metric.mem_ball_self hr, hBV, Ω' × 𝓓'((⊤ : Opens (Space d)), ℝ), inferInstance, Q, fun p => π p.1, Prod.snd, F, hπ.comp hfst.1,
    isAdmissible_of_field hG, hFm, ?_⟩
  filter_upwards [hc, hfst.1.quasiMeasurePreserving.ae he] with p hp hp'
  ext ψ
  have e1 : restr U' (h (π p.1)) = restr U' (g p.1) := by
    rw [← ST.restr_restr hU'W hWU, hp', ST.restr_restr hU'W le_top]
  have hfc : ContinuousOn (fun x => f p.1 (θ.toFun x)) B := (f p.1).continuous.comp_continuousOn hθc
  -- the continuous part of the coupled field
  have e2 : restr U' (g p.1) (θ.pushTest ψ) = compDist θ (restr U' (g₀ p.1)) ψ + ∫ x, ψ x * f p.1 (θ.toFun x) := by
    have h1 : g p.1 = g₀ p.1 + Distribution.ofFun ⊤ (f p.1) volume ⊤ := (sub_add_cancel _ _).symm
    have h2 : Distribution.ofFun ⊤ (f p.1) volume ⊤ (ext U' (θ.pushTest ψ)) = ∫ x, ψ x * f p.1 (θ.toFun x) := by
      rw [Distribution.ofFun_apply ((f p.1).continuous.locallyIntegrable.locallyIntegrableOn _), ext_coe, ← integral_push θ ψ (f p.1)]
      rfl
    rw [← h2]
    exact DFunLike.congr_fun h1 (ext U' (θ.pushTest ψ))
  have e3 := DFunLike.congr_fun hp ψ
  have e4 : Distribution.ofFun B (Function.extend Subtype.val (F p) 0) volume ⊤ ψ =
      c p * (∫ x, ψ x) + (∫ x, ψ x * f p.1 (θ.toFun x)) + ∫ x, ψ x * (q * Real.log (φ.symm.lam x)) := by
    have hl : LocallyIntegrableOn (Function.extend Subtype.val (F p) 0) (B : Set (Space d)) volume := by
      refine ContinuousOn.locallyIntegrableOn ?_ B.isOpen.measurableSet
      rw [continuousOn_iff_continuous_domRestrict]
      exact (F p).continuous.congr fun x => (Subtype.val_injective.extend_apply (F p) 0 x).symm
    rw [Distribution.ofFun_apply hl, ← integral_const_mul, ← integral_add, ← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ B
      · have h1 : Function.extend Subtype.val (F p) 0 x = F p ⟨x, hx⟩ := Subtype.val_injective.extend_apply (F p) 0 (⟨x, hx⟩ : B)
        have h2 : F p ⟨x, hx⟩ = c p + f p.1 (θ.toFun x) + q * Real.log (φ.symm.lam x) := rfl
        simp only [smul_eq_mul, h1, h2]; ring
      · simp [test_zero ψ hx]
    · exact ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _).add (integrable_test_mul ψ hfc)
    · exact integrable_test_mul ψ hLc
    · exact (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _
    · exact integrable_test_mul ψ hfc
  have e5 : compDist θ (restr U' (g₀ p.1)) ψ = restr B p.2 ψ + c p * ∫ x, ψ x := by
    rw [← ofFun_const_apply]; exact e3
  change restr B (confPush q φ (h (π p.1))) ψ = restr B p.2 ψ + Distribution.ofFun B _ volume ⊤ ψ
  rw [restr_confPush_apply q φ hBV, e4, e1]
  change restr U' (g p.1) (θ.pushTest ψ) + _ = _
  rw [e2, e5]
  ring

end AllChargeCovariance.Adm
