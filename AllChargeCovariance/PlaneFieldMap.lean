import AllChargeCovariance.PlaneMap
import LQGMetric.Field.ZeroBoundaryAffine

/-!
# The transported field on a small disc is the conformal pullback of the finished theorem

`χ : V → U` is a conformal diffeomorphism (later `χ = φ⁻¹`), `B' ⊆ V` open, `B = χ(B') ⊆ U`.

* `confPull_eq_holo`: if `χ` is holomorphic on `B'`, then `(h ∘ χ + q log λ_χ)|_{B'}` is `confPullbackField` of `h|_B` under `χ : B' → B`.
* `confPull_eq_antiholo`: if `χ̄` is holomorphic on `B'`, it is `confPullbackField` under `χ̄ : B' → B̄` of the reflected field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Function
open scoped Topology ComplexConjugate Distributions
open LQGMetric SupercriticalConformalCovariance
open SupercriticalConformalCovariance.GM24 (isConformalBijection_invFunOn)

namespace AllChargeCovariance.Plane

/-- The inverse of a conformal bijection near a point where it is known. -/
theorem abs_det_inv {Ψ : ℂ → ℂ} {B' B : Opens ℂ} (hΨ : IsConformalBijection Ψ B' B) {f : ℂ → ℂ} {y : ℂ} (hy : y ∈ B) (hf : ∀ z ∈ B, f z = invFunOn Ψ B' z) :
    |(fderiv ℝ f y).det| = ‖deriv (invFunOn Ψ B') y‖ ^ 2 := by
  have h1 : DifferentiableAt ℂ (invFunOn Ψ B') y := ((isConformalBijection_invFunOn hΨ).1 y hy).differentiableAt (B.isOpen.mem_nhds hy)
  refine abs_det_of_hasDerivAt (h1.hasDerivAt.congr_of_eventuallyEq ?_)
  filter_upwards [B.isOpen.mem_nhds hy] with z hz using hf z hz

theorem abs_det_inv_conj {Ψ : ℂ → ℂ} {B' B : Opens ℂ} (hΨ : IsConformalBijection Ψ B' (conjOpen B)) {f : ℂ → ℂ} {y : ℂ} (hy : y ∈ B)
    (hf : ∀ z ∈ B, f z = invFunOn Ψ B' (cj z)) : |(fderiv ℝ f y).det| = ‖deriv (invFunOn Ψ B') (cj y)‖ ^ 2 := by
  have hy' : cj y ∈ conjOpen B := cj_mem_conjOpen.2 hy
  have h1 : DifferentiableAt ℂ (invFunOn Ψ B') (cj y) := ((isConformalBijection_invFunOn hΨ).1 _ hy').differentiableAt ((conjOpen B).isOpen.mem_nhds hy')
  refine abs_det_of_hasDerivAt_comp_conj (h1.hasDerivAt.congr_of_eventuallyEq ?_)
  filter_upwards [(conjOpen B).isOpen.mem_nhds hy'] with z hz
  rw [hf (cj z) hz, cj_cj]

variable {U V : Opens ℂ}

/-- The logarithmic terms agree. -/
theorem log_term_eq (q : ℝ) (χ : ConformalDiffeo V U) {B' : Opens ℂ} (hB' : B' ≤ V) (F : ℂ → ℝ) (hF : ∀ z ∈ B', q * Real.log (χ.lam z) = F z) (ψ : TestOn B') :
    Distribution.ofFun V (fun x => q * Real.log (χ.lam x)) volume ⊤ (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B') (Ω₂ := V) ψ) =
      Distribution.ofFun B' F volume ⊤ ψ := by
  have h1 : LocallyIntegrableOn (fun x => q * Real.log (χ.lam x)) (V : Set ℂ) volume := (ST.continuousOn_log_lam q χ).locallyIntegrableOn V.isOpen.measurableSet
  have h2 : LocallyIntegrableOn F (B' : Set ℂ) volume :=
    (((ST.continuousOn_log_lam q χ).mono hB').congr fun z hz => (hF z hz).symm).locallyIntegrableOn B'.isOpen.measurableSet
  rw [Distribution.ofFun_apply h1, Distribution.ofFun_apply h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [ST.coe_mono hB']
  by_cases hx : x ∈ B'
  · simp only [hF x hx]
  · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (ψ.tsupport_subset h)
    simp only [this, zero_smul]

theorem confPull_eq_holo (q : ℝ) (χ : ConformalDiffeo V U) {B' B : Opens ℂ} (hB' : B' ≤ V) (hB : B ≤ U) (hΨ : IsConformalBijection χ.toFun B' B) (h : 𝓓'(U, ℝ)) :
    restr B' (confPull q χ h) = confPullbackField q hΨ (restr B h) := by
  have hinv : ∀ y ∈ B, invFunOn χ.toFun B' y = χ.invFun y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hΨ.2.surjOn hy
    rw [hΨ.2.injOn.leftInvOn_invFunOn hx, χ.left_inv x (hB' hx)]
  ext ψ
  change h (χ.pushTest (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B') (Ω₂ := V) ψ)) + Distribution.ofFun V _ volume ⊤ _ =
    h (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B) (Ω₂ := U) (confPushTest hΨ ψ)) + Distribution.ofFun B' _ volume ⊤ ψ
  congr 1
  · congr 1
    ext y
    rw [ST.coe_mono hB, ConformalDiffeo.pushTest_apply]
    change _ = (B : Set ℂ).indicator (fun y => ‖deriv (invFunOn χ.toFun B') y‖ ^ 2 * ψ (invFunOn χ.toFun B' y)) y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem (show y ∈ (B : Set ℂ) from hy), χ.pushFun_of_mem _ (hB hy), ST.coe_mono hB', hinv y hy,
        abs_det_inv hΨ hy fun z hz => (hinv z hz).symm]
    · rw [indicator_of_notMem (show y ∉ (B : Set ℂ) from hy)]
      by_cases hyU : y ∈ U
      · have h0 : ψ (χ.invFun y) = 0 := image_eq_zero_of_notMem_tsupport fun hc => hy (by
          have h1 := hΨ.2.mapsTo (ψ.tsupport_subset hc)
          rwa [χ.right_inv y hyU] at h1)
        rw [χ.pushFun_of_mem _ hyU, ST.coe_mono hB', h0, mul_zero]
      · exact χ.pushFun_of_notMem _ hyU
  · refine log_term_eq q χ hB' _ (fun z hz => ?_) ψ
    have h1 : DifferentiableAt ℂ χ.toFun z := (hΨ.1 z hz).differentiableAt (B'.isOpen.mem_nhds hz)
    rw [lam_eq_norm χ (abs_det_of_hasDerivAt h1.hasDerivAt)]

theorem confPull_eq_antiholo (q : ℝ) (χ : ConformalDiffeo V U) {B' B : Opens ℂ} (hB' : B' ≤ V) (hB : B ≤ U)
    (hΨ : IsConformalBijection (fun z => cj (χ.toFun z)) B' (conjOpen B)) (h : 𝓓'(U, ℝ)) :
    restr B' (confPull q χ h) = confPullbackField q hΨ (conjDistOn B (restr B h)) := by
  have hinv : ∀ y ∈ B, invFunOn (fun z => cj (χ.toFun z)) B' (cj y) = χ.invFun y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hΨ.2.surjOn (cj_mem_conjOpen.2 hy)
    have h1 : χ.toFun x = y := by rw [← cj_cj (χ.toFun x), show cj (χ.toFun x) = cj y from hxy, cj_cj]
    rw [← hxy, hΨ.2.injOn.leftInvOn_invFunOn hx, ← h1, χ.left_inv x (hB' hx)]
  ext ψ
  change h (χ.pushTest (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B') (Ω₂ := V) ψ)) + Distribution.ofFun V _ volume ⊤ _ =
    h (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := B) (Ω₂ := U) (testConjOn B (confPushTest hΨ ψ))) + Distribution.ofFun B' _ volume ⊤ ψ
  congr 1
  · congr 1
    ext y
    rw [ST.coe_mono hB, ConformalDiffeo.pushTest_apply, testConjOn_apply]
    change _ = (conjOpen B : Set ℂ).indicator (fun y => ‖deriv (invFunOn (fun z => cj (χ.toFun z)) B') y‖ ^ 2 * ψ (invFunOn (fun z => cj (χ.toFun z)) B' y)) (cj y)
    by_cases hy : y ∈ B
    · rw [indicator_of_mem (show cj y ∈ (conjOpen B : Set ℂ) from cj_mem_conjOpen.2 hy), χ.pushFun_of_mem _ (hB hy), ST.coe_mono hB', hinv y hy,
        abs_det_inv_conj hΨ hy fun z hz => (hinv z hz).symm]
    · rw [indicator_of_notMem (show cj y ∉ (conjOpen B : Set ℂ) from fun hc => hy (cj_mem_conjOpen.1 hc))]
      by_cases hyU : y ∈ U
      · have h0 : ψ (χ.invFun y) = 0 := image_eq_zero_of_notMem_tsupport fun hc => hy (by
          have h1 := cj_mem_conjOpen.1 (hΨ.2.mapsTo (ψ.tsupport_subset hc))
          rwa [χ.right_inv y hyU] at h1)
        rw [χ.pushFun_of_mem _ hyU, ST.coe_mono hB', h0, mul_zero]
      · exact χ.pushFun_of_notMem _ hyU
  · refine log_term_eq q χ hB' _ (fun z hz => ?_) ψ
    have h1 : DifferentiableAt ℂ (fun z => cj (χ.toFun z)) z := (hΨ.1 z hz).differentiableAt (B'.isOpen.mem_nhds hz)
    rw [lam_eq_norm χ (abs_det_of_hasDerivAt_conj h1.hasDerivAt)]

/-- Bounded open sets are Greenian. -/
theorem isGreenian_of_isBounded {W : Opens ℂ} (hW : Bornology.IsBounded (W : Set ℂ)) : IsGreenian W := LQGMetric.zbAdmissible_of_isBounded hW

/-- **Good discs.** Near every point `x ∈ U` there is an open `B ∋ x` in any given neighborhood, with `B' = φ(B)` open; both are connected and bounded, and `φ⁻¹` is holomorphic or
antiholomorphic on `B'`. -/
theorem exists_good (φ : ConformalDiffeo U V) {x : ℂ} (hx : x ∈ U) (O : Opens ℂ) (hxO : x ∈ O) :
    ∃ B B' : Opens ℂ, x ∈ B ∧ B ≤ O ∧ B ≤ U ∧ B' ≤ V ∧ φ.toFun '' B = B' ∧ IsConnected (B : Set ℂ) ∧ IsConnected (B' : Set ℂ) ∧
      Bornology.IsBounded (B : Set ℂ) ∧ Bornology.IsBounded (B' : Set ℂ) ∧
      (IsConformalBijection φ.symm.toFun B' B ∨ IsConformalBijection (fun z => cj (φ.symm.toFun z)) B' (conjOpen B)) := by
  obtain ⟨r, hr, hrU⟩ := ST.exists_ball (U := U ⊓ O) ⟨hx, hxO⟩
  let B : Opens ℂ := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  have hBU : B ≤ U := fun z hz => (hrU (Metric.ball_subset_closedBall hz)).1
  let B' : Opens ℂ := ⟨(V : Set ℂ) ∩ φ.invFun ⁻¹' B, φ.smooth_inv.continuousOn.isOpen_inter_preimage V.isOpen B.isOpen⟩
  have himg : φ.toFun '' B = B' := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ.mapsTo (hBU hz), by rw [mem_preimage, φ.left_inv z (hBU hz)]; exact hz⟩
    · rintro ⟨hy, hyB⟩
      exact ⟨φ.invFun y, hyB, φ.right_inv y hy⟩
  have hB'V : B' ≤ V := fun z hz => hz.1
  have hcB : IsConnected (B : Set ℂ) := (convex_ball x r).isConnected ⟨x, Metric.mem_ball_self hr⟩
  have hcB' : IsConnected (B' : Set ℂ) := by
    rw [← himg]; exact hcB.image _ (φ.smooth.continuousOn.mono hBU)
  have hbB' : Bornology.IsBounded (B' : Set ℂ) := by
    rw [← himg]
    exact ((isCompact_closedBall x r).image_of_continuousOn (φ.smooth.continuousOn.mono fun z hz => (hrU hz).1)).isBounded.subset (image_mono Metric.ball_subset_closedBall)
  have hbij : BijOn φ.symm.toFun B' B := by
    refine ⟨fun y hy => hy.2, fun a ha b hb hab => ?_, fun z hz => ⟨φ.toFun z, ?_, φ.left_inv z (hBU hz)⟩⟩
    · rw [← φ.right_inv a ha.1, ← φ.right_inv b hb.1]; exact congrArg φ.toFun hab
    · rw [← himg]; exact ⟨z, hz, rfl⟩
  refine ⟨B, B', Metric.mem_ball_self hr, fun z hz => (hrU (Metric.ball_subset_closedBall hz)).2, hBU, hB'V, himg, hcB, hcB', Metric.isBounded_ball, hbB', ?_⟩
  rcases holo_or_antiholo φ.symm hcB'.isPreconnected hB'V with h | h
  · exact Or.inl ⟨fun z hz => (h z hz).differentiableWithinAt, hbij⟩
  · refine Or.inr ⟨fun z hz => (h z hz).differentiableWithinAt, fun y hy => cj_mem_conjOpen.2 (hbij.mapsTo hy), fun a ha b hb hab => ?_, fun z hz => ?_⟩
    · refine hbij.injOn ha hb ?_
      have h1 := congrArg cj hab
      simpa only [cj_cj] using h1
    · obtain ⟨y, hy, hyz⟩ := hbij.surjOn (show cj z ∈ (B : Set ℂ) from hz)
      exact ⟨y, hy, by simp only [hyz, cj_cj]⟩

end AllChargeCovariance.Plane
