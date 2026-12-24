import SupercriticalConformalCovariance.Root.AllXi

/-!
# Complex conjugation of the plane: test functions, distributions, the whole-plane field

`conjDist h` is the pullback `h(z̄)` of a distribution `h` on `ℂ`: `⟨conjDist h, φ⟩ = ⟨h, φ(z̄)⟩` (the Jacobian is `1`).
The model is `GaussianLQG.rotDist` and `SupercriticalConformalCovariance.Rotation.Field` (rotations).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped Distributions
open LQGMetric LQGMetric.GFFInv

namespace AllChargeCovariance.Plane

/-- Complex conjugation as a plain function. -/
abbrev cj (z : ℂ) : ℂ := (starRingEnd ℂ) z

theorem cj_cj (z : ℂ) : cj (cj z) = z := Complex.conj_conj z

theorem continuous_cj : Continuous cj := Complex.continuous_conj

theorem measurePreserving_cj : MeasurePreserving cj volume volume := Complex.conjLIE.measurePreserving

theorem integral_comp_cj (F : ℂ → ℝ) : ∫ x, F (cj x) = ∫ x, F x :=
  measurePreserving_cj.integral_comp Complex.conjCLE.toHomeomorph.measurableEmbedding F

/-- `φ ↦ φ(z̄)` on test functions. -/
def testConj : TestC →L[ℝ] TestC := GaussianLQG.testCLEPull Complex.conjCLE

theorem testConj_apply (φ : TestC) (x : ℂ) : testConj φ x = φ (cj x) := rfl

/-- The pullback `h(z̄)` of a distribution on the plane. -/
def conjDist (h : DistC) : DistC := h.comp testConj

theorem conjDist_apply (h : DistC) (φ : TestC) : conjDist h φ = h (testConj φ) := rfl

theorem conjDist_conjDist (h : DistC) : conjDist (conjDist h) = h := by
  ext φ
  rw [conjDist_apply, conjDist_apply]
  congr 1
  ext x
  rw [testConj_apply, testConj_apply, cj_cj]

theorem measurable_conjDist : Measurable conjDist :=
  measurable_distC_iff.2 fun φ => measurable_pair (testConj φ)

theorem conjDist_add (g k : DistC) : conjDist (g + k) = conjDist g + conjDist k := rfl

theorem conjDist_sub (g k : DistC) : conjDist (g - k) = conjDist g - conjDist k := rfl

/-- `z ↦ z̄` as a continuous map. -/
def cjCM : C(ℂ, ℂ) := ⟨cj, continuous_cj⟩

@[simp] theorem cjCM_apply (x : ℂ) : cjCM x = cj x := rfl

theorem conjDist_ofCont (f : C(ℂ, ℝ)) : conjDist (ofCont f) = ofCont (f.comp cjCM) := by
  ext φ
  rw [conjDist_apply, ofCont_apply, ofCont_apply, ← integral_comp_cj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [testConj_apply, cj_cj, ContinuousMap.comp_apply, cjCM_apply]

theorem conjDist_addFun (h : DistC) (f : C(ℂ, ℝ)) : conjDist (addFun h f) = addFun (conjDist h) (f.comp cjCM) := by
  rw [addFun, addFun, conjDist_add, conjDist_ofCont]

theorem conjDist_addConst (h : DistC) (c : ℝ) : conjDist (addConst h c) = addConst (conjDist h) c := by
  rw [addConst, addConst, conjDist_addFun]
  rfl

theorem integral_testConj (φ : TestC) : ∫ x, testConj φ x = ∫ x, φ x := integral_comp_cj fun x => φ x

theorem norm_cj_sub (x y : ℂ) : ‖cj x - cj y‖ = ‖x - y‖ := by
  rw [show cj x - cj y = cj (x - y) from (map_sub _ _ _).symm]
  exact Complex.norm_conj _

theorem logCov_comp_cj (φ ψ : ℂ → ℝ) : logCov (fun x => φ (cj x)) (fun y => ψ (cj y)) = logCov φ ψ := by
  unfold logCov
  rw [← integral_comp_cj]
  congr 1
  funext x
  rw [← integral_comp_cj]
  congr 1
  funext y
  beta_reduce
  rw [cj_cj, cj_cj, norm_cj_sub]

/-- conjugation on mean-zero test functions -/
def testConj0 (φ : TestC0) : TestC0 := ⟨testConj φ.1, by rw [integral_testConj, φ.2]⟩

theorem logCov_testConj0 (φ ψ : TestC0) : logCov (testConj0 φ).1 (testConj0 ψ).1 = logCov φ.1 ψ.1 :=
  logCov_comp_cj _ _

/-- The whole-plane field modulo constants is invariant under conjugation. -/
theorem isWholePlaneGFF_conjDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) : IsWholePlaneGFF (fun ω => conjDist (h ω)) P where
  measurable := measurable_distC_iff.2 fun φ => (measurable_pair (testConj φ)).comp hh.measurable
  gaussian := hh.gaussian.comp_right testConj0
  centered := fun φ => hh.centered (testConj0 φ)
  covariance_eq := fun φ ψ => (hh.covariance_eq (testConj0 φ) (testConj0 ψ)).trans (logCov_testConj0 φ ψ)

theorem isGFFPlusCont_conjDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    IsGFFPlusCont (fun ω => conjDist (h ω)) P := by
  obtain ⟨hm, f, hf, hg⟩ := hh
  refine ⟨measurable_conjDist.comp hm, fun ω => (f ω).comp cjCM,
    (ContinuousMap.continuous_precomp cjCM).measurable.comp hf, ?_⟩
  have e : (fun ω => conjDist (h ω) - ofCont ((f ω).comp cjCM)) = fun ω => conjDist (h ω - ofCont (f ω)) := by
    funext ω
    rw [conjDist_sub, conjDist_ofCont]
  rw [e]
  exact isWholePlaneGFF_conjDist hg

/-- Conjugation and similarities. -/
theorem conjDist_affineComp {r : ℝ} (hr : 0 < r) (z : ℂ) (h : DistC) :
    conjDist (affineComp r z h) = affineComp r (cj z) (conjDist h) := by
  ext φ
  rw [conjDist_apply, GFFInv.affineComp_apply, GFFInv.affineComp_apply, conjDist_apply]
  apply congrArg (fun t : ℝ => (r ^ 2)⁻¹ * t)
  apply congrArg h
  apply TestFunction.ext
  intro x
  rw [testAffinePull_apply r z hr.ne', testConj_apply, testConj_apply, testAffinePull_apply r (cj z) hr.ne']
  congr 1
  simp [cj]

/-! ### On open sets -/

/-- The conjugate `{z : z̄ ∈ U}` of an open set. -/
def conjOpen (U : Opens ℂ) : Opens ℂ := ⟨cj ⁻¹' (U : Set ℂ), U.isOpen.preimage continuous_cj⟩

theorem mem_conjOpen {U : Opens ℂ} {z : ℂ} : z ∈ conjOpen U ↔ cj z ∈ U := Iff.rfl

theorem cj_mem_conjOpen {U : Opens ℂ} {z : ℂ} : cj z ∈ conjOpen U ↔ z ∈ U := by
  rw [mem_conjOpen, cj_cj]

private def testConjFun (U : Opens ℂ) (φ : TestOn (conjOpen U)) : TestOn U :=
  ⟨φ ∘ Complex.conjCLE, φ.contDiff.comp Complex.conjCLE.contDiff,
    φ.hasCompactSupport.comp_isClosedEmbedding Complex.conjCLE.toHomeomorph.isClosedEmbedding,
    (tsupport_comp_subset_preimage _ Complex.conjCLE.continuous).trans (by
      intro x hx
      have hφ : cj x ∈ (conjOpen U : Set ℂ) := φ.tsupport_subset hx
      exact cj_mem_conjOpen.1 hφ)⟩

/-- `φ ↦ φ(z̄)` from `𝓓(Ū)` to `𝓓(U)`. -/
def testConjOn (U : Opens ℂ) : TestOn (conjOpen U) →L[ℝ] TestOn U :=
  TestFunction.mkCLM ℝ (testConjFun U) (fun _ _ => rfl) (fun _ _ => rfl) (fun K hK => by
    have hsub : (GaussianLQG.cleK Complex.conjCLE K : Set ℂ) ⊆ U := by
      rintro x ⟨y, hy, rfl⟩
      exact (hK hy : y ∈ conjOpen U)
    have key : (testConjFun U ∘ TestFunction.ofSupportedIn hK) =
        TestFunction.ofSupportedInCLM ℝ hsub ∘ GaussianLQG.clePullK Complex.conjCLE K := by
      funext φ; ext x; rfl
    rw [key]
    exact (TestFunction.ofSupportedInCLM ℝ hsub).continuous.comp (GaussianLQG.continuous_clePullK Complex.conjCLE K))

theorem testConjOn_apply (U : Opens ℂ) (φ : TestOn (conjOpen U)) (x : ℂ) : testConjOn U φ x = φ (cj x) := rfl

/-- The pullback `k(z̄)` on `Ū` of a distribution `k` on `U`. -/
def conjDistOn (U : Opens ℂ) (k : DistOn U) : DistOn (conjOpen U) := k.comp (testConjOn U)

theorem conjDistOn_apply (U : Opens ℂ) (k : DistOn U) (φ : TestOn (conjOpen U)) :
    conjDistOn U k φ = k (testConjOn U φ) := rfl

theorem measurable_conjDistOn (U : Opens ℂ) : Measurable (conjDistOn U) :=
  measurable_distOn_iff.2 fun φ => measurable_distOn_apply (testConjOn U φ)

theorem restrictTo_conjDist (U : Opens ℂ) (h : DistC) :
    restrictTo (conjOpen U) (conjDist h) = conjDistOn U (restrictTo U h) := by
  apply DFunLike.ext
  intro φ
  change h (testConj (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := conjOpen U) (Ω₂ := ⊤) φ)) =
    h (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) (testConjOn U φ))
  apply congrArg h
  apply TestFunction.ext
  intro x
  rw [testConj_apply, TestFunction.monoCLM_apply, TestFunction.monoCLM_apply]
  simp only [le_refl, le_top, and_self, ite_true]
  rfl

end AllChargeCovariance.Plane
