import LBMHigherDim.Prototype.TierA
import HigherDimLQGMetric.LGF.Invariance
import HigherDimLQGMetric.Sphere.Growth
import HigherDimLQGMetric.Field.Bump
import HigherDimLQGMetric.Field.Measurable

/-!
# Rotations of distributions and of the whole-space LGF (blueprint L1, Lemma 3.3 with rotations; ARCHITECTURE R11)

For a linear isometry `U` of `ℝ^d`, `isomComp U h = h ∘ U` (`⟨h ∘ U, φ⟩ = ⟨h, φ ∘ U⁻¹⟩`, Definition L0.4(d) with `c = 1`):

* `testIsomPullCLM U`: `φ ↦ φ ∘ U⁻¹` as a continuous linear map of `𝓓(ℝ^d)` (template: HigherDimLQGMetric's `testAffinePull`);
* **`isomComp_apply'`** (prototype `isomComp_apply`), `isomComp_eq_comp`, linearity, `measurable_isomComp`;
* `integral_testIsomPull`, `logCovRd_testIsomPull`: the Lebesgue measure and the log kernel are `U`-invariant;
* **`IsWholeSpaceLGF.isomComp`**: `h ∘ U` is again a whole-space LGF;
* `unitSphereProb_preimage_isom`, `integral_unitSphereProb_comp_isom`: the uniform sphere measure is `U`-invariant;
* `testIsomPull_bumpTest`: `ψ_{n,y} ∘ U⁻¹ = ψ_{n,Uy}` (the bumps are radial);
* **`sphereAvg_isomComp`**: `(h ∘ U)_r(x) = h_r(Ux)` for EVERY distribution `h` (deterministic; the defining sequences agree);
* `isomComp_addConst`: `(h + c) ∘ U = h ∘ U + c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Distributions Pointwise

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The pullback `φ ↦ φ ∘ U⁻¹` as a continuous linear map -/

/-- `φ ↦ φ ∘ U⁻¹` on `𝓓(ℝ^d)`, continuous linear (its underlying function is the prototype's `testIsomPull U`). -/
def testIsomPullCLM (U : Rd d ≃ₗᵢ[ℝ] Rd d) : TestRd d →L[ℝ] TestRd d :=
  TestFunction.mkCLM ℝ (testIsomPull U) (fun _ _ => rfl) (fun _ _ => rfl) (fun K _ => by
    set L : Rd d →L[ℝ] Rd d := (U.symm.toContinuousLinearEquiv : Rd d →L[ℝ] Rd d) with hL
    have hLx : ∀ x, L x = U.symm x := fun x => rfl
    have hA : Continuous (fun x : Rd d => U.symm x) := U.symm.continuous
    have hiter : ∀ (φ : Rd d → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → ∀ (i : ℕ) (x : Rd d),
        iteratedFDeriv ℝ i (fun y => φ (U.symm y)) x =
          (iteratedFDeriv ℝ i φ (U.symm x)).compContinuousLinearMap fun _ => L := by
      intro φ hφ i x
      have hE : (fun y => φ (U.symm y)) = φ ∘ L := by ext y; simp [hLx]
      rw [hE, L.iteratedFDeriv_comp_right hφ _ (by exact_mod_cast le_top)]
      rfl
    let K' : TopologicalSpace.Compacts (Rd d) := K.map (fun y => U y) U.continuous
    have hmem : ∀ x, U.symm x ∈ (K : Set (Rd d)) → x ∈ (K' : Set (Rd d)) :=
      fun x hx => ⟨U.symm x, hx, by simp⟩
    let pull : 𝓓^{⊤}_{K}(Rd d, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K'}(Rd d, ℝ) :=
      { toFun := fun φ =>
          { toFun := fun x => φ (U.symm x)
            contDiff' := φ.contDiff.comp U.symm.contDiff
            zero_on_compl' := fun x hx => φ.zero_on_compl (fun hK => hx (hmem x hK)) }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hpull : Continuous pull := by
      rw [ContDiffMapSupportedIn.continuous_iff_comp]
      intro i
      let Ψ := (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ)
          (E := fun _ : Fin i => Rd d) (E₁ := fun _ : Fin i => Rd d) (F := ℝ)
          (fun _ => L)).compLeftContinuousBounded (Rd d)
      have key : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ∘ pull) =
          (fun g => (Ψ g).compContinuous ⟨fun x : Rd d => U.symm x, hA⟩) ∘
            ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i := by
        funext φ
        ext x : 1
        simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
        rw [BoundedContinuousFunction.compContinuous_apply,
          ContinuousLinearMap.compLeftContinuousBounded_apply,
          ContDiffMapSupportedIn.structureMapCLM_top_apply]
        exact hiter φ φ.contDiff i x
      rw [key]
      exact ((BoundedContinuousFunction.continuous_compContinuous _).comp Ψ.continuous).comp
        (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous
    refine Continuous.congr
      ((TestFunction.ofSupportedInCLM ℝ (subset_univ (K' : Set (Rd d)))).continuous.comp hpull)
      (fun φ => ?_)
    ext x
    rfl)

@[simp]
theorem testIsomPullCLM_apply (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd d) : testIsomPullCLM U φ = testIsomPull U φ := rfl

@[simp]
theorem testIsomPull_apply (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd d) (x : Rd d) : testIsomPull U φ x = φ (U.symm x) := rfl

/-! ### `h ∘ U` -/

/-- **`isomComp_apply`** (prototype statement verbatim): `⟨h ∘ U, φ⟩ = ⟨h, φ ∘ U⁻¹⟩`. -/
theorem isomComp_apply' (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) (φ : TestRd d) :
    isomComp U h φ = h (testIsomPull U φ) := by
  have hT : ∃ T : DistRd d, ∀ φ, T φ = h (testIsomPull U φ) := ⟨h.comp (testIsomPullCLM U), fun φ => rfl⟩
  rw [isomComp, dif_pos hT]
  exact hT.choose_spec φ

theorem isomComp_eq_comp (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) : isomComp U h = h.comp (testIsomPullCLM U) := by
  ext φ
  exact isomComp_apply' U h φ

theorem isomComp_add (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h k : DistRd d) : isomComp U (h + k) = isomComp U h + isomComp U k := by
  ext φ
  simp only [isomComp_apply', ContinuousLinearMap.add_apply]

theorem isomComp_sub (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h k : DistRd d) : isomComp U (h - k) = isomComp U h - isomComp U k := by
  ext φ
  simp only [isomComp_apply', ContinuousLinearMap.sub_apply]

theorem isomComp_smul (U : Rd d ≃ₗᵢ[ℝ] Rd d) (c : ℝ) (h : DistRd d) : isomComp U (c • h) = c • isomComp U h := by
  ext φ
  simp only [isomComp_apply', ContinuousLinearMap.smul_apply]

theorem measurable_isomComp (U : Rd d ≃ₗᵢ[ℝ] Rd d) : Measurable (isomComp (d := d) U) :=
  measurable_distOn_iff.2 fun φ => by
    simp_rw [isomComp_apply']
    exact measurable_distOn_apply (testIsomPull U φ)

theorem testIsomPull_testIsomPull_symm (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd d) :
    testIsomPull U (testIsomPull U.symm φ) = φ := by
  ext x
  simp

theorem isomComp_symm_isomComp (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) : isomComp U.symm (isomComp U h) = h := by
  ext φ
  rw [isomComp_apply', isomComp_apply']
  congr 1
  ext x
  simp

theorem isomComp_isomComp_symm (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) : isomComp U (isomComp U.symm h) = h := by
  simpa using isomComp_symm_isomComp U.symm h

/-! ### Invariance of the Lebesgue measure and of the log kernel -/

theorem integral_comp_isom (U : Rd d ≃ₗᵢ[ℝ] Rd d) (F : Rd d → ℝ) : ∫ x, F (U x) = ∫ x, F x :=
  (U.measurePreserving).integral_comp U.toHomeomorph.measurableEmbedding F

theorem integral_testIsomPull (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd d) : ∫ x, testIsomPull U φ x = ∫ x, φ x := by
  simp only [testIsomPull_apply]
  exact integral_comp_isom U.symm φ

/-- `∫∫ φ(U⁻¹x) (−log|x − y|) ψ(U⁻¹y) = ∫∫ φ(x) (−log|x − y|) ψ(y)`. -/
theorem logCovRd_comp_isom (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ ψ : Rd d → ℝ) :
    logCovRd (fun x => φ (U.symm x)) (fun y => ψ (U.symm y)) = logCovRd φ ψ := by
  unfold logCovRd
  have hin : ∀ x : Rd d, ∫ y, φ (U.symm x) * (-Real.log ‖x - y‖) * ψ (U.symm y) =
      ∫ y, φ (U.symm x) * (-Real.log ‖U.symm x - y‖) * ψ y := by
    intro x
    rw [← integral_comp_isom U]
    congr 1
    ext y
    have : ‖x - U y‖ = ‖U.symm x - y‖ := by
      rw [← U.symm.norm_map (x - U y), map_sub, LinearIsometryEquiv.symm_apply_apply]
    simp [this]
  simp_rw [hin]
  exact integral_comp_isom U.symm (fun x => ∫ y, φ x * (-Real.log ‖x - y‖) * ψ y)

theorem logCovRd_testIsomPull (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ ψ : TestRd d) :
    logCovRd (testIsomPull U φ) (testIsomPull U ψ) = logCovRd φ ψ :=
  logCovRd_comp_isom U φ ψ

/-- `φ ↦ φ ∘ U⁻¹` on mean-zero test functions. -/
def testIsomPull0 (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd0 d) : TestRd0 d :=
  ⟨testIsomPull U φ.1, by rw [integral_testIsomPull]; exact φ.2⟩

@[simp]
theorem testIsomPull0_val (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd0 d) : (testIsomPull0 U φ).1 = testIsomPull U φ.1 := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Rotation invariance of the whole-space LGF** (Lemma 3.3 for `ϕ = U`): `h ∘ U` is a whole-space LGF. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.isomComp {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (U : Rd d ≃ₗᵢ[ℝ] Rd d) :
    IsWholeSpaceLGF (fun ω => isomComp U (h ω)) P where
  measurable := (measurable_isomComp U).comp hh.measurable
  gaussian := by
    have := hh.gaussian.comp_right (testIsomPull0 U)
    have e : (fun (φ : TestRd0 d) ω => LBMHigherDim.isomComp U (h ω) φ.1) =
        ((fun (φ : TestRd0 d) ω => h ω φ.1) ∘ testIsomPull0 U) := by
      funext φ ω
      simp only [isomComp_apply', Function.comp_apply, testIsomPull0_val]
    rw [e]
    exact this
  centered := fun φ => by
    simp only [isomComp_apply']
    have := hh.centered (testIsomPull0 U φ)
    simpa only [testIsomPull0_val] using this
  covariance_eq := fun φ ψ => by
    simp only [isomComp_apply']
    have := hh.covariance_eq (testIsomPull0 U φ) (testIsomPull0 U ψ)
    simp only [testIsomPull0_val] at this
    rw [this, logCovRd_testIsomPull]

/-! ### The sphere measure and the bumps are rotation invariant -/

theorem unitSphereProb_preimage_isom (hd : 1 ≤ d) (U : Rd d ≃ₗᵢ[ℝ] Rd d) {A : Set (Rd d)} (hA : MeasurableSet A) :
    unitSphereProb d (U ⁻¹' A) = unitSphereProb d A := by
  have hUm : Measurable U := U.continuous.measurable
  rw [unitSphereProb_apply_eq hd (hUm hA), unitSphereProb_apply_eq hd hA]
  congr 1
  have hset : Metric.sphere (0 : Rd d) 1 ∩ U ⁻¹' A = U ⁻¹' (Metric.sphere (0 : Rd d) 1 ∩ A) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  have hsmul : ∀ S : Set (Rd d), Ioo (0 : ℝ) 1 • (U ⁻¹' S) = U ⁻¹' (Ioo (0 : ℝ) 1 • S) := by
    intro S
    ext x
    simp only [mem_preimage, Set.mem_smul]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      exact ⟨a, ha, U y, hy, by simp⟩
    · rintro ⟨a, ha, y, hy, hxy⟩
      refine ⟨a, ha, U.symm y, by simpa using hy, ?_⟩
      apply U.injective
      simp [hxy]
  rw [hset, hsmul]
  have hmp : MeasurePreserving (U.toHomeomorph.toMeasurableEquiv) volume volume := U.measurePreserving
  exact hmp.measure_preimage_equiv _

theorem map_unitSphereProb_isom (hd : 1 ≤ d) (U : Rd d ≃ₗᵢ[ℝ] Rd d) :
    (unitSphereProb d).map U = unitSphereProb d := by
  ext A hA
  rw [Measure.map_apply U.continuous.measurable hA]
  exact unitSphereProb_preimage_isom hd U hA

theorem integral_unitSphereProb_comp_isom (hd : 1 ≤ d) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (g : Rd d → ℝ) :
    ∫ u, g (U u) ∂(unitSphereProb d) = ∫ u, g u ∂(unitSphereProb d) := by
  conv_rhs => rw [← map_unitSphereProb_isom hd U]
  exact ((U.toHomeomorph.measurableEmbedding).integral_map g).symm

/-- `ψ_{n,y} ∘ U⁻¹ = ψ_{n,Uy}`: the bumps are radial. -/
theorem testIsomPull_bumpTest (U : Rd d ≃ₗᵢ[ℝ] Rd d) (n : ℕ) (y : Rd d) :
    testIsomPull U (bumpTest n y) = bumpTest n (U y) := by
  ext v
  rw [testIsomPull_apply, bumpTest_apply, bumpTest_apply]
  congr 1
  apply radialProfile_eq_of_norm_eq
  rw [norm_smul, norm_smul]
  congr 1
  rw [← U.norm_map (U.symm v - y), map_sub, LinearIsometryEquiv.apply_symm_apply]

/-- The defining sequences of `(h ∘ U)_r(x)` and `h_r(Ux)` agree. -/
theorem sphereAvgSeq_isomComp (hd : 1 ≤ d) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) (r : ℝ) (x : Rd d) (n : ℕ) :
    sphereAvgSeq (isomComp U h) r x n = sphereAvgSeq h r (U x) n := by
  simp only [sphereAvgSeq, isomComp_apply', testIsomPull_bumpTest, map_add, map_smul]
  exact integral_unitSphereProb_comp_isom hd U (fun u => h (bumpTest n (U x + r • u)))

/-- **Sphere averages under rotations** (deterministic): `(h ∘ U)_r(x) = h_r(Ux)` for every distribution `h`. -/
theorem sphereAvg_isomComp (hd : 1 ≤ d) (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) (r : ℝ) (x : Rd d) :
    sphereAvg (isomComp U h) r x = sphereAvg h r (U x) := by
  rw [sphereAvg_eq_limUnder, sphereAvg_eq_limUnder]
  congr 1
  funext n
  exact sphereAvgSeq_isomComp hd U h r x n

theorem testIsomPull_integral (U : Rd d ≃ₗᵢ[ℝ] Rd d) (φ : TestRd d) :
    ∫ x, (testIsomPull U φ : Rd d → ℝ) x = ∫ x, φ x := integral_testIsomPull U φ

/-- `(h + c) ∘ U = h ∘ U + c`. -/
theorem isomComp_addConst (U : Rd d ≃ₗᵢ[ℝ] Rd d) (h : DistRd d) (c : ℝ) :
    isomComp U (addConst h c) = addConst (isomComp U h) c := by
  ext φ
  rw [isomComp_apply', addConst_apply, addConst_apply, isomComp_apply', integral_testIsomPull]

end LBMHigherDim
