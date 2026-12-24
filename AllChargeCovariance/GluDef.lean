import AllChargeCovariance.StatementCheckInternal
import AllChargeCovariance.StatementCheckForms

/-!
# The local hypothesis, and restriction of a conformal diffeomorphism (every dimension)

`E` is `ℝ^d` or `ℂ`, `D` a whole-space assignment `g ↦ D_g`, `q` the charge.

* `LocalBound D q 𝒢`: what the hard part of the paper has to prove. For every conformal `φ : U → V`, every point of `U` and every `c > 1` there is a neighbourhood `B`
  such that for whole-space fields `g` of the class `𝒢` and any admissible `g'` with `g'|_V = (g|_U)^φ` almost surely
  `D_{g'}(φ(y), φ(z); V) ≤ c · D_g(y, z; B)` for all `y, z ∈ B`.
  It is one inequality only; on the left the paths may leave `φ(B)`; `c = 1` is not needed; no finiteness; `𝒢` may be the class of normalized fields, without a continuous
  correction.
* `res φ N`: the restriction `N → φ(N)`, and `restr_confPush`: `(h^φ)|_{φ(N)} = (h|_N)^{φ|_N}`.
* `confPush_add`: `(h + f)^φ = h^φ + f ∘ φ⁻¹`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Glu

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- A class of random fields on the whole space, on all probability spaces. -/
abbrev FieldClass (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type 1 :=
  ∀ (Ω : Type) [MeasurableSpace Ω], (Ω → 𝓓'((⊤ : Opens E), ℝ)) → Measure Ω → Prop

/-- **The local hypothesis.** -/
def LocalBound (D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E) (q : ℝ) (𝒢 : FieldClass E) : Prop :=
  ∀ {U V : Opens E} (φ : ConformalDiffeo U V), ∀ x ∈ U, ∀ c : ℝ, 1 < c → ∃ B : Opens E, x ∈ B ∧ B ≤ U ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g g' : Ω → 𝓓'((⊤ : Opens E), ℝ)), 𝒢 Ω g P → IsAdmissible g' P →
      (∀ᵐ ω ∂P, restr V (g' ω) = confPush q φ (restr U (g ω))) →
        ∀ᵐ ω ∂P, ∀ y ∈ B, ∀ z ∈ B, intDist (D (g' ω)).toExtMetric V (φ.toFun y) (φ.toFun z) ≤ ENNReal.ofReal c * intDist (D (g ω)).toExtMetric B y z

/-- The class of all admissible fields. -/
def admClass : FieldClass E := fun _ _ g P => IsAdmissible g P

/-! ### Restriction of `φ` -/

variable {U V : Opens E}

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem isOpen_img (φ : ConformalDiffeo U V) (N : Opens E) : IsOpen ((V : Set E) ∩ φ.invFun ⁻¹' N) :=
  φ.smooth_inv.continuousOn.isOpen_inter_preimage V.isOpen N.isOpen

/-- The open set `φ(N)`, for `N ⊆ U`. -/
def img (φ : ConformalDiffeo U V) (N : Opens E) : Opens E := ⟨(V : Set E) ∩ φ.invFun ⁻¹' N, isOpen_img φ N⟩

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem img_le (φ : ConformalDiffeo U V) (N : Opens E) : img φ N ≤ V := fun _ h => h.1

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] in
theorem mem_img (φ : ConformalDiffeo U V) {N : Opens E} (hN : N ≤ U) {x : E} (hx : x ∈ N) : φ.toFun x ∈ img φ N :=
  ⟨φ.mapsTo (hN hx), by change φ.invFun (φ.toFun x) ∈ N; rwa [φ.left_inv x (hN hx)]⟩

/-- The restriction `φ|_N : N → φ(N)`. -/
def res (φ : ConformalDiffeo U V) (N : Opens E) (hN : N ≤ U) : ConformalDiffeo N (img φ N) where
  toFun := φ.toFun
  invFun := φ.invFun
  mapsTo _ hx := mem_img φ hN hx
  mapsTo_inv _ hy := hy.2
  left_inv x hx := φ.left_inv x (hN hx)
  right_inv y hy := φ.right_inv y hy.1
  smooth := φ.smooth.mono hN
  smooth_inv := φ.smooth_inv.mono (img_le φ N)
  conformal x hx := φ.conformal x (hN hx)

section
variable [IsLocallyFiniteMeasure (volume : Measure E)]

/-- `(h^φ)|_{φ(N)} = (h|_N)^{φ|_N}`. -/
theorem restr_confPush (q : ℝ) (φ : ConformalDiffeo U V) {N : Opens E} (hN : N ≤ U) (h : 𝓓'(U, ℝ)) :
    restr (img φ N) (confPush q φ h) = confPush q (res φ N hN) (restr N h) := by
  ext g
  change confPull q φ.symm h (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := img φ N) (Ω₂ := V) g) = confPull q (res φ N hN).symm (restr N h) g
  rw [ST.confPull_apply, ST.confPull_apply, ST.coe_mono (img_le φ N)]
  congr 1
  change h _ = h _
  congr 1
  ext x
  refine Eq.trans ?_ (congrFun (ST.coe_mono hN _) x).symm
  rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushTest_apply, ST.coe_mono (img_le φ N)]
  by_cases hx : x ∈ N
  · rw [ConformalDiffeo.pushFun_of_mem _ _ hx, ConformalDiffeo.pushFun_of_mem _ _ (hN hx)]
    rfl
  · rw [ConformalDiffeo.pushFun_of_notMem _ _ hx]
    by_cases hU : x ∈ U
    · rw [ConformalDiffeo.pushFun_of_mem _ _ hU]
      have h1 : g (φ.toFun x) = 0 := image_eq_zero_of_notMem_tsupport fun ht => hx (by
        have h2 := (g.tsupport_subset ht).2
        change φ.invFun (φ.toFun x) ∈ N at h2
        rwa [φ.left_inv x hU] at h2)
      change _ * g (φ.toFun x) = 0
      rw [h1, mul_zero]
    · exact ConformalDiffeo.pushFun_of_notMem _ _ hU

/-- `(h + f)^φ = h^φ + f ∘ φ⁻¹` for `f` continuous on `U`. -/
theorem confPush_add [(volume : Measure E).IsAddHaarMeasure] (q : ℝ) (φ : ConformalDiffeo U V) (h : 𝓓'(U, ℝ)) {f : E → ℝ} (hf : ContinuousOn f U) :
    confPush q φ (h + Distribution.ofFun U f volume ⊤) = confPush q φ h + Distribution.ofFun V (fun y => f (φ.invFun y)) volume ⊤ := by
  have hl1 : LocallyIntegrableOn f U volume := hf.locallyIntegrableOn U.isOpen.measurableSet
  have hl2 : LocallyIntegrableOn (fun y => f (φ.invFun y)) V volume :=
    (hf.comp φ.smooth_inv.continuousOn φ.mapsTo_inv).locallyIntegrableOn V.isOpen.measurableSet
  ext g
  change confPull q φ.symm _ g = confPull q φ.symm h g + Distribution.ofFun V _ volume ⊤ g
  rw [ST.confPull_apply, ST.confPull_apply, Distribution.ofFun_apply hl2]
  change h _ + Distribution.ofFun U f volume ⊤ (φ.symm.pushTest g) + _ = _
  rw [Distribution.ofFun_apply hl1]
  have key : ∫ x, φ.symm.pushTest g x • f x = ∫ y, g y • f (φ.invFun y) := by
    have hV : V = φ.toFun '' (U : Set E) := by
      ext y; exact ⟨fun hy => ⟨_, φ.mapsTo_inv hy, φ.right_inv y hy⟩, fun ⟨x, hx, e⟩ => e ▸ φ.mapsTo hx⟩
    have hL := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (U : Set E)) (f := fun x => φ.symm.pushTest g x • f x) fun x hx => by
      rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushFun_of_notMem _ _ hx, zero_smul]
    have hR := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (V : Set E)) (f := fun y => g y • f (φ.invFun y)) fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (g.tsupport_subset h), zero_smul]
    rw [← hL, ← hR, hV,
      integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet (fun x hx => (φ.hasFDerivAt hx).hasFDerivWithinAt)
        fun x hx y hy e => by rw [← φ.left_inv x hx, e, φ.left_inv y hy]]
    refine setIntegral_congr_fun U.isOpen.measurableSet fun x hx => ?_
    rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushFun_of_mem _ _ hx, φ.left_inv x hx, smul_smul]
    rfl
  rw [key]
  ring

end
end AllChargeCovariance.Glu
