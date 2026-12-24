import AllChargeCovariance.PulDefs
import AllChargeCovariance.AdmCov
import AllChargeCovariance.RotFinal

/-!
# Calculus of `h ∘ φ + q log λ_φ`: chain rule and restriction

* `confPull_comp`: `(h ∘ χ + q log λ_χ) ∘ φ + q log λ_φ = h ∘ θ + q log λ_θ` for `θ = χ ∘ φ` on `U`.
* `confPull_restr`: restriction to `M`, for any diffeomorphism `σ : M → M'` which agrees with `φ` on `M`.
* `confPull_congr`: two diffeomorphisms which agree on `M` give the same field.
* `rep_iff`: `g'` represents `η^φ` on `φ(N)` if and only if `η|_N = g'|_{φ(N)} ∘ φ + q log λ_φ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Pul

variable {d : ℕ} {U V W : Opens (Space d)}

theorem inv_unique (φ : ConformalDiffeo U V) {x y : Space d} (hx : x ∈ U) (h : φ.toFun x = y) : φ.invFun y = x := by rw [← h, φ.left_inv x hx]

theorem det_comp (A B : Space d →L[ℝ] Space d) : (A.comp B).det = A.det * B.det := LinearMap.det_comp _ _

/-- **Chain rule for `λ`.** -/
theorem lam_comp (φ : ConformalDiffeo U V) (χ : ConformalDiffeo V W) (θ : ConformalDiffeo U W) (h : ∀ x ∈ U, θ.toFun x = χ.toFun (φ.toFun x)) {x : Space d} (hx : x ∈ U) :
    θ.lam x = χ.lam (φ.toFun x) * φ.lam x := by
  have h1 : fderiv ℝ θ.toFun x = (fderiv ℝ χ.toFun (φ.toFun x)).comp (fderiv ℝ φ.toFun x) := by
    refine HasFDerivAt.fderiv (((χ.hasFDerivAt (φ.mapsTo hx)).comp x (φ.hasFDerivAt hx)).congr_of_eventuallyEq ?_)
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using h y hy
  rw [ConformalDiffeo.lam, ConformalDiffeo.lam, ConformalDiffeo.lam, h1, det_comp, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem inv_comp (φ : ConformalDiffeo U V) (χ : ConformalDiffeo V W) (θ : ConformalDiffeo U W) (h : ∀ x ∈ U, θ.toFun x = χ.toFun (φ.toFun x)) {y : Space d} (hy : y ∈ W) :
    θ.invFun y = φ.invFun (χ.invFun y) := by
  have h1 := χ.mapsTo_inv hy
  refine inv_unique θ (φ.mapsTo_inv h1) ?_
  rw [h _ (φ.mapsTo_inv h1), φ.right_inv _ h1, χ.right_inv _ hy]

theorem pushTest_comp (φ : ConformalDiffeo U V) (χ : ConformalDiffeo V W) (θ : ConformalDiffeo U W) (h : ∀ x ∈ U, θ.toFun x = χ.toFun (φ.toFun x)) (g : 𝓓(U, ℝ)) :
    χ.pushTest (φ.pushTest g) = θ.pushTest g := by
  ext y
  rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushTest_apply]
  by_cases hy : y ∈ W
  · have h1 := χ.mapsTo_inv hy
    rw [ConformalDiffeo.pushFun_of_mem _ _ hy, ConformalDiffeo.pushFun_of_mem _ _ hy, ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushFun_of_mem _ _ h1, inv_comp φ χ θ h hy]
    have h2 : fderiv ℝ θ.invFun y = (fderiv ℝ φ.invFun (χ.invFun y)).comp (fderiv ℝ χ.invFun y) := by
      refine HasFDerivAt.fderiv (((φ.hasFDerivAt_inv h1).comp y (χ.hasFDerivAt_inv hy)).congr_of_eventuallyEq ?_)
      filter_upwards [W.isOpen.mem_nhds hy] with z hz using inv_comp φ χ θ h hz
    rw [h2, det_comp, abs_mul]
    ring
  · rw [ConformalDiffeo.pushFun_of_notMem _ _ hy, ConformalDiffeo.pushFun_of_notMem _ _ hy]

/-- **Chain rule.** -/
theorem confPull_comp (q : ℝ) (φ : ConformalDiffeo U V) (χ : ConformalDiffeo V W) (θ : ConformalDiffeo U W) (h : ∀ x ∈ U, θ.toFun x = χ.toFun (φ.toFun x)) (k : 𝓓'(W, ℝ)) :
    confPull q φ (confPull q χ k) = confPull q θ k := by
  ext g
  rw [ST.confPull_apply, ST.confPull_apply, ST.confPull_apply, pushTest_comp φ χ θ h, add_assoc]
  congr 1
  rw [Adm.integral_push φ g fun y => q * Real.log (χ.lam y)]
  have h1 : ContinuousOn (fun x => q * Real.log (χ.lam (φ.toFun x))) U := (ST.continuousOn_log_lam q χ).comp φ.smooth.continuousOn φ.mapsTo
  have hi : ∀ {F : Space d → ℝ}, ContinuousOn F U → Integrable fun x => g x * F x := fun {F} hF => by
    have h := (g.continuous.continuousOn.mul (hF.mono g.tsupport_subset)).integrableOn_compact (μ := volume) g.hasCompactSupport.isCompact
    refine (integrableOn_iff_integrable_of_support_subset fun v hv => ?_).1 h
    exact subset_tsupport _ (left_ne_zero_of_mul hv)
  rw [← integral_add (hi h1) (hi (ST.continuousOn_log_lam q φ))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change g x * _ + g x * _ = g x * _
  by_cases hx : x ∈ U
  · rw [lam_comp φ χ θ h hx, Real.log_mul (ST.lam_pos χ (φ.mapsTo hx)).ne' (ST.lam_pos φ hx).ne']; ring
  · rw [Adm.test_zero g hx]; ring

/-- **Restriction.** -/
theorem confPull_restr (q : ℝ) (φ : ConformalDiffeo U V) {M M' : Opens (Space d)} (hM : M ≤ U) (hM' : M' ≤ V) (σ : ConformalDiffeo M M') (h : ∀ x ∈ M, σ.toFun x = φ.toFun x)
    (k : 𝓓'(V, ℝ)) : restr M (confPull q φ k) = confPull q σ (restr M' k) := by
  have hinv : ∀ y ∈ M', σ.invFun y = φ.invFun y := fun y hy =>
    (inv_unique φ (hM (σ.mapsTo_inv hy)) (by rw [← h _ (σ.mapsTo_inv hy), σ.right_inv y hy])).symm
  ext g
  change confPull q φ k (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := M) (Ω₂ := U) g) = _
  rw [ST.confPull_apply, ST.confPull_apply, ST.coe_mono hM]
  congr 1
  · change k _ = k _
    congr 1
    ext y
    refine Eq.trans ?_ (congrFun (ST.coe_mono hM' _) y).symm
    rw [ConformalDiffeo.pushTest_apply, ConformalDiffeo.pushTest_apply, ST.coe_mono hM]
    by_cases hy : y ∈ M'
    · rw [ConformalDiffeo.pushFun_of_mem _ _ hy, ConformalDiffeo.pushFun_of_mem _ _ (hM' hy), hinv y hy]
      have h2 : fderiv ℝ σ.invFun y = fderiv ℝ φ.invFun y := Filter.EventuallyEq.fderiv_eq (by filter_upwards [M'.isOpen.mem_nhds hy] with z hz using hinv z hz)
      rw [h2]
    · rw [ConformalDiffeo.pushFun_of_notMem _ _ hy]
      by_cases hV : y ∈ V
      · rw [ConformalDiffeo.pushFun_of_mem _ _ hV]
        rw [Adm.test_zero g fun ht => hy (by have h3 := σ.mapsTo ht; rwa [h _ ht, φ.right_inv y hV] at h3), mul_zero]
      · exact ConformalDiffeo.pushFun_of_notMem _ _ hV
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change g x * _ = g x * _
    by_cases hx : x ∈ M
    · have h2 : fderiv ℝ σ.toFun x = fderiv ℝ φ.toFun x := Filter.EventuallyEq.fderiv_eq (by filter_upwards [M.isOpen.mem_nhds hx] with z hz using h z hz)
      rw [ConformalDiffeo.lam, ConformalDiffeo.lam, h2]
    · rw [Adm.test_zero g hx, zero_mul, zero_mul]

theorem coe_target (φ : ConformalDiffeo U V) : (V : Set (Space d)) = φ.toFun '' U := by
  ext y; exact ⟨fun hy => ⟨_, φ.mapsTo_inv hy, φ.right_inv y hy⟩, fun ⟨x, hx, e⟩ => e ▸ φ.mapsTo hx⟩

theorem restr_self (h : 𝓓'(U, ℝ)) : restr U h = h := by
  ext g
  change h _ = h _
  congr 1
  ext x
  exact congrFun (ST.coe_mono le_rfl g) x

/-- Two diffeomorphisms which agree on `M` have the same target and pull fields back in the same way. -/
theorem confPull_congr (q : ℝ) {M M₁ M₂ : Opens (Space d)} (θ₁ : ConformalDiffeo M M₁) (θ₂ : ConformalDiffeo M M₂) (h : ∀ x ∈ M, θ₁.toFun x = θ₂.toFun x)
    (k : Distribution d) : confPull q θ₁ (restr M₁ k) = confPull q θ₂ (restr M₂ k) := by
  have e : M₁ = M₂ := Opens.ext (by rw [coe_target θ₁, coe_target θ₂]; exact image_congr h)
  subst e
  have h1 := confPull_restr q θ₂ le_rfl le_rfl θ₁ h (restr M₁ k)
  rw [restr_self, restr_self] at h1
  exact h1.symm

theorem confPull_injective (q : ℝ) (φ : ConformalDiffeo U V) : Function.Injective (confPull q φ : 𝓓'(V, ℝ) → 𝓓'(U, ℝ)) := by
  refine Function.LeftInverse.injective (g := confPush q φ) fun k => ?_
  exact ST.confPush_symm_confPush q φ.symm k

theorem confPull_confPush (q : ℝ) (φ : ConformalDiffeo U V) (h : 𝓓'(U, ℝ)) : confPull q φ (confPush q φ h) = h := ST.confPush_symm_confPush q φ h

/-- **`g'` represents `η^φ` on `φ(N)`**, pulled back to `N`. -/
theorem rep_iff (q : ℝ) (φ : ConformalDiffeo U V) {N : Opens (Space d)} (hN : N ≤ U) (T T' : Distribution d) :
    restr (Glu.img φ N) T' = restr (Glu.img φ N) (confPush q φ (restr U T)) ↔ restr N T = confPull q (Glu.res φ N hN) (restr (Glu.img φ N) T') := by
  rw [Glu.restr_confPush q φ hN, ST.restr_restr hN le_top]
  constructor
  · intro h; rw [h, confPull_confPush]
  · intro h; rw [h]; exact (ST.confPush_symm_confPush q (Glu.res φ N hN).symm _).symm

/-- The representation property does not see the size of `U`. -/
theorem rep_res (q : ℝ) (φ : ConformalDiffeo U V) {N O : Opens (Space d)} (hO : O ≤ U) (hN : N ≤ O) (T T' : Distribution d) :
    restr (Glu.img φ N) T' = restr (Glu.img φ N) (confPush q φ (restr U T)) ↔
      restr (Glu.img (Glu.res φ O hO) N) T' = restr (Glu.img (Glu.res φ O hO) N) (confPush q (Glu.res φ O hO) (restr O T)) := by
  rw [rep_iff q φ (hN.trans hO), rep_iff q (Glu.res φ O hO) hN, confPull_congr q (Glu.res φ N (hN.trans hO)) (Glu.res (Glu.res φ O hO) N hN) fun _ _ => rfl]

end AllChargeCovariance.Pul
