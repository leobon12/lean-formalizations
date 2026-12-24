import ChargeContinuity.A2Main
import PositiveQMetric.Lit.CMDensity
import PositiveQMetric.Lit.CMCompletedBound
import HigherDimLQGMetric.LogEnergy.QuantDeriv

/-!
# The Cameron–Martin norm, and the change of the pin

* `cmNorm f`: the smallest `M ≥ 0` with `IsCMBounded f M` (`|∫ f φ| ≤ M ‖φ‖_log` for all tests of integral zero); `isCMBounded_iff`: `IsCMBounded f M' ↔ cmNorm f ≤ M'` for `M' ≥ 0`
* **(b)** `isCMBounded_affine_iff`, `cmNorm_affine`: the norm of `f((· - z)/r)` is the norm of `f`; `exists_cm_deriv`: `‖f((· - z)/r)‖_CM ≤ C ‖f‖_{C^{d+2}}`, `C = C(d,R)` for supports in the ball of radius `R`
* `KeepsPin h P f`: `h` is pinned on the unit sphere and `f = 0` there, or `h` is pinned by a density `η` and `∫ f η = 0`
* `KeepsPin.transfer`: two measurable maps `N`, `T` of distributions such that `N(h)` is normalized on the unit sphere, `h = T(N(h))` and `h + f = T(shiftNorm (N h) f)` almost surely
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open HigherDimLQGMetric (IsCMBounded IsNormalizedLGF shiftNorm sphereAvg addConst addFun ofCont logNorm TestRd0 unitSphereProb)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.A3

variable {d : ℕ}

/-! ### The norm -/

/-- the smallest Cameron–Martin bound -/
def cmNorm (f : Space d → ℝ) : ℝ := sInf {M : ℝ | 0 ≤ M ∧ IsCMBounded (d := d) f M}

theorem cmNorm_nonneg (f : Space d → ℝ) : 0 ≤ cmNorm f := Real.sInf_nonneg fun _ h => h.1

theorem IsCMBounded.max {f : Space d → ℝ} {M : ℝ} (h : IsCMBounded (d := d) f M) : IsCMBounded (d := d) f (max M 0) := h.mono (le_max_left _ _)

/-- the infimum is attained -/
theorem isCMBounded_cmNorm {f : Space d → ℝ} {M : ℝ} (h : IsCMBounded (d := d) f M) : IsCMBounded (d := d) f (cmNorm f) := fun φ => by
  have hne : {M : ℝ | 0 ≤ M ∧ IsCMBounded (d := d) f M}.Nonempty := ⟨_, le_max_right M 0, IsCMBounded.max h⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h0 := HigherDimLQGMetric.logNorm_nonneg φ.1
  obtain ⟨M', hM', hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (cmNorm f) (div_pos hε (by linarith : 0 < logNorm φ.1 + 1)))
  refine (hM'.2 φ).trans ((mul_le_mul_of_nonneg_right hlt.le h0).trans ?_)
  rw [add_mul]
  have : ε / (logNorm φ.1 + 1) * logNorm φ.1 ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

theorem cmNorm_le {f : Space d → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : IsCMBounded (d := d) f M) : cmNorm f ≤ M := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hM, h⟩

theorem isCMBounded_iff {f : Space d → ℝ} {M : ℝ} (h : IsCMBounded (d := d) f M) {M' : ℝ} (hM' : 0 ≤ M') : IsCMBounded (d := d) f M' ↔ cmNorm f ≤ M' :=
  ⟨cmNorm_le hM', (isCMBounded_cmNorm h).mono⟩

theorem isCMBounded_neg {f : Space d → ℝ} {M : ℝ} (h : IsCMBounded (d := d) f M) : IsCMBounded (d := d) (fun x => -f x) M := fun φ => by
  have : ∫ x, -f x * φ.1 x = -∫ x, f x * φ.1 x := by rw [← integral_neg]; congr 1; funext x; ring
  rw [this, abs_neg]; exact h φ

/-- **(b), first half: the norm does not change under similarities.** -/
theorem isCMBounded_affine_iff {f : Space d → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) (z : Space d) (M : ℝ) :
    IsCMBounded (d := d) (fun x => f (r⁻¹ • (x - z))) M ↔ IsCMBounded (d := d) f M := by
  refine ⟨fun h => ?_, fun h => h.comp_affine hf hr z⟩
  have h1 := h.comp_affine (by fun_prop) (inv_pos.2 hr) (-(r⁻¹ • z))
  convert h1 using 1
  funext x
  congr 1
  rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_sub_cancel_right, inv_smul_smul₀ hr.ne']

theorem cmNorm_affine {f : Space d → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) (z : Space d) : cmNorm (fun x => f (r⁻¹ • (x - z))) = cmNorm f := by
  unfold cmNorm; congr 1; ext M; exact and_congr_right fun _ => isCMBounded_affine_iff hf hr z M

/-- a smooth function with compact support has a finite norm -/
theorem exists_cm (hd : 1 ≤ d) {f : Space d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) : IsCMBounded (d := d) f (cmNorm f) := by
  obtain ⟨C, -, hC⟩ := HigherDimLQGMetric.exists_isCMBounded hd hf hc
  exact isCMBounded_cmNorm hC

/-- **(b)** `‖f((· - z)/r)‖_CM ≤ C N` if the derivatives of `f` up to the order `d + 2` are at most `N`. -/
theorem exists_cm_deriv (hd : 1 ≤ d) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → tsupport f ⊆ Metric.closedBall 0 R →
    ∀ N : ℝ, (∀ m : ℕ, m ≤ d + 2 → ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ N) → ∀ (z : Space d) (r : ℝ), 0 < r → IsCMBounded (d := d) (fun x => f (r⁻¹ • (x - z))) (C * N) := by
  obtain ⟨C, hC, h⟩ := HigherDimLQGMetric.exists_isCMBounded_quantDeriv hd (Metric.closedBall (0 : Space d) R) measurableSet_closedBall measure_closedBall_lt_top.ne
  refine ⟨C, hC, fun f hf hs N hN z r hr => ?_⟩
  have h0 : ∀ x, |f x| ≤ N := fun x => by simpa using hN 0 (by omega) x
  exact IsCMBounded.comp_affine (h hf (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ((subset_tsupport f).trans hs)) hs ((abs_nonneg _).trans (h0 0)) h0 (hN _ (by omega))) hf.continuous hr z

/-! ### Pins -/

/-- the shift by `f` keeps the pin of `h` (the words of `Skel.KeepsPin`, on any probability space) -/
def KeepsPin {Ω : Type*} [MeasurableSpace Ω] (h : Ω → Distr d) (P : Measure Ω) (f : Space d → ℝ) : Prop :=
  (IsSpherePinnedField h P ∧ ∀ x, ‖x‖ = 1 → f x = 0) ∨ ∃ η : PinDensity (Space d), IsPinnedField η h P ∧ ∫ x, f x * η.toFun x = 0

section Pins
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr d}

theorem KeepsPin.field {f : Space d → ℝ} (hk : KeepsPin h P f) : IsWholeSpaceField h P := by
  obtain ⟨h1, -⟩ | ⟨η, h1, -⟩ := hk <;> exact h1.field

theorem KeepsPin.measurable {f : Space d → ℝ} (hk : KeepsPin h P f) : Measurable h := (Pin.field_iff.1 hk.field).measurable

theorem KeepsPin.neg {f : C(Space d, ℝ)} (hk : KeepsPin h P f) : KeepsPin h P (-f : C(Space d, ℝ)) := by
  refine hk.imp (fun h1 => ⟨h1.1, fun x hx => ?_⟩) fun ⟨η, h1, h2⟩ => ⟨η, h1, ?_⟩
  · change -f x = 0; rw [h1.2 x hx, neg_zero]
  · change ∫ x, -f x * η.toFun x = 0
    simp only [neg_mul, integral_neg, h2, neg_zero]

/-- `f = 0` on the support of the pin -/
theorem keepsPin_of_eqOn {η : PinDensity (Space d)} (hh : IsPinnedField η h P) {f : Space d → ℝ} (hf : ∀ x ∈ tsupport η.toFun, f x = 0) : KeepsPin h P f :=
  Or.inr ⟨η, hh, by
    rw [← integral_zero (Space d) ℝ]; congr 1; funext x
    by_cases hx : x ∈ tsupport η.toFun
    · rw [hf x hx, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]⟩

/-- the field pinned at `(z,r)` in the frame `O` (`StA2`) and `f = 0` on the support of the pin -/
theorem keepsPin_pinO [IsProbabilityMeasure P] (hd : 1 ≤ d) (η : PinDensity (Space d)) (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d)
    {f : Space d → ℝ} (hf : ∀ x ∈ tsupport η.toFun, f x = 0) : KeepsPin (fun ω => A2.pinO η hr O z (h ω)) P f :=
  keepsPin_of_eqOn (A2.isPinnedField_pinO hd η hh hr O z).1 hf

theorem addF_apply_pin (g : Distr d) (f : C(Space d, ℝ)) (η : PinDensity (Space d)) : (addF g f) η.toFun = g η.toFun + ∫ x, f x * η.toFun x := by
  change g η.toFun + ofCont f η.toFun = _
  rw [HigherDimLQGMetric.ofCont_apply]; congr 2; funext x; exact mul_comm _ _

/-- **The change of the pin.** -/
theorem KeepsPin.transfer [IsProbabilityMeasure P] (hd : 2 ≤ d) {f : C(Space d, ℝ)} (hk : KeepsPin h P f) : ∃ N T : Distr d → Distr d, Measurable N ∧ Measurable T ∧ (∀ (g : Distr d) (φ : TestRd0 d), N g φ.1 = g φ.1) ∧
    IsNormalizedLGF (fun ω => N (h ω)) P ∧ (∀ᵐ ω ∂P, T (N (h ω)) = h ω) ∧ ∀ᵐ ω ∂P, T (shiftNorm (N (h ω)) f) = addF (h ω) f := by
  obtain ⟨h1, h2⟩ | ⟨η, h1, h2⟩ := hk
  · refine ⟨id, id, measurable_id, measurable_id, fun _ _ => rfl, ChargeContinuity.ST.isSpherePinnedField_iff.1 h1, ae_of_all _ fun _ => rfl, ae_of_all _ fun ω => ?_⟩
    have h3 : ∫ u, f u ∂(unitSphereProb d) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [HigherDimLQGMetric.ae_unitSphereProb_mem_sphere d] with u hu
      exact h2 u (mem_sphere_zero_iff_norm.1 hu)
    change addConst (addFun (h ω) f) (-∫ u, f u ∂(unitSphereProb d)) = _
    rw [h3, neg_zero]; exact HigherDimLQGMetric.addConst_zero _
  · have hL := Pin.field_iff.1 h1.field
    refine ⟨fun g => addConst g (-sphereAvg g 1 0), Lfp.repin η, HigherDimLQGMetric.Measurable.addConst measurable_id (HigherDimLQGMetric.measurable_sphereAvg_left 1 0).neg, Lfp.measurable_repin η,
      fun g φ => HigherDimLQGMetric.addConst_apply_testRd0 g _ φ,
      hL.isNormalizedLGF_normalize (by omega) (hL.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0), ?_, ?_⟩
    · filter_upwards [h1.pinned] with ω hω
      refine (Lfp.repin_add_const η (h ω) _).trans ?_
      unfold Lfp.repin; rw [hω, neg_zero, Lfp.addF_zero]
    · filter_upwards [h1.pinned] with ω hω
      refine (Lfp.repin_add_const η (addFun (addConst (h ω) (-sphereAvg (h ω) 1 0)) f) _).trans ?_
      refine (congrArg (Lfp.repin η) (Lfp.addF_right_comm (h ω) (fun _ => -sphereAvg (h ω) 1 0) f)).trans ?_
      rw [Lfp.repin_add_const]
      unfold Lfp.repin
      rw [addF_apply_pin, hω, h2, add_zero, neg_zero, Lfp.addF_zero]

end Pins

end ChargeContinuity.A3
