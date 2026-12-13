import HigherDimLQGMetric.CM.Direction

/-!
# G: a common linear isonormal map `F ↦ Y_F` for Cameron–Martin shifts (packet G2-P9g of PLAN-G)

G §9 (proof of Proposition 9.1, (9.6), p. 29) needs, for the finitely many drifts `f_b`, Cameron–Martin variables with
`Y_{f_b} − Y_{f_{b'}} = Y_{f_b − f_{b'}}`, jointly Gaussian with the field pairings, so that the chaining bound for
`E max_k exp(Y_{f_{b_k}} − ½ E Y²)` applies (flaw F9.3 of `blueprint/G2.md`: only a finite family is used).
`HigherDimLQGMetric.lgf_cameronMartin_aug` (`HDM/CM/Direction.lean:355`) produces each `Y` separately (from the private
`cmExistsVec`, a Riesz representative in the closed Gaussian span chosen by Hahn–Banach), with no relation between
different `F`. Here the construction is ported and made canonical and linear:

* `cmSpace d : Submodule ℝ C(Rd d, ℝ)`: the continuous `F` with `IsCMBounded F C` for some `C`.
* `gaussSpaceLGF hh`: the closed span in `L²(P)` of the mean-zero pairings `ω ↦ h ω φ` (`φ ∈ TestRd0 d`).
* `cmIsonormal hh : cmSpace d →ₗ[ℝ] Lp ℝ 2 P` (**G2-P9g**): `Y_F` is the unique element of `gaussSpaceLGF hh` with
  `⟪Y_F, h(φ)⟫ = ∫ F φ` for every mean-zero test `φ` (`cmIsonormal_unique`); linear by uniqueness.
* Properties: `cmIsonormal_mem`, `integral_cmIsonormal_mul` (covariance with the pairings), `norm_cmIsonormal_le`,
  `integral_cmIsonormal_sq_le` (`E Y_F² ≤ C²` when `IsCMBounded F C`), `integral_cmIsonormal` (centred),
  `measurable_cmIsonormal`, `isGaussianProcess_cmIsonormal` (all `Y_F` jointly Gaussian with all pairings),
  `cmIsonormal_sub_ae` / `cmIsonormal_add_ae` / `cmIsonormal_smul_ae` (pathwise linearity a.s.).
* `lgf_cameronMartin_isonormal`: the Cameron–Martin formula of `lgf_cameronMartin` with this `Y_F`.

The Hahn–Banach/Riesz part is a verbatim port of the private lemmas of `HDM/CM/Direction.lean` (lines 44–250), and the
tilting part follows `lgf_cameronMartin_aug` (lines 355–424) for any `Y` with the stated covariance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal NNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ## The Cameron–Martin space of continuous functions -/

private theorem iso_integrable_mul_test (F : C(Rd d, ℝ)) (φ : TestRd d) :
    Integrable (fun x => F x * φ x) :=
  (F.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- The continuous functions with a dual Cameron–Martin bound `IsCMBounded F C` for some `C`. -/
def cmSpace (d : ℕ) : Submodule ℝ C(Rd d, ℝ) where
  carrier := {F | ∃ C : ℝ, IsCMBounded F C}
  add_mem' := by
    rintro F G ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    refine ⟨C₁ + C₂, fun φ => ?_⟩
    have e : (∫ x, (F + G : C(Rd d, ℝ)) x * φ.1 x) = (∫ x, F x * φ.1 x) + ∫ x, G x * φ.1 x := by
      simp only [ContinuousMap.add_apply, add_mul]
      exact integral_add (iso_integrable_mul_test F φ.1) (iso_integrable_mul_test G φ.1)
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁ φ) (h₂ φ))
  zero_mem' := ⟨0, fun φ => by simp⟩
  smul_mem' := by
    rintro c F ⟨C, hC⟩
    refine ⟨|c| * C, fun φ => ?_⟩
    have e : (∫ x, (c • F : C(Rd d, ℝ)) x * φ.1 x) = c * ∫ x, F x * φ.1 x := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
      exact integral_const_mul c _
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC φ) (abs_nonneg c)

theorem mem_cmSpace {F : C(Rd d, ℝ)} : F ∈ cmSpace d ↔ ∃ C : ℝ, IsCMBounded F C := Iff.rfl

theorem mem_cmSpace_of_isCMBounded {F : C(Rd d, ℝ)} {C : ℝ} (hF : IsCMBounded F C) : F ∈ cmSpace d :=
  ⟨C, hF⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → DistRd d}

/-! ## The Gaussian Hilbert space of the pairings -/

/-- A mean-zero pairing `ω ↦ h ω φ` as an element of `L²(P)`. -/
def pairL2 (hh : IsWholeSpaceLGF h P) (φ : TestRd0 d) : Lp ℝ 2 P :=
  ((hh.gaussian.hasGaussianLaw_eval φ).memLp_two).toLp (fun ω => h ω φ.1)

omit [IsProbabilityMeasure P] in
theorem coeFn_pairL2 (hh : IsWholeSpaceLGF h P) (φ : TestRd0 d) :
    (pairL2 hh φ : Ω → ℝ) =ᵐ[P] fun ω => h ω φ.1 :=
  ((hh.gaussian.hasGaussianLaw_eval φ).memLp_two).coeFn_toLp

/-- The closed linear span in `L²(P)` of the mean-zero pairings of the field. -/
def gaussSpaceLGF (hh : IsWholeSpaceLGF h P) : Submodule ℝ (Lp ℝ 2 P) :=
  LQGMetric.MarkovGauss.gaussSpace (fun (φ : TestRd0 d) (ω : Ω) => h ω φ.1)
    (fun φ => (hh.gaussian.hasGaussianLaw_eval φ).memLp_two)

omit [IsProbabilityMeasure P] in
theorem pairL2_mem (hh : IsWholeSpaceLGF h P) (φ : TestRd0 d) : pairL2 hh φ ∈ gaussSpaceLGF hh :=
  LQGMetric.MarkovGauss.toLp_mem_gaussSpace
    (fun ψ : TestRd0 d => (hh.gaussian.hasGaussianLaw_eval ψ).memLp_two) φ

omit [IsProbabilityMeasure P] in
/-- An element of the Gaussian space orthogonal to every pairing vanishes. -/
theorem eq_zero_of_mem_of_inner_pairL2 (hh : IsWholeSpaceLGF h P) {y : Lp ℝ 2 P}
    (hy : y ∈ gaussSpaceLGF hh) (h0 : ∀ φ : TestRd0 d, ⟪y, pairL2 hh φ⟫ = 0) : y = 0 := by
  have hcl : IsClosed (LinearMap.ker (innerSL ℝ y).toLinearMap : Set (Lp ℝ 2 P)) :=
    IsClosed.preimage (innerSL ℝ y).continuous isClosed_singleton
  have hle : gaussSpaceLGF hh ≤ LinearMap.ker (innerSL ℝ y).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ hcl
    rw [Submodule.span_le]
    rintro _ ⟨φ, rfl⟩
    exact h0 φ
  have hyy : ⟪y, y⟫ = 0 := hle hy
  exact inner_self_eq_zero.mp hyy

/-! ## Port of the private Hahn–Banach/Riesz construction of `HDM/CM/Direction.lean` -/

/-- The finite linear combinations of the Gaussian coordinates. -/
private def isoPairLin (hh : IsWholeSpaceLGF h P) :
    (TestRd0 d →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ (pairL2 hh)

omit [IsProbabilityMeasure P] in
private theorem isoPairLin_eq (hh : IsWholeSpaceLGF h P) (c : TestRd0 d →₀ ℝ) :
    isoPairLin hh c = pairL2 hh (cmTestSum c) := by
  apply Lp.ext
  have hsum := Lp.coeFn_fun_finsetSum (μ := P) (p := 2) c.support
    (fun φ => c φ • pairL2 hh φ)
  have hterms : ∀ᵐ ω ∂P, ∀ φ ∈ c.support,
      ((c φ • pairL2 hh φ : Lp ℝ 2 P) : Ω → ℝ) ω = c φ * h ω φ.1 := by
    apply (ae_ball_iff c.support.countable_toSet).2
    intro φ _
    filter_upwards [Lp.coeFn_smul (c φ) (pairL2 hh φ),
      ((hh.gaussian.hasGaussianLaw_eval φ).memLp_two).coeFn_toLp] with ω ha hb
    calc
      ((c φ • pairL2 hh φ : Lp ℝ 2 P) : Ω → ℝ) ω =
          c φ * (pairL2 hh φ : Ω → ℝ) ω := by rw [ha]; rfl
      _ = c φ * h ω φ.1 := congrArg (fun x => c φ * x) (by simpa only [pairL2] using hb)
  filter_upwards [hsum, hterms,
    ((hh.gaussian.hasGaussianLaw_eval (cmTestSum c)).memLp_two).coeFn_toLp] with ω ha hb hc
  change ((∑ φ ∈ c.support, c φ • pairL2 hh φ : Lp ℝ 2 P) : Ω → ℝ) ω = _
  rw [ha]
  rw [Finset.sum_congr rfl (fun φ hφ => hb φ hφ)]
  rw [show (pairL2 hh (cmTestSum c) : Ω → ℝ) ω = h ω (cmTestSum c).1 from
    (by simpa only [pairL2] using hc)]
  simp only [cmTestSum, Finsupp.sum, map_sum, map_smul, smul_eq_mul]

/-- The covariance norm of a finite combination of pairings. -/
private theorem isoPairLin_norm (hh : IsWholeSpaceLGF h P) (c : TestRd0 d →₀ ℝ) :
    ‖isoPairLin hh c‖ = logNorm (cmTestSum c).1 := by
  have hM := (hh.gaussian.hasGaussianLaw_eval (cmTestSum c)).memLp_two
  have hcov : ‖isoPairLin hh c‖ ^ 2 = logCovRd (cmTestSum c).1 (cmTestSum c).1 := by
    rw [isoPairLin_eq, ← real_inner_self_eq_norm_sq]
    exact (LQGMetric.MarkovZB.inner_toLp_eq_cov hM hM (hh.centered (cmTestSum c))).trans
      (hh.covariance_eq (cmTestSum c) (cmTestSum c))
  have hnn : 0 ≤ logCovRd (cmTestSum c).1 (cmTestSum c).1 := by
    rw [← hcov]; positivity
  have hsq : (logNorm (cmTestSum c).1) ^ 2 =
      logCovRd (cmTestSum c).1 (cmTestSum c).1 := Real.sq_sqrt hnn
  nlinarith [norm_nonneg (isoPairLin hh c), logNorm_nonneg (cmTestSum c).1]

/-- The deterministic shift pairing as a continuous functional on test functions. -/
private def isoShiftCLM (F : C(Rd d, ℝ)) : TestRd d →L[ℝ] ℝ :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume F

private theorem isoShiftCLM_apply (F : C(Rd d, ℝ)) (φ : TestRd d) :
    isoShiftCLM F φ = ∫ x, F x * φ x := by
  rw [isoShiftCLM, TestFunction.integralAgainstBilinCLM_eq_integral
    (F.continuous.locallyIntegrable.locallyIntegrableOn _)]
  change (∫ x, φ x * F x) = ∫ x, F x * φ x
  congr 1
  funext x
  exact mul_comm _ _

private def isoShiftLin (F : C(Rd d, ℝ)) : (TestRd0 d →₀ ℝ) →ₗ[ℝ] ℝ :=
  (isoShiftCLM F).toLinearMap.comp (Finsupp.linearCombination ℝ (fun φ : TestRd0 d => φ.1))

private theorem isoShiftLin_apply (F : C(Rd d, ℝ)) (c : TestRd0 d →₀ ℝ) :
    isoShiftLin F c = ∫ x, F x * (cmTestSum c).1 x := by
  rw [isoShiftLin, LinearMap.comp_apply, Finsupp.linearCombination_apply]
  exact isoShiftCLM_apply F _


omit [IsProbabilityMeasure P] in
private theorem isoPairLin_mem (hh : IsWholeSpaceLGF h P) (c : TestRd0 d →₀ ℝ) :
    isoPairLin hh c ∈ gaussSpaceLGF hh := by
  rw [isoPairLin_eq]
  exact LQGMetric.MarkovGauss.toLp_mem_gaussSpace
    (fun φ : TestRd0 d => (hh.gaussian.hasGaussianLaw_eval φ).memLp_two) (cmTestSum c)

private def isoPairLinG (hh : IsWholeSpaceLGF h P) :
    (TestRd0 d →₀ ℝ) →ₗ[ℝ] gaussSpaceLGF hh :=
  (isoPairLin hh).codRestrict (gaussSpaceLGF hh) (isoPairLin_mem hh)

private theorem isoShiftLin_ker (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ))
    {C : ℝ} (hF : IsCMBounded F C) :
    LinearMap.ker (isoPairLinG hh) ≤ LinearMap.ker (isoShiftLin F) := by
  intro c hc
  have hzero : isoPairLin hh c = 0 := by
    have := LinearMap.mem_ker.mp hc
    exact Subtype.ext_iff.mp this
  have hnorm : logNorm (cmTestSum c).1 = 0 := by
    rw [← isoPairLin_norm hh c, hzero, norm_zero]
  have hb := hF (cmTestSum c)
  rw [hnorm, mul_zero] at hb
  have hz : (∫ x, F x * (cmTestSum c).1 x) = 0 :=
    abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  exact LinearMap.mem_ker.mpr ((isoShiftLin_apply F c).trans hz)

/-- The shift functional on the finite Gaussian span. -/
private def isoRangeLin (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ))
    {C : ℝ} (hF : IsCMBounded F C) :
    LinearMap.range (isoPairLinG hh) →ₗ[ℝ] ℝ :=
  ((LinearMap.ker (isoPairLinG hh)).liftQ (isoShiftLin F) (isoShiftLin_ker hh F hF)).comp
    (isoPairLinG hh).quotKerEquivRange.symm.toLinearMap

private theorem isoRangeLin_apply (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ))
    {C : ℝ} (hF : IsCMBounded F C) (c : TestRd0 d →₀ ℝ) :
    isoRangeLin hh F hF ⟨isoPairLinG hh c, LinearMap.mem_range_self _ c⟩ =
      isoShiftLin F c := by
  simp only [isoRangeLin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

private theorem isoRangeLin_bound (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ))
    {C : ℝ} (hF : IsCMBounded F C) (v : LinearMap.range (isoPairLinG hh)) :
    ‖isoRangeLin hh F hF v‖ ≤ |C| * ‖v‖ := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨c, rfl⟩ := hv
  rw [isoRangeLin_apply, Real.norm_eq_abs, isoShiftLin_apply]
  have hb := hF (cmTestSum c)
  have hc : C * logNorm (cmTestSum c).1 ≤ |C| * logNorm (cmTestSum c).1 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (logNorm_nonneg _)
  have hn : ‖(⟨isoPairLinG hh c, LinearMap.mem_range_self _ c⟩ :
      LinearMap.range (isoPairLinG hh))‖ = logNorm (cmTestSum c).1 :=
    isoPairLin_norm hh c
  rw [hn]
  exact hb.trans hc

/-- Hahn–Banach extends the bounded functional from the finite Gaussian span. -/
private theorem isoExistsDual (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ))
    {C : ℝ} (hF : IsCMBounded F C) :
    ∃ L : StrongDual ℝ (gaussSpaceLGF hh),
      (∀ v, ‖L v‖ ≤ |C| * ‖v‖) ∧
      ∀ c : TestRd0 d →₀ ℝ, L (isoPairLinG hh c) = isoShiftLin F c := by
  let sm : SMul NNReal (Seminorm ℝ (gaussSpaceLGF hh)) := Seminorm.instSMul
  let q : Seminorm ℝ (gaussSpaceLGF hh) :=
    sm.smul (⟨|C|, abs_nonneg C⟩ : NNReal) (normSeminorm ℝ (gaussSpaceLGF hh))
  have hqval (v : gaussSpaceLGF hh) : q v = |C| * ‖v‖ := rfl
  have hq : Continuous q := by
    have heq : (q : gaussSpaceLGF hh → ℝ) = fun v => |C| * ‖v‖ :=
      funext hqval
    rw [heq]
    exact continuous_norm.const_mul _
  have hbound : ∀ v : LinearMap.range (isoPairLinG hh),
      ‖isoRangeLin hh F hF v‖ ≤ q v := by
    intro v
    rw [hqval, Submodule.norm_coe]
    exact isoRangeLin_bound hh F hF v
  obtain ⟨L, hL, hLb⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm
    (LinearMap.range (isoPairLinG hh)) (isoRangeLin hh F hF) hq hbound
  refine ⟨L, ?_, fun c => ?_⟩
  · intro v
    have hb := hLb v
    rw [hqval] at hb
    exact hb
  · exact (hL ⟨isoPairLinG hh c, LinearMap.mem_range_self _ c⟩).trans
      (isoRangeLin_apply hh F hF c)

omit [IsProbabilityMeasure P] in
private theorem isoGaussComplete (hh : IsWholeSpaceLGF h P) :
    CompleteSpace (gaussSpaceLGF hh) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Riesz representative of the deterministic shift on the Gaussian Hilbert space. -/
private theorem isoExistsVec (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ))
    {C : ℝ} (hF : IsCMBounded F C) :
    ∃ y : gaussSpaceLGF hh, ‖y‖ ≤ |C| ∧
      ∀ φ : TestRd0 d, ⟪y, (⟨pairL2 hh φ,
        LQGMetric.MarkovGauss.toLp_mem_gaussSpace
          (fun ψ : TestRd0 d => (hh.gaussian.hasGaussianLaw_eval ψ).memLp_two) φ⟩ :
        gaussSpaceLGF hh)⟫ = ∫ x, F x * φ.1 x := by
  haveI : CompleteSpace (gaussSpaceLGF hh) := isoGaussComplete hh
  obtain ⟨L, hLb, hL⟩ := isoExistsDual hh F hF
  let y : gaussSpaceLGF hh := (InnerProductSpace.toDual ℝ (gaussSpaceLGF hh)).symm L
  have hy : ‖y‖ ≤ |C| := by
    have heq : ⟪y, y⟫ = L y := InnerProductSpace.toDual_symm_apply
    have hb := hLb y
    rw [← heq, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at hb
    by_cases hz : ‖y‖ = 0
    · simpa only [hz] using abs_nonneg C
    · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      by_contra hn
      have ha : |C| < ‖y‖ := lt_of_not_ge hn
      have hm : 0 < ‖y‖ * (‖y‖ - |C|) := mul_pos hpos (sub_pos.mpr ha)
      nlinarith only [hb, hm]
  refine ⟨y, hy, fun φ => ?_⟩
  have hsingle := hL (Finsupp.single φ 1)
  have hp : isoPairLinG hh (Finsupp.single φ 1) =
      (⟨pairL2 hh φ, LQGMetric.MarkovGauss.toLp_mem_gaussSpace
        (fun ψ : TestRd0 d => (hh.gaussian.hasGaussianLaw_eval ψ).memLp_two) φ⟩ :
        gaussSpaceLGF hh) := by
    apply Subtype.ext
    simp only [isoPairLinG, LinearMap.codRestrict_apply, isoPairLin,
      Finsupp.linearCombination_single, one_smul]
  have hs : isoShiftLin F (Finsupp.single φ 1) = ∫ x, F x * φ.1 x := by
    simp only [isoShiftLin, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
    exact isoShiftCLM_apply F φ.1
  rw [hp, hs] at hsingle
  exact (InnerProductSpace.toDual_symm_apply).trans hsingle

/-! ## The isonormal map -/

/-- Existence of the Riesz vector in `Lp` form (from the port of `cmExistsVec`). -/
theorem exists_cmVec (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ)) {C : ℝ} (hF : IsCMBounded F C) :
    ∃ y ∈ gaussSpaceLGF hh, ‖y‖ ≤ |C| ∧ ∀ φ : TestRd0 d, ⟪y, pairL2 hh φ⟫ = ∫ x, F x * φ.1 x := by
  obtain ⟨y, hy, hyφ⟩ := isoExistsVec hh F hF
  refine ⟨y.1, y.2, by simpa only [Submodule.norm_coe] using hy, fun φ => ?_⟩
  have := hyφ φ
  rw [Submodule.coe_inner] at this
  exact this

omit [IsProbabilityMeasure P] in
/-- Uniqueness: an element of the Gaussian space is determined by its inner products with the pairings. -/
theorem eq_of_inner_pairL2 (hh : IsWholeSpaceLGF h P) {y₁ y₂ : Lp ℝ 2 P} (h₁ : y₁ ∈ gaussSpaceLGF hh)
    (h₂ : y₂ ∈ gaussSpaceLGF hh) {v : TestRd0 d → ℝ} (e₁ : ∀ φ, ⟪y₁, pairL2 hh φ⟫ = v φ)
    (e₂ : ∀ φ, ⟪y₂, pairL2 hh φ⟫ = v φ) : y₁ = y₂ :=
  sub_eq_zero.mp (eq_zero_of_mem_of_inner_pairL2 hh (sub_mem h₁ h₂) fun φ => by
    rw [inner_sub_left, e₁, e₂, sub_self])

/-- The Riesz vector of a Cameron–Martin function (a choice; canonical by `eq_of_inner_pairL2`). -/
def cmVec (hh : IsWholeSpaceLGF h P) (F : cmSpace d) : Lp ℝ 2 P :=
  (exists_cmVec hh F.1 F.2.choose_spec).choose

theorem cmVec_mem (hh : IsWholeSpaceLGF h P) (F : cmSpace d) : cmVec hh F ∈ gaussSpaceLGF hh :=
  (exists_cmVec hh F.1 F.2.choose_spec).choose_spec.1

theorem inner_cmVec (hh : IsWholeSpaceLGF h P) (F : cmSpace d) (φ : TestRd0 d) :
    ⟪cmVec hh F, pairL2 hh φ⟫ = ∫ x, (F : C(Rd d, ℝ)) x * φ.1 x :=
  (exists_cmVec hh F.1 F.2.choose_spec).choose_spec.2.2 φ

/-- **G2-P9g. The common linear isonormal map** `F ↦ Y_F` on the Cameron–Martin functions: `Y_F` is the unique element
of the closed Gaussian span of the pairings with `⟪Y_F, h(φ)⟫ = ∫ F φ` for all mean-zero tests `φ`. -/
def cmIsonormal (hh : IsWholeSpaceLGF h P) : cmSpace d →ₗ[ℝ] Lp ℝ 2 P where
  toFun := cmVec hh
  map_add' F G := by
    refine eq_of_inner_pairL2 hh (cmVec_mem hh (F + G)) (add_mem (cmVec_mem hh F) (cmVec_mem hh G))
      (inner_cmVec hh (F + G)) fun φ => ?_
    rw [inner_add_left, inner_cmVec, inner_cmVec, Submodule.coe_add]
    simp only [ContinuousMap.add_apply, add_mul]
    exact (integral_add (iso_integrable_mul_test _ φ.1) (iso_integrable_mul_test _ φ.1)).symm
  map_smul' c F := by
    refine eq_of_inner_pairL2 hh (cmVec_mem hh (c • F)) (Submodule.smul_mem _ c (cmVec_mem hh F))
      (inner_cmVec hh (c • F)) fun φ => ?_
    rw [RingHom.id_apply, real_inner_smul_left, inner_cmVec, Submodule.coe_smul]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    exact (integral_const_mul c _).symm

theorem cmIsonormal_apply (hh : IsWholeSpaceLGF h P) (F : cmSpace d) : cmIsonormal hh F = cmVec hh F := rfl

/-- `Y_F` lies in the closed Gaussian span of the pairings. -/
theorem cmIsonormal_mem (hh : IsWholeSpaceLGF h P) (F : cmSpace d) : cmIsonormal hh F ∈ gaussSpaceLGF hh :=
  cmVec_mem hh F

/-- The defining inner products `⟪Y_F, h(φ)⟫ = ∫ F φ`. -/
theorem inner_cmIsonormal (hh : IsWholeSpaceLGF h P) (F : cmSpace d) (φ : TestRd0 d) :
    ⟪cmIsonormal hh F, pairL2 hh φ⟫ = ∫ x, (F : C(Rd d, ℝ)) x * φ.1 x :=
  inner_cmVec hh F φ

/-- Characterization of `Y_F`. -/
theorem cmIsonormal_unique (hh : IsWholeSpaceLGF h P) (F : cmSpace d) {y : Lp ℝ 2 P}
    (hy : y ∈ gaussSpaceLGF hh) (hyφ : ∀ φ : TestRd0 d, ⟪y, pairL2 hh φ⟫ = ∫ x, (F : C(Rd d, ℝ)) x * φ.1 x) :
    cmIsonormal hh F = y :=
  eq_of_inner_pairL2 hh (cmIsonormal_mem hh F) hy (inner_cmIsonormal hh F) hyφ

/-- `‖Y_F‖_{L²} ≤ |C|` for every `C` with `IsCMBounded F C`. -/
theorem norm_cmIsonormal_le (hh : IsWholeSpaceLGF h P) (F : cmSpace d) {C : ℝ}
    (hF : IsCMBounded (F : C(Rd d, ℝ)) C) : ‖cmIsonormal hh F‖ ≤ |C| := by
  obtain ⟨y, hy, hn, hφ⟩ := exists_cmVec hh F.1 hF
  rw [cmIsonormal_unique hh F hy hφ]
  exact hn

/-- The representative `ω ↦ Y_F ω` is measurable. -/
theorem measurable_cmIsonormal (hh : IsWholeSpaceLGF h P) (F : cmSpace d) :
    Measurable (cmIsonormal hh F : Ω → ℝ) :=
  (Lp.stronglyMeasurable _).measurable

/-- Covariance of `Y_F` with the pairings: `E[Y_F h(φ)] = ∫ F φ`. -/
theorem integral_cmIsonormal_mul (hh : IsWholeSpaceLGF h P) (F : cmSpace d) (φ : TestRd0 d) :
    ∫ ω, (cmIsonormal hh F : Ω → ℝ) ω * h ω φ.1 ∂P = ∫ x, (F : C(Rd d, ℝ)) x * φ.1 x := by
  have hinner := inner_cmIsonormal hh F φ
  rw [L2.inner_def] at hinner
  rw [← hinner]
  apply integral_congr_ae
  filter_upwards [coeFn_pairL2 hh φ] with ω hb
  rw [hb]
  simp [mul_comm]

/-- `E[Y_F²] = ‖Y_F‖²`. -/
theorem integral_cmIsonormal_sq (hh : IsWholeSpaceLGF h P) (F : cmSpace d) :
    ∫ ω, (cmIsonormal hh F : Ω → ℝ) ω ^ 2 ∂P = ‖cmIsonormal hh F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by simp [pow_two]

/-- `E[Y_F²] ≤ C²` for every `C` with `IsCMBounded F C`. -/
theorem integral_cmIsonormal_sq_le (hh : IsWholeSpaceLGF h P) (F : cmSpace d) {C : ℝ}
    (hF : IsCMBounded (F : C(Rd d, ℝ)) C) : ∫ ω, (cmIsonormal hh F : Ω → ℝ) ω ^ 2 ∂P ≤ C ^ 2 := by
  rw [integral_cmIsonormal_sq]
  have hn := norm_cmIsonormal_le hh F hF
  nlinarith only [hn, norm_nonneg (cmIsonormal hh F), abs_nonneg C, sq_abs C]

/-- `Y_F` is centred. -/
theorem integral_cmIsonormal (hh : IsWholeSpaceLGF h P) (F : cmSpace d) :
    ∫ ω, (cmIsonormal hh F : Ω → ℝ) ω ∂P = 0 :=
  (LQGMetric.MarkovGauss.isCGauss_of_mem_gaussSpace hh.gaussian hh.centered
    (fun φ => (hh.gaussian.hasGaussianLaw_eval φ).memLp_two) (cmIsonormal_mem hh F)).2

/-- All `Y_F` (`F ∈ cmSpace d`) and all mean-zero pairings form one Gaussian process. -/
theorem isGaussianProcess_cmIsonormal (hh : IsWholeSpaceLGF h P) :
    IsGaussianProcess (Sum.elim (fun F : cmSpace d => (cmIsonormal hh F : Ω → ℝ))
      (fun φ : TestRd0 d => fun ω => h ω φ.1)) P :=
  LQGMetric.MarkovGauss.isGaussianProcess_sumElim hh.gaussian hh.centered
    (fun φ => (hh.gaussian.hasGaussianLaw_eval φ).memLp_two) (fun F => cmIsonormal hh F)
    (cmIsonormal_mem hh) id

/-- One `Y_F` jointly with the pairings (the index shape of `lgf_cameronMartin_aug`). -/
theorem isGaussianProcess_cmIsonormal_unit (hh : IsWholeSpaceLGF h P) (F : cmSpace d) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => (cmIsonormal hh F : Ω → ℝ))
      (fun φ : TestRd0 d => fun ω => h ω φ.1)) P :=
  LQGMetric.MarkovGauss.isGaussianProcess_sumElim hh.gaussian hh.centered
    (fun φ => (hh.gaussian.hasGaussianLaw_eval φ).memLp_two) (fun _ : Unit => cmIsonormal hh F)
    (fun _ => cmIsonormal_mem hh F) id

/-- Pathwise additivity a.s.: `Y_{F+G} = Y_F + Y_G`. -/
theorem cmIsonormal_add_ae (hh : IsWholeSpaceLGF h P) (F G : cmSpace d) :
    (cmIsonormal hh (F + G) : Ω → ℝ) =ᵐ[P]
      fun ω => (cmIsonormal hh F : Ω → ℝ) ω + (cmIsonormal hh G : Ω → ℝ) ω := by
  rw [map_add]; exact Lp.coeFn_add _ _

/-- Pathwise differences a.s.: `Y_{F−G} = Y_F − Y_G` (the identity G (9.6) needs). -/
theorem cmIsonormal_sub_ae (hh : IsWholeSpaceLGF h P) (F G : cmSpace d) :
    (cmIsonormal hh (F - G) : Ω → ℝ) =ᵐ[P]
      fun ω => (cmIsonormal hh F : Ω → ℝ) ω - (cmIsonormal hh G : Ω → ℝ) ω := by
  rw [map_sub]; exact Lp.coeFn_sub _ _

/-- Pathwise homogeneity a.s.: `Y_{cF} = c Y_F`. -/
theorem cmIsonormal_smul_ae (hh : IsWholeSpaceLGF h P) (c : ℝ) (F : cmSpace d) :
    (cmIsonormal hh (c • F) : Ω → ℝ) =ᵐ[P] fun ω => c * (cmIsonormal hh F : Ω → ℝ) ω := by
  rw [map_smul]; exact Lp.coeFn_smul _ _

/-! ## The Cameron–Martin formula with `Y_F` (tilting part of `lgf_cameronMartin_aug`) -/

private theorem isoCovShift (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ))
    {Y : Ω → ℝ}
    (hYcov : ∀ φ : TestRd0 d, ∫ ω, Y ω * h ω φ.1 ∂P = ∫ x, F x * φ.1 x)
    (hYgp : IsGaussianProcess (Sum.elim (fun _ : Unit => Y)
        (fun φ : TestRd0 d => fun ω => h ω φ.1)) P)
    (hYzero : ∫ ω, Y ω ∂P = 0) (φ : TestRd0 d) :
    QuantumZipper.CameronMartin.covShift
      (Sum.elim (fun _ : Unit => Y) (fun φ : TestRd0 d => fun ω => h ω φ.1)) P
      (Finsupp.single (Sum.inl ()) 1) (Sum.inr φ) = ∫ x, F x * φ.1 x := by
  have hYL2 : MemLp Y 2 P := (hYgp.hasGaussianLaw_eval (Sum.inl ())).memLp_two
  have hφL2 : MemLp (fun ω => h ω φ.1) 2 P := (hh.gaussian.hasGaussianLaw_eval φ).memLp_two
  simp only [QuantumZipper.CameronMartin.covShift,
    QuantumZipper.CameronMartin.covK,
    Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_mul]
  change cov[fun ω => h ω φ.1, Y; P] = _
  rw [covariance_eq_sub hφL2 hYL2, hYzero, mul_zero, sub_zero]
  rw [← hYcov φ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply, mul_comm]

private theorem isoCovNorm (_hh : IsWholeSpaceLGF h P) {Y : Ω → ℝ}
    (hYgp : IsGaussianProcess (Sum.elim (fun _ : Unit => Y)
        (fun φ : TestRd0 d => fun ω => h ω φ.1)) P)
    (hYzero : ∫ ω, Y ω ∂P = 0) :
    QuantumZipper.CameronMartin.covNorm
      (Sum.elim (fun _ : Unit => Y) (fun φ : TestRd0 d => fun ω => h ω φ.1)) P
      (Finsupp.single (Sum.inl ()) 1) = ∫ ω, Y ω ^ 2 ∂P := by
  have hYL2 : MemLp Y 2 P := (hYgp.hasGaussianLaw_eval (Sum.inl ())).memLp_two
  simp only [QuantumZipper.CameronMartin.covNorm,
    QuantumZipper.CameronMartin.covShift, QuantumZipper.CameronMartin.covK,
    Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_mul]
  change cov[Y, Y; P] = _
  rw [covariance_eq_sub hYL2 hYL2, hYzero, zero_mul, sub_zero]
  congr 1
  funext ω
  simp only [Pi.mul_apply, pow_two]

/-- **Cameron–Martin formula for any `Y` with the shift covariance** (the tilting half of
`HigherDimLQGMetric.lgf_cameronMartin_aug`, for a given `Y` instead of an existentially chosen one). -/
theorem lgf_cameronMartin_of_cov (hh : IsWholeSpaceLGF h P) (F : C(Rd d, ℝ)) {Y : Ω → ℝ}
    (hYm : Measurable Y)
    (hYcov : ∀ φ : TestRd0 d, ∫ ω, Y ω * h ω φ.1 ∂P = ∫ x, F x * φ.1 x)
    (hYgp : IsGaussianProcess (Sum.elim (fun _ : Unit => Y)
        (fun φ : TestRd0 d => fun ω => h ω φ.1)) P)
    (hYzero : ∫ ω, Y ω ∂P = 0) :
    ∀ Φ : (TestRd0 d → ℝ) → ℝ≥0∞, Measurable Φ →
      ∫⁻ ω, Φ (pair0Rd (addFun (h ω) F)) ∂P =
        ∫⁻ ω, Φ (pair0Rd (h ω)) *
          ENNReal.ofReal (Real.exp (Y ω - (∫ ω', Y ω' ^ 2 ∂P) / 2)) ∂P := by
  let X : Sum Unit (TestRd0 d) → Ω → ℝ :=
    Sum.elim (fun _ : Unit => Y) (fun φ : TestRd0 d => fun ω => h ω φ.1)
  have hXm : ∀ i, Measurable (X i) := by
    intro i
    cases i with
    | inl u => exact hYm
    | inr φ => exact (measurable_distOn_apply φ.1).comp hh.measurable
  have hX0 : ∀ i, ∫ ω, X i ω ∂P = 0 := by
    intro i
    cases i with
    | inl u => exact hYzero
    | inr φ => exact hh.centered φ
  let σ : Sum Unit (TestRd0 d) →₀ ℝ := Finsupp.single (Sum.inl ()) 1
  intro Φ hΦ
  let Ψ : (Sum Unit (TestRd0 d) → ℝ) → ℝ≥0∞ :=
    fun a => Φ (fun φ => a (Sum.inr φ))
  have hΨ : Measurable Ψ := hΦ.comp (measurable_pi_iff.mpr fun φ => measurable_pi_apply _)
  have ht := QuantumZipper.PalmNorm.lintegral_mul_tiltDensity hYgp hXm hX0 σ Ψ hΨ
  have eBase (ω : Ω) : Ψ (fun j => X j ω) = Φ (pair0Rd (h ω)) := rfl
  have eDensity (ω : Ω) : QuantumZipper.CameronMartin.tiltDensity X P σ ω =
      Real.exp (Y ω - (∫ ω', Y ω' ^ 2 ∂P) / 2) := by
    rw [QuantumZipper.CameronMartin.tiltDensity]
    change Real.exp (QuantumZipper.CameronMartin.comb X σ ω -
      QuantumZipper.CameronMartin.covNorm X P σ / 2) = _
    rw [show QuantumZipper.CameronMartin.covNorm X P σ = ∫ ω', Y ω' ^ 2 ∂P from
      isoCovNorm hh hYgp hYzero]
    simp only [QuantumZipper.CameronMartin.comb, σ,
      Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, one_mul]
    rfl
  have eShift (ω : Ω) :
      Ψ (fun j => X j ω + QuantumZipper.CameronMartin.covShift X P σ j) =
      Φ (pair0Rd (addFun (h ω) F)) := by
    change Φ (fun φ => X (Sum.inr φ) ω +
      QuantumZipper.CameronMartin.covShift X P σ (Sum.inr φ)) = _
    apply congrArg Φ
    funext φ
    change h ω φ.1 + QuantumZipper.CameronMartin.covShift X P σ (Sum.inr φ) =
      pair0Rd (addFun (h ω) F) φ
    rw [show QuantumZipper.CameronMartin.covShift X P σ (Sum.inr φ) =
      ∫ x, F x * φ.1 x from isoCovShift hh F hYcov hYgp hYzero φ]
    exact (cmPair0_addFun (h ω) F φ).symm
  calc
    (∫⁻ ω, Φ (pair0Rd (addFun (h ω) F)) ∂P) =
        ∫⁻ ω, Ψ (fun j => X j ω + QuantumZipper.CameronMartin.covShift X P σ j) ∂P := by
          apply lintegral_congr
          intro ω
          exact (eShift ω).symm
    _ = ∫⁻ ω, Ψ (fun j => X j ω) *
          ENNReal.ofReal (QuantumZipper.CameronMartin.tiltDensity X P σ ω) ∂P := ht.symm
    _ = ∫⁻ ω, Φ (pair0Rd (h ω)) *
          ENNReal.ofReal (Real.exp (Y ω - (∫ ω', Y ω' ^ 2 ∂P) / 2)) ∂P := by
          apply lintegral_congr
          intro ω
          rw [eBase, eDensity]

/-- **Cameron–Martin formula with the isonormal variable**: for `F ∈ cmSpace d`,
`E Φ(h + F) = E[Φ(h) exp(Y_F − ½ E Y_F²)]` on mean-zero pairings, with `Y_F = cmIsonormal hh F`. -/
theorem lgf_cameronMartin_isonormal (hh : IsWholeSpaceLGF h P) (F : cmSpace d) :
    ∀ Φ : (TestRd0 d → ℝ) → ℝ≥0∞, Measurable Φ →
      ∫⁻ ω, Φ (pair0Rd (addFun (h ω) (F : C(Rd d, ℝ)))) ∂P =
        ∫⁻ ω, Φ (pair0Rd (h ω)) *
          ENNReal.ofReal (Real.exp ((cmIsonormal hh F : Ω → ℝ) ω -
            (∫ ω', (cmIsonormal hh F : Ω → ℝ) ω' ^ 2 ∂P) / 2)) ∂P :=
  lgf_cameronMartin_of_cov hh F.1 (measurable_cmIsonormal hh F) (integral_cmIsonormal_mul hh F)
    (isGaussianProcess_cmIsonormal_unit hh F) (integral_cmIsonormal hh F)

end SmallParameterAllDim.G
