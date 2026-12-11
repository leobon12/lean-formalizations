import MinkowskiContent.Filtration.Markov
import MinkowskiContent.Killed.Harmonic

/-!
# The one-step identity in kernel form, and the martingale property of `H^a_t(w)` (blueprint C, F4 with K2, H)

Source: [MC] §10; blueprint `blueprint/C.md` §C.F, **F4** ("`(P_r f)(y) = ∫_0^∞ f(z) e^{dr} p^{Q,+}_r(y,z) dz`" and "In
particular (H) `E[1_A H^a_t(w)] = E[1_A H^a_s(w)]`"), combined with packet MC-1a's K2 (a) and H
(`MinkowskiContent.Killed`).

* `survPath_eq_survSet`: our path event is MC-1a's `survSet` (`rfl`).
* `killedOp_eq_lintegral_kernel`, `killedOpR_eq_integral_kernel` (K2 (a)): for `r > 0`,
  `(P_r f)(y) = ∫_0^∞ f(z) e^{dr} p^{Q,+}_r(y,z) dz` (`[0, ∞]` form for every `y`; real form for `y ≥ 0`).
* `killedOpR_harmonicH` (H): `P_r h_δ = h_δ` on `(0, ∞)` (`r ≥ 0`, `Q = γ + δ`, `γQ = d + γ²/2`).
* **F4 (H)** `setIntegral_occ_harmonicH_eq`, `integral_mul_occ_harmonicH_eq`: for `0 ≤ s ≤ t`, `γ ≥ 0`, `δ > 0`,
  `Q = γ + δ`, `γQ = d + γ²/2` and integrable Borel `w`, `E[1_A H^a_t(w)] = E[1_A H^a_s(w)]` for `A ∈ 𝓕_s` (and with any
  bounded `𝓕_s`-measurable weight), `H^a_t(w) = occ P W Q a t (harmonicH γ δ) w = ∫ w(x) e^{dt} h_δ(Y^a_t(x))
  1{t < τ_a(x)} dx`; this is the martingale property of blueprint C.10.1 (i).

`h_δ` is unbounded on `(-∞, 0)`, which never matters (the heights are positive before killing): F4 is applied to the
bounded `h_δ(max(·, 0))`, which agrees with `h_δ` on `(0, ∞)` (`occ_congr_pos`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (survSet killedDriftDens harmonicH)

namespace MinkowskiContent.Filtration

theorem survPath_eq_survSet (y Q : ℝ) (r : ℝ≥0) : survPath y Q r = survSet y Q r := rfl

/-- **F4's semigroup in kernel form** (K2 (a)): for `r > 0` and Borel `f ≥ 0`,
`(P_r f)(y) = ∫_0^∞ f(z) e^{dr} p^{Q,+}_r(y,z) dz`. -/
theorem killedOp_eq_lintegral_kernel (d : ℕ) (Q y : ℝ) {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    killedOp d Q r f y = ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (Real.exp (d * r) * killedDriftDens Q r y z) := by
  have hr' : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have h := MinkowskiContent.Killed.setLIntegral_survSet_drift_eq Q y hr' hf
  rw [Real.coe_toNNReal _ hr.le] at h
  rw [killedOp, survPath_eq_survSet, h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- **F4's semigroup in kernel form** (K2 (a)), real version: for `r > 0`, `y ≥ 0` and Borel `f` (bounded, or such
that the integrals make sense), `(P_r f)(y) = ∫_0^∞ e^{dr} p^{Q,+}_r(y,z) f(z) dz`. -/
theorem killedOpR_eq_integral_kernel (d : ℕ) (Q : ℝ) {y : ℝ} (hy : 0 ≤ y) {r : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf : Measurable f) :
    killedOpR d Q r f y = ∫ z in Ioi 0, Real.exp (d * r) * killedDriftDens Q r y z * f z := by
  have hr' : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have h := MinkowskiContent.Killed.setIntegral_survSet_drift_eq Q hy hr' hf
  rw [Real.coe_toNNReal _ hr.le] at h
  rw [killedOpR, survPath_eq_survSet, h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

/-- **H**: `P_r h_δ = h_δ` on `(0, ∞)` (`r ≥ 0`, `Q = γ + δ`, `γQ = d + γ²/2`). -/
theorem killedOpR_harmonicH (d : ℕ) {γ δ Q : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2)
    {y : ℝ} (hy : 0 < y) {r : ℝ} (hr : 0 ≤ r) : killedOpR d Q r (harmonicH γ δ) y = harmonicH γ δ y := by
  have h := MinkowskiContent.Killed.harmonic_identity_integral hδ hQ hd hy r.toNNReal
  rw [Real.coe_toNNReal _ hr] at h
  exact h

/-- `P_r` only sees `f` on `(0, ∞)` when evaluated at `y` (the drifted path is positive on the survival event). -/
theorem killedOpR_congr_pos (d : ℕ) (Q r : ℝ) (hr : 0 ≤ r) {f g : ℝ → ℝ} (hfg : ∀ y, 0 < y → f y = g y)
    (y : ℝ) : killedOpR d Q r f y = killedOpR d Q r g y := by
  rw [killedOpR, killedOpR]
  congr 1
  refine setIntegral_congr_fun (measurableSet_survPath y Q _) fun w hw => ?_
  have h := hw r.toNNReal le_rfl
  rw [Real.coe_toNNReal _ hr] at h
  exact hfg _ h

section Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `H^a_t(w)` only sees `f` on `(0, ∞)`. -/
theorem occ_congr_pos (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ} (hfg : ∀ y, 0 < y → f y = g y)
    (w : Rd d → ℝ) (ω : Ω) : occ P W Q a t f w ω = occ P W Q a t g w ω := by
  simp only [occ]
  congr 1
  funext x
  rw [stepVar_congr_pos Q a ht hfg x ω]

/-- `h_δ(max(y, 0))`: bounded, Borel, `= h_δ` on `[0, ∞)`. -/
def harmonicHPos (γ δ y : ℝ) : ℝ := harmonicH γ δ (max y 0)

theorem measurable_harmonicHPos (γ δ : ℝ) : Measurable (harmonicHPos γ δ) :=
  (MinkowskiContent.Killed.measurable_harmonicH γ δ).comp (measurable_id.max measurable_const)

theorem abs_harmonicHPos_le {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (y : ℝ) :
    |harmonicHPos γ δ y| ≤ 1 / (2 * δ) := by
  have h0 : 0 ≤ max y 0 := le_max_right _ _
  rw [harmonicHPos, abs_of_nonneg (MinkowskiContent.Killed.harmonicH_nonneg γ hδ h0)]
  refine (MinkowskiContent.Killed.harmonicH_le_exp_div γ hδ _).trans ?_
  have he : Real.exp (-(γ * max y 0)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hγ h0
  exact div_le_div_of_nonneg_right he (by positivity)

theorem harmonicHPos_eq {γ δ y : ℝ} (hy : 0 < y) : harmonicHPos γ δ y = harmonicH γ δ y := by
  rw [harmonicHPos, max_eq_left hy.le]

/-- **F4 (H) for `h_δ`**, weighted form: for `0 ≤ s ≤ t`, integrable Borel `w` and bounded `𝓕_s`-measurable `Z`,
`E[Z H^a_t(w)] = E[Z H^a_s(w)]` (`γ ≥ 0`, `δ > 0`, `Q = γ + δ`, `γQ = d + γ²/2`). -/
theorem integral_mul_occ_harmonicH_eq (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2) (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {Z : Ω → ℝ} (hZ : Measurable[filt P W s] Z)
    {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * occ P W Q a t (harmonicH γ δ) w ω ∂P = ∫ ω, Z ω * occ P W Q a s (harmonicH γ δ) w ω ∂P := by
  have hpos : ∀ y, 0 < y → harmonicHPos γ δ y = harmonicH γ δ y := fun y hy => harmonicHPos_eq hy
  have hharm : ∀ y, 0 < y → killedOpR d Q (t - s) (harmonicHPos γ δ) y = harmonicHPos γ δ y := by
    intro y hy
    rw [killedOpR_congr_pos d Q (t - s) (sub_nonneg.2 hst) hpos y, killedOpR_harmonicH d hδ hQ hd hy
      (sub_nonneg.2 hst), harmonicHPos_eq hy]
  have h := integral_mul_occ_eq_of_harmonic hW Q a hs hst (measurable_harmonicHPos γ δ)
    (abs_harmonicHPos_le hγ hδ) hharm hwm hw hZ hK
  simp_rw [occ_congr_pos (P := P) (W := W) Q a (hs.trans hst) hpos,
    occ_congr_pos (P := P) (W := W) Q a hs hpos] at h
  exact h

/-- **F4 (H) for `h_δ`** (blueprint C.10.1 (i), the martingale property): for `0 ≤ s ≤ t`, integrable Borel `w` and
`A ∈ 𝓕_s`, `E[1_A H^a_t(w)] = E[1_A H^a_s(w)]`. -/
theorem setIntegral_occ_harmonicH_eq (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2) (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {A : Set Ω}
    (hA : MeasurableSet[filt P W s] A) :
    ∫ ω in A, occ P W Q a t (harmonicH γ δ) w ω ∂P = ∫ ω in A, occ P W Q a s (harmonicH γ δ) w ω ∂P := by
  have hAm : MeasurableSet A := MinkowskiContent.Field.filt_le s _ hA
  have h := integral_mul_occ_harmonicH_eq hW hγ hδ hQ hd a hs hst hwm hw (Z := A.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hA) (K := 1) (abs_indicator_one_le A)
  simp_rw [indicator_one_mul_eq] at h
  rwa [← integral_indicator hAm, ← integral_indicator hAm]

end Field

end MinkowskiContent.Filtration
