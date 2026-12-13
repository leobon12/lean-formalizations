import LFPPSmallDisorder.Defs.Profile
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# U2 (part 1) — The compact mixture class

Packet P-LS-U2 of `planning/PACKETS-LS.md`.  Nodes: `RU:U0` (the class), `SD:s2-B-hypotheses`
(`B` convex and smooth on `ℝ`, `B' ≤ 0`, `B'' ≥ 0`), `SD:eq2.16` (`B_ε'' = Bpp ε`),
`SD:s2-scalar-fe#Bhat-class` (`m⁻¹ B(m ·)` stays in the class).

* `mixMoment ν k s = ∫ (-l)^k e^{-sl} ν(dl)`; for `ν` finite and carried by `[0, L]` it is
  differentiable with derivative `mixMoment ν (k+1)` (dominated differentiation under the
  integral, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`).  Hence every compact mixture is
  smooth, `iteratedDeriv k B = mixMoment ν k`, `B' ≤ 0`, `B'' ≥ 0`, `B` convex on `ℝ`.
* `B_ε` (SD (1.20)) is the compact mixture with `ν` the image of `√(π/2) u^{-1/2} du` on
  `(ε², 1]` under `u ↦ 1/(2u)` (`bepsMixMeasure`); no change of variables is needed, only
  `integral_map` and `integral_withDensity_eq_integral_smul`.  Then
  `B_ε'' = ∫ l² e^{-sl} dν = √(π/2) ∫ u^{-1/2} (2u)^{-2} e^{-s/(2u)} du = Bpp ε` (SD (2.16)).
* `m⁻¹ B(m s)` is the compact mixture of `m⁻¹ • (l ↦ m l)_* ν` on `[0, mL]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LFPPSmallDisorder

/-! ## Moments of a compactly supported finite measure -/

/-- `s ↦ ∫ (-l)^k e^{-sl} ν(dl)`: the `k`-th derivative of the mixture `∫ e^{-sl} ν(dl)`. -/
def mixMoment (ν : Measure ℝ) (k : ℕ) (s : ℝ) : ℝ := ∫ l, (-l) ^ k * Real.exp (-s * l) ∂ν

section Moments

variable {ν : Measure ℝ} {L : ℝ}

lemma mixMoment_ae_mem (hsupp : ν (Icc 0 L)ᶜ = 0) : ∀ᵐ l ∂ν, l ∈ Icc 0 L :=
  mem_ae_iff.mpr hsupp

lemma mixMoment_norm_le (k : ℕ) {x R l : ℝ} (hx : |x| ≤ R) (hl : l ∈ Icc 0 L) :
    ‖(-l) ^ k * Real.exp (-x * l)‖ ≤ L ^ k * Real.exp (R * L) := by
  rw [norm_mul, norm_pow, norm_neg, Real.norm_eq_abs, abs_of_nonneg hl.1, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (pow_le_pow_left₀ hl.1 hl.2 k) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (pow_nonneg (hl.1.trans hl.2) k)
  have h1 : -x * l ≤ |x| * l := mul_le_mul_of_nonneg_right (neg_le_abs x) hl.1
  have h2 : |x| * l ≤ R * L := mul_le_mul hx hl.2 hl.1 ((abs_nonneg x).trans hx)
  linarith

lemma mixMoment_integrable [IsFiniteMeasure ν] (hsupp : ν (Icc 0 L)ᶜ = 0) (k : ℕ) (s : ℝ) :
    Integrable (fun l => (-l) ^ k * Real.exp (-s * l)) ν := by
  have hc : Continuous fun l : ℝ => (-l) ^ k * Real.exp (-s * l) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable (L ^ k * Real.exp (|s| * L)) ?_
  filter_upwards [mixMoment_ae_mem hsupp] with l hl
  exact mixMoment_norm_le k le_rfl hl

lemma mixMoment_hasDerivAt [IsFiniteMeasure ν] (hsupp : ν (Icc 0 L)ᶜ = 0) (k : ℕ) (s₀ : ℝ) :
    HasDerivAt (mixMoment ν k) (mixMoment ν (k + 1) s₀) s₀ := by
  have hcont : ∀ (j : ℕ) (x : ℝ), Continuous fun l : ℝ => (-l) ^ j * Real.exp (-x * l) :=
    fun j x => by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun x l => (-l) ^ k * Real.exp (-x * l))
    (F' := fun x l => (-l) ^ (k + 1) * Real.exp (-x * l))
    (bound := fun _ => L ^ (k + 1) * Real.exp ((|s₀| + 1) * L))
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun x => (hcont k x).aestronglyMeasurable)
    (mixMoment_integrable hsupp k s₀) (hcont (k + 1) s₀).aestronglyMeasurable ?_
    (integrable_const _) ?_).2
  · filter_upwards [mixMoment_ae_mem hsupp] with l hl x hx
    refine mixMoment_norm_le (k + 1) ?_ hl
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := abs_sub_abs_le_abs_sub x s₀
    linarith
  · refine Eventually.of_forall fun l x _ => ?_
    have h := HasDerivAt.const_mul ((-l) ^ k)
      (HasDerivAt.exp (HasDerivAt.mul_const (hasDerivAt_neg x) l))
    exact h.congr_deriv (by ring)

lemma mixMoment_deriv [IsFiniteMeasure ν] (hsupp : ν (Icc 0 L)ᶜ = 0) (k : ℕ) :
    deriv (mixMoment ν k) = mixMoment ν (k + 1) :=
  funext fun s => (mixMoment_hasDerivAt hsupp k s).deriv

lemma mixMoment_iteratedDeriv [IsFiniteMeasure ν] (hsupp : ν (Icc 0 L)ᶜ = 0) (k n : ℕ) :
    iteratedDeriv n (mixMoment ν k) = mixMoment ν (k + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, mixMoment_deriv hsupp, add_assoc]

lemma mixMoment_differentiable [IsFiniteMeasure ν] (hsupp : ν (Icc 0 L)ᶜ = 0) (k : ℕ) :
    Differentiable ℝ (mixMoment ν k) :=
  fun s => (mixMoment_hasDerivAt hsupp k s).differentiableAt

/-- Even moments are nonnegative. -/
lemma mixMoment_even_nonneg (k : ℕ) (s : ℝ) : 0 ≤ mixMoment ν (2 * k) s :=
  integral_nonneg fun l => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
    (Real.exp_pos _).le

/-- The first moment is nonpositive (needs the support in `[0, ∞)`). -/
lemma mixMoment_one_nonpos (hsupp : ν (Icc 0 L)ᶜ = 0) (s : ℝ) : mixMoment ν 1 s ≤ 0 := by
  refine integral_nonpos_of_ae ?_
  filter_upwards [mixMoment_ae_mem hsupp] with l hl
  simp only [pow_one, Pi.zero_apply]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hl.1) (Real.exp_pos _).le

end Moments

/-! ## The API of the compact mixture class (`RU:U0`, `SD:s2-B-hypotheses`) -/

namespace IsCompactMixture

variable {B : ℝ → ℝ}

/-- A compact mixture is the zeroth moment of its mixing measure. -/
lemma eq_mixMoment {ν : Measure ℝ} (hB : ∀ s : ℝ, B s = ∫ l, Real.exp (-s * l) ∂ν) :
    B = mixMoment ν 0 := by
  funext s; simp [mixMoment, hB s]

/-- Derivatives under the integral: `B^{(k)}(s) = ∫ (-l)^k e^{-sl} ν(dl)`. -/
theorem exists_iteratedDeriv (hB : IsCompactMixture B) :
    ∃ (ν : Measure ℝ) (L : ℝ), IsFiniteMeasure ν ∧ ν (Set.Icc 0 L)ᶜ = 0 ∧
      ∀ (k : ℕ) (s : ℝ), iteratedDeriv k B s = ∫ l, (-l) ^ k * Real.exp (-s * l) ∂ν := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  refine ⟨ν, L, hfin, hsupp, fun k s => ?_⟩
  rw [eq_mixMoment hBν, mixMoment_iteratedDeriv hsupp, zero_add, mixMoment]

theorem differentiable_iteratedDeriv (hB : IsCompactMixture B) (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k B) := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  rw [eq_mixMoment hBν, mixMoment_iteratedDeriv hsupp]
  exact mixMoment_differentiable hsupp _

theorem differentiable (hB : IsCompactMixture B) : Differentiable ℝ B := by
  simpa using hB.differentiable_iteratedDeriv 0

theorem continuous (hB : IsCompactMixture B) : Continuous B := hB.differentiable.continuous

/-- A compact mixture is `C^∞` on `ℝ`. -/
theorem contDiff (hB : IsCompactMixture B) : ContDiff ℝ (⊤ : ℕ∞) B :=
  contDiff_of_differentiable_iteratedDeriv fun k _ => hB.differentiable_iteratedDeriv k

theorem hasDerivAt_iteratedDeriv (hB : IsCompactMixture B) (k : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv k B) (iteratedDeriv (k + 1) B s) s := by
  rw [iteratedDeriv_succ]
  exact ((hB.differentiable_iteratedDeriv k) s).hasDerivAt

/-- `B ≥ 0` on `ℝ`. -/
theorem nonneg (hB : IsCompactMixture B) (s : ℝ) : 0 ≤ B s := by
  obtain ⟨ν, L, -, -, hBν⟩ := hB
  rw [hBν]; exact integral_nonneg fun l => (Real.exp_pos _).le

/-- `B' ≤ 0` on `ℝ`. -/
theorem deriv_nonpos (hB : IsCompactMixture B) (s : ℝ) : deriv B s ≤ 0 := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  rw [eq_mixMoment hBν, mixMoment_deriv hsupp]
  exact mixMoment_one_nonpos hsupp s

/-- `B'' ≥ 0` on `ℝ` (in the `iteratedDeriv` form). -/
theorem iteratedDeriv_two_nonneg (hB : IsCompactMixture B) (s : ℝ) :
    0 ≤ iteratedDeriv 2 B s := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  rw [eq_mixMoment hBν, mixMoment_iteratedDeriv hsupp]
  exact mixMoment_even_nonneg 1 s

/-- `B'' ≥ 0` on `ℝ` (in the `deriv (deriv B)` form). -/
theorem deriv_deriv_nonneg (hB : IsCompactMixture B) (s : ℝ) : 0 ≤ deriv (deriv B) s := by
  have := hB.iteratedDeriv_two_nonneg s
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at this

/-- `B` is convex on all of `ℝ`. -/
theorem convexOn (hB : IsCompactMixture B) : ConvexOn ℝ Set.univ B := by
  refine convexOn_univ_of_deriv2_nonneg hB.differentiable ?_ fun s => ?_
  · simpa [iteratedDeriv_one] using hB.differentiable_iteratedDeriv 1
  · simpa using hB.deriv_deriv_nonneg s

/-- `B` is nonincreasing on `ℝ`. -/
theorem antitone (hB : IsCompactMixture B) : Antitone B :=
  antitone_of_deriv_nonpos hB.differentiable hB.deriv_nonpos

/-- Bounded on `[0, ∞)`: `0 ≤ B s ≤ B 0`. -/
theorem le_zero (hB : IsCompactMixture B) {s : ℝ} (hs : 0 ≤ s) : B s ≤ B 0 := hB.antitone hs

end IsCompactMixture

/-! ## `B_ε` is a compact mixture (`SD (1.20)`, `SD:eq2.16`) -/

/-- The density `√(π/2) u^{-1/2}` of the mixing measure of `B_ε` in the variable `u`. -/
def bepsMixDensity (u : ℝ) : ℝ≥0 := Real.toNNReal (Real.sqrt (Real.pi / 2) * u ^ (-(1 / 2 : ℝ)))

/-- The mixing measure of `B_ε`: the image of `√(π/2) u^{-1/2} du` on `(ε², 1]` under
`u ↦ 1/(2u)` (carried by `[1/2, 1/(2ε²)]`). -/
def bepsMixMeasure (ε : ℝ) : Measure ℝ :=
  Measure.map (fun u : ℝ => 1 / (2 * u))
    ((volume.restrict (Ioc (ε ^ 2) 1)).withDensity fun u => (bepsMixDensity u : ℝ≥0∞))

section Beps

variable {ε : ℝ}

lemma bepsMix_measurable_density : Measurable bepsMixDensity := by
  unfold bepsMixDensity; fun_prop

lemma bepsMix_measurable_map : Measurable fun u : ℝ => 1 / (2 * u) := by fun_prop

lemma bepsMix_eps_sq (hε : ε ∈ Ioo (0 : ℝ) 1) : 0 < ε ^ 2 ∧ ε ^ 2 ≤ 1 := by
  refine ⟨pow_pos hε.1 2, ?_⟩
  nlinarith [hε.1, hε.2]

lemma bepsMix_continuousOn_density (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun u : ℝ => Real.sqrt (Real.pi / 2) * u ^ (-(1 / 2 : ℝ))) (Icc (ε ^ 2) 1) := by
  refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_)
  exact ((bepsMix_eps_sq hε).1.trans_le hu.1).ne'

lemma bepsMixMeasure_isFiniteMeasure (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IsFiniteMeasure (bepsMixMeasure ε) := by
  have hint : IntegrableOn (fun u : ℝ => Real.sqrt (Real.pi / 2) * u ^ (-(1 / 2 : ℝ)))
      (Ioc (ε ^ 2) 1) :=
    ((bepsMix_continuousOn_density hε).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have : IsFiniteMeasure ((volume.restrict (Ioc (ε ^ 2) 1)).withDensity
      fun u => (bepsMixDensity u : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  unfold bepsMixMeasure
  infer_instance

/-- `bepsMixMeasure ε` is carried by `[0, 1/(2ε²)]`. -/
lemma bepsMixMeasure_compl (hε : ε ∈ Ioo (0 : ℝ) 1) :
    bepsMixMeasure ε (Icc 0 (1 / (2 * ε ^ 2)))ᶜ = 0 := by
  have hε2 := bepsMix_eps_sq hε
  rw [bepsMixMeasure, Measure.map_apply bepsMix_measurable_map measurableSet_Icc.compl]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply' measurableSet_Ioc]
  convert measure_empty (μ := (volume : Measure ℝ))
  refine eq_empty_of_forall_notMem fun u ⟨hu, hu'⟩ => hu ?_
  have hu0 : 0 < u := hε2.1.trans hu'.1
  refine ⟨by positivity, one_div_le_one_div_of_le (by linarith [hε2.1]) ?_⟩
  linarith [hu'.1]

/-- Integration against `bepsMixMeasure ε` (for continuous integrands). -/
lemma integral_bepsMixMeasure (hε : ε ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ l, g l ∂(bepsMixMeasure ε) =
      ∫ u in ε ^ 2..1, Real.sqrt (Real.pi / 2) * u ^ (-(1 / 2 : ℝ)) * g (1 / (2 * u)) := by
  have hε2 := bepsMix_eps_sq hε
  rw [bepsMixMeasure, integral_map bepsMix_measurable_map.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul bepsMix_measurable_density,
    intervalIntegral.integral_of_le hε2.2]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu0 : 0 < u := hε2.1.trans hu.1
  simp only [bepsMixDensity, NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu0.le _))]

/-- SD (1.20) as a mixture: `B_ε(s) = ∫ e^{-sl} ν_ε(dl)`. -/
lemma beps_eq_integral_bepsMixMeasure (hε : ε ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    Beps ε s = ∫ l, Real.exp (-s * l) ∂(bepsMixMeasure ε) := by
  rw [integral_bepsMixMeasure hε (g := fun l => Real.exp (-s * l)) (by fun_prop), Beps,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [mul_one_div, mul_assoc]

/-- The algebra behind SD (2.16): `u^{-1/2} (1/(2u))² = u^{-5/2}/4` for `u > 0`. -/
lemma bepsMix_rpow_identity {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) * (-(1 / (2 * u))) ^ 2 = u ^ (-(5 / 2 : ℝ)) / 4 := by
  have hr : u ^ (-(5 / 2 : ℝ)) = u ^ (-(1 / 2 : ℝ)) * (u ^ 2)⁻¹ := by
    rw [show (-(5 / 2 : ℝ)) = -(1 / 2) + -2 by norm_num, Real.rpow_add hu, Real.rpow_neg hu.le 2,
      Real.rpow_two]
  rw [hr]
  field_simp
  ring

end Beps

/-- **U2** (`RU:U0`, SD (1.20), SD (2.16)): `B_ε` is a compact mixture and `B_ε'' = Bpp ε`. -/
theorem P_U2_Beps_mixture {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IsCompactMixture (Beps ε) ∧ ∀ s, iteratedDeriv 2 (Beps ε) s = Bpp ε s := by
  have hε2 := bepsMix_eps_sq hε
  have hfin := bepsMixMeasure_isFiniteMeasure hε
  have hsupp := bepsMixMeasure_compl hε
  have hB := beps_eq_integral_bepsMixMeasure hε
  refine ⟨⟨bepsMixMeasure ε, 1 / (2 * ε ^ 2), hfin, hsupp, hB⟩, fun s => ?_⟩
  rw [IsCompactMixture.eq_mixMoment hB, mixMoment_iteratedDeriv hsupp, zero_add, mixMoment,
    integral_bepsMixMeasure hε (g := fun l => (-l) ^ 2 * Real.exp (-s * l)) (by fun_prop), Bpp,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hε2.2] at hu
  have hu0 : 0 < u := hε2.1.trans_le hu.1
  rw [mul_one_div, ← mul_assoc, mul_assoc _ (u ^ _), bepsMix_rpow_identity hu0]
  ring

/-- **U2** (`SD:s2-scalar-fe#Bhat-class`): `s ↦ m⁻¹ B(m s)` is again a compact mixture, with
mixing measure `m⁻¹ • (l ↦ m l)_* ν` carried by `[0, mL]`. -/
theorem P_U2_Bhat (m : ℕ) (hm : 1 ≤ m) (B : ℝ → ℝ) (hB : IsCompactMixture B) :
    IsCompactMixture (fun s => (m : ℝ)⁻¹ * B (m * s)) := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmeas : Measurable fun l : ℝ => (m : ℝ) * l := by fun_prop
  refine ⟨(m : ℝ≥0)⁻¹ • ν.map (fun l => (m : ℝ) * l), m * L, inferInstance, ?_, fun s => ?_⟩
  · rw [Measure.smul_apply, Measure.map_apply hmeas measurableSet_Icc.compl]
    have hsub : (fun l : ℝ => (m : ℝ) * l) ⁻¹' (Icc 0 (m * L))ᶜ ⊆ (Icc 0 L)ᶜ := by
      intro l hl hl'
      exact hl ⟨mul_nonneg hm0.le hl'.1, mul_le_mul_of_nonneg_left hl'.2 hm0.le⟩
    rw [measure_mono_null hsub hsupp, smul_zero]
  · have hc : Continuous fun l : ℝ => Real.exp (-s * l) := by fun_prop
    show (m : ℝ)⁻¹ * B (m * s) = _
    rw [integral_smul_nnreal_measure, integral_map hmeas.aemeasurable hc.aestronglyMeasurable,
      hBν, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    simp only
    ring_nf

end LFPPSmallDisorder
