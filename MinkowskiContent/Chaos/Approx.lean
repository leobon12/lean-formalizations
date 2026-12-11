import MinkowskiContent.Chaos.Limit
import MinkowskiContent.Chaos.Barrier

/-!
# The approximating measures `A_t` and their comparison with `ν^a_t` on the barrier (blueprint C.10.2, Step 1)

Source: [MC] §10, Theorem 10.2; blueprint `blueprint/C.md` **C.10.2** (definitions and Step 1, **[CHANGED: no
additive-martingale/Fatou argument; the deficit makes `A_t − ν^a_t → 0` on `E_a(K)` directly]**).

* `chaosDens P W γ t x ω = e^{γX_t(x) − γ²t/2}`; `chaosApprox P W γ t ω = A_t(ω)`, the measure with this density
  (locally finite); `integral_chaosApprox` (`∫ f dA_t = ∫ e^{γX_t − γ²t/2} f dx`), `measurable_integral_chaosApprox`.
* `E A_t = Lebesgue` (`t ≥ 0`): `lintegral_chaosDens` (`E e^{γX_t(x) − γ²t/2} = 1`, from F1: `X_t(x) ~ N(0, t)`) and
  `lintegral_chaosApprox_apply` (`E A_t(B) = |B|`); not needed in this packet, provided for C.10.ID (Scheffé step).
* **The density identity** (blueprint C §C.0) `two_mul_exp_mul_stepVar_eq`: on `{t < τ_a(x)}`,
  `2δ e^{γa} e^{dt} h_δ(Y^a_t(x)) = e^{γX_t(x) − γ²t/2}(1 − e^{−2δY^a_t(x)})`; so `ν^a_t(f) := 2δ e^{γa} H^a_t(f)` has
  density `≤ e^{γX_t − γ²t/2}`, nondecreasing in `a` (`two_mul_exp_mul_stepVar_mono`, `two_mul_exp_mul_occ_mono`).
* **Step 1 (comparison on the barrier)** `abs_integral_chaosApprox_sub_le`, `integral_abs_chaosApprox_le`: on `E_a(K)`,
  for `f` supported in `K`, `|A_t(f) − ν^a_t(f)| ≤ ε_t A_t(|f|)` and `A_t(|f|) ≤ ν^a_t(|f|) + ε_t A_t(|f|)` whenever
  `e^{−2δY^a_t} ≤ ε_t` on `K`.
* `ae_tendsto_integral_chaosApprox`: for bounded integrable Borel `f` vanishing off a compact `K`, `a > 0` and every
  monotone `s_n → ∞` (`s_0 ≥ 0`): a.s. on `E_a(K)`, `A_{s_n}(f) → 2δ e^{γa} H^a_∞(f) = ν^a(f)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Killed (harmonicH)
open MinkowskiContent.Filtration

namespace MinkowskiContent.Chaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The approximating measures -/

/-- The density `e^{γX_t(x) − γ²t/2}` of `A_t`. -/
def chaosDens (P : Measure Ω) (W : WN d → Ω → ℝ) (γ t : ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)

theorem chaosDens_pos (γ t : ℝ) (x : Rd d) (ω : Ω) : 0 < chaosDens P W γ t x ω := Real.exp_pos _

theorem continuous_chaosDens (γ t : ℝ) (ω : Ω) : Continuous fun x : Rd d => chaosDens P W γ t x ω :=
  Real.continuous_exp.comp ((continuous_const.mul ((MinkowskiContent.Field.continuous_bandField ω).comp
    (continuous_const.prodMk continuous_id))).sub continuous_const)

theorem measurable_chaosDens_uncurry (γ t : ℝ) :
    Measurable fun p : Rd d × Ω => chaosDens P W γ t p.1 p.2 := by
  have h : Measurable (Function.uncurry fun (x : Rd d) (ω : Ω) => bandField P W t x ω) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (MinkowskiContent.Field.continuous_bandField ω).comp (continuous_const.prodMk continuous_id))
      fun x => MinkowskiContent.Field.measurable_bandField t x
  exact Real.measurable_exp.comp ((measurable_const.mul h).sub measurable_const)

/-- **The approximating measures** `A_t(ω)(dx) = e^{γX_t(x) − γ²t/2} dx` (blueprint C.10.2). -/
def chaosApprox (P : Measure Ω) (W : WN d → Ω → ℝ) (γ t : ℝ) (ω : Ω) : Measure (Rd d) :=
  volume.withDensity fun x => ENNReal.ofReal (chaosDens P W γ t x ω)

instance isLocallyFiniteMeasure_chaosApprox (γ t : ℝ) (ω : Ω) :
    IsLocallyFiniteMeasure (chaosApprox P W γ t ω) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_chaosDens γ t ω)

theorem integral_chaosApprox (γ t : ℝ) (ω : Ω) (f : Rd d → ℝ) :
    ∫ x, f x ∂(chaosApprox P W γ t ω) = ∫ x, chaosDens P W γ t x ω * f x := by
  rw [chaosApprox, integral_withDensity_eq_integral_toReal_smul
    ((continuous_chaosDens γ t ω).measurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (chaosDens_pos γ t x ω).le, smul_eq_mul]

theorem measurable_integral_chaosApprox (γ t : ℝ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable fun ω => ∫ x, f x ∂(chaosApprox P W γ t ω) := by
  simp_rw [integral_chaosApprox]
  have hm : Measurable fun p : Ω × Rd d => chaosDens P W γ t p.2 p.1 * f p.2 :=
    ((measurable_chaosDens_uncurry γ t).comp measurable_swap).mul (hf.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

/-- A bounded-support integrable `f` is `A_t`-integrable (the density is bounded on the compact support). -/
theorem integrable_chaosDens_mul (γ t : ℝ) (ω : Ω) {K : Set (Rd d)} (hK : IsCompact K) {f : Rd d → ℝ}
    (hf : Integrable f) (hfK : ∀ x ∉ K, f x = 0) : Integrable fun x => chaosDens P W γ t x ω * f x := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_chaosDens (P := P) (W := W) γ t ω).continuousOn
  have e : (fun x => chaosDens P W γ t x ω * f x) = fun x => K.indicator (fun x => chaosDens P W γ t x ω) x * f x := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hfK x hx, mul_zero, zero_mul]
  rw [e]
  refine hf.bdd_mul (c := max M 0) (((continuous_chaosDens γ t ω).measurable.indicator
    hK.measurableSet).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]; exact (hM x hx).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, norm_zero]; exact le_max_right _ _

/-! ## `E A_t = Lebesgue` -/

/-- `E e^{γX_t(x) − γ²t/2} = 1` for `t ≥ 0` (`X_t(x) ~ N(0, t)` by F1). -/
theorem lintegral_chaosDens (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    ∫⁻ ω, ENNReal.ofReal (chaosDens P W γ t x ω) ∂P = 1 := by
  have := hW.isProbabilityMeasure
  rcases ht.eq_or_lt with h | h
  · subst h
    simp only [chaosDens, ConformalDimension.Chaos.bandField_of_nonpos le_rfl, mul_zero, sub_zero, zero_div,
      Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]
  · set F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (γ * z - γ ^ 2 * t / 2)) with hFdef
    have hF : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_const.mul measurable_id).sub
        measurable_const))
    have hX : ∀ ω, bandField P W t x ω = incrPath P W 0 x ω t.toNNReal := fun ω => by
      rw [incrPath_apply, Real.coe_toNNReal _ ht, zero_add, ConformalDimension.Chaos.bandField_of_nonpos le_rfl,
        sub_zero]
    have hint : Integrable fun z => MinkowskiContent.Killed.heatDens t (z - 0) * Real.exp (γ * z) * Real.exp (-(γ ^ 2 * t / 2)) :=
      (MinkowskiContent.Killed.integrable_heatDens_mul_exp h γ 0).mul_const _
    calc ∫⁻ ω, ENNReal.ofReal (chaosDens P W γ t x ω) ∂P = ∫⁻ ω, F (incrPath P W 0 x ω t.toNNReal) ∂P := by
          simp_rw [chaosDens, hX]; rfl
      _ = ∫⁻ w, F (w t.toNNReal) ∂(P.map (incrPath P W 0 x)) :=
          (lintegral_map (hF.comp (continuous_eval_const _).measurable) (measurable_incrPath 0 x)).symm
      _ = ∫⁻ w, F (w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw := by rw [map_incrPath hW le_rfl x]
      _ = ∫⁻ z, ENNReal.ofReal (MinkowskiContent.Killed.heatDens t.toNNReal z) * F z :=
          MinkowskiContent.Killed.lintegral_eval_realWienerLaw (Real.toNNReal_pos.2 h) hF
      _ = ∫⁻ z, ENNReal.ofReal (MinkowskiContent.Killed.heatDens t (z - 0) * Real.exp (γ * z) * Real.exp (-(γ ^ 2 * t / 2))) := by
          refine lintegral_congr fun z => ?_
          rw [Real.coe_toNNReal _ ht, hFdef, ← ENNReal.ofReal_mul
            (MinkowskiContent.Killed.heatDens_nonneg _ _), sub_zero, mul_assoc, ← Real.exp_add]
          ring_nf
      _ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => by
            have := MinkowskiContent.Killed.heatDens_nonneg t (z - 0); positivity), integral_mul_const,
            MinkowskiContent.Killed.integral_heatDens_mul_exp h γ 0, ← Real.exp_add]
          simp

/-- **`E A_t = Lebesgue`**: `E A_t(B) = |B|` for `t ≥ 0` and Borel `B`. -/
theorem lintegral_chaosApprox_apply (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) {B : Set (Rd d)}
    (hB : MeasurableSet B) : ∫⁻ ω, chaosApprox P W γ t ω B ∂P = volume B := by
  have := hW.isProbabilityMeasure
  simp_rw [chaosApprox, withDensity_apply _ hB]
  rw [lintegral_lintegral_swap (((measurable_chaosDens_uncurry γ t).comp measurable_swap).ennreal_ofReal.aemeasurable)]
  simp_rw [lintegral_chaosDens hW γ ht]
  rw [lintegral_one, Measure.restrict_apply_univ]

/-! ## The density identity and monotonicity in `a` -/

theorem height_eq_add (Q a a' t : ℝ) (x : Rd d) (ω : Ω) :
    height P W Q a' t x ω = height P W Q a t x ω + (a' - a) := by
  simp only [height]; ring

theorem alive_mono {Q a a' : ℝ} (haa' : a ≤ a') {t : ℝ} {x : Rd d} {ω : Ω} (h : ω ∈ alive P W Q a t x) :
    ω ∈ alive P W Q a' t x := fun u hu => by
  rw [height_eq_add Q a a' u x ω]; linarith [h u hu]

/-- **The density identity** (blueprint C §C.0): on `{t < τ_a(x)}`,
`2δ e^{γa} V^t_x = 2δ e^{γa} e^{dt} h_δ(Y^a_t(x)) = e^{γX_t(x) − γ²t/2}(1 − e^{−2δ Y^a_t(x)})`. -/
theorem two_mul_exp_mul_stepVar_eq {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a t : ℝ) (x : Rd d) {ω : Ω}
    (h : ω ∈ alive P W Q a t x) :
    2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω =
      chaosDens P W γ t x ω * (1 - Real.exp (-(2 * δ * height P W Q a t x ω))) := by
  rw [stepVar, indicator_of_mem h, ← mul_assoc, chaosDens, height,
    MinkowskiContent.Killed.two_mul_exp_mul_exp_mul_harmonicH hp.δ_pos.ne' hp.hd a t (bandField P W t x ω)]

theorem two_mul_exp_mul_stepVar_nonneg {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : Rd d) (ω : Ω) : 0 ≤ 2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω :=
  mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.δ_pos.le) (Real.exp_pos _).le)
    (stepVar_harmonicH_nonneg γ hp.δ_pos Q a ht x ω)

/-- The density of `ν^a_t` is at most that of `A_t`. -/
theorem two_mul_exp_mul_stepVar_le {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (a t : ℝ) (x : Rd d) (ω : Ω) :
    2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω ≤ chaosDens P W γ t x ω := by
  by_cases h : ω ∈ alive P W Q a t x
  · rw [two_mul_exp_mul_stepVar_eq hp a t x h]
    have := chaosDens_pos (P := P) (W := W) γ t x ω
    have := Real.exp_pos (-(2 * δ * height P W Q a t x ω))
    nlinarith
  · rw [stepVar, indicator_of_notMem h, mul_zero]
    exact (chaosDens_pos γ t x ω).le

/-- **Monotonicity in `a`** of the density of `ν^a_t` (`0 < a ≤ a'`). -/
theorem two_mul_exp_mul_stepVar_mono {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a a' : ℝ} (haa' : a ≤ a') {t : ℝ}
    (ht : 0 ≤ t) (x : Rd d) (ω : Ω) :
    2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω ≤
      2 * δ * Real.exp (γ * a') * stepVar P W Q a' t (harmonicH γ δ) x ω := by
  by_cases h : ω ∈ alive P W Q a t x
  · rw [two_mul_exp_mul_stepVar_eq hp a t x h, two_mul_exp_mul_stepVar_eq hp a' t x (alive_mono haa' h)]
    refine mul_le_mul_of_nonneg_left ?_ (chaosDens_pos γ t x ω).le
    have e := height_eq_add (P := P) (W := W) Q a a' t x ω
    have := Real.exp_le_exp.2 (show -(2 * δ * height P W Q a' t x ω) ≤ -(2 * δ * height P W Q a t x ω) by
      rw [e]; nlinarith [hp.δ_pos])
    linarith
  · rw [stepVar, indicator_of_notMem h, mul_zero]
    exact two_mul_exp_mul_stepVar_nonneg hp a' ht x ω

/-- `ν^a_t(f) = 2δ e^{γa} H^a_t(f)` is nondecreasing in `a` for `f ≥ 0`. -/
theorem two_mul_exp_mul_occ_mono {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a a' : ℝ} (haa' : a ≤ a') {t : ℝ}
    (ht : 0 ≤ t) {f : Rd d → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x) (ω : Ω) :
    2 * δ * Real.exp (γ * a) * occ P W Q a t (harmonicH γ δ) f ω ≤
      2 * δ * Real.exp (γ * a') * occ P W Q a' t (harmonicH γ δ) f ω := by
  simp only [occ]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((integrable_mul_stepVar_harmonicH hp.γ_pos.le hp.δ_pos Q a ht hf ω).const_mul _)
    ((integrable_mul_stepVar_harmonicH hp.γ_pos.le hp.δ_pos Q a' ht hf ω).const_mul _) fun x => ?_
  have h := two_mul_exp_mul_stepVar_mono (P := P) (W := W) hp haa' ht x ω
  calc 2 * δ * Real.exp (γ * a) * (f x * stepVar P W Q a t (harmonicH γ δ) x ω)
      = f x * (2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω) := by ring
    _ ≤ f x * (2 * δ * Real.exp (γ * a') * stepVar P W Q a' t (harmonicH γ δ) x ω) :=
        mul_le_mul_of_nonneg_left h (hf0 x)
    _ = 2 * δ * Real.exp (γ * a') * (f x * stepVar P W Q a' t (harmonicH γ δ) x ω) := by ring

/-! ## Step 1: comparison on the barrier -/

theorem two_mul_exp_mul_occ_eq (γ δ Q a t : ℝ) (f : Rd d → ℝ) (ω : Ω) :
    2 * δ * Real.exp (γ * a) * occ P W Q a t (harmonicH γ δ) f ω =
      ∫ x, f x * (2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω) := by
  rw [occ, ← integral_const_mul]
  congr 1; funext x; ring

/-- **Step 1 (comparison)**: on `E_a(K)`, for `f` vanishing off `K` and `e^{−2δ Y^a_t} ≤ ε` on `K`:
`|A_t(f) − ν^a_t(f)| ≤ ε A_t(|f|)` and `A_t(|f|) ≤ ν^a_t(|f|) + ε A_t(|f|)`. -/
theorem abs_integral_chaosApprox_sub_le {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} {K : Set (Rd d)}
    (hK : IsCompact K) {ω : Ω} (hω : ω ∈ barrier P W Q a K) {t : ℝ} (ht : 0 ≤ t) {f : Rd d → ℝ}
    (hf : Integrable f) (hfK : ∀ x ∉ K, f x = 0) {ε : ℝ}
    (hε : ∀ x ∈ K, Real.exp (-(2 * δ * height P W Q a t x ω)) ≤ ε) :
    |∫ x, f x ∂(chaosApprox P W γ t ω) - 2 * δ * Real.exp (γ * a) * occ P W Q a t (harmonicH γ δ) f ω| ≤
        ε * ∫ x, |f x| ∂(chaosApprox P W γ t ω) ∧
      ∫ x, |f x| ∂(chaosApprox P W γ t ω) ≤
        2 * δ * Real.exp (γ * a) * occ P W Q a t (harmonicH γ δ) (fun x => |f x|) ω +
          ε * ∫ x, |f x| ∂(chaosApprox P W γ t ω) := by
  have hfK' : ∀ x ∉ K, |f x| = 0 := fun x hx => by rw [hfK x hx, abs_zero]
  have hi1 := integrable_chaosDens_mul (P := P) (W := W) γ t ω hK hf hfK
  have hi1' := integrable_chaosDens_mul (P := P) (W := W) γ t ω hK hf.abs hfK'
  have hi2 : Integrable fun x => f x * (2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω) := by
    have := (integrable_mul_stepVar_harmonicH hp.γ_pos.le hp.δ_pos Q a ht hf ω (P := P) (W := W)).const_mul
      (2 * δ * Real.exp (γ * a))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; ring
  have hi2' : Integrable fun x => |f x| * (2 * δ * Real.exp (γ * a) *
      stepVar P W Q a t (harmonicH γ δ) x ω) := by
    have := (integrable_mul_stepVar_harmonicH hp.γ_pos.le hp.δ_pos Q a ht hf.abs ω (P := P) (W := W)).const_mul
      (2 * δ * Real.exp (γ * a))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; ring
  -- the pointwise identity on `K`
  have hbound : ∀ x, |f x| * |chaosDens P W γ t x ω -
      2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω| ≤ ε * (chaosDens P W γ t x ω * |f x|) := by
    intro x
    by_cases hx : x ∈ K
    · have h : chaosDens P W γ t x ω - 2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω =
          chaosDens P W γ t x ω * Real.exp (-(2 * δ * height P W Q a t x ω)) := by
        rw [two_mul_exp_mul_stepVar_eq hp a t x (mem_alive_of_mem_barrier hω hx t)]
        ring
      have hc := chaosDens_pos (P := P) (W := W) γ t x ω
      rw [h, abs_of_pos (mul_pos hc (Real.exp_pos _))]
      calc |f x| * (chaosDens P W γ t x ω * Real.exp (-(2 * δ * height P W Q a t x ω)))
          = (chaosDens P W γ t x ω * |f x|) * Real.exp (-(2 * δ * height P W Q a t x ω)) := by ring
        _ ≤ (chaosDens P W γ t x ω * |f x|) * ε :=
            mul_le_mul_of_nonneg_left (hε x hx) (mul_nonneg hc.le (abs_nonneg _))
        _ = ε * (chaosDens P W γ t x ω * |f x|) := by ring
    · rw [hfK x hx]; simp
  have hε0 : ∀ x ∈ K, 0 ≤ ε := fun x hx => (Real.exp_pos _).le.trans (hε x hx)
  constructor
  · rw [integral_chaosApprox, integral_chaosApprox, two_mul_exp_mul_occ_eq, ← integral_sub hi1 hi2,
      ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hi1.sub hi2).abs (hi1'.const_mul ε) fun x => ?_)
    have e : chaosDens P W γ t x ω * f x - f x * (2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω)
        = f x * (chaosDens P W γ t x ω - 2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω) := by
      ring
    simp only
    rw [e, abs_mul]
    exact hbound x
  · rw [integral_chaosApprox, two_mul_exp_mul_occ_eq, ← integral_const_mul, ← integral_add hi2' (hi1'.const_mul ε)]
    refine integral_mono hi1' (hi2'.add (hi1'.const_mul ε)) fun x => ?_
    have h1 := hbound x
    have h2 : chaosDens P W γ t x ω * |f x| ≤ |f x| * (2 * δ * Real.exp (γ * a) *
        stepVar P W Q a t (harmonicH γ δ) x ω) + |f x| * |chaosDens P W γ t x ω -
          2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω| := by
      have := le_abs_self (chaosDens P W γ t x ω -
        2 * δ * Real.exp (γ * a) * stepVar P W Q a t (harmonicH γ δ) x ω)
      have := abs_nonneg (f x)
      nlinarith
    simp only
    linarith

/-- **Step 1, a.s. form**: for bounded integrable Borel `f` vanishing off a compact `K`, `a > 0` and every monotone
`s_n → ∞` with `s_0 ≥ 0`: a.s. on `E_a(K)`, `A_{s_n}(f) → ν^a(f) = 2δ e^{γa} H^a_∞(f)`. -/
theorem ae_tendsto_integral_chaosApprox (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {f : Rd d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    {Cf : ℝ} (hCf : ∀ x, |f x| ≤ Cf) (hfK : ∀ x ∉ K, f x = 0) {s : ℕ → ℝ} (hs : Monotone s) (hs0 : 0 ≤ s 0)
    (hsinf : Tendsto s atTop atTop) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W Q a K →
      Tendsto (fun n => ∫ x, f x ∂(chaosApprox P W γ (s n) ω)) atTop
        (𝓝 (2 * δ * Real.exp (γ * a) * harmLim P W γ δ Q a f ω)) := by
  have hsn : ∀ n, 0 ≤ s n := fun n => hs0.trans (hs (Nat.zero_le n))
  have hCf' : ∀ x, |(fun x => |f x|) x| ≤ Cf := fun x => by simp only [abs_abs]; exact hCf x
  filter_upwards [ae_barrier hW hp, ae_tendsto_harmLim hW hp ha hfm hf hCf hs hs0 hsinf,
    ae_tendsto_harmLim hW hp ha hfm.abs hf.abs hCf' hs hs0 hsinf] with ω hbar h1 h2 hω
  obtain ⟨C₀, -, -, -, hexp⟩ := hbar K hK
  set c₁ : ℝ := (Q - √(2 * d)) / 2 with hc₁
  have hc₁0 : 0 < c₁ := by rw [hc₁]; linarith [hp.sqrt_lt]
  set ε : ℕ → ℝ := fun n => Real.exp (2 * δ * (C₀ - a)) * Real.exp (-(2 * δ * c₁ * s n)) with hεdef
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h : Tendsto (fun n => -(2 * δ * c₁ * s n)) atTop atBot := by
      have hpos : 0 < 2 * δ * c₁ := by have := hp.δ_pos; positivity
      exact tendsto_neg_atTop_atBot.comp (hsinf.const_mul_atTop hpos)
    have := (Real.tendsto_exp_atBot.comp h).const_mul (Real.exp (2 * δ * (C₀ - a)))
    rwa [mul_zero] at this
  have hεn : ∀ n, ∀ x ∈ K, Real.exp (-(2 * δ * height P W Q a (s n) x ω)) ≤ ε n := fun n x hx =>
    hexp a x hx (s n) (hsn n)
  set A : ℕ → ℝ := fun n => ∫ x, f x ∂(chaosApprox P W γ (s n) ω) with hA
  set Aabs : ℕ → ℝ := fun n => ∫ x, |f x| ∂(chaosApprox P W γ (s n) ω) with hAabs
  set ν : ℕ → ℝ := fun n => 2 * δ * Real.exp (γ * a) * occ P W Q a (s n) (harmonicH γ δ) f ω with hν
  set νabs : ℕ → ℝ := fun n => 2 * δ * Real.exp (γ * a) * occ P W Q a (s n) (harmonicH γ δ) (fun x => |f x|) ω
    with hνabs
  have hcomp := fun n => abs_integral_chaosApprox_sub_le (P := P) (W := W) (γ := γ) hp hK hω (hsn n) hf hfK (hεn n)
  have hν_lim : Tendsto ν atTop (𝓝 (2 * δ * Real.exp (γ * a) * harmLim P W γ δ Q a f ω)) := h1.const_mul _
  have hνabs_lim : Tendsto νabs atTop
      (𝓝 (2 * δ * Real.exp (γ * a) * harmLim P W γ δ Q a (fun x => |f x|) ω)) := h2.const_mul _
  -- eventually `ε_n ≤ 1/2`, then `A_n(|f|) ≤ 2 ν_n(|f|)` and `|A_n(f) − ν_n(f)| ≤ 2 ε_n ν_n(|f|)`
  have hdiff : Tendsto (fun n => A n - ν n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 2 * ε n * νabs n) atTop (𝓝 0) := by
      have := (hε0.const_mul 2).mul hνabs_lim
      rwa [mul_zero, zero_mul] at this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hε0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
    obtain ⟨hc1, hc2⟩ := hcomp n
    have hAabs0 : 0 ≤ Aabs n := integral_nonneg fun x => abs_nonneg _
    have hεpos : 0 ≤ ε n := by positivity
    have hA2 : Aabs n ≤ 2 * νabs n := by
      have : (1 - ε n) * Aabs n ≤ νabs n := by simp only [hAabs, hνabs]; nlinarith
      nlinarith
    rw [Real.norm_eq_abs]
    calc |A n - ν n| ≤ ε n * Aabs n := hc1
      _ ≤ ε n * (2 * νabs n) := mul_le_mul_of_nonneg_left hA2 hεpos
      _ = 2 * ε n * νabs n := by ring
  have := hν_lim.add hdiff
  rw [add_zero] at this
  exact this.congr fun n => by simp only [hA, hν]; ring

end MinkowskiContent.Chaos
