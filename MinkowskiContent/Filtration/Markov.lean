import MinkowskiContent.Filtration.Independence

/-!
# The one-step (Markov) identity at a point and in space (blueprint C, node F4)

Source: [MC] §10 (the martingale property of `H^a_t`), §11 (conditioning on `𝓕_{t_n}`); blueprint `blueprint/C.md`
§C.F, **F4**.

For `0 ≤ s ≤ t`, `a, Q ∈ ℝ`, `x ∈ ℝ^d`, Borel `f`:
`E[Z e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}] = E[Z e^{ds} (P_{t-s} f)(Y^a_s(x)) 1{s < τ_a(x)}]` for every `𝓕_s`-measurable
weight `Z` (in particular `Z = 1_A`, `A ∈ 𝓕_s`), where `P_r = killedOp d Q r` (resp. `killedOpR`) is the killed drifted
semigroup with discount `e^{dr}` (by K2 (a) of MC-1a, `(P_r f)(y) = ∫_0^∞ f(z) e^{dr} p^{Q,+}_r(y,z) dz`).

* `lintegral_mul_alive_eq` — `f ≥ 0`, `Z ≥ 0` (values in `[0, ∞]`);
* `integral_mul_stepVar_eq` — `f`, `Z` bounded real: `E[Z V^t_x] = E[Z V̄_x]`, `V̄_x = V^s_x[P_{t-s} f]`;
* `integral_stepVar_eq`, `lintegral_alive_eq` — the case `s = 0`: `E V^t_x = (P_t f)(a)` for `a > 0` (blueprint C.11.2
  S0: `e^{dt} E[f(Y^a_t(x)); t < τ_a(x)] = e^{dt} E[f(a + Qt + B_t); min_{u≤t}(a + Qu + B_u) > 0]`, independent of `x`);
* `integral_mul_occ_eq`, `setIntegral_occ_eq` — the spatial version (Fubini in `x`): for `w ∈ L¹`,
  `E[Z ∫ w V^t_x dx] = E[Z ∫ w V̄_x dx]`;
* `integral_mul_occ_eq_of_harmonic`, `setIntegral_occ_eq_of_harmonic` — **(H)**: if `P_{t-s} f = f` on `(0, ∞)`
  (e.g. `f = h_δ`, node H of MC-1a), then `E[1_A H^a_t(w)] = E[1_A H^a_s(w)]` for `A ∈ 𝓕_s`.

Proof: `Y^a_t = Y^a_s + Q(t − s) + (−D^{s,x})_{t-s}` and `{t < τ} = {s < τ} ∩ {−D^{s,x} ∈ survPath (Y^a_s) Q (t − s)}`
(`height_eq_of_le`, `mem_alive_iff`); freeze `V = (Z, Y^a_s(x), 1{s < τ})` (`𝓕_s`-measurable) against `U = −D^{s,x}`
(independent of `𝓕_s`, Wiener law; F1, F2 (c), F3: `lintegral_freeze_point`, `integral_freeze_point`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)

namespace MinkowskiContent.Filtration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The path functional of the one-step identity: `(y, w) ↦ 1{w ∈ survPath y Q r} g(y + Q r + w_r)`. -/
def stepFun (Q r : ℝ) (g : ℝ → ℝ) (p : ℝ × C(ℝ≥0, ℝ)) : ℝ :=
  {q : ℝ × C(ℝ≥0, ℝ) | q.2 ∈ survPath q.1 Q r.toNNReal}.indicator
    (fun q => g (q.1 + Q * r + q.2 r.toNNReal)) p

theorem measurable_stepFun (Q r : ℝ) {g : ℝ → ℝ} (hg : Measurable g) : Measurable (stepFun Q r g) :=
  Measurable.indicator (hg.comp ((measurable_fst.add measurable_const).add
    ((continuous_eval_const _).measurable.comp measurable_snd))) (measurableSet_survPath_uncurry Q _)

theorem stepFun_apply (Q r : ℝ) (g : ℝ → ℝ) (y : ℝ) (w : C(ℝ≥0, ℝ)) :
    stepFun Q r g (y, w) = (survPath y Q r.toNNReal).indicator (fun w => g (y + Q * r + w r.toNNReal)) w := by
  simp only [stepFun, indicator, mem_ofPred_eq]

theorem abs_stepFun_le (Q r : ℝ) {g : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (p : ℝ × C(ℝ≥0, ℝ)) :
    |stepFun Q r g p| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  unfold stepFun
  by_cases h : p ∈ {q : ℝ × C(ℝ≥0, ℝ) | q.2 ∈ survPath q.1 Q r.toNNReal}
  · rw [indicator_of_mem h]; exact hM _
  · rw [indicator_of_notMem h, abs_zero]; exact hM0

theorem integral_stepFun (d : ℕ) (Q r : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    Real.exp (d * r) * ∫ w, stepFun Q r g (y, w) ∂BouRabeeGwynne.realWienerLaw = killedOpR d Q r g y := by
  simp only [stepFun_apply, killedOpR]
  rw [integral_indicator (measurableSet_survPath y Q _)]

/-- The pathwise one-step identity: `V^t_x = 1{s < τ} e^{dt} stepFun(Y^a_s, −D^{s,x})`. -/
theorem stepVar_eq_stepFun (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (f : ℝ → ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W Q a t f x ω = (alive P W Q a s x).indicator (fun _ => (1 : ℝ)) ω * Real.exp (d * t) *
      stepFun Q (t - s) f (height P W Q a s x ω, -incrPath P W s x ω) := by
  rw [stepFun_apply]
  by_cases ht : ω ∈ alive P W Q a t x
  · have h := (mem_alive_iff Q a hs hst x ω).1 ht
    rw [stepVar, indicator_of_mem ht, indicator_of_mem h.1, indicator_of_mem h.2,
      height_eq_of_le Q a hst x ω, one_mul]
  · rw [stepVar, indicator_of_notMem ht]
    by_cases hs' : ω ∈ alive P W Q a s x
    · have h2 : -incrPath P W s x ω ∉ survPath (height P W Q a s x ω) Q (t - s).toNNReal :=
        fun h => ht ((mem_alive_iff Q a hs hst x ω).2 ⟨hs', h⟩)
      rw [indicator_of_notMem h2, mul_zero]
    · rw [indicator_of_notMem hs', zero_mul, zero_mul]

/-- The `[0, ∞]`-valued path functional. -/
def stepFunE (Q r : ℝ) (g : ℝ → ℝ≥0∞) (p : ℝ × C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  {q : ℝ × C(ℝ≥0, ℝ) | q.2 ∈ survPath q.1 Q r.toNNReal}.indicator
    (fun q => g (q.1 + Q * r + q.2 r.toNNReal)) p

theorem measurable_stepFunE (Q r : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (stepFunE Q r g) :=
  Measurable.indicator (hg.comp ((measurable_fst.add measurable_const).add
    ((continuous_eval_const _).measurable.comp measurable_snd))) (measurableSet_survPath_uncurry Q _)

theorem stepFunE_apply (Q r : ℝ) (g : ℝ → ℝ≥0∞) (y : ℝ) (w : C(ℝ≥0, ℝ)) :
    stepFunE Q r g (y, w) = (survPath y Q r.toNNReal).indicator (fun w => g (y + Q * r + w r.toNNReal)) w := by
  simp only [stepFunE, indicator, mem_ofPred_eq]

/-- **F4** (`[0, ∞]`-valued form): for `0 ≤ s ≤ t`, Borel `f ≥ 0` and `𝓕_s`-measurable `Z ≥ 0`,
`E[Z e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}] = E[Z e^{ds} (P_{t-s} f)(Y^a_s(x)) 1{s < τ_a(x)}]`. -/
theorem lintegral_mul_alive_eq (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Rd d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) {Z : Ω → ℝ≥0∞} (hZ : Measurable[filt P W s] Z) :
    ∫⁻ ω, Z ω * (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * f (height P W Q a t x ω)) ω ∂P =
      ∫⁻ ω, Z ω * (alive P W Q a s x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * s)) * killedOp d Q (t - s) f (height P W Q a s x ω)) ω ∂P := by
  set c : Ω → ℝ≥0∞ := (alive P W Q a s x).indicator fun _ => 1 with hc
  have hcm : Measurable[filt P W s] c :=
    measurable_const.indicator (measurableSet_alive_filt hW Q a hs le_rfl x)
  set V : Ω → ℝ≥0∞ × ℝ × ℝ≥0∞ := fun ω => (Z ω, height P W Q a s x ω, c ω) with hV
  have hVm : Measurable[filt P W s] V :=
    hZ.prodMk ((measurable_height_filt hW Q a le_rfl x).prodMk hcm)
  set Φ : (ℝ≥0∞ × ℝ × ℝ≥0∞) × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p =>
    p.1.1 * p.1.2.2 * ENNReal.ofReal (Real.exp (d * t)) * stepFunE Q (t - s) f (p.1.2.1, p.2) with hΦ
  have hΦm : Measurable Φ :=
    ((measurable_fst.comp measurable_fst).mul ((measurable_snd.comp measurable_snd).comp measurable_fst)).mul
      measurable_const |>.mul ((measurable_stepFunE Q (t - s) hf).comp
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
  have hL : ∀ ω, Z ω * (alive P W Q a t x).indicator
      (fun ω => ENNReal.ofReal (Real.exp (d * t)) * f (height P W Q a t x ω)) ω =
        Φ (V ω, -incrPath P W s x ω) := by
    intro ω
    simp only [hΦ, hV, hc, stepFunE_apply]
    by_cases ht : ω ∈ alive P W Q a t x
    · have h := (mem_alive_iff Q a hs hst x ω).1 ht
      rw [indicator_of_mem ht, indicator_of_mem h.1, indicator_of_mem h.2, height_eq_of_le Q a hst x ω]
      ring
    · rw [indicator_of_notMem ht, mul_zero]
      by_cases hs' : ω ∈ alive P W Q a s x
      · have h2 : -incrPath P W s x ω ∉ survPath (height P W Q a s x ω) Q (t - s).toNNReal :=
          fun h => ht ((mem_alive_iff Q a hs hst x ω).2 ⟨hs', h⟩)
        rw [indicator_of_notMem h2, mul_zero]
      · rw [indicator_of_notMem hs', mul_zero, zero_mul, zero_mul]
  have hR : ∀ ω, ∫⁻ w, Φ (V ω, w) ∂BouRabeeGwynne.realWienerLaw =
      Z ω * (alive P W Q a s x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * s)) * killedOp d Q (t - s) f (height P W Q a s x ω)) ω := by
    intro ω
    simp only [hΦ, hV]
    rw [lintegral_const_mul (f := fun w => stepFunE Q (t - s) f (height P W Q a s x ω, w)) _
      ((measurable_stepFunE Q (t - s) hf).comp measurable_prodMk_left)]
    simp only [stepFunE_apply]
    rw [lintegral_indicator (measurableSet_survPath _ Q _)]
    have he : ENNReal.ofReal (Real.exp (d * t)) =
        ENNReal.ofReal (Real.exp (d * s)) * ENNReal.ofReal (Real.exp (d * (t - s))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    by_cases hs' : ω ∈ alive P W Q a s x
    · rw [hc, indicator_of_mem hs', indicator_of_mem hs', killedOp, he]
      ring
    · rw [hc, indicator_of_notMem hs', indicator_of_notMem hs']
      ring
  simp_rw [hL]
  rw [lintegral_freeze_point hW hs x hVm hΦm]
  simp_rw [hR]

/-- **F4** (real form): for `0 ≤ s ≤ t`, bounded Borel `f` and bounded `𝓕_s`-measurable `Z`,
`E[Z V^t_x] = E[Z V̄_x]` with `V^t_x = e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}` and
`V̄_x = e^{ds} (P_{t-s} f)(Y^a_s(x)) 1{s < τ_a(x)}` (`= stepVar … s (killedOpR d Q (t - s) f) x`). -/
theorem integral_mul_stepVar_eq (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Rd d) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {Z : Ω → ℝ}
    (hZ : Measurable[filt P W s] Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * stepVar P W Q a t f x ω ∂P =
      ∫ ω, Z ω * stepVar P W Q a s (killedOpR d Q (t - s) f) x ω ∂P := by
  have := hW.isProbabilityMeasure
  set c : Ω → ℝ := (alive P W Q a s x).indicator fun _ => 1 with hc
  have hcm : Measurable[filt P W s] c :=
    measurable_const.indicator (measurableSet_alive_filt hW Q a hs le_rfl x)
  set V : Ω → ℝ × ℝ × ℝ := fun ω => (Z ω, height P W Q a s x ω, c ω) with hV
  have hVm : Measurable[filt P W s] V :=
    hZ.prodMk ((measurable_height_filt hW Q a le_rfl x).prodMk hcm)
  set Φ : (ℝ × ℝ × ℝ) × C(ℝ≥0, ℝ) → ℝ := fun p =>
    p.1.1 * p.1.2.2 * Real.exp (d * t) * stepFun Q (t - s) f (p.1.2.1, p.2) with hΦ
  have hΦm : Measurable Φ :=
    ((measurable_fst.comp measurable_fst).mul ((measurable_snd.comp measurable_snd).comp measurable_fst)).mul
      measurable_const |>.mul ((measurable_stepFun Q (t - s) hf).comp
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
  have hL : ∀ ω, Z ω * stepVar P W Q a t f x ω = Φ (V ω, -incrPath P W s x ω) := by
    intro ω
    simp only [hΦ, hV]
    rw [stepVar_eq_stepFun Q a hs hst f x ω]
    ring
  have hc01 : ∀ ω, |c ω| ≤ 1 := fun ω => by
    simp only [hc, indicator]; split_ifs <;> norm_num
  have hint : Integrable (fun ω => Φ (V ω, -incrPath P W s x ω)) P := by
    refine Integrable.of_bound (hΦm.comp ((hVm.mono (MinkowskiContent.Field.filt_le s) le_rfl).prodMk
      (measurable_neg_incrPath s x))).aestronglyMeasurable (K * 1 * Real.exp (d * t) * M)
      (Eventually.of_forall fun ω => ?_)
    simp only [hΦ, hV, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ω)
    gcongr
    · exact hK ω
    · exact hc01 ω
    · exact abs_stepFun_le Q (t - s) hM _
  have hR : ∀ ω, ∫ w, Φ (V ω, w) ∂BouRabeeGwynne.realWienerLaw =
      Z ω * stepVar P W Q a s (killedOpR d Q (t - s) f) x ω := by
    intro ω
    simp only [hΦ, hV]
    rw [integral_const_mul]
    have he : Real.exp (d * t) = Real.exp (d * s) * Real.exp (d * (t - s)) := by
      rw [← Real.exp_add]; ring_nf
    by_cases hs' : ω ∈ alive P W Q a s x
    · rw [hc, stepVar, indicator_of_mem hs', indicator_of_mem hs', ← integral_stepFun d Q (t - s) f, he]
      ring
    · rw [hc, stepVar, indicator_of_notMem hs', indicator_of_notMem hs']
      ring
  simp_rw [hL]
  rw [integral_freeze_point hW hs x hVm hΦm hint]
  simp_rw [hR]

/-- At time `0` the height is `a` and (for `a > 0`) everybody is alive. -/
theorem height_zero (Q a : ℝ) (x : Rd d) (ω : Ω) : height P W Q a 0 x ω = a := by
  rw [height, ConformalDimension.Chaos.bandField_of_nonpos le_rfl, mul_zero, add_zero, sub_zero]

theorem alive_zero (Q : ℝ) {a : ℝ} (ha : 0 < a) (x : Rd d) : alive P W Q a 0 x = univ := by
  ext ω
  simp only [alive, mem_ofPred_eq, mem_univ, iff_true]
  intro u hu
  rw [le_antisymm hu.2 hu.1, height_zero]
  exact ha

theorem stepVar_zero (Q : ℝ) {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W Q a 0 g x ω = g a := by
  rw [stepVar, alive_zero Q ha x, indicator_of_mem (mem_univ _), height_zero, mul_zero, Real.exp_zero, one_mul]

/-- **F4 at `s = 0`** (blueprint C.11.2, S0): for `a > 0`, `t ≥ 0` and bounded Borel `f`,
`E[e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}] = (P_t f)(a)`, the same for every `x`. -/
theorem integral_stepVar_eq (hW : IsWhiteNoise P W) (Q : ℝ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (x : Rd d) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    ∫ ω, stepVar P W Q a t f x ω ∂P = killedOpR d Q t f a := by
  have := hW.isProbabilityMeasure
  have h := integral_mul_stepVar_eq hW Q a le_rfl ht x hf hM (Z := fun _ => 1) measurable_const
    (K := 1) (fun _ => by norm_num)
  simp only [one_mul, sub_zero] at h
  rw [h]
  simp_rw [stepVar_zero Q ha]
  rw [integral_const, probReal_univ, one_smul]

/-- **F4 at `s = 0`** (`[0, ∞]` form): `E[e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}] = (P_t f)(a)` for `a > 0`, `f ≥ 0`. -/
theorem lintegral_alive_eq (hW : IsWhiteNoise P W) (Q : ℝ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (x : Rd d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (alive P W Q a t x).indicator
        (fun ω => ENNReal.ofReal (Real.exp (d * t)) * f (height P W Q a t x ω)) ω ∂P = killedOp d Q t f a := by
  have := hW.isProbabilityMeasure
  have h := lintegral_mul_alive_eq hW Q a le_rfl ht x hf (Z := fun _ => 1) measurable_const
  simp only [one_mul, sub_zero] at h
  rw [h, alive_zero Q ha x]
  simp only [indicator_univ, height_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [lintegral_const, measure_univ, mul_one]

/-! ## The spatial version (Fubini in `x`) -/

/-- Fubini for the weighted occupation: `E[Z ∫ w V^u_x dx] = ∫ w(x) E[Z V^u_x] dx` (`w ∈ L¹`, `f`, `Z` bounded). -/
theorem integral_mul_occ (hW : IsWhiteNoise P W) (Q a : ℝ) {u : ℝ} (hu : 0 ≤ u) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) {Z : Ω → ℝ} (hZ : Measurable Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * occ P W Q a u f w ω ∂P = ∫ x, w x * ∫ ω, Z ω * stepVar P W Q a u f x ω ∂P := by
  have := hW.isProbabilityMeasure
  set F : Ω → Rd d → ℝ := fun ω x => Z ω * (w x * stepVar P W Q a u f x ω) with hF
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : Ω × Rd d => stepVar P W Q a u f p.2 p.1 :=
      (measurable_stepVar_uncurry Q a hu hf).comp measurable_swap
    exact (hZ.comp measurable_fst).mul ((hwm.comp measurable_snd).mul h1)
  have hFi : Integrable (Function.uncurry F) (P.prod volume) := by
    have hg := (integrable_const (K * (Real.exp (d * u) * M)) (μ := P)).mul_prod hw.abs
    refine hg.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hF, Real.norm_eq_abs, abs_mul]
    have h2 := abs_stepVar_le (P := P) (W := W) Q a u hM p.2 p.1
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK p.1)
    calc |Z p.1| * (|w p.2| * |stepVar P W Q a u f p.2 p.1|)
        ≤ K * (|w p.2| * (Real.exp (d * u) * M)) := by gcongr; exact hK _
      _ = K * (Real.exp (d * u) * M) * |w p.2| := by ring
  calc ∫ ω, Z ω * occ P W Q a u f w ω ∂P = ∫ ω, ∫ x, F ω x ∂volume ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [occ, hF]
        rw [← integral_const_mul]
    _ = ∫ x, ∫ ω, F ω x ∂P ∂volume := integral_integral_swap hFi
    _ = ∫ x, w x * ∫ ω, Z ω * stepVar P W Q a u f x ω ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hF]
        rw [← integral_const_mul]
        congr 1
        funext ω
        ring

/-- **F4, spatial form**: for `0 ≤ s ≤ t`, `w ∈ L¹`, bounded Borel `f` and bounded `𝓕_s`-measurable `Z`,
`E[Z ∫ w(x) V^t_x dx] = E[Z ∫ w(x) V̄_x dx]`. -/
theorem integral_mul_occ_eq (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) {Z : Ω → ℝ} (hZ : Measurable[filt P W s] Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * occ P W Q a t f w ω ∂P =
      ∫ ω, Z ω * occ P W Q a s (killedOpR d Q (t - s) f) w ω ∂P := by
  have hZm : Measurable Z := hZ.mono (MinkowskiContent.Field.filt_le s) le_rfl
  rw [integral_mul_occ hW Q a (hs.trans hst) hf hM hwm hw hZm hK,
    integral_mul_occ hW Q a hs (measurable_killedOpR d Q (t - s) hf) (abs_killedOpR_le d Q hM) hwm hw hZm hK]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_mul_stepVar_eq hW Q a hs hst x hf hM hZ hK]

omit [MeasurableSpace Ω] in
theorem indicator_one_mul_eq (A : Set Ω) (g : Ω → ℝ) (ω : Ω) :
    A.indicator (fun _ => (1 : ℝ)) ω * g ω = A.indicator g ω := by
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

omit [MeasurableSpace Ω] in
theorem abs_indicator_one_le (A : Set Ω) (ω : Ω) : |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h, abs_one]
  · rw [indicator_of_notMem h, abs_zero]; norm_num

/-- **F4, spatial form on events**: `E[1_A ∫ w V^t_x dx] = E[1_A ∫ w V̄_x dx]` for `A ∈ 𝓕_s`. -/
theorem setIntegral_occ_eq (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) {A : Set Ω} (hA : MeasurableSet[filt P W s] A) :
    ∫ ω in A, occ P W Q a t f w ω ∂P = ∫ ω in A, occ P W Q a s (killedOpR d Q (t - s) f) w ω ∂P := by
  have hAm : MeasurableSet A := MinkowskiContent.Field.filt_le s _ hA
  have h := integral_mul_occ_eq hW Q a hs hst hf hM hwm hw (Z := A.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hA) (K := 1) (abs_indicator_one_le A)
  simp_rw [indicator_one_mul_eq] at h
  rwa [← integral_indicator hAm, ← integral_indicator hAm]

/-- On `{s < τ_a(x)}` the height is positive, so only `(0, ∞)` matters for `V^s_x`. -/
theorem stepVar_congr_pos (Q a : ℝ) {s : ℝ} (hs : 0 ≤ s) {f g : ℝ → ℝ} (hfg : ∀ y, 0 < y → f y = g y)
    (x : Rd d) (ω : Ω) : stepVar P W Q a s f x ω = stepVar P W Q a s g x ω := by
  by_cases h : ω ∈ alive P W Q a s x
  · rw [stepVar, stepVar, indicator_of_mem h, indicator_of_mem h, hfg _ (h s ⟨hs, le_rfl⟩)]
  · rw [stepVar, stepVar, indicator_of_notMem h, indicator_of_notMem h]

/-- **F4 (H)**: if `P_{t-s} f = f` on `(0, ∞)` (e.g. `f = h_δ`, MC-1a's harmonic identity), then
`E[Z ∫ w V^t_x dx] = E[Z ∫ w V^s_x dx]` for bounded `𝓕_s`-measurable `Z`. -/
theorem integral_mul_occ_eq_of_harmonic (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (hharm : ∀ y, 0 < y → killedOpR d Q (t - s) f y = f y) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) {Z : Ω → ℝ} (hZ : Measurable[filt P W s] Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * occ P W Q a t f w ω ∂P = ∫ ω, Z ω * occ P W Q a s f w ω ∂P := by
  rw [integral_mul_occ_eq hW Q a hs hst hf hM hwm hw hZ hK]
  simp only [occ]
  simp_rw [stepVar_congr_pos (P := P) (W := W) Q a hs hharm]

/-- **F4 (H)** on events: `E[1_A H^a_t(w)] = E[1_A H^a_s(w)]` for `A ∈ 𝓕_s`, when `P_{t-s} f = f` on `(0, ∞)`. -/
theorem setIntegral_occ_eq_of_harmonic (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    (hharm : ∀ y, 0 < y → killedOpR d Q (t - s) f y = f y) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) {A : Set Ω} (hA : MeasurableSet[filt P W s] A) :
    ∫ ω in A, occ P W Q a t f w ω ∂P = ∫ ω in A, occ P W Q a s f w ω ∂P := by
  rw [setIntegral_occ_eq hW Q a hs hst hf hM hwm hw hA]
  simp only [occ]
  simp_rw [stepVar_congr_pos (P := P) (W := W) Q a hs hharm]

end MinkowskiContent.Filtration
