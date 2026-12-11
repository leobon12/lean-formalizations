import MinkowskiContent.Occupation.Martingale

/-!
# Centering the marks: the `L^p` bound on `J_T − J̄_T` (blueprint C.11.2, S5–S6)

Source: [MC] §11, proof of Theorem 11.2 ("It remains to center the marks…", (11.8)); blueprint `blueprint/C.md`
**C.11.2 S5–S6**, **[CHANGED: route]**: instead of the decomposition into unit threshold windows `φ_j` and the Gaussian tail
estimate of S5, Minkowski's inequality is applied directly over the generations `n`, with F6 (c) (MC-2) at each time
`t_n` and the free drifted one-point bound S0; the resulting time sum `Σ_n κ_n(T)^{1/p}` is bounded by `C(1 + T)` with the
Gaussian moment generating function (`κ_n(T) ≤ min(1, e^{η₁(T−a)} e^{−η₁δt_n/2})`, `η₁ = min(η, δ)`). The bound is the
blueprint's: `‖J_T − J̄_T‖_p ≤ C A_p^{1/p} (1 + T) e^{−(p−1)γT/p}`.

* `centVar` — the centred one-point variable `U_{n,x} = e^{−γT} e^{dt} 1{t<τ} (φ(Y_t − T, Z) − m(Y_t − T))`;
* `lintegral_enorm_centVar_rpow_le` — `E|U_{n,x}|^p ≤ 2^p A_p e^{−γa} e^{−(p−1)γT} e^{(p−1)dt} κ_t(T)` (freezing the mark,
  `|φ − m|^p ≤ 2^{p−1}(|φ|^p + |m|^p)`, Jensen, S0);
* `setIntegral_centVar_eq_zero` — `E[U_{n,x}; A] = 0` for `A ∈ 𝓕_{t_n}` (freezing); `measurable_centVar_sup` — `U_{n,x}` is
  `𝓕_{t_n} ∨ 𝒢_{t_n}(B(x, R e^{−t_n}))`-measurable;
* `integral_abs_centOcc_rpow_le` — F6 (c): `E|∫ w U_{n,x} dx|^p ≤ C(d,p,R) ‖w‖_p^p 2^p A_p e^{−γa} e^{−(p−1)γT} κ_n(T)`;
* `tsum_kappa_rpow_le` — `Σ_n κ_n(T)^{1/p} ≤ C_Σ (1 + T)` (`T ≥ 0`);
* `lintegral_enorm_occJ_sub_rpow_le` — **S6**: `E|J_T − J̄_T|^p ≤ C_cent A_p (1 + T)^p e^{−(p−1)γT}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (harmonicH)
open MinkowskiContent.Filtration
open MinkowskiContent.Chaos (IsParam harmLim)

namespace MinkowskiContent.Occupation

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {𝒵 : Type*} [MeasurableSpace 𝒵]

/-! ## Elementary `[0, ∞]` inequalities -/

/-- `|a − b|^p ≤ 2^{p−1}(|a|^p + |b|^p)` (`p ≥ 1`). -/
theorem enorm_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    ‖a - b‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) :=
  (ENNReal.rpow_le_rpow (enorm_sub_le) (by linarith)).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)

/-- Jensen on a probability space: `|∫ f|^p ≤ ∫ |f|^p` (`p > 1`). -/
theorem enorm_integral_rpow_le {ν : Measure 𝒵} [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 < p) {f : 𝒵 → ℝ}
    (hf : AEMeasurable f ν) : ‖∫ z, f z ∂ν‖ₑ ^ p ≤ ∫⁻ z, ‖f z‖ₑ ^ p ∂ν := by
  calc ‖∫ z, f z ∂ν‖ₑ ^ p ≤ (∫⁻ z, ‖f z‖ₑ ∂ν) ^ p :=
        ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by linarith)
    _ ≤ ν univ ^ (p - 1) * ∫⁻ z, ‖f z‖ₑ ^ p ∂ν := lintegral_rpow_le hp hf.enorm
    _ = ∫⁻ z, ‖f z‖ₑ ^ p ∂ν := by rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- The centred `p`-th moment of a characteristic: `∫ |φ(u,z) − m(u)|^p ν(dz) ≤ 2^p ∫ |φ(u,z)|^p ν(dz)`. -/
theorem lintegral_enorm_sub_meanChar_rpow_le {ν : Measure 𝒵} [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 < p)
    {φ : ℝ → 𝒵 → ℝ} (hφ : Measurable (Function.uncurry φ)) (u : ℝ) :
    ∫⁻ z, ‖φ u z - meanChar ν φ u‖ₑ ^ p ∂ν ≤ 2 ^ p * ∫⁻ z, ‖φ u z‖ₑ ^ p ∂ν := by
  have hφu : Measurable (φ u) := hφ.comp measurable_prodMk_left
  calc ∫⁻ z, ‖φ u z - meanChar ν φ u‖ₑ ^ p ∂ν
      ≤ ∫⁻ z, 2 ^ (p - 1) * (‖φ u z‖ₑ ^ p + ‖meanChar ν φ u‖ₑ ^ p) ∂ν :=
        lintegral_mono fun z => enorm_sub_rpow_le hp.le _ _
    _ = 2 ^ (p - 1) * (∫⁻ z, ‖φ u z‖ₑ ^ p ∂ν + ‖meanChar ν φ u‖ₑ ^ p) := by
        rw [lintegral_const_mul (f := fun z => ‖φ u z‖ₑ ^ p + ‖meanChar ν φ u‖ₑ ^ p) _
          (hφu.enorm.pow_const p |>.add measurable_const), lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ, mul_one]
    _ ≤ 2 ^ (p - 1) * (∫⁻ z, ‖φ u z‖ₑ ^ p ∂ν + ∫⁻ z, ‖φ u z‖ₑ ^ p ∂ν) := by
        gcongr
        exact enorm_integral_rpow_le hp hφu.aemeasurable
    _ = 2 ^ p * ∫⁻ z, ‖φ u z‖ₑ ^ p ∂ν := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        conv_rhs => rw [show p = (p - 1) + 1 by ring, ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
          ENNReal.rpow_one]

/-! ## The centred one-point variable -/

/-- **The centred one-point variable** `U_x = e^{−γT} e^{dt} 1{t<τ_a(x)} φ(Y^a_t(x) − T, Z(x)) − e^{dt} 1{t<τ_a(x)} q_T(Y^a_t(x))`,
`q_T(y) = e^{−γT} m(y − T)` (`m = meanChar ν φ`). -/
def centVar (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a t T : ℝ) (φ : ℝ → 𝒵 → ℝ) (ν : Measure 𝒵)
    (Z : Rd d → Ω → 𝒵) (x : Rd d) (ω : Ω) : ℝ :=
  Real.exp (-(γ * T)) * markVar P W Q a t T φ Z x ω - stepVar P W Q a t (qFun γ T (meanChar ν φ)) x ω

theorem centVar_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (γ Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (T : ℝ)
    (φ : ℝ → 𝒵 → ℝ) (ν : Measure 𝒵) (Z : Rd d → Ω → 𝒵) (x : Rd d) (ω : Ω) :
    centVar P W γ Q a t T φ ν Z x ω = (alive P W Q a t x).indicator (fun ω => Real.exp (d * t - γ * T) *
      (φ (height P W Q a t x ω - T) (Z x ω) - meanChar ν φ (height P W Q a t x ω - T))) ω := by
  by_cases h : ω ∈ alive P W Q a t x
  · have hY : 0 < height P W Q a t x ω := h t ⟨ht, le_rfl⟩
    simp only [centVar, markVar, stepVar, indicator_of_mem h, qFun_of_pos γ T _ hY]
    rw [sub_eq_add_neg (d * t : ℝ) (γ * T), Real.exp_add]
    ring
  · simp [centVar, markVar, stepVar, h]

theorem measurable_centVar_uncurry (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (γ T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (ν : Measure 𝒵) [SFinite ν] {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable fun p : Rd d × Ω => Z p.1 p.2) :
    Measurable fun p : Rd d × Ω => centVar P W γ Q a t T φ ν Z p.1 p.2 :=
  (measurable_const.mul (measurable_markVar_uncurry Q a ht T hφ hZ)).sub
    (measurable_stepVar_uncurry Q a ht (measurable_qFun γ T (measurable_meanChar ν hφ)))

theorem measurable_centVar (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (γ T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (ν : Measure 𝒵) [SFinite ν] {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable fun p : Rd d × Ω => Z p.1 p.2) (x : Rd d) :
    Measurable (centVar P W γ Q a t T φ ν Z x) :=
  (measurable_const.mul (measurable_markVar Q a ht T hφ hZ x)).sub
    (measurable_stepVar Q a ht (measurable_qFun γ T (measurable_meanChar ν hφ)) x)

/-- **The centred `p`-th moment** (blueprint S5): `E|U_x|^p ≤ 2^p A_p e^{−γa} e^{−(p−1)γT} e^{(p−1)dt} κ_t(T)`. -/
theorem lintegral_enorm_centVar_rpow_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (T : ℝ) {S : Set (Rd d)} {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] (Z x)) {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν)
    {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hφ : IsEnvelope ν φ γ η p A₁ Ap) :
    ∫⁻ ω, ‖centVar P W γ Q a t T φ ν Z x ω‖ₑ ^ p ∂P ≤
      2 ^ p * ENNReal.ofReal (Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) *
        Real.exp ((p - 1) * (d * t))) * occKappa δ a η t T := by
  have := hW.isProbabilityMeasure
  have hZm := measurable_of_wnsSigma hZ
  have hν : IsProbabilityMeasure ν := hlaw ▸ (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hp0 : 0 < p := by linarith
  have hmm := measurable_meanChar ν hφ.meas
  set c := Real.exp ((p - 1) * (d * t) - p * (γ * T)) with hc
  -- pointwise form
  have hpt : ∀ ω, ‖centVar P W γ Q a t T φ ν Z x ω‖ₑ ^ p = (alive P W Q a t x).indicator (fun ω =>
      ENNReal.ofReal (Real.exp (d * t)) * (ENNReal.ofReal c *
        ‖φ (height P W Q a t x ω - T) (Z x ω) - meanChar ν φ (height P W Q a t x ω - T)‖ₑ ^ p)) ω := by
    intro ω
    rw [centVar_eq P W γ Q a ht T φ ν Z x ω]
    by_cases h : ω ∈ alive P W Q a t x
    · simp only [indicator_of_mem h, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp0.le,
        ← Real.exp_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      ring
    · simp [h, ENNReal.zero_rpow_of_pos hp0]
  simp_rw [hpt]
  have hF : Measurable fun q : ℝ × 𝒵 => ENNReal.ofReal c * ‖φ (q.1 - T) q.2 - meanChar ν φ (q.1 - T)‖ₑ ^ p :=
    measurable_const.mul (((hφ.meas.comp ((measurable_fst.sub_const T).prodMk measurable_snd)).sub
      (hmm.comp (measurable_fst.sub_const T))).enorm.pow_const p)
  refine (lintegral_alive_mark_le hW hp ha ht x hZ hF).trans ?_
  rw [hlaw]
  -- the inner integral
  have hin : ∀ y, ENNReal.ofReal (Real.exp (γ * y)) *
      ∫⁻ z, ENNReal.ofReal c * ‖φ (y - T) z - meanChar ν φ (y - T)‖ₑ ^ p ∂ν ≤
        (2 ^ p * ENNReal.ofReal c * ENNReal.ofReal (Ap * Real.exp (γ * T))) *
          ENNReal.ofReal (Real.exp (-(η * |y - T|))) := by
    intro y
    rw [lintegral_const_mul (f := fun z => ‖φ (y - T) z - meanChar ν φ (y - T)‖ₑ ^ p) _
      (((hφ.meas.comp measurable_prodMk_left).sub measurable_const).enorm.pow_const p)]
    calc ENNReal.ofReal (Real.exp (γ * y)) *
          (ENNReal.ofReal c * ∫⁻ z, ‖φ (y - T) z - meanChar ν φ (y - T)‖ₑ ^ p ∂ν)
        ≤ ENNReal.ofReal (Real.exp (γ * y)) * (ENNReal.ofReal c * (2 ^ p *
            ENNReal.ofReal (Ap * Real.exp (-(γ * (y - T)) - η * |y - T|)))) := by
          gcongr
          exact (lintegral_enorm_sub_meanChar_rpow_le hp1 hφ.meas (y - T)).trans
            (mul_le_mul' le_rfl (hφ.pow (y - T)))
      _ = 2 ^ p * ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (γ * y)) *
            ENNReal.ofReal (Ap * Real.exp (-(γ * (y - T)) - η * |y - T|))) := by ring
      _ = (2 ^ p * ENNReal.ofReal c * ENNReal.ofReal (Ap * Real.exp (γ * T))) *
            ENNReal.ofReal (Real.exp (-(η * |y - T|))) := by rw [exp_mul_envelope]; ring
  calc ENNReal.ofReal (Real.exp (-(γ * a))) * driftExp δ a t (fun y => ENNReal.ofReal (Real.exp (γ * y)) *
        ∫⁻ z, ENNReal.ofReal c * ‖φ (y - T) z - meanChar ν φ (y - T)‖ₑ ^ p ∂ν)
      ≤ ENNReal.ofReal (Real.exp (-(γ * a))) * driftExp δ a t (fun y =>
          (2 ^ p * ENNReal.ofReal c * ENNReal.ofReal (Ap * Real.exp (γ * T))) *
            ENNReal.ofReal (Real.exp (-(η * |y - T|)))) := mul_le_mul' le_rfl (driftExp_mono δ a t hin)
    _ = 2 ^ p * (ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal c * ENNReal.ofReal (Ap * Real.exp (γ * T))) *
          occKappa δ a η t T := by
        rw [driftExp_const_mul δ a t _ (measurable_exp_neg_abs_sub η T), occKappa]; ring
    _ ≤ 2 ^ p * ENNReal.ofReal (Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) *
          Real.exp ((p - 1) * (d * t))) * occKappa δ a η t T := by
        refine le_of_eq ?_
        congr 2
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hc, show Real.exp (-(γ * a)) * Real.exp ((p - 1) * (d * t) - p * (γ * T)) * (Ap * Real.exp (γ * T)) =
            Ap * Real.exp (-(γ * a) + ((p - 1) * (d * t) - p * (γ * T)) + γ * T) by
              rw [Real.exp_add, Real.exp_add]; ring,
          show Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) * Real.exp ((p - 1) * (d * t)) =
            Ap * Real.exp (-(γ * a) + -((p - 1) * γ * T) + (p - 1) * (d * t)) by
              rw [Real.exp_add, Real.exp_add]; ring]
        congr 2
        ring

/-- `markVar` is integrable (its first moment is finite, `lintegral_markVar_le`). -/
theorem integrable_markVar (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (T : ℝ) {S : Set (Rd d)} {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] (Z x)) {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν)
    {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 ≤ η) (hφ : IsEnvelope ν φ γ η p A₁ Ap) :
    Integrable (markVar P W Q a t T φ Z x) P := by
  refine ⟨(((measurable_const.mul (hφ.meas.comp (((measurable_height Q a t x).sub_const T).prodMk
    (measurable_of_wnsSigma hZ)))).indicator (measurableSet_alive Q a ht x))).aestronglyMeasurable, ?_⟩
  refine (lintegral_markVar_le hW hp ha ht x T hZ hlaw hφ).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (occKappa_ne_top δ a η t T hη).lt_top

/-- The mean characteristic satisfies the first envelope: `|m(u)| ≤ A₁ e^{−γu − η|u|}`. -/
theorem abs_meanChar_le {ν : Measure 𝒵} {φ : ℝ → 𝒵 → ℝ} {γ η p A₁ Ap : ℝ} (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) (u : ℝ) :
    |meanChar ν φ u| ≤ A₁ * Real.exp (-(γ * u) - η * |u|) := by
  have h := (enorm_integral_le_lintegral_enorm (μ := ν) (φ u)).trans (hφ.one u)
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **Centering** (blueprint S5; freezing the mark): `E[U_x; A] = 0` for every `A ∈ 𝓕_t`. -/
theorem setIntegral_centVar_eq_zero (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (T : ℝ) {S : Set (Rd d)} {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] (Z x)) {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν)
    {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 ≤ η) (hA₁ : 0 ≤ A₁) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {A : Set Ω}
    (hA : MeasurableSet[filt P W t] A) :
    ∫ ω in A, centVar P W γ Q a t T φ ν Z x ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hZm := measurable_of_wnsSigma hZ
  have hν : IsProbabilityMeasure ν := hlaw ▸ (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hmm := measurable_meanChar ν hφ.meas
  have hmi := integrable_markVar hW hp ha ht x T hZ hlaw hη hφ
  have hqb : ∀ y, |qFun γ T (meanChar ν φ) y| ≤ A₁ :=
    abs_qFun_le_const hp.γ_pos.le hη (abs_meanChar_le hA₁ hφ)
  have hsi : Integrable (stepVar P W Q a t (qFun γ T (meanChar ν φ)) x) P :=
    integrable_of_abs_le (measurable_stepVar Q a ht (measurable_qFun γ T hmm) x) (abs_stepVar_le Q a t hqb x)
  set c : Ω → ℝ := (alive P W Q a t x).indicator fun _ => 1 with hc
  have hcm : Measurable[filt P W t] c := measurable_const.indicator (measurableSet_alive_filt hW Q a ht le_rfl x)
  set V : Ω → ℝ × ℝ := fun ω => (height P W Q a t x ω, c ω) with hV
  have hVm : Measurable[filt P W t] V := (measurable_height_filt hW Q a le_rfl x).prodMk hcm
  set Φ : (ℝ × ℝ) × 𝒵 → ℝ := fun q => q.1.2 * (Real.exp (d * t) * φ (q.1.1 - T) q.2) with hΦ
  have hΦm : Measurable Φ := (measurable_snd.comp measurable_fst).mul (measurable_const.mul
    (hφ.meas.comp (((measurable_fst.comp measurable_fst).sub_const T).prodMk measurable_snd)))
  have hmark : ∀ ω, markVar P W Q a t T φ Z x ω = Φ (V ω, Z x ω) := fun ω => by
    simp only [hΦ, hV, hc, markVar_eq]
  have hint : Integrable (fun ω => Φ (V ω, Z x ω)) P := hmi.congr (Eventually.of_forall hmark)
  have hfr := setIntegral_freeze (MinkowskiContent.Field.filt_le t) hVm hZm (indep_filt_comap_of_wnsSigma hW hZ)
    hΦm hint hA
  have hfr2 : ∀ ω, ∫ u, Φ (V ω, u) ∂(P.map (Z x)) =
      c ω * (Real.exp (d * t) * meanChar ν φ (height P W Q a t x ω - T)) := by
    intro ω
    simp only [hΦ, hlaw]
    rw [integral_const_mul, integral_const_mul, meanChar]
  have hstep : ∀ ω, Real.exp (-(γ * T)) * (c ω * (Real.exp (d * t) * meanChar ν φ (height P W Q a t x ω - T))) =
      stepVar P W Q a t (qFun γ T (meanChar ν φ)) x ω := by
    intro ω
    by_cases h : ω ∈ alive P W Q a t x
    · have hY : 0 < height P W Q a t x ω := h t ⟨ht, le_rfl⟩
      simp only [hc, stepVar, indicator_of_mem h, qFun_of_pos γ T _ hY]
      ring
    · simp [hc, stepVar, h]
  have e1 : ∫ ω in A, centVar P W γ Q a t T φ ν Z x ω ∂P =
      Real.exp (-(γ * T)) * (∫ ω in A, markVar P W Q a t T φ Z x ω ∂P) -
        ∫ ω in A, stepVar P W Q a t (qFun γ T (meanChar ν φ)) x ω ∂P := by
    rw [← integral_const_mul]
    exact integral_sub (hmi.integrableOn.const_mul _) hsi.integrableOn
  rw [e1]
  simp_rw [hmark]
  rw [hfr]
  simp_rw [hfr2]
  rw [← integral_const_mul]
  simp_rw [hstep]
  ring

/-- `U_x` is `𝓕_t ∨ 𝒢_t(B(x, Re^{-t}))`-measurable (F6 (c)'s hypothesis). -/
theorem measurable_centVar_sup (hW : IsWhiteNoise P W) {γ Q a t : ℝ} (ht : 0 ≤ t) (T : ℝ) {φ : ℝ → 𝒵 → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (ν : Measure 𝒵) [SFinite ν] {Z : Rd d → Ω → 𝒵} (x : Rd d) {R : ℝ}
    (hZ : Measurable[wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t))] (Z x)) :
    Measurable[filt P W t ⊔ wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t))]
      (centVar P W γ Q a t T φ ν Z x) := by
  have hl : filt P W t ≤ filt P W t ⊔ wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t)) :=
    le_sup_left
  have hr : wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t)) ≤
      filt P W t ⊔ wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t)) := le_sup_right
  have h1 := (measurable_height_filt hW Q a le_rfl x (P := P)).mono hl le_rfl
  have h2 := hZ.mono hr le_rfl
  have h3 := hl _ (measurableSet_alive_filt hW Q a ht le_rfl x (P := P))
  have hmark := ((measurable_const (a := Real.exp (d * t))).mul (hφ.comp ((h1.sub_const T).prodMk h2))).indicator h3
  have hstep := (measurable_stepVar_filt hW Q a ht le_rfl (measurable_qFun γ T (measurable_meanChar ν hφ))
    x (P := P)).mono hl le_rfl
  exact (measurable_const.mul hmark).sub hstep

/-! ## F6 (c) at one generation -/

theorem integrable_abs_rpow_of_compact {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) {p : ℝ} (hp : 0 < p) : Integrable fun x => |w x| ^ p := by
  have hsupp : Function.support (fun x => |w x| ^ p) ⊆ tsupport w := fun x hx => by
    refine subset_tsupport w ?_
    intro h
    apply hx
    simp only [h, abs_zero, Real.zero_rpow hp.ne']
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  refine IntegrableOn.of_bound hwc.isCompact.measure_lt_top (hwm.abs.pow_const p).aestronglyMeasurable (Cw ^ p)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hCw x) hp.le

/-- **F6 (c) at one generation** (blueprint S5): `E|∫ w(x) U_x dx|^p ≤ C(d,p,R) ‖w‖_p^p · 2^p A_p e^{−γa} e^{−(p−1)γT}
κ_t(T)` — the factors `e^{(p−1)dt}` of the moment and `e^{−d(p−1)t}` of F6 (c) cancel. -/
theorem integral_abs_centOcc_rpow_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {t : ℝ} (ht : 0 ≤ t) (T : ℝ) {R : ℝ}
    {Z : Rd d → Ω → 𝒵} (hZm : Measurable fun q : Rd d × Ω => Z q.1 q.2)
    (hZ : ∀ x, Measurable[wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t))] (Z x))
    {ν : Measure 𝒵} (hlaw : ∀ x, P.map (Z x) = ν) {φ : ℝ → 𝒵 → ℝ} {η A₁ Ap : ℝ} (hη : 0 ≤ η) (hA₁ : 0 ≤ A₁)
    (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∫ ω, |∫ x, w x * centVar P W γ Q a t T φ ν Z x ω| ^ p ∂P ≤
      spatialConst d p R * (∫ x, |w x| ^ p) *
        (2 ^ p * Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) * (occKappa δ a η t T).toReal) := by
  have := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hν : IsProbabilityMeasure ν := (hlaw 0) ▸ (Measure.isProbabilityMeasure_map_iff
    (measurable_of_wnsSigma (hZ 0)).aemeasurable).2 inferInstance
  have hκ := occKappa_ne_top δ a η t T hη
  set K := 2 ^ p * Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) * Real.exp ((p - 1) * (d * t)) *
    (occKappa δ a η t T).toReal with hK
  have hK0 : 0 ≤ K := by positivity
  have hmom : ∀ x, ∫⁻ ω, ‖centVar P W γ Q a t T φ ν Z x ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal K := by
    intro x
    refine (lintegral_enorm_centVar_rpow_le hW hp ha ht x T (hZ x) (hlaw x) hp1 hφ).trans (le_of_eq ?_)
    rw [hK]
    conv_rhs => rw [show (2 : ℝ) ^ p * Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) *
        Real.exp ((p - 1) * (d * t)) * (occKappa δ a η t T).toReal = 2 ^ p * (Ap * Real.exp (-(γ * a)) *
          Real.exp (-((p - 1) * γ * T)) * Real.exp ((p - 1) * (d * t))) * (occKappa δ a η t T).toReal by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hκ,
      ← ENNReal.ofReal_rpow_of_nonneg zero_le_two hp0.le, ENNReal.ofReal_ofNat]
  have hUm : Measurable (Function.uncurry (centVar P W γ Q a t T φ ν Z)) :=
    measurable_centVar_uncurry Q a ht γ T hφ.meas ν hZm
  have hUx : ∀ x, Measurable (centVar P W γ Q a t T φ ν Z x) := measurable_centVar Q a ht γ T hφ.meas ν hZm
  have hUp : ∀ x, MemLp (centVar P W γ Q a t T φ ν Z x) (ENNReal.ofReal p) P := by
    intro x
    refine ⟨(hUx x).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact (hmom x).trans_lt ENNReal.ofReal_lt_top
  have hUK : ∀ x, ∫ ω, |centVar P W γ Q a t T φ ν Z x ω| ^ p ∂P ≤ K := by
    intro x
    rw [integral_abs_rpow_eq_toReal hp0.le (hUx x).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK0 (hmom x)
  have hcent : ∀ x A, MeasurableSet[filt P W t] A → ∫ ω in A, centVar P W γ Q a t T φ ν Z x ω ∂P = 0 :=
    fun x A hA => setIntegral_centVar_eq_zero hW hp ha ht x T (hZ x) (hlaw x) hη hA₁ hφ hA
  have h := integral_abs_integral_rpow_le hW hp1 hp2 R t hUm
    (fun x => measurable_centVar_sup hW ht T hφ.meas ν x (hZ x)) hUp hUK hcent hwm hwc hCw
  refine h.trans ?_
  have hwp := integrable_abs_rpow_of_compact hwm hwc hCw hp0
  have h2 : ∫ x, |w x| ^ p * ∫ ω, |centVar P W γ Q a t T φ ν Z x ω| ^ p ∂P ≤ ∫ x, |w x| ^ p * K :=
    integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)) (hwp.mul_const K)
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_left (hUK x) (Real.rpow_nonneg (abs_nonneg _) _))
  have hsc : 0 ≤ spatialConst d p R := by
    unfold spatialConst vbeConst; positivity
  calc spatialConst d p R * Real.exp (-(d * (p - 1) * t)) *
        ∫ x, |w x| ^ p * ∫ ω, |centVar P W γ Q a t T φ ν Z x ω| ^ p ∂P
      ≤ spatialConst d p R * Real.exp (-(d * (p - 1) * t)) * ∫ x, |w x| ^ p * K := by gcongr
    _ = spatialConst d p R * (∫ x, |w x| ^ p) *
        (2 ^ p * Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) * (occKappa δ a η t T).toReal) := by
        rw [integral_mul_const, hK]
        have e : Real.exp (-(d * (p - 1) * t)) * Real.exp ((p - 1) * (d * t)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc spatialConst d p R * Real.exp (-(d * (p - 1) * t)) * ((∫ x, |w x| ^ p) *
              (2 ^ p * Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) * Real.exp ((p - 1) * (d * t)) *
                (occKappa δ a η t T).toReal))
            = spatialConst d p R * (∫ x, |w x| ^ p) * (2 ^ p * Ap * Real.exp (-(γ * a)) *
                Real.exp (-((p - 1) * γ * T)) * (occKappa δ a η t T).toReal) *
                (Real.exp (-(d * (p - 1) * t)) * Real.exp ((p - 1) * (d * t))) := by ring
          _ = _ := by rw [e, mul_one]

/-! ## The time sum `Σ_n κ_n(T)^{1/p}` -/

/-- `κ_t(T) ≤ e^{η₁(T−a) − η₁δt/2}` for `0 ≤ η₁ ≤ min(η, δ)` (Gaussian moment generating function). -/
theorem occKappa_le_exp {δ a η η₁ : ℝ} (hη₁ : 0 ≤ η₁) (hη₁η : η₁ ≤ η) (hη₁δ : η₁ ≤ δ) {t : ℝ} (ht : 0 ≤ t)
    (T : ℝ) : occKappa δ a η t T ≤ ENNReal.ofReal (Real.exp (η₁ * (T - a) - η₁ * δ * t / 2)) := by
  have hpt : ∀ z, ENNReal.ofReal (Real.exp (-(η * |z - T|))) ≤
      ENNReal.ofReal (Real.exp (η₁ * T)) * ENNReal.ofReal (Real.exp (-η₁ * z)) := by
    intro z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : z - T ≤ |z - T| := le_abs_self _
    nlinarith [abs_nonneg (z - T)]
  refine (driftExp_mono δ a t hpt).trans ?_
  rw [driftExp_const_mul δ a t _ (g := fun z => ENNReal.ofReal (Real.exp (-η₁ * z)))
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal,
    driftExp_exp δ a ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  nlinarith [mul_nonneg hη₁ ht, mul_nonneg (mul_nonneg hη₁ hη₁) ht, mul_le_mul_of_nonneg_right hη₁δ
    (mul_nonneg hη₁ ht)]

/-- The constant `C_Σ = 2/(δℓ) + 1 + (1 − e^{−λℓ})⁻¹`, `λ = η₁δ/(2p)`, `η₁ = min(η, δ)`. -/
def sumConst (δ ℓ η p : ℝ) : ℝ :=
  2 / (δ * ℓ) + 1 + (1 - Real.exp (-(min η δ * δ / (2 * p) * ℓ)))⁻¹

theorem sumConst_nonneg {δ ℓ η p : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hη : 0 < η) (hp : 0 < p) :
    0 ≤ sumConst δ ℓ η p := by
  have h1 : Real.exp (-(min η δ * δ / (2 * p) * ℓ)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    have := lt_min hη hδ
    positivity
  have h2 : 0 ≤ (1 - Real.exp (-(min η δ * δ / (2 * p) * ℓ)))⁻¹ := inv_nonneg.2 (by linarith)
  unfold sumConst; positivity

/-- **The time sum** (blueprint S5–S6, **[CHANGED]**): for `T ≥ 0`, `Σ_n κ_{t_n}(T)^{1/p} ≤ C_Σ (1 + T)`. -/
theorem summable_and_tsum_occKappa_rpow_le {δ ℓ t₀ η p a : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) (hη : 0 < η)
    (hp : 0 < p) (ha : 0 < a) {T : ℝ} (hT : 0 ≤ T) :
    Summable (fun n : ℕ => (occKappa δ a η (t₀ + n * ℓ) T).toReal ^ (1 / p)) ∧
      ∑' n : ℕ, (occKappa δ a η (t₀ + n * ℓ) T).toReal ^ (1 / p) ≤ sumConst δ ℓ η p * (1 + T) := by
  set η₁ := min η δ with hη₁
  have hη₁0 : 0 < η₁ := lt_min hη hδ
  set lam := η₁ * δ / (2 * p) with hlam
  have hlam0 : 0 < lam := by positivity
  set β : ℕ → ℝ := fun n => (occKappa δ a η (t₀ + n * ℓ) T).toReal ^ (1 / p) with hβ
  have hβ0 : ∀ n, 0 ≤ β n := fun n => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hβ1 : ∀ n, β n ≤ 1 := fun n => Real.rpow_le_one ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact occKappa_le_one _ _ _ _ _ hη.le))
    (by positivity)
  have hβe : ∀ n : ℕ, β n ≤ Real.exp (η₁ / p * T - lam * (t₀ + n * ℓ)) := by
    intro n
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    have h1 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (occKappa_le_exp hη₁0.le (min_le_left _ _) (min_le_right _ _) htn T (a := a))
    calc β n ≤ Real.exp (η₁ * (T - a) - η₁ * δ * (t₀ + n * ℓ) / 2) ^ (1 / p) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (by positivity)
      _ = Real.exp ((η₁ * (T - a) - η₁ * δ * (t₀ + n * ℓ) / 2) * (1 / p)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (η₁ / p * T - lam * (t₀ + n * ℓ)) := by
          rw [Real.exp_le_exp, hlam]
          have : η₁ * a * (1 / p) ≥ 0 := by positivity
          field_simp
          nlinarith [mul_pos hη₁0 ha]
  -- the split index
  set N₀ : ℕ := ⌈2 * T / (δ * ℓ)⌉₊ with hN₀
  have hN₀le : (N₀ : ℝ) ≤ 2 * T / (δ * ℓ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hN₀ge : 2 * T / (δ * ℓ) ≤ N₀ := Nat.le_ceil _
  have hq0 : 0 ≤ Real.exp (-(lam * ℓ)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(lam * ℓ)) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have htail : ∀ k : ℕ, β (k + N₀) ≤ Real.exp (-(lam * ℓ)) ^ k := by
    intro k
    refine (hβe (k + N₀)).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have h1 : η₁ / p * T ≤ lam * (N₀ * ℓ) := by
      rw [hlam]
      have h2 : 2 * T ≤ N₀ * (δ * ℓ) := by rwa [div_le_iff₀ (by positivity)] at hN₀ge
      have h3 : η₁ / p * T = η₁ / (2 * p) * (2 * T) := by field_simp
      rw [h3]
      calc η₁ / (2 * p) * (2 * T) ≤ η₁ / (2 * p) * (N₀ * (δ * ℓ)) := by gcongr
        _ = η₁ * δ / (2 * p) * (N₀ * ℓ) := by field_simp
    nlinarith [mul_nonneg hlam0.le ht₀, mul_nonneg (mul_nonneg hlam0.le (Nat.cast_nonneg k)) hℓ.le]
  have hsumm_tail : Summable fun k : ℕ => β (k + N₀) :=
    Summable.of_nonneg_of_le (fun k => hβ0 _) htail (summable_geometric_of_lt_one hq0 hq1)
  have hsumm : Summable β := (summable_nat_add_iff N₀).1 hsumm_tail
  refine ⟨hsumm, ?_⟩
  rw [← hsumm.sum_add_tsum_nat_add N₀]
  have hA : ∑ i ∈ Finset.range N₀, β i ≤ N₀ := by
    calc ∑ i ∈ Finset.range N₀, β i ≤ ∑ _i ∈ Finset.range N₀, (1 : ℝ) := Finset.sum_le_sum fun i _ => hβ1 i
      _ = N₀ := by simp
  have hB : ∑' k : ℕ, β (k + N₀) ≤ (1 - Real.exp (-(lam * ℓ)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0 hq1]
    exact hsumm_tail.tsum_le_tsum htail (summable_geometric_of_lt_one hq0 hq1)
  have hC : 0 ≤ (1 - Real.exp (-(lam * ℓ)))⁻¹ := inv_nonneg.2 (by linarith)
  calc (∑ i ∈ Finset.range N₀, β i) + ∑' k : ℕ, β (k + N₀)
      ≤ (2 * T / (δ * ℓ) + 1) + (1 - Real.exp (-(lam * ℓ)))⁻¹ := add_le_add (hA.trans hN₀le) hB
    _ ≤ sumConst δ ℓ η p * (1 + T) := by
        rw [sumConst, ← hη₁]
        have e : lam * ℓ = min η δ * δ / (2 * p) * ℓ := by rw [hlam, hη₁]
        rw [← e]
        have h1 : 2 * T / (δ * ℓ) = 2 / (δ * ℓ) * T := by ring
        rw [h1]
        have h2 : 0 ≤ 2 / (δ * ℓ) := by positivity
        nlinarith [mul_nonneg hC hT, mul_nonneg h2 hT]

/-! ## Assembly: Minkowski over the generations -/

/-- Jensen for the spatial integral: `E|∫ w U|^p ≤ ‖w‖₁^{p−1} ∫ |w(x)| E|U_x|^p dx` (`p > 1`). -/
theorem lintegral_enorm_integral_rpow_le [SFinite P] {p : ℝ} (hp : 1 < p) {w : Rd d → ℝ} (hwm : Measurable w)
    {U : Rd d → Ω → ℝ} (hUm : Measurable (Function.uncurry U)) :
    ∫⁻ ω, ‖∫ x, w x * U x ω‖ₑ ^ p ∂P ≤
      (∫⁻ x, ‖w x‖ₑ) ^ (p - 1) * ∫⁻ x, ‖w x‖ₑ * ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  set μw : Measure (Rd d) := volume.withDensity fun x => ‖w x‖ₑ with hμw
  have hpt : ∀ ω, ‖∫ x, w x * U x ω‖ₑ ^ p ≤ (∫⁻ x, ‖w x‖ₑ) ^ (p - 1) * ∫⁻ x, ‖w x‖ₑ * ‖U x ω‖ₑ ^ p := by
    intro ω
    have hUω : Measurable fun x => U x ω := hUm.comp (measurable_id.prodMk measurable_const)
    have h1 : ‖∫ x, w x * U x ω‖ₑ ≤ ∫⁻ x, ‖U x ω‖ₑ ∂μw := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      rw [hμw, lintegral_withDensity_eq_lintegral_mul _ hwm.enorm hUω.enorm]
      simp only [enorm_mul, Pi.mul_apply]
    have h2 := lintegral_rpow_le hp (μ := μw) hUω.enorm.aemeasurable
    rw [hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_withDensity_eq_lintegral_mul _ hwm.enorm (hUω.enorm.pow_const p)] at h2
    calc ‖∫ x, w x * U x ω‖ₑ ^ p ≤ (∫⁻ x, ‖U x ω‖ₑ ∂μw) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
      _ ≤ _ := h2
      _ = _ := by simp only [Pi.mul_apply]
  calc ∫⁻ ω, ‖∫ x, w x * U x ω‖ₑ ^ p ∂P
      ≤ ∫⁻ ω, (∫⁻ x, ‖w x‖ₑ) ^ (p - 1) * (∫⁻ x, ‖w x‖ₑ * ‖U x ω‖ₑ ^ p) ∂P := lintegral_mono hpt
    _ = (∫⁻ x, ‖w x‖ₑ) ^ (p - 1) * ∫⁻ ω, (∫⁻ x, ‖w x‖ₑ * ‖U x ω‖ₑ ^ p) ∂P := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_left' (μ := (volume : Measure (Rd d)))
          (f := fun q : Rd d × Ω => ‖w q.1‖ₑ * ‖U q.1 q.2‖ₑ ^ p)
          ((hwm.comp measurable_fst).enorm.mul (hUm.enorm.pow_const p))
    _ = (∫⁻ x, ‖w x‖ₑ) ^ (p - 1) * ∫⁻ x, ‖w x‖ₑ * ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P := by
        congr 1
        have hm2 : AEMeasurable (Function.uncurry fun (ω : Ω) (x : Rd d) => ‖w x‖ₑ * ‖U x ω‖ₑ ^ p) (P.prod volume) :=
          ((hwm.comp measurable_snd).enorm.mul ((hUm.comp measurable_swap).enorm.pow_const p)).aemeasurable
        rw [lintegral_lintegral_swap hm2]
        refine lintegral_congr fun x => ?_
        exact lintegral_const_mul _ ((hUm.comp measurable_prodMk_left).enorm.pow_const p)

/-- The constant of S6: `C(d,p,R) ‖w‖_p^p 2^p e^{−γa} C_Σ^p`. -/
def centConst (d : ℕ) (γ δ a ℓ η p R wp : ℝ) : ℝ :=
  spatialConst d p R * wp * 2 ^ p * Real.exp (-(γ * a)) * sumConst δ ℓ η p ^ p

theorem integrable_of_compact {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) : Integrable w := by
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport w)]
  exact IntegrableOn.of_bound hwc.isCompact.measure_lt_top hwm.aestronglyMeasurable Cw
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCw x)

/-- **S6** (blueprint C.11.2; [MC] (11.8) and the window sum, **[CHANGED: route]**): for `T ≥ 0`,
`E|J_T − J̄_T|^p ≤ C_cent A_p (1 + T)^p e^{−(p−1)γT}`, with `J̄_T = Σ_n occ(t_n, q_T)` the occupation of the mean
characteristic. -/
theorem lintegral_enorm_occJ_sub_rpow_le (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hη : 0 < η)
    (hA₁ : 0 ≤ A₁) (hAp : 0 ≤ Ap) (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : Rd d → ℝ} (hwm : Measurable w)
    (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ ω, ‖occJ P W γ Q a t₀ ℓ T φ Z w ω - occJbar P W γ Q a t₀ ℓ T (meanChar ν φ) w ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (centConst d γ δ a ℓ η p R (∫ x, |w x| ^ p) * Ap * (1 + T) ^ p *
        Real.exp (-((p - 1) * γ * T))) := by
  have := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hν : IsProbabilityMeasure ν := (hZ.law 0 0) ▸ (Measure.isProbabilityMeasure_map_iff
    (measurable_of_wnsSigma (hZ.loc 0 0)).aemeasurable).2 inferInstance
  have hmm := measurable_meanChar ν hφ.meas
  have hmA := abs_meanChar_le hA₁ hφ
  have hwi := integrable_of_compact hwm hwc hCw
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  set m := meanChar ν φ with hmdef
  set X : ℕ → Ω → ℝ := fun n ω => ∫ x, w x * centVar P W γ Q a (t₀ + n * ℓ) T φ ν (Z n) x ω with hX
  -- (1) a.e. `J_T − J̄_T = Σ_n X_n`
  have hsum : ∀ᵐ ω ∂P, HasSum (fun n => X n ω)
      (occJ P W γ Q a t₀ ℓ T φ Z w ω - occJbar P W γ Q a t₀ ℓ T m w ω) := by
    have h1 := ae_summable_markOcc hW hp ha ht₀ hℓ hZ hη hA₁ hφ (w := fun _ => w) (fun _ => hwm)
      (B := ∫⁻ x, ‖w x‖ₑ) (fun _ => le_rfl) hwi.2.ne T
    have h2 := ae_summable_occ_qFun hW hp ha ht₀ hℓ hη hmm hmA hwm hwi (T := T)
    filter_upwards [h1, h2] with ω hω1 hω2
    obtain ⟨hint, hs1⟩ := hω1
    have hsM : Summable fun n : ℕ => markOcc P W Q a (t₀ + n * ℓ) T φ (Z n) w ω :=
      Summable.of_norm_bounded hs1 fun n => by
        rw [Real.norm_eq_abs, markOcc]; exact abs_integral_le_integral_abs
    have hsO : Summable fun n : ℕ => occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω :=
      Summable.of_norm (ENNReal.summable_toReal hω2)
    have hqb : ∀ y, |qFun γ T m y| ≤ A₁ := abs_qFun_le_const hp.γ_pos.le hη.le hmA
    have hXe : ∀ n : ℕ, X n ω = Real.exp (-(γ * T)) * markOcc P W Q a (t₀ + n * ℓ) T φ (Z n) w ω -
        occ P W Q a (t₀ + n * ℓ) (qFun γ T m) w ω := by
      intro n
      have e : ∀ x, w x * centVar P W γ Q a (t₀ + n * ℓ) T φ ν (Z n) x ω = Real.exp (-(γ * T)) *
          (w x * markVar P W Q a (t₀ + n * ℓ) T φ (Z n) x ω) - w x * stepVar P W Q a (t₀ + n * ℓ) (qFun γ T m) x ω :=
        fun x => by simp only [centVar, hmdef]; ring
      simp only [hX]
      rw [integral_congr_ae (Eventually.of_forall e), integral_sub ((hint n).const_mul _)
        (integrable_mul_stepVar Q a _ hqb hwi (ht := htn n) (measurable_qFun γ T hmm) ω), integral_const_mul]
      rfl
    simp_rw [hXe]
    exact (hsM.hasSum.mul_left _).sub hsO.hasSum
  -- (2) the moment of each generation
  set c := spatialConst d p R * (∫ x, |w x| ^ p) * (2 ^ p * Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)))
    with hc
  have hsc : 0 ≤ spatialConst d p R := by unfold spatialConst vbeConst; positivity
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∫ x, |w x| ^ p := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
    positivity
  have hUm : ∀ n : ℕ, Measurable (Function.uncurry (centVar P W γ Q a (t₀ + n * ℓ) T φ ν (Z n))) := fun n =>
    measurable_centVar_uncurry Q a (htn n) γ T hφ.meas ν (hZ.meas n)
  have hXm : ∀ n, Measurable (X n) := fun n =>
    (((hwm.comp measurable_fst).mul (hUm n)).stronglyMeasurable.integral_prod_left).measurable
  have hmom : ∀ n : ℕ, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (c * (occKappa δ a η (t₀ + n * ℓ) T).toReal) := by
    intro n
    have hκ := occKappa_ne_top δ a η (t₀ + n * ℓ) T hη.le
    have hfin : ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P < ∞ := by
      refine (lintegral_enorm_integral_rpow_le hp1 hwm (hUm n)).trans_lt ?_
      have hb : ∀ x, ∫⁻ ω, ‖centVar P W γ Q a (t₀ + n * ℓ) T φ ν (Z n) x ω‖ₑ ^ p ∂P ≤
          2 ^ p * ENNReal.ofReal (Ap * Real.exp (-(γ * a)) * Real.exp (-((p - 1) * γ * T)) *
            Real.exp ((p - 1) * (d * (t₀ + n * ℓ)))) * occKappa δ a η (t₀ + n * ℓ) T := fun x =>
        lintegral_enorm_centVar_rpow_le hW hp ha (htn n) x T (hZ.loc n x) (hZ.law n x) hp1 hφ
      refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) hwi.2.ne) ?_
      refine (lintegral_mono fun x => mul_le_mul' le_rfl (hb x)).trans_lt ?_
      rw [lintegral_mul_const _ hwm.enorm]
      exact ENNReal.mul_lt_top hwi.2 (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
        hp0.le ENNReal.ofNat_ne_top) ENNReal.ofReal_lt_top) hκ.lt_top)
    have hint : Integrable (fun ω => |X n ω| ^ p) P := by
      refine ⟨((hXm n).abs.pow_const p).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hfin
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.enorm_eq_ofReal_abs]
    rw [← ofReal_integral_abs_rpow hp0.le hint]
    refine ENNReal.ofReal_le_ofReal ((integral_abs_centOcc_rpow_le hW hp ha hp1 hp2 (htn n) T (hZ.meas n)
      (hZ.loc n) (hZ.law n) hη.le hA₁ hAp hφ hwm hwc hCw).trans (le_of_eq ?_))
    rw [hc]; ring
  -- (3) the `L^p` norm of each generation
  have hnorm : ∀ n : ℕ, eLpNorm (X n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (c ^ (1 / p) * (occKappa δ a η (t₀ + n * ℓ) T).toReal ^ (1 / p)) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← Real.mul_rpow hc0 ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc0 ENNReal.toReal_nonneg) (by positivity)]
    exact ENNReal.rpow_le_rpow (hmom n) (by positivity)
  obtain ⟨hκs, hκb⟩ := summable_and_tsum_occKappa_rpow_le hp.δ_pos hℓ ht₀ hη hp0 ha hT (a := a)
  have hS : ∑' n : ℕ, eLpNorm (X n) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (c ^ (1 / p) * (sumConst δ ℓ η p * (1 + T))) := by
    refine (ENNReal.tsum_le_tsum hnorm).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hκs.mul_left _), tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hκb (by positivity))
  -- (4) Minkowski over the generations (Fatou for the `L^p` norm)
  have hL : eLpNorm (fun ω => occJ P W γ Q a t₀ ℓ T φ Z w ω - occJbar P W γ Q a t₀ ℓ T m w ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (c ^ (1 / p) * (sumConst δ ℓ η p * (1 + T))) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (f := fun N : ℕ => ∑ n ∈ Finset.range N, X n) (u := atTop)
      (Eventually.of_forall fun N => ?_) (fun N => by
        have h := Finset.measurable_fun_sum (Finset.range N) fun n _ => hXm n
        have e : (∑ n ∈ Finset.range N, X n) = fun ω => ∑ n ∈ Finset.range N, X n ω := by ext ω; simp
        rw [e]; exact h.aestronglyMeasurable)
      ?_
    · refine (eLpNorm_sum_le (fun n _ => (hXm n).aestronglyMeasurable) (by simpa using hp1.le)).trans ?_
      exact (ENNReal.sum_le_tsum _).trans hS
    · filter_upwards [hsum] with ω hω
      simp only [Finset.sum_apply]
      exact hω.tendsto_sum_nat
  -- (5) back to the `p`-th moment
  have hEq : ∫⁻ ω, ‖occJ P W γ Q a t₀ ℓ T φ Z w ω - occJbar P W γ Q a t₀ ℓ T m w ω‖ₑ ^ p ∂P =
      eLpNorm (fun ω => occJ P W γ Q a t₀ ℓ T φ Z w ω - occJbar P W γ Q a t₀ ℓ T m w ω)
        (ENNReal.ofReal p) P ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  rw [hEq]
  refine (ENNReal.rpow_le_rpow hL hp0.le).trans (le_of_eq ?_)
  have hSig := sumConst_nonneg hp.δ_pos hℓ hη hp0
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc0, one_div, inv_mul_cancel₀ hp0.ne',
    Real.rpow_one, Real.mul_rpow hSig (by positivity), hc, centConst]
  ring

end MinkowskiContent.Occupation
