import MinkowskiContent.Killed.Drift
import MinkowskiContent.Killed.Laplace
import MinkowskiContent.Killed.Semigroup

/-!
# The harmonic function `h_δ` and the potential identity (blueprint C, nodes H and G)

Source: [MC] §10 ((10.1), (10.5)–(10.6)); blueprint `blueprint/C.md` §C.0 and §C.K, nodes **H** and **G**.

Parameters: `δ > 0`, `Q = γ + δ` and `γQ = d + γ²/2` (in the paper `Q = d/γ + γ/2`, `δ = Q - γ`), so that
`Q² - 2d = δ²`. `Y_t = y + Qt + w_t` under the Wiener law, killed when it reaches `0`.

* `integral_sinh_mul_killedDens` : `∫_0^∞ sinh(δz) p⁺_t(y,z) dz = e^{δ²t/2} sinh(δy)`;
* `integral_harmonicH_mul_killedDriftDens` (**H**, kernel form): `∫_0^∞ h_δ(z) e^{dt} p^{Q,+}_t(y,z) dz = h_δ(y)`;
* `harmonic_identity` (**H**): `e^{dt} E[h_δ(Y_t); t < τ] = h_δ(y)` for `y > 0`, `t ≥ 0`;
* `lintegral_potential_eq` (**G0** = (10.1)): `∫_0^∞ e^{dt} E[f(Y_t); t < τ] dt = ∫_0^∞ e^{Q(z-y)} R_δ(y,z) f(z) dz`;
* **G1** `exp_mul_resolventR_le` (equality `exp_mul_resolventR_eq_of_le` for `z ≥ y`), **G2** `resolventR_le`,
  **G3** `harmonicH_le_min`, `harmonicH_le_exp_half`, **G4** `two_mul_exp_mul_harmonicH`;
* the density identity of §C.0: `two_mul_exp_mul_exp_mul_harmonicH`
  (`b_γ e^{γa} e^{dt} h_δ(a + Qt - X) = e^{γX - γ²t/2}(1 - e^{-2δ(a + Qt - X)})`, `b_γ = 2δ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

open LBMHigherDim LBMHigherDim.DMS

/-! ### The `sinh` moment of the killed kernel -/

theorem integrable_sinh_mul_heatDens {t : ℝ} (ht : 0 < t) (δ y : ℝ) :
    Integrable fun z => sinh (δ * z) * heatDens t (z - y) := by
  have e : (fun z => sinh (δ * z) * heatDens t (z - y)) =
      fun z => (heatDens t (z - y) * exp (δ * z) - heatDens t (z - y) * exp ((-δ) * z)) / 2 := by
    funext z
    rw [sinh_eq, neg_mul]
    ring
  rw [e]
  exact ((integrable_heatDens_mul_exp ht δ y).sub (integrable_heatDens_mul_exp ht (-δ) y)).div_const 2

theorem integral_sinh_mul_heatDens {t : ℝ} (ht : 0 < t) (δ y : ℝ) :
    ∫ z, sinh (δ * z) * heatDens t (z - y) = exp (δ ^ 2 * t / 2) * sinh (δ * y) := by
  have e : (fun z => sinh (δ * z) * heatDens t (z - y)) =
      fun z => (heatDens t (z - y) * exp (δ * z) - heatDens t (z - y) * exp ((-δ) * z)) / 2 := by
    funext z
    rw [sinh_eq, neg_mul]
    ring
  rw [e, integral_div, integral_sub (integrable_heatDens_mul_exp ht δ y) (integrable_heatDens_mul_exp ht (-δ) y),
    integral_heatDens_mul_exp ht, integral_heatDens_mul_exp ht, sinh_eq, exp_add, exp_add]
  ring_nf

theorem sinh_mul_killedDens_eq (t δ y z : ℝ) :
    sinh (δ * z) * killedDens t y z = sinh (δ * z) * heatDens t (z - y) + sinh (δ * -z) * heatDens t (-z - y) := by
  have e : heatDens t (-z - y) = heatDens t (z + y) := by rw [← heatDens_neg]; ring_nf
  rw [e, mul_neg, sinh_neg, killedDens]
  ring

/-- `∫_0^∞ sinh(δz) p⁺_t(y,z) dz = e^{δ²t/2} sinh(δy)` (oddness of `sinh` and the Gaussian moment generating function;
blueprint C, proof of H). -/
theorem integral_sinh_mul_killedDens {t : ℝ} (ht : 0 < t) (δ y : ℝ) :
    ∫ z in Ioi (0 : ℝ), sinh (δ * z) * killedDens t y z = exp (δ ^ 2 * t / 2) * sinh (δ * y) := by
  simp_rw [sinh_mul_killedDens_eq t δ y]
  rw [integral_Ioi_add_comp_neg (F := fun z => sinh (δ * z) * heatDens t (z - y))
    (integrable_sinh_mul_heatDens ht δ y), integral_sinh_mul_heatDens ht]

theorem integrableOn_sinh_mul_killedDens {t : ℝ} (ht : 0 < t) (δ y : ℝ) :
    IntegrableOn (fun z => sinh (δ * z) * killedDens t y z) (Ioi 0) := by
  simp_rw [sinh_mul_killedDens_eq t δ y]
  exact integrableOn_Ioi_add_comp_neg (F := fun z => sinh (δ * z) * heatDens t (z - y))
    (integrable_sinh_mul_heatDens ht δ y)

/-! ### The harmonic identity H -/

theorem sq_sub_two_mul_eq {γ δ Q d : ℝ} (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2) : Q ^ 2 - 2 * d = δ ^ 2 := by
  have hd' : d = γ * Q - γ ^ 2 / 2 := by linarith
  rw [hd', hQ]
  ring

/-- `h_δ(z) e^{dt} p^{Q,+}_t(y,z) = (e^{-Qy - δ²t/2}/δ) sinh(δz) p⁺_t(y,z)`. -/
theorem harmonicH_mul_killedDriftDens_eq {γ δ Q d : ℝ} (hδ : δ ≠ 0) (hQ : Q = γ + δ) (hQd : Q ^ 2 - 2 * d = δ ^ 2)
    (t y z : ℝ) :
    harmonicH γ δ z * (exp (d * t) * killedDriftDens Q t y z) =
      exp (-(Q * y) - δ ^ 2 * t / 2) / δ * (sinh (δ * z) * killedDens t y z) := by
  rw [harmonicH_eq_sinh γ hδ, killedDriftDens, ← hQ]
  have e : exp (-(Q * z)) * (exp (d * t) * exp (Q * (z - y) - Q ^ 2 * t / 2)) = exp (-(Q * y) - δ ^ 2 * t / 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    rw [← hQd]
    ring
  calc exp (-(Q * z)) * sinh (δ * z) / δ * (exp (d * t) * (exp (Q * (z - y) - Q ^ 2 * t / 2) * killedDens t y z))
      = (exp (-(Q * z)) * (exp (d * t) * exp (Q * (z - y) - Q ^ 2 * t / 2))) / δ *
          (sinh (δ * z) * killedDens t y z) := by ring
    _ = _ := by rw [e]

theorem integrableOn_harmonicH_mul_killedDriftDens {γ δ Q d : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ)
    (hd : γ * Q = d + γ ^ 2 / 2) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    IntegrableOn (fun z => harmonicH γ δ z * (exp (d * t) * killedDriftDens Q t y z)) (Ioi 0) := by
  simp_rw [harmonicH_mul_killedDriftDens_eq hδ.ne' hQ (sq_sub_two_mul_eq hQ hd)]
  exact (integrableOn_sinh_mul_killedDens ht δ y).const_mul _

/-- **H, kernel form** (blueprint C; [MC] §10): `∫_0^∞ h_δ(z) e^{dt} p^{Q,+}_t(y,z) dz = h_δ(y)` for `t > 0` and every real
`y`, when `δ > 0`, `Q = γ + δ` and `γQ = d + γ²/2`. -/
theorem integral_harmonicH_mul_killedDriftDens {γ δ Q d : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ)
    (hd : γ * Q = d + γ ^ 2 / 2) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ z in Ioi (0 : ℝ), harmonicH γ δ z * (exp (d * t) * killedDriftDens Q t y z) = harmonicH γ δ y := by
  simp_rw [harmonicH_mul_killedDriftDens_eq hδ.ne' hQ (sq_sub_two_mul_eq hQ hd)]
  rw [integral_const_mul, integral_sinh_mul_killedDens ht, harmonicH_eq_sinh γ hδ.ne', ← hQ]
  have e : exp (-(Q * y) - δ ^ 2 * t / 2) * exp (δ ^ 2 * t / 2) = exp (-(Q * y)) := by
    rw [← exp_add]
    ring_nf
  calc exp (-(Q * y) - δ ^ 2 * t / 2) / δ * (exp (δ ^ 2 * t / 2) * sinh (δ * y))
      = exp (-(Q * y) - δ ^ 2 * t / 2) * exp (δ ^ 2 * t / 2) * sinh (δ * y) / δ := by ring
    _ = _ := by rw [e]

/-- **H** (blueprint C; [MC] §10): for `y > 0` and `t ≥ 0`, `e^{dt} E[h_δ(y + Qt + w_t); min_{u≤t}(y + Qu + w_u) > 0]
= h_δ(y)` under the Wiener law. -/
theorem harmonic_identity {γ δ Q d : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2) {y : ℝ}
    (hy : 0 < y) (t : ℝ≥0) :
    ENNReal.ofReal (exp (d * t)) *
        ∫⁻ w in survSet y Q t, ENNReal.ofReal (harmonicH γ δ (y + Q * t + w t)) ∂BouRabeeGwynne.realWienerLaw =
      ENNReal.ofReal (harmonicH γ δ y) := by
  set W := BouRabeeGwynne.realWienerLaw
  rcases eq_zero_or_pos t with ht | ht
  · -- `t = 0`
    subst ht
    have hfull : ∀ᵐ w ∂W, w ∈ survSet y Q 0 := by
      filter_upwards [ae_realWiener_zero] with w hw u hu
      have hu0 : u = 0 := nonpos_iff_eq_zero.1 hu
      subst hu0
      simp [hw, hy]
    rw [Measure.restrict_eq_self_of_ae_mem hfull]
    have h2 : ∫⁻ w, ENNReal.ofReal (harmonicH γ δ (y + Q * ((0 : ℝ≥0) : ℝ) + w 0)) ∂W =
        ∫⁻ _w, ENNReal.ofReal (harmonicH γ δ y) ∂W := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_realWiener_zero] with w hw
      simp [hw]
    rw [h2, lintegral_const, measure_univ, mul_one]
    simp
  · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have hmeas : Measurable fun z => ENNReal.ofReal (harmonicH γ δ z) := (measurable_harmonicH γ δ).ennreal_ofReal
    rw [setLIntegral_survSet_drift_eq Q y ht hmeas]
    have hint : IntegrableOn (fun z => harmonicH γ δ z * killedDriftDens Q t y z) (Ioi 0) := by
      have h : IntegrableOn (fun z => exp (-(d * t)) * (harmonicH γ δ z * (exp (d * t) * killedDriftDens Q t y z)))
          (Ioi 0) := (integrableOn_harmonicH_mul_killedDriftDens hδ hQ hd ht' y).const_mul (exp (-(d * t)))
      refine h.congr_fun (fun z _ => ?_) measurableSet_Ioi
      beta_reduce
      calc exp (-(d * t)) * (harmonicH γ δ z * (exp (d * t) * killedDriftDens Q t y z))
          = (exp (-(d * t)) * exp (d * t)) * (harmonicH γ δ z * killedDriftDens Q t y z) := by ring
        _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, one_mul]
    have hval : ∫ z in Ioi (0 : ℝ), harmonicH γ δ z * killedDriftDens Q t y z =
        exp (-(d * t)) * harmonicH γ δ y := by
      rw [← integral_harmonicH_mul_killedDriftDens hδ hQ hd ht' y, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      calc harmonicH γ δ z * killedDriftDens Q t y z
          = (exp (-(d * t)) * exp (d * t)) * (harmonicH γ δ z * killedDriftDens Q t y z) := by
            rw [← exp_add, neg_add_cancel, exp_zero, one_mul]
        _ = _ := by ring
    have hnn : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ harmonicH γ δ z * killedDriftDens Q t y z := fun z hz =>
      mul_nonneg (harmonicH_nonneg γ hδ (le_of_lt hz)) (killedDriftDens_nonneg _ _ hy.le (le_of_lt hz))
    have hl : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (harmonicH γ δ z) * ENNReal.ofReal (killedDriftDens Q t y z) =
        ENNReal.ofReal (exp (-(d * t)) * harmonicH γ δ y) := by
      rw [← hval, ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ hnn))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [ENNReal.ofReal_mul (harmonicH_nonneg γ hδ (le_of_lt hz))]
    rw [hl, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- **H, real form**: `e^{dt} ∫_{survSet} h_δ(y + Qt + w_t) dW = h_δ(y)` (Bochner integral; `y > 0`, `t ≥ 0`). -/
theorem harmonic_identity_integral {γ δ Q d : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2)
    {y : ℝ} (hy : 0 < y) (t : ℝ≥0) :
    exp (d * t) * ∫ w in survSet y Q t, harmonicH γ δ (y + Q * t + w t) ∂BouRabeeGwynne.realWienerLaw =
      harmonicH γ δ y := by
  have h := harmonic_identity hδ hQ hd hy t
  have hnn : 0 ≤ᵐ[BouRabeeGwynne.realWienerLaw.restrict (survSet y Q t)]
      fun w => harmonicH γ δ (y + Q * t + w t) := by
    filter_upwards [ae_restrict_mem (measurableSet_survSet y Q t)] with w hw
    exact harmonicH_nonneg γ hδ (pos_of_mem_survSet hw).le
  have hmeas : Measurable fun w : C(ℝ≥0, ℝ) => harmonicH γ δ (y + Q * t + w t) :=
    (measurable_harmonicH γ δ).comp (measurable_const.add (continuous_eval_const t).measurable)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (exp_pos (d * t)).le, ← ENNReal.toReal_mul, h,
    ENNReal.toReal_ofReal (harmonicH_nonneg γ hδ hy.le)]

/-! ### The potential identity G0 = (10.1) -/

/-- **G0 = (10.1)** (blueprint C; [MC] §10): for `y ≥ 0` and every Borel `f ≥ 0`,
`∫_0^∞ e^{dt} E[f(y + Qt + w_t); min_{u≤t}(y + Qu + w_u) > 0] dt = ∫_0^∞ e^{Q(z-y)} R_δ(y,z) f(z) dz`, when `δ > 0` and
`Q² - 2d = δ²`. -/
theorem lintegral_potential_eq {δ Q d : ℝ} (hδ : 0 < δ) (hQd : Q ^ 2 - 2 * d = δ ^ 2) {y : ℝ} (hy : 0 ≤ y)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (d * t)) *
        ∫⁻ w in survSet y Q t.toNNReal, f (y + Q * t + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ z in Ioi 0, ENNReal.ofReal (exp (Q * (z - y)) * resolventR δ y z) * f z := by
  have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (exp (d * t)) *
      ∫⁻ w in survSet y Q t.toNNReal, f (y + Q * t + w t.toNNReal) ∂BouRabeeGwynne.realWienerLaw =
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (exp (d * t)) * (f z * ENNReal.ofReal (killedDriftDens Q t y z)) := by
    intro t ht
    have ht0 : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
    have h := setLIntegral_survSet_drift_eq Q y ht0 hf
    rw [Real.coe_toNNReal t (le_of_lt ht)] at h
    rw [h, ← lintegral_const_mul]
    exact hf.mul ((measurable_killedDriftDens Q t y).ennreal_ofReal)
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (exp (d * p.1)) * (f p.2 * ENNReal.ofReal (killedDriftDens Q p.1 y p.2)) := by
    have hk : Measurable fun p : ℝ × ℝ => killedDriftDens Q p.1 y p.2 :=
      (measurable_killedDriftDens_uncurry Q).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (exp (d * p.1))).mul
      ((hf.comp measurable_snd).mul hk.ennreal_ofReal)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have e : ∀ t, ENNReal.ofReal (exp (d * t)) * (f z * ENNReal.ofReal (killedDriftDens Q t y z)) =
      f z * ENNReal.ofReal (exp (d * t) * killedDriftDens Q t y z) := fun t => by
    rw [ENNReal.ofReal_mul (exp_pos _).le]
    ring
  simp_rw [e]
  rw [lintegral_const_mul _ (by
      have hk : Measurable fun t => killedDriftDens Q t y z :=
        (measurable_killedDriftDens_uncurry Q).comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
      exact ((by fun_prop : Measurable fun t : ℝ => exp (d * t)).mul hk).ennreal_ofReal),
    lintegral_exp_mul_killedDriftDens hδ hQd hy (le_of_lt hz), mul_comm]

/-! ### Elementary facts G1–G4 and the density identity -/

/-- **G1, equality case**: for `y ≤ z`, `e^{Q(z-y)} R_δ(y,z) = 2 h_δ(y) e^{γz}` (`Q = γ + δ`). -/
theorem exp_mul_resolventR_eq_of_le {γ δ Q : ℝ} (hδ : δ ≠ 0) (hQ : Q = γ + δ) {y z : ℝ} (hyz : y ≤ z) :
    exp (Q * (z - y)) * resolventR δ y z = 2 * harmonicH γ δ y * exp (γ * z) := by
  rw [resolventR_eq_of_le hyz, harmonicH_eq_sinh γ hδ, ← hQ]
  have e : exp (Q * (z - y)) * exp (-(δ * z)) = exp (-(Q * y)) * exp (γ * z) := by
    rw [← exp_add, ← exp_add, hQ]
    ring_nf
  calc exp (Q * (z - y)) * (exp (-(δ * z)) * (2 * sinh (δ * y)) / δ)
      = (exp (Q * (z - y)) * exp (-(δ * z))) * (2 * sinh (δ * y)) / δ := by ring
    _ = _ := by rw [e]; ring

/-- **G1** (blueprint C): `e^{Q(z-y)} R_δ(y,z) ≤ 2 h_δ(y) e^{γz}` (`δ > 0`, `Q = γ + δ`; all real `y, z`, in
particular `y, z > 0`). -/
theorem exp_mul_resolventR_le {γ δ Q : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (y z : ℝ) :
    exp (Q * (z - y)) * resolventR δ y z ≤ 2 * harmonicH γ δ y * exp (γ * z) := by
  rcases le_total y z with hyz | hzy
  · exact (exp_mul_resolventR_eq_of_le hδ.ne' hQ hyz).le
  · -- `z ≤ y`: both sides are explicit sums of exponentials
    have hL : exp (Q * (z - y)) * resolventR δ y z =
        (exp ((γ + 2 * δ) * (z - y)) - exp (γ * z - (γ + 2 * δ) * y)) / δ := by
      rw [resolventR, abs_of_nonpos (by linarith : z - y ≤ 0), mul_div_assoc', mul_sub, ← exp_add, ← exp_add, hQ]
      ring_nf
    have hR : 2 * harmonicH γ δ y * exp (γ * z) =
        (exp (γ * (z - y)) - exp (γ * z - (γ + 2 * δ) * y)) / δ := by
      rw [harmonicH]
      field_simp
      rw [mul_sub, mul_one, sub_mul, ← exp_add, ← exp_add, ← exp_add]
      ring_nf
    rw [hL, hR]
    refine div_le_div_of_nonneg_right (sub_le_sub_right (exp_le_exp.2 ?_) _) hδ.le
    nlinarith

/-- **G2** (blueprint C): `R_δ(y,z) ≤ 2 e^{-δz} sinh(δy)/δ` (`δ > 0`; all real `y, z`). -/
theorem resolventR_le {δ : ℝ} (hδ : 0 < δ) (y z : ℝ) :
    resolventR δ y z ≤ 2 * exp (-(δ * z)) * sinh (δ * y) / δ := by
  rcases le_total y z with hyz | hzy
  · rw [resolventR_eq_of_le hyz]
    exact le_of_eq (by ring)
  · rw [resolventR, abs_of_nonpos (by linarith : z - y ≤ 0), sinh_eq]
    have e : 2 * exp (-(δ * z)) * ((exp (δ * y) - exp (-(δ * y))) / 2) =
        exp (δ * (y - z)) - exp (-(δ * (z + y))) := by
      rw [mul_comm 2, mul_assoc, mul_div_cancel₀ _ (two_ne_zero), mul_sub, ← exp_add, ← exp_add]
      ring_nf
    rw [e]
    refine div_le_div_of_nonneg_right (sub_le_sub_right (exp_le_exp.2 ?_) _) hδ.le
    nlinarith

/-- **G3** (first part): `h_δ(y) ≤ y e^{-γy}`. -/
theorem harmonicH_le_mul_exp (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    harmonicH γ δ y ≤ y * exp (-(γ * y)) := by
  rw [harmonicH, div_le_iff₀ (by positivity)]
  have h : 1 - exp (-(2 * δ * y)) ≤ 2 * δ * y := by linarith [add_one_le_exp (-(2 * δ * y))]
  nlinarith [exp_pos (-(γ * y))]

/-- **G3** (second part): `h_δ(y) ≤ e^{-γy}/(2δ)`. -/
theorem harmonicH_le_exp_div (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    harmonicH γ δ y ≤ exp (-(γ * y)) / (2 * δ) := by
  rw [harmonicH]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := exp_pos (-(2 * δ * y))
  nlinarith [exp_pos (-(γ * y))]

/-- **G3** (blueprint C): `h_δ(y) ≤ min(y, 1/(2δ)) e^{-γy}`. -/
theorem harmonicH_le_min (γ : ℝ) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    harmonicH γ δ y ≤ min y (1 / (2 * δ)) * exp (-(γ * y)) := by
  rcases le_total y (1 / (2 * δ)) with h | h
  · rw [min_eq_left h]
    exact harmonicH_le_mul_exp γ hδ y
  · rw [min_eq_right h, one_div, ← div_eq_inv_mul]
    exact harmonicH_le_exp_div γ hδ y

/-- **G3** (blueprint C): `h_δ(y) ≤ (2/γ) e^{-γy/2}` (`γ, δ > 0`). -/
theorem harmonicH_le_exp_half {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (y : ℝ) :
    harmonicH γ δ y ≤ 2 / γ * exp (-(γ * y / 2)) := by
  refine (harmonicH_le_mul_exp γ hδ y).trans ?_
  have h1 : γ * y / 2 + 1 ≤ exp (γ * y / 2) := add_one_le_exp _
  have h2 : y ≤ 2 / γ * exp (γ * y / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    nlinarith
  have e : exp (-(γ * y)) = exp (-(γ * y / 2)) * exp (-(γ * y / 2)) := by
    rw [← exp_add]
    ring_nf
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  calc y * exp (-(γ * y / 2)) ≤ 2 / γ * exp (γ * y / 2) * exp (-(γ * y / 2)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = 2 / γ := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **G4** (blueprint C; [MC] (10.6)): `b_γ e^{γa} h_δ(a) = 1 - e^{-2δa}` with `b_γ = 2δ`. -/
theorem two_mul_exp_mul_harmonicH (γ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (a : ℝ) :
    2 * δ * exp (γ * a) * harmonicH γ δ a = 1 - exp (-(2 * δ * a)) := by
  rw [harmonicH]
  field_simp
  rw [← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- **The density identity** of blueprint C §C.0: with `Y = a + Qt - X` and `γQ = d + γ²/2`,
`2δ e^{γa} e^{dt} h_δ(Y) = e^{γX - γ²t/2}(1 - e^{-2δY})` (so `dν^a_t/dA_t = (1 - e^{-2δY^a_t}) 1{t < τ_a}`). -/
theorem two_mul_exp_mul_exp_mul_harmonicH {γ δ Q d : ℝ} (hδ : δ ≠ 0) (hd : γ * Q = d + γ ^ 2 / 2) (a t X : ℝ) :
    2 * δ * exp (γ * a) * exp (d * t) * harmonicH γ δ (a + Q * t - X) =
      exp (γ * X - γ ^ 2 * t / 2) * (1 - exp (-(2 * δ * (a + Q * t - X)))) := by
  rw [harmonicH]
  have e : exp (γ * a) * exp (d * t) * exp (-(γ * (a + Q * t - X))) = exp (γ * X - γ ^ 2 * t / 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    have hd' : d = γ * Q - γ ^ 2 / 2 := by linarith
    rw [hd']
    ring
  calc 2 * δ * exp (γ * a) * exp (d * t) *
        (exp (-(γ * (a + Q * t - X))) * (1 - exp (-(2 * δ * (a + Q * t - X)))) / (2 * δ))
      = exp (γ * a) * exp (d * t) * exp (-(γ * (a + Q * t - X))) * (1 - exp (-(2 * δ * (a + Q * t - X)))) *
          ((2 * δ) / (2 * δ)) := by ring
    _ = _ := by rw [e, div_self (mul_ne_zero two_ne_zero hδ), mul_one]

end MinkowskiContent.Killed
