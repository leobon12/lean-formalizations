import MinkowskiContent.Occupation.Absolute

/-!
# The sampled potential and its comparison with `c_φ h_δ` (blueprint C.11.2, S2–S3)

Source: [MC] §11, proof of Theorem 11.2, (11.4)–(11.5); blueprint `blueprint/C.md` **C.11.2 S2, S3 (S3a, S3b, S3c)**.
Throughout `m` is a Borel function with `|m(u)| ≤ A e^{−γu − η|u|}` (the mean characteristic), `T` a threshold.

* `qFun γ T m = q_T`, `q_T(y) = 1{y > 0} e^{−γT} m(y − T)` (only values on `(0, ∞)` matter); `mConst γ ℓ m = c_m =
  (2/ℓ) ∫ e^{γu} m(u) du`;
* `potFun δ Q ℓ q = Φ`, `Φ(y) = ∫_0^∞ q(z) e^{Q(z−y)} G_{δ,ℓ}(y,z) dz` (`G_{δ,ℓ}` = MC-1a's `sampledGreenOne`), so that
  `F_T = q_T + Φ` is the potential `Σ_{k ≥ 0} P_{kℓ} q_T` of (11.4);
* `gFun = g_T = 1{y > 0}(F_T − c_m h_δ)` (bounded, Borel);
* **S3a** `abs_potFun_le`: `|Φ(y)| ≤ (4C₁/η) A h_δ(y)` (Lemma 11.1 (a), G1);
* **S3b** `abs_potFun_sub_le`: for `T ≥ 4`, `0 ≤ y ≤ T/4`: `|Φ(y) − c_m h_δ(y)| ≤ C₄ A e^{−ρT} h_δ(y)`,
  `ρ = min(η/4, c/2)`, `c` the rate of Lemma 11.1 (b) (MC-1b);
* **S3c** `abs_gFun_le`, `lintegral_exp_mul_gFun_sq_le` (`T ≥ 0`): `sup |g_T| ≤ C₅ A e^{−c₀T}`,
  `∫_0^∞ e^{γy} g_T(y)² dy ≤ C₆ A² e^{−2c₀T}`, `c₀ = min(ρ, γ/32)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MinkowskiContent.Killed (harmonicH killedDens killedDriftDens resolventR sampledGreenOne sampledGreen)
open MinkowskiContent.Chaos (IsParam)

namespace MinkowskiContent.Occupation

/-! ## Definitions -/

/-- `C₁ = 2√2 e^{δ²ℓ/2}/ℓ`, the constant of Lemma 11.1 (a). -/
def c1Const (δ ℓ : ℝ) : ℝ := 2 * √2 * Real.exp (δ ^ 2 * ℓ / 2) / ℓ

theorem c1Const_nonneg (δ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 ≤ c1Const δ ℓ := by unfold c1Const; positivity

/-- `q_T(y) = 1{y > 0} e^{−γT} m(y − T)`. -/
def qFun (γ T : ℝ) (m : ℝ → ℝ) (y : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun y => Real.exp (-(γ * T)) * m (y - T)) y

/-- The sampled potential `Φ(y) = ∫_0^∞ q(z) e^{Q(z−y)} G_{δ,ℓ}(y,z) dz` (`= Σ_{k ≥ 1} (P_{kℓ} q)(y)`). -/
def potFun (δ Q ℓ : ℝ) (q : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Ioi 0, q z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z)

/-- `c_m = (2/ℓ) ∫ e^{γu} m(u) du` (for `m = meanChar ν φ` this is `charConst γ ℓ ν φ = c_φ`). -/
def mConst (γ ℓ : ℝ) (m : ℝ → ℝ) : ℝ := 2 / ℓ * ∫ u, Real.exp (γ * u) * m u

/-- `g_T = 1{y > 0}(q_T + Φ − c_m h_δ)`, the bounded version of `F_T − c_φ h_δ`. -/
def gFun (γ δ Q ℓ T : ℝ) (m : ℝ → ℝ) (y : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator
    (fun y => qFun γ T m y + potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y) y

theorem charConst_eq_mConst {𝒵 : Type*} [MeasurableSpace 𝒵] (γ ℓ : ℝ) (ν : Measure 𝒵) (φ : ℝ → 𝒵 → ℝ) :
    charConst γ ℓ ν φ = mConst γ ℓ (meanChar ν φ) := rfl

/-! ## The source `q_T` -/

theorem nonneg_of_envelope {γ η A : ℝ} {m : ℝ → ℝ} (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) :
    0 ≤ A := by
  have h := (abs_nonneg _).trans (hmA 0)
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

theorem qFun_of_nonpos (γ T : ℝ) (m : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) : qFun γ T m y = 0 := by
  simp [qFun, not_lt.2 hy]

theorem qFun_of_pos (γ T : ℝ) (m : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    qFun γ T m y = Real.exp (-(γ * T)) * m (y - T) := by
  simp [qFun, hy]

theorem measurable_qFun (γ T : ℝ) {m : ℝ → ℝ} (hm : Measurable m) : Measurable (qFun γ T m) :=
  (measurable_const.mul (hm.comp (measurable_id.sub_const T))).indicator measurableSet_Ioi

/-- `|q_T(y)| ≤ A e^{−γy − η|y − T|}`. -/
theorem abs_qFun_le {γ η A T : ℝ} {m : ℝ → ℝ} (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (y : ℝ) :
    |qFun γ T m y| ≤ A * Real.exp (-(γ * y) - η * |y - T|) := by
  have hA := nonneg_of_envelope hmA
  rcases le_or_gt y 0 with hy | hy
  · rw [qFun_of_nonpos γ T m hy, abs_zero]; positivity
  · rw [qFun_of_pos γ T m hy, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(γ * T)) * |m (y - T)| ≤ Real.exp (-(γ * T)) * (A * Real.exp (-(γ * (y - T)) - η * |y - T|)) :=
          mul_le_mul_of_nonneg_left (hmA _) (Real.exp_pos _).le
      _ = A * Real.exp (-(γ * y) - η * |y - T|) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- `e^{γy} |q_T(y)| ≤ A e^{−η|y − T|}`. -/
theorem exp_mul_abs_qFun_le {γ η A T : ℝ} {m : ℝ → ℝ} (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    (y : ℝ) : Real.exp (γ * y) * |qFun γ T m y| ≤ A * Real.exp (-(η * |y - T|)) := by
  calc Real.exp (γ * y) * |qFun γ T m y| ≤ Real.exp (γ * y) * (A * Real.exp (-(γ * y) - η * |y - T|)) :=
        mul_le_mul_of_nonneg_left (abs_qFun_le hmA y) (Real.exp_pos _).le
    _ = A * Real.exp (-(η * |y - T|)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- `|q_T| ≤ A` on `ℝ` (`γ ≥ 0`). -/
theorem abs_qFun_le_const {γ η A T : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η) {m : ℝ → ℝ}
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (y : ℝ) : |qFun γ T m y| ≤ A := by
  have hA := nonneg_of_envelope hmA
  rcases le_or_gt y 0 with hy | hy
  · rw [qFun_of_nonpos γ T m hy, abs_zero]; exact hA
  · refine (abs_qFun_le hmA y).trans (mul_le_of_le_one_right hA ?_)
    rw [Real.exp_le_one_iff]
    nlinarith [abs_nonneg (y - T), mul_nonneg hη (abs_nonneg (y - T))]

/-! ## The sampled Green kernel -/

theorem measurable_sampledGreenOne_uncurry (δ ℓ : ℝ) :
    Measurable fun p : ℝ × ℝ => sampledGreenOne δ ℓ p.1 p.2 := by
  unfold sampledGreenOne
  refine Measurable.tsum fun n => measurable_const.mul ?_
  exact MinkowskiContent.Killed.measurable_killedDens_uncurry.comp
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))

theorem sampledGreenOne_nonneg (δ ℓ : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ sampledGreenOne δ ℓ y z := by
  rw [MinkowskiContent.Killed.sampledGreenOne_eq]
  exact MinkowskiContent.Killed.sampledGreen_nonneg δ ℓ ℓ hy hz

/-- `0 ≤ e^{Q(z−y)} G_{δ,ℓ}(y,z) ≤ 2C₁ h_δ(y) e^{γz}` (Lemma 11.1 (a) and G1). -/
theorem exp_mul_sampledGreenOne_le {γ δ Q ℓ : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z ≤ 2 * c1Const δ ℓ * harmonicH γ δ y * Real.exp (γ * z) := by
  calc Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z
      ≤ Real.exp (Q * (z - y)) * (c1Const δ ℓ * resolventR δ y z) :=
        mul_le_mul_of_nonneg_left (MinkowskiContent.Killed.sampledGreenOne_le hδ hℓ hy hz) (Real.exp_pos _).le
    _ = c1Const δ ℓ * (Real.exp (Q * (z - y)) * resolventR δ y z) := by ring
    _ ≤ c1Const δ ℓ * (2 * harmonicH γ δ y * Real.exp (γ * z)) :=
        mul_le_mul_of_nonneg_left (MinkowskiContent.Killed.exp_mul_resolventR_le hδ hQ y z) (c1Const_nonneg δ hℓ)
    _ = 2 * c1Const δ ℓ * harmonicH γ δ y * Real.exp (γ * z) := by ring

theorem exp_mul_sampledGreenOne_nonneg (δ Q ℓ : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z :=
  mul_nonneg (Real.exp_pos _).le (sampledGreenOne_nonneg δ ℓ hy hz)

/-! ## S3a: integrability and the first bound -/

section Potential

variable {γ δ Q ℓ η A T : ℝ} {q : ℝ → ℝ}

/-- The integrand of `Φ(y)` is dominated by `2C₁ A h_δ(y) e^{−η|z−T|}` (`y ≥ 0`). -/
theorem abs_potFun_integrand_le (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ)
    (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |q z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z)| ≤
      2 * c1Const δ ℓ * harmonicH γ δ y * (A * Real.exp (-(η * |z - T|))) := by
  rw [abs_mul, abs_of_nonneg (exp_mul_sampledGreenOne_nonneg δ Q ℓ hy hz)]
  have h1 := exp_mul_sampledGreenOne_le (γ := γ) hδ hQ hℓ hy hz
  have h0 : 0 ≤ 2 * c1Const δ ℓ * harmonicH γ δ y :=
    mul_nonneg (mul_nonneg zero_le_two (c1Const_nonneg δ hℓ)) (MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy)
  calc |q z| * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z)
      ≤ |q z| * (2 * c1Const δ ℓ * harmonicH γ δ y * Real.exp (γ * z)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 2 * c1Const δ ℓ * harmonicH γ δ y * (Real.exp (γ * z) * |q z|) := by ring
    _ ≤ 2 * c1Const δ ℓ * harmonicH γ δ y * (A * Real.exp (-(η * |z - T|))) :=
        mul_le_mul_of_nonneg_left (hq z) h0

theorem measurable_potFun_integrand (δ Q ℓ : ℝ) (hqm : Measurable q) :
    Measurable fun p : ℝ × ℝ => q p.2 * (Real.exp (Q * (p.2 - p.1)) * sampledGreenOne δ ℓ p.1 p.2) :=
  (hqm.comp measurable_snd).mul ((Real.measurable_exp.comp (measurable_const.mul
    (measurable_snd.sub measurable_fst))).mul (measurable_sampledGreenOne_uncurry δ ℓ))

theorem integrableOn_potFun_integrand (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hqm : Measurable q) (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y : ℝ}
    (hy : 0 ≤ y) :
    IntegrableOn (fun z => q z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z)) (Ioi 0) := by
  refine Integrable.mono' ((integrable_exp_neg_abs_sub hη T).const_mul (2 * c1Const δ ℓ * harmonicH γ δ y * A)
    |>.integrableOn) ((measurable_potFun_integrand δ Q ℓ hqm).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_eq_abs]
  calc _ ≤ _ := abs_potFun_integrand_le hδ hQ hℓ hq hy (le_of_lt hz)
    _ = _ := by ring

theorem measurable_potFun (δ Q ℓ : ℝ) (hqm : Measurable q) : Measurable (potFun δ Q ℓ q) :=
  ((measurable_potFun_integrand δ Q ℓ hqm).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- **S3a**: `|Φ(y)| ≤ (4C₁/η) A h_δ(y)` for `y ≥ 0`. -/
theorem abs_potFun_le (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y : ℝ} (hy : 0 ≤ y) :
    |potFun δ Q ℓ q y| ≤ 4 * c1Const δ ℓ / η * A * harmonicH γ δ y := by
  have hA : 0 ≤ A := by
    have := (mul_nonneg (Real.exp_pos (γ * 0)).le (abs_nonneg (q 0))).trans (hq 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hb : ∀ z ∈ Ioi (0 : ℝ), ‖q z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z)‖ ≤
      2 * c1Const δ ℓ * harmonicH γ δ y * A * Real.exp (-(η * |z - T|)) := fun z hz => by
    rw [Real.norm_eq_abs, mul_assoc (2 * c1Const δ ℓ * harmonicH γ δ y)]
    exact abs_potFun_integrand_le hδ hQ hℓ hq hy (le_of_lt hz)
  have hi : Integrable (fun z => 2 * c1Const δ ℓ * harmonicH γ δ y * A * Real.exp (-(η * |z - T|))) :=
    (integrable_exp_neg_abs_sub hη T).const_mul _
  calc |potFun δ Q ℓ q y| = ‖∫ z in Ioi 0, q z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z in Ioi 0, 2 * c1Const δ ℓ * harmonicH γ δ y * A * Real.exp (-(η * |z - T|)) :=
        norm_integral_le_of_norm_le hi.integrableOn ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall hb))
    _ ≤ ∫ z, 2 * c1Const δ ℓ * harmonicH γ δ y * A * Real.exp (-(η * |z - T|)) :=
        setIntegral_le_integral hi (Eventually.of_forall fun z => by
          have := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy
          have := c1Const_nonneg δ hℓ
          positivity)
    _ = 4 * c1Const δ ℓ / η * A * harmonicH γ δ y := by
        rw [integral_const_mul, integral_exp_neg_abs_sub hη T]
        field_simp
        ring

end Potential

/-! ## S3b: the comparison with `c_m h_δ` at low heights -/

/-- The rate `ρ = min(η/4, c/2)`, `c = poissonRate δ ℓ` the rate of Lemma 11.1 (b). -/
def rhoRate (δ ℓ η : ℝ) : ℝ := min (η / 4) (MinkowskiContent.Killed.poissonRate δ ℓ / 2)

/-- `C₄ = (8C₁ + 4C₂ + 8/ℓ)/η`, `C₂ = poissonConst δ ℓ` the constant of Lemma 11.1 (b). -/
def c4Const (δ ℓ η : ℝ) : ℝ := (8 * c1Const δ ℓ + 4 * MinkowskiContent.Killed.poissonConst δ ℓ + 8 / ℓ) / η

theorem rhoRate_pos {δ ℓ η : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hη : 0 < η) : 0 < rhoRate δ ℓ η :=
  lt_min (by linarith) (by linarith [MinkowskiContent.Killed.poissonRate_pos hδ hℓ])

theorem c4Const_nonneg (δ : ℝ) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) : 0 ≤ c4Const δ ℓ η := by
  have := c1Const_nonneg δ hℓ
  have := MinkowskiContent.Killed.poissonConst_nonneg δ hℓ
  unfold c4Const; positivity

/-- `e^{−η|v|} ≤ e^{−ηs/2} e^{−(η/2)|v|}` when `|v| ≥ s`. -/
theorem exp_neg_abs_le_of_le {η s v : ℝ} (hη : 0 ≤ η) (hsv : s ≤ |v|) :
    Real.exp (-(η * |v|)) ≤ Real.exp (-(η * s / 2)) * Real.exp (-(η / 2 * |v|)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- The translated tail: `∫_{[s, ∞)} f(z − T) dz = ∫_{[s − T, ∞)} f`. -/
theorem setIntegral_Ici_comp_sub (f : ℝ → ℝ) (s T : ℝ) :
    ∫ z in Ici s, f (z - T) = ∫ u in Ici (s - T), f u := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun u => (Ici (s - T)).indicator f u) T
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : s ≤ z
  · have hz' : s - T ≤ z - T := by linarith
    simp [indicator, hz, hz']
  · have hz' : ¬ s - T ≤ z - T := by intro h'; exact hz (by linarith)
    simp [indicator, hz, hz']

/-- `|e^{γu} m(u)| ≤ A e^{−η|u|}` and integrability of `u ↦ e^{γu} m(u)`. -/
theorem abs_exp_mul_le {γ η A : ℝ} {m : ℝ → ℝ} (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (u : ℝ) :
    |Real.exp (γ * u) * m u| ≤ A * Real.exp (-(η * |u|)) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (γ * u) * |m u| ≤ Real.exp (γ * u) * (A * Real.exp (-(γ * u) - η * |u|)) :=
        mul_le_mul_of_nonneg_left (hmA u) (Real.exp_pos _).le
    _ = A * Real.exp (-(η * |u|)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

theorem integrable_exp_mul {γ η A : ℝ} (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) : Integrable fun u => Real.exp (γ * u) * m u := by
  refine Integrable.mono' ((integrable_exp_neg_abs_sub hη 0).const_mul A)
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hm).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, sub_zero]; exact abs_exp_mul_le hmA u

/-- Step 1 of S3b: `∫_{(0,∞)} 1{z ≥ T/2} q_T(z) K e^{γz} dz = K ∫_{[−T/2, ∞)} e^{γu} m(u) du` (`T > 0`). -/
theorem setIntegral_indicator_qFun (γ T : ℝ) (m : ℝ → ℝ) (hT : 0 < T) (K : ℝ) :
    ∫ z in Ioi 0, (Ici (T / 2)).indicator (fun z => qFun γ T m z * (K * Real.exp (γ * z))) z =
      K * ∫ u in Ici (-(T / 2)), Real.exp (γ * u) * m u := by
  have hT2 : 0 < T / 2 := by linarith
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.2 (Ici_subset_Ioi.2 hT2)]
  have e1 : ∫ z in Ici (T / 2), qFun γ T m z * (K * Real.exp (γ * z)) =
      ∫ z in Ici (T / 2), K * (Real.exp (γ * (z - T)) * m (z - T)) := by
    refine setIntegral_congr_fun measurableSet_Ici fun z hz => ?_
    rw [qFun_of_pos γ T m (lt_of_lt_of_le hT2 hz), show γ * (z - T) = γ * z + -(γ * T) by ring, Real.exp_add]
    ring
  rw [e1, integral_const_mul, setIntegral_Ici_comp_sub (fun u => Real.exp (γ * u) * m u) (T / 2) T,
    show T / 2 - T = -(T / 2) by ring]

/-- Step 2 of S3b: `c_m = (2/ℓ)(∫_{[s,∞)} e^{γu} m + ∫_{(−∞,s)} e^{γu} m)`. -/
theorem mConst_eq_add (γ ℓ : ℝ) {m : ℝ → ℝ} (hgi : Integrable fun u => Real.exp (γ * u) * m u) (s : ℝ) :
    mConst γ ℓ m = 2 / ℓ * ((∫ u in Ici s, Real.exp (γ * u) * m u) + ∫ u in Iio s, Real.exp (γ * u) * m u) := by
  rw [← compl_Ici, integral_add_compl measurableSet_Ici hgi, mConst]

/-- Step 6 of S3b: `|∫_{(−∞,−T/2)} e^{γu} m(u) du| ≤ A e^{−ηT/4}·4/η`. -/
theorem abs_setIntegral_Iio_le {γ η A : ℝ} (hη : 0 < η) {m : ℝ → ℝ}
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) :
    |∫ u in Iio (-(T / 2)), Real.exp (γ * u) * m u| ≤ A * Real.exp (-(η * T / 4)) * (4 / η) := by
  have hA := nonneg_of_envelope hmA
  have hb : ∀ u ∈ Iio (-(T / 2)), ‖Real.exp (γ * u) * m u‖ ≤
      A * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |u - 0|)) := by
    intro u hu
    rw [Real.norm_eq_abs, sub_zero]
    have hu' : T / 2 ≤ |u| := le_trans (by linarith [mem_Iio.1 hu]) (neg_le_abs u)
    have h2 : Real.exp (-(η * |u|)) ≤ Real.exp (-(η * (T / 2) / 2)) * Real.exp (-(η / 2 * |u|)) :=
      exp_neg_abs_le_of_le hη.le hu'
    rw [show η * (T / 2) / 2 = η * T / 4 by ring] at h2
    calc |Real.exp (γ * u) * m u| ≤ A * Real.exp (-(η * |u|)) := abs_exp_mul_le hmA u
      _ ≤ A * (Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |u|))) := mul_le_mul_of_nonneg_left h2 hA
      _ = A * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |u|)) := by ring
  have hi : Integrable fun u => A * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |u - 0|)) :=
    (integrable_exp_neg_abs_sub (by linarith : 0 < η / 2) 0).const_mul _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.integrableOn ((ae_restrict_iff' measurableSet_Iio).2
    (Eventually.of_forall hb))).trans ((setIntegral_le_integral hi (Eventually.of_forall fun u => by
      positivity)).trans (le_of_eq ?_))
  rw [integral_const_mul, integral_exp_neg_abs_sub (by linarith : 0 < η / 2) 0]
  field_simp
  ring

/-- The majorant of S3b: `2A h (C₁ e^{−ηT/4} e^{−(η/2)|z−T|} + C₂ e^{−cT/2} e^{−η|z−T|})`. -/
def s3bMaj (δ ℓ η A h T z : ℝ) : ℝ :=
  2 * A * h * (c1Const δ ℓ * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |z - T|)) +
    MinkowskiContent.Killed.poissonConst δ ℓ * Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) *
      Real.exp (-(η * |z - T|)))

/-- Step 4 of S3b (the pointwise bound): for `T ≥ 4`, `0 ≤ y ≤ T/4`, `z > 0`,
`|q(z) e^{Q(z−y)} G(y,z) − 1{z ≥ T/2} q(z) (2/ℓ) h_δ(y) e^{γz}| ≤ s3bMaj` (Lemma 11.1 (a) for `z < T/2`, Lemma 11.1 (b)
and G1 with equality for `z ≥ T/2`). -/
theorem abs_potFun_integrand_sub_le {γ δ Q ℓ η A T : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ)
    (hη : 0 < η) {q : ℝ → ℝ} (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) (hA : 0 ≤ A)
    (hT : 4 ≤ T) {y : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T / 4) {z : ℝ} (hz : 0 < z) :
    |q z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z) -
        (Ici (T / 2)).indicator (fun z => q z * (2 / ℓ * harmonicH γ δ y * Real.exp (γ * z))) z| ≤
      s3bMaj δ ℓ η A (harmonicH γ δ y) T z := by
  set h := harmonicH γ δ y with hh
  have hh0 : 0 ≤ h := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy
  have hC₁0 : 0 ≤ c1Const δ ℓ := c1Const_nonneg δ hℓ
  have hC₂0 : 0 ≤ MinkowskiContent.Killed.poissonConst δ ℓ := MinkowskiContent.Killed.poissonConst_nonneg δ hℓ
  have hc0 : 0 < MinkowskiContent.Killed.poissonRate δ ℓ := MinkowskiContent.Killed.poissonRate_pos hδ hℓ
  have hM1 : 0 ≤ 2 * A * h * (MinkowskiContent.Killed.poissonConst δ ℓ *
      Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) * Real.exp (-(η * |z - T|))) := by positivity
  have hM2 : 0 ≤ 2 * A * h * (c1Const δ ℓ * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |z - T|))) := by
    positivity
  have hsplit : s3bMaj δ ℓ η A h T z = 2 * A * h * (c1Const δ ℓ * Real.exp (-(η * T / 4)) *
      Real.exp (-(η / 2 * |z - T|))) + 2 * A * h * (MinkowskiContent.Killed.poissonConst δ ℓ *
      Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) * Real.exp (-(η * |z - T|))) := by
    rw [s3bMaj, mul_add]
  rw [hsplit]
  by_cases hzT : z < T / 2
  · rw [indicator_of_notMem (by simpa using hzT), sub_zero]
    have h1 := abs_potFun_integrand_le hδ hQ hℓ hq hy hz.le (q := q) (A := A)
    have h2 : Real.exp (-(η * |z - T|)) ≤ Real.exp (-(η * (T / 2) / 2)) * Real.exp (-(η / 2 * |z - T|)) :=
      exp_neg_abs_le_of_le hη.le (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    rw [show η * (T / 2) / 2 = η * T / 4 by ring] at h2
    refine le_add_of_le_of_nonneg ?_ hM1
    calc |q z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z)|
        ≤ 2 * c1Const δ ℓ * h * (A * Real.exp (-(η * |z - T|))) := h1
      _ ≤ 2 * c1Const δ ℓ * h * (A * (Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |z - T|)))) := by
          gcongr
      _ = 2 * A * h * (c1Const δ ℓ * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |z - T|))) := by ring
  · rw [not_lt] at hzT
    have hyz : y ≤ z := by linarith
    have hE : q z * (2 / ℓ * h * Real.exp (γ * z)) = q z * (Real.exp (Q * (z - y)) * (ℓ⁻¹ * resolventR δ y z)) := by
      congr 1
      have := MinkowskiContent.Killed.exp_mul_resolventR_eq_of_le hδ.ne' hQ hyz (γ := γ)
      rw [show Real.exp (Q * (z - y)) * (ℓ⁻¹ * resolventR δ y z) =
        ℓ⁻¹ * (Real.exp (Q * (z - y)) * resolventR δ y z) by ring, this, hh]
      field_simp
    rw [indicator_of_mem (show z ∈ Ici (T / 2) from hzT), hE, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hP := MinkowskiContent.Killed.abs_sampledGreenOne_sub_le hδ hℓ hy (by linarith : y ≤ z / 2)
      (by linarith : (2 : ℝ) ≤ z)
    have hG1 := MinkowskiContent.Killed.exp_mul_resolventR_le hδ hQ y z (γ := γ)
    have hcz : Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * z)) ≤
        Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) := by
      rw [Real.exp_le_exp]; nlinarith
    refine le_add_of_nonneg_of_le hM2 ?_
    calc |q z| * (Real.exp (Q * (z - y)) * |sampledGreenOne δ ℓ y z - ℓ⁻¹ * resolventR δ y z|)
        ≤ |q z| * (Real.exp (Q * (z - y)) * (MinkowskiContent.Killed.poissonConst δ ℓ * resolventR δ y z *
            Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * z)))) := by gcongr
      _ = MinkowskiContent.Killed.poissonConst δ ℓ * Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * z)) *
            |q z| * (Real.exp (Q * (z - y)) * resolventR δ y z) := by ring
      _ ≤ MinkowskiContent.Killed.poissonConst δ ℓ * Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * z)) *
            |q z| * (2 * h * Real.exp (γ * z)) := by gcongr
      _ = 2 * h * MinkowskiContent.Killed.poissonConst δ ℓ *
            Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * z)) * (Real.exp (γ * z) * |q z|) := by ring
      _ ≤ 2 * h * MinkowskiContent.Killed.poissonConst δ ℓ *
            Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) * (A * Real.exp (-(η * |z - T|))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcz (by positivity)) (hq z) (by positivity) (by positivity)
      _ = 2 * A * h * (MinkowskiContent.Killed.poissonConst δ ℓ *
            Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) * Real.exp (-(η * |z - T|))) := by ring

theorem integrable_s3bMaj (δ ℓ : ℝ) {η : ℝ} (hη : 0 < η) (A h T : ℝ) : Integrable (s3bMaj δ ℓ η A h T) := by
  unfold s3bMaj
  refine Integrable.const_mul (Integrable.add ?_ ?_) _
  · exact (integrable_exp_neg_abs_sub (by linarith : 0 < η / 2) T).const_mul _
  · exact (integrable_exp_neg_abs_sub hη T).const_mul _

theorem integral_s3bMaj (δ ℓ : ℝ) {η : ℝ} (hη : 0 < η) (A h T : ℝ) :
    ∫ z, s3bMaj δ ℓ η A h T z = 2 * A * h * (c1Const δ ℓ * Real.exp (-(η * T / 4)) * (4 / η) +
      MinkowskiContent.Killed.poissonConst δ ℓ * Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) *
        (2 / η)) := by
  unfold s3bMaj
  rw [integral_const_mul, integral_add ((integrable_exp_neg_abs_sub (by linarith : 0 < η / 2) T).const_mul _)
    ((integrable_exp_neg_abs_sub hη T).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_abs_sub (by linarith : 0 < η / 2) T, integral_exp_neg_abs_sub hη T]
  congr 3
  field_simp
  ring

/-- **S3b** (blueprint C.11.2; [MC] (11.4)–(11.5)): for `T ≥ 4` and `0 ≤ y ≤ T/4`,
`|Φ(y) − c_m h_δ(y)| ≤ C₄ A e^{−ρT} h_δ(y)`. -/
theorem abs_potFun_sub_le {γ δ Q ℓ η A : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ)
    (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    {T : ℝ} (hT : 4 ≤ T) {y : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T / 4) :
    |potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y| ≤
      c4Const δ ℓ η * A * Real.exp (-(rhoRate δ ℓ η * T)) * harmonicH γ δ y := by
  have hA := nonneg_of_envelope hmA
  set h := harmonicH γ δ y with hh
  have hh0 : 0 ≤ h := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy
  have hq := exp_mul_abs_qFun_le (T := T) hmA
  have hqm := measurable_qFun γ T hm
  have hgi := integrable_exp_mul hη hm hmA (γ := γ)
  set F : ℝ → ℝ := fun z => qFun γ T m z * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z) with hF
  set E : ℝ → ℝ := (Ici (T / 2)).indicator fun z => qFun γ T m z * (2 / ℓ * h * Real.exp (γ * z)) with hE
  have hFi : IntegrableOn F (Ioi 0) := integrableOn_potFun_integrand hδ hQ hℓ hη hqm hq hy
  have hEi : Integrable E := by
    refine Integrable.mono' ((integrable_exp_neg_abs_sub hη T).const_mul (2 / ℓ * h * A))
      ((hqm.mul (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))).indicator
        measurableSet_Ici).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, hE]
    by_cases hz : z ∈ Ici (T / 2)
    · rw [indicator_of_mem hz, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ℓ * h * Real.exp (γ * z))]
      calc |qFun γ T m z| * (2 / ℓ * h * Real.exp (γ * z)) = 2 / ℓ * h * (Real.exp (γ * z) * |qFun γ T m z|) := by
            ring
        _ ≤ 2 / ℓ * h * (A * Real.exp (-(η * |z - T|))) := mul_le_mul_of_nonneg_left (hq z) (by positivity)
        _ = 2 / ℓ * h * A * Real.exp (-(η * |z - T|)) := by ring
    · rw [indicator_of_notMem hz, abs_zero]; positivity
  have hE1 : ∫ z in Ioi 0, E z = 2 / ℓ * h * ∫ u in Ici (-(T / 2)), Real.exp (γ * u) * m u :=
    setIntegral_indicator_qFun γ T m (by linarith) (2 / ℓ * h)
  have hdec : potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * h =
      (∫ z in Ioi 0, (F z - E z)) - 2 / ℓ * h * ∫ u in Iio (-(T / 2)), Real.exp (γ * u) * m u := by
    have e3 : ∫ z in Ioi 0, (F z - E z) = (∫ z in Ioi 0, F z) - ∫ z in Ioi 0, E z :=
      integral_sub hFi hEi.integrableOn
    have e4 : potFun δ Q ℓ (qFun γ T m) y = ∫ z in Ioi 0, F z := rfl
    rw [e3, hE1, mConst_eq_add γ ℓ hgi (-(T / 2)), e4]
    ring
  have hS5 : |∫ z in Ioi 0, (F z - E z)| ≤ ∫ z, s3bMaj δ ℓ η A h T z := by
    have hMi := integrable_s3bMaj δ ℓ hη A h T
    have hM0 : ∀ z, 0 ≤ s3bMaj δ ℓ η A h T z := fun z => by
      have := c1Const_nonneg δ hℓ
      have := MinkowskiContent.Killed.poissonConst_nonneg δ hℓ
      unfold s3bMaj; positivity
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hMi.integrableOn ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun z hz => ?_))).trans (setIntegral_le_integral hMi (Eventually.of_forall hM0))
    rw [Real.norm_eq_abs]
    exact abs_potFun_integrand_sub_le hδ hQ hℓ hη hq hA hT hy hyT hz
  have hS6 := abs_setIntegral_Iio_le hη hmA T (γ := γ)
  have hρ1 : Real.exp (-(η * T / 4)) ≤ Real.exp (-(rhoRate δ ℓ η * T)) := by
    rw [Real.exp_le_exp]
    have : rhoRate δ ℓ η ≤ η / 4 := min_le_left _ _
    nlinarith
  have hρ2 : Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) ≤
      Real.exp (-(rhoRate δ ℓ η * T)) := by
    rw [Real.exp_le_exp]
    have : rhoRate δ ℓ η ≤ MinkowskiContent.Killed.poissonRate δ ℓ / 2 := min_le_right _ _
    nlinarith
  have hC₁0 := c1Const_nonneg δ hℓ
  have hC₂0 := MinkowskiContent.Killed.poissonConst_nonneg δ hℓ
  refine (le_of_eq (congrArg abs hdec)).trans ?_
  calc |(∫ z in Ioi 0, (F z - E z)) - 2 / ℓ * h * ∫ u in Iio (-(T / 2)), Real.exp (γ * u) * m u|
      ≤ |∫ z in Ioi 0, (F z - E z)| + 2 / ℓ * h * |∫ u in Iio (-(T / 2)), Real.exp (γ * u) * m u| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ℓ * h)]
    _ ≤ (∫ z, s3bMaj δ ℓ η A h T z) + 2 / ℓ * h * (A * Real.exp (-(η * T / 4)) * (4 / η)) := by gcongr
    _ = A * h / η * (8 * c1Const δ ℓ * Real.exp (-(η * T / 4)) + 4 * MinkowskiContent.Killed.poissonConst δ ℓ *
          Real.exp (-(MinkowskiContent.Killed.poissonRate δ ℓ * T / 2)) + 8 / ℓ * Real.exp (-(η * T / 4))) := by
        rw [integral_s3bMaj δ ℓ hη]
        field_simp
        ring
    _ ≤ A * h / η * (8 * c1Const δ ℓ * Real.exp (-(rhoRate δ ℓ η * T)) +
          4 * MinkowskiContent.Killed.poissonConst δ ℓ * Real.exp (-(rhoRate δ ℓ η * T)) +
          8 / ℓ * Real.exp (-(rhoRate δ ℓ η * T))) := by gcongr
    _ = c4Const δ ℓ η * A * Real.exp (-(rhoRate δ ℓ η * T)) * h := by
        rw [c4Const]
        field_simp

/-! ## S3c: the bounds on `g_T` -/

/-- `C₃ = 4C₁/η + 4/(ℓη)`: `|Φ| + |c_m| h_δ ≤ C₃ A h_δ`. -/
def c3Const (δ ℓ η : ℝ) : ℝ := 4 * c1Const δ ℓ / η + 4 / (ℓ * η)

/-- `C₄' = max(C₄, C₃ e^{4ρ})`: the S3b bound for every `T`. -/
def c4Const' (δ ℓ η : ℝ) : ℝ := max (c4Const δ ℓ η) (c3Const δ ℓ η * Real.exp (4 * rhoRate δ ℓ η))

/-- The rate `c₀ = min(ρ, γ/32)`. -/
def c0Rate (γ δ ℓ η : ℝ) : ℝ := min (rhoRate δ ℓ η) (γ / 32)

/-- `C₅ = 1 + C₄'/(2δ) + 2C₃/γ`. -/
def c5Const (γ δ ℓ η : ℝ) : ℝ := 1 + c4Const' δ ℓ η / (2 * δ) + 2 * c3Const δ ℓ η / γ

/-- `C₆ = (2 + 16C₄'²/γ² + 16C₃²/γ²) · 4/γ`. -/
def c6Const (γ δ ℓ η : ℝ) : ℝ := (2 + 16 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 16 * c3Const δ ℓ η ^ 2 / γ ^ 2) * (4 / γ)

theorem c3Const_nonneg (δ : ℝ) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) : 0 ≤ c3Const δ ℓ η := by
  have := c1Const_nonneg δ hℓ
  unfold c3Const; positivity

theorem c4Const'_nonneg (δ : ℝ) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) : 0 ≤ c4Const' δ ℓ η :=
  le_max_of_le_left (c4Const_nonneg δ hℓ hη)

theorem c0Rate_pos {γ δ ℓ η : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hℓ : 0 < ℓ) (hη : 0 < η) : 0 < c0Rate γ δ ℓ η :=
  lt_min (rhoRate_pos hδ hℓ hη) (by linarith)

theorem c0Rate_le_rho (γ δ ℓ η : ℝ) : c0Rate γ δ ℓ η ≤ rhoRate δ ℓ η := min_le_left _ _

theorem c0Rate_le_gamma (γ δ ℓ η : ℝ) : c0Rate γ δ ℓ η ≤ γ / 32 := min_le_right _ _

theorem rhoRate_le_eta (δ ℓ η : ℝ) : rhoRate δ ℓ η ≤ η / 4 := min_le_left _ _

theorem c5Const_nonneg {γ δ ℓ η : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hℓ : 0 < ℓ) (hη : 0 < η) :
    0 ≤ c5Const γ δ ℓ η := by
  have := c4Const'_nonneg δ hℓ hη
  have := c3Const_nonneg δ hℓ hη
  unfold c5Const; positivity

theorem c6Const_nonneg {γ δ ℓ η : ℝ} (hγ : 0 < γ) : 0 ≤ c6Const γ δ ℓ η := by
  unfold c6Const; positivity

/-- `|c_m| ≤ 4A/(ℓη)`. -/
theorem abs_mConst_le {γ ℓ η A : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ}
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) : |mConst γ ℓ m| ≤ 4 * A / (ℓ * η) := by
  have hb : ∀ u, ‖Real.exp (γ * u) * m u‖ ≤ A * Real.exp (-(η * |u - 0|)) := fun u => by
    rw [Real.norm_eq_abs, sub_zero]; exact abs_exp_mul_le hmA u
  have h1 := norm_integral_le_of_norm_le ((integrable_exp_neg_abs_sub hη 0).const_mul A)
    (Eventually.of_forall hb)
  rw [integral_const_mul, integral_exp_neg_abs_sub hη 0, Real.norm_eq_abs] at h1
  rw [mConst, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ℓ)]
  calc 2 / ℓ * |∫ u, Real.exp (γ * u) * m u| ≤ 2 / ℓ * (A * (2 / η)) := by gcongr
    _ = 4 * A / (ℓ * η) := by field_simp; ring

/-- S3a for `q_T` and the constant: `|Φ(y)| + |c_m| h_δ(y) ≤ C₃ A h_δ(y)` (`y ≥ 0`). -/
theorem abs_potFun_add_le {γ δ Q ℓ η A T : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {y : ℝ}
    (hy : 0 ≤ y) :
    |potFun δ Q ℓ (qFun γ T m) y| + |mConst γ ℓ m| * harmonicH γ δ y ≤
      c3Const δ ℓ η * A * harmonicH γ δ y := by
  have h1 := abs_potFun_le hδ hQ hℓ hη (exp_mul_abs_qFun_le (T := T) hmA) hy (q := qFun γ T m)
  have h2 := abs_mConst_le hℓ hη hmA (γ := γ)
  have hh0 := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy
  calc |potFun δ Q ℓ (qFun γ T m) y| + |mConst γ ℓ m| * harmonicH γ δ y
      ≤ 4 * c1Const δ ℓ / η * A * harmonicH γ δ y + 4 * A / (ℓ * η) * harmonicH γ δ y := by gcongr
    _ = c3Const δ ℓ η * A * harmonicH γ δ y := by unfold c3Const; field_simp

/-- **S3b for every `T`** (with `C₄'`): `|Φ(y) − c_m h_δ(y)| ≤ C₄' A e^{−ρT} h_δ(y)` for `0 ≤ y ≤ T/4`. -/
theorem abs_potFun_sub_le' {γ δ Q ℓ η A : ℝ} (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T y : ℝ}
    (hy : 0 ≤ y) (hyT : y ≤ T / 4) :
    |potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y| ≤
      c4Const' δ ℓ η * A * Real.exp (-(rhoRate δ ℓ η * T)) * harmonicH γ δ y := by
  have hA := nonneg_of_envelope hmA
  have hh0 := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy
  rcases le_or_gt 4 T with hT | hT
  · refine (abs_potFun_sub_le hδ hQ hℓ hη hm hmA hT hy hyT).trans ?_
    gcongr
    exact le_max_left _ _
  · have h1 : |potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y| ≤
        c3Const δ ℓ η * A * harmonicH γ δ y := by
      refine (abs_sub _ _).trans ((le_of_eq ?_).trans (abs_potFun_add_le hδ hQ hℓ hη hmA hy (T := T)))
      rw [abs_mul, abs_of_nonneg hh0]
    refine h1.trans ?_
    have hρ := rhoRate_pos hδ hℓ hη
    have he : 1 ≤ Real.exp (4 * rhoRate δ ℓ η) * Real.exp (-(rhoRate δ ℓ η * T)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    have h3 := c3Const_nonneg δ hℓ hη
    calc c3Const δ ℓ η * A * harmonicH γ δ y
        ≤ c3Const δ ℓ η * A * harmonicH γ δ y * (Real.exp (4 * rhoRate δ ℓ η) * Real.exp (-(rhoRate δ ℓ η * T))) :=
          le_mul_of_one_le_right (by positivity) he
      _ = (c3Const δ ℓ η * Real.exp (4 * rhoRate δ ℓ η)) * A * Real.exp (-(rhoRate δ ℓ η * T)) *
            harmonicH γ δ y := by ring
      _ ≤ c4Const' δ ℓ η * A * Real.exp (-(rhoRate δ ℓ η * T)) * harmonicH γ δ y := by
          gcongr; exact le_max_right _ _

/-- `y² e^{−γy} ≤ (8/γ²) e^{−γy/2}` (`y ≥ 0`, `γ > 0`). -/
theorem sq_mul_exp_neg_le {γ : ℝ} (hγ : 0 < γ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 * Real.exp (-(γ * y)) ≤ 8 / γ ^ 2 * Real.exp (-(γ * y / 2)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ γ * y / 2)
  have h2 : y ^ 2 ≤ 8 / γ ^ 2 * Real.exp (γ * y / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (γ * y), mul_nonneg hγ.le hy]
  calc y ^ 2 * Real.exp (-(γ * y)) ≤ 8 / γ ^ 2 * Real.exp (γ * y / 2) * Real.exp (-(γ * y)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 8 / γ ^ 2 * Real.exp (-(γ * y / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `e^{γy} h_δ(y)² ≤ (8/γ²) e^{−γy/2}` (`y ≥ 0`). -/
theorem exp_mul_harmonicH_sq_le {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (γ * y) * harmonicH γ δ y ^ 2 ≤ 8 / γ ^ 2 * Real.exp (-(γ * y / 2)) := by
  have hh := MinkowskiContent.Killed.harmonicH_le_mul_exp γ hδ y
  have hh0 := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy
  calc Real.exp (γ * y) * harmonicH γ δ y ^ 2 ≤ Real.exp (γ * y) * (y * Real.exp (-(γ * y))) ^ 2 := by gcongr
    _ = y ^ 2 * Real.exp (-(γ * y)) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp _) (y ^ 2), mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ 8 / γ ^ 2 * Real.exp (-(γ * y / 2)) := sq_mul_exp_neg_le hγ hy

theorem gFun_of_pos (γ δ Q ℓ T : ℝ) (m : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    gFun γ δ Q ℓ T m y = qFun γ T m y + (potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y) := by
  simp only [gFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
  ring

theorem gFun_of_nonpos (γ δ Q ℓ T : ℝ) (m : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) : gFun γ δ Q ℓ T m y = 0 := by
  simp [gFun, not_lt.2 hy]

theorem measurable_gFun (γ δ Q ℓ T : ℝ) {m : ℝ → ℝ} (hm : Measurable m) : Measurable (gFun γ δ Q ℓ T m) :=
  (((measurable_qFun γ T hm).add (measurable_potFun δ Q ℓ (measurable_qFun γ T hm))).sub
    (measurable_const.mul (MinkowskiContent.Killed.measurable_harmonicH γ δ))).indicator measurableSet_Ioi

/-- **S3c, sup bound**: for `T ≥ 0`, `|g_T(y)| ≤ C₅ A e^{−c₀T}` for every `y`. -/
theorem abs_gFun_le {γ δ Q ℓ η A : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ}
    (hT : 0 ≤ T) (y : ℝ) :
    |gFun γ δ Q ℓ T m y| ≤ c5Const γ δ ℓ η * A * Real.exp (-(c0Rate γ δ ℓ η * T)) := by
  have hA := nonneg_of_envelope hmA
  have h3 := c3Const_nonneg δ hℓ hη
  have h4 := c4Const'_nonneg δ hℓ hη
  have hc0ρ := c0Rate_le_rho γ δ ℓ η
  have hc0γ := c0Rate_le_gamma γ δ ℓ η
  have hρη := rhoRate_le_eta δ ℓ η
  have hc0 := c0Rate_pos hγ hδ hℓ hη
  set E := Real.exp (-(c0Rate γ δ ℓ η * T)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  rcases le_or_gt y 0 with hy | hy
  · rw [gFun_of_nonpos γ δ Q ℓ T m hy, abs_zero]
    exact mul_nonneg (mul_nonneg (c5Const_nonneg hγ hδ hℓ hη) hA) hE0.le
  rw [gFun_of_pos γ δ Q ℓ T m hy]
  have hh0 := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy.le
  refine (abs_add_le _ _).trans ?_
  rcases le_or_gt y (T / 4) with hyT | hyT
  · -- low heights
    have hq : |qFun γ T m y| ≤ A * E := by
      refine (abs_qFun_le hmA y).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [hE, Real.exp_le_exp, abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg hγ.le hy.le, mul_nonneg hη.le hT]
    have hΦ := abs_potFun_sub_le' hδ hQ hℓ hη hm hmA hy.le hyT
    have hh : harmonicH γ δ y ≤ 1 / (2 * δ) := by
      refine (MinkowskiContent.Killed.harmonicH_le_exp_div γ hδ y).trans (div_le_div_of_nonneg_right ?_
        (by positivity))
      rw [Real.exp_le_one_iff]; nlinarith
    have hρE : Real.exp (-(rhoRate δ ℓ η * T)) ≤ E := by rw [hE, Real.exp_le_exp]; nlinarith
    calc |qFun γ T m y| + |potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y|
        ≤ A * E + c4Const' δ ℓ η * A * E * (1 / (2 * δ)) := by
          gcongr
          refine hΦ.trans ?_
          gcongr
      _ ≤ c5Const γ δ ℓ η * A * E := by
          have e : c5Const γ δ ℓ η * A * E = A * E + c4Const' δ ℓ η * A * E * (1 / (2 * δ)) +
              2 * c3Const δ ℓ η / γ * A * E := by unfold c5Const; ring
          have : 0 ≤ 2 * c3Const δ ℓ η / γ * A * E := by positivity
          linarith
  · -- high heights
    have hq : |qFun γ T m y| ≤ A * E := by
      refine (abs_qFun_le hmA y).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [hE, Real.exp_le_exp]
      nlinarith [abs_nonneg (y - T), mul_nonneg hη.le (abs_nonneg (y - T))]
    have hΦ : |potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y| ≤ c3Const δ ℓ η * A * (2 / γ * E) := by
      refine (abs_sub _ _).trans ?_
      have h1 := abs_potFun_add_le hδ hQ hℓ hη hmA hy.le (T := T)
      rw [abs_mul, abs_of_nonneg hh0]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (MinkowskiContent.Killed.harmonicH_le_exp_half hγ hδ y).trans (mul_le_mul_of_nonneg_left ?_
        (by positivity))
      rw [hE, Real.exp_le_exp]; nlinarith
    calc |qFun γ T m y| + |potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y|
        ≤ A * E + c3Const δ ℓ η * A * (2 / γ * E) := add_le_add hq hΦ
      _ ≤ c5Const γ δ ℓ η * A * E := by
          have e : c5Const γ δ ℓ η * A * E = A * E + c4Const' δ ℓ η / (2 * δ) * A * E +
              c3Const δ ℓ η * A * (2 / γ * E) := by unfold c5Const; ring
          have : 0 ≤ c4Const' δ ℓ η / (2 * δ) * A * E := by positivity
          linarith

/-- `∫_0^∞ e^{−κy} dy = 1/κ` in `[0, ∞]`. -/
theorem lintegral_Ioi_exp_neg {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(κ * y))) = ENNReal.ofReal (1 / κ) := by
  have hi : IntegrableOn (fun y : ℝ => Real.exp (-κ * y)) (Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
  have h1 := integral_exp_mul_Ioi (a := -κ) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h1
  have e : ∀ y : ℝ, Real.exp (-(κ * y)) = Real.exp (-κ * y) := fun y => by ring_nf
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => (Real.exp_pos _).le), h1]
  congr 1
  field_simp

/-- `x² ≤ b²` from `|x| ≤ b`. -/
theorem sq_le_sq_of_abs_le {x b : ℝ} (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- The source part of the pointwise bound of S3c: `e^{γy} q_T(y)² ≤ A² e^{−2c₀T} e^{−γy/4}` (`y > 0`, `T ≥ 0`). -/
theorem exp_mul_qFun_sq_le {γ δ ℓ η A : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ}
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 < y) :
    Real.exp (γ * y) * qFun γ T m y ^ 2 ≤
      A ^ 2 * (Real.exp (-(2 * c0Rate γ δ ℓ η * T)) * Real.exp (-(γ * y / 4))) := by
  have hc0ρ := c0Rate_le_rho γ δ ℓ η
  have hc0γ := c0Rate_le_gamma γ δ ℓ η
  have hρη := rhoRate_le_eta δ ℓ η
  have hc0 := c0Rate_pos hγ hδ hℓ hη
  have hqa := abs_qFun_le (T := T) hmA y
  have h1 : Real.exp (γ * y) * qFun γ T m y ^ 2 ≤ Real.exp (γ * y) * (A * Real.exp (-(γ * y) - η * |y - T|)) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hqa) (Real.exp_pos _).le
  have e1 : Real.exp (γ * y) * (A * Real.exp (-(γ * y) - η * |y - T|)) ^ 2 =
      A ^ 2 * Real.exp (-(γ * y) - 2 * η * |y - T|) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  rw [e1] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← Real.exp_add, Real.exp_le_exp]
  rcases le_or_gt y (T / 4) with hyT | hyT
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg hγ.le hy.le]
  · nlinarith [abs_nonneg (y - T), mul_nonneg hη.le (abs_nonneg (y - T))]

/-- The potential part of the pointwise bound of S3c:
`e^{γy} (Φ − c_m h_δ)(y)² ≤ 8(C₄'² + C₃²)/γ² A² e^{−2c₀T} e^{−γy/4}` (`y > 0`, `T ≥ 0`). -/
theorem exp_mul_potFun_sub_sq_le {γ δ Q ℓ η A : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ)
    (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 < y) :
    Real.exp (γ * y) * (potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y) ^ 2 ≤
      (8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 8 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
        (Real.exp (-(2 * c0Rate γ δ ℓ η * T)) * Real.exp (-(γ * y / 4))) := by
  have hA := nonneg_of_envelope hmA
  have h3 := c3Const_nonneg δ hℓ hη
  have h4 := c4Const'_nonneg δ hℓ hη
  have hc0ρ := c0Rate_le_rho γ δ ℓ η
  have hc0γ := c0Rate_le_gamma γ δ ℓ η
  have hc0 := c0Rate_pos hγ hδ hℓ hη
  set D := potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y with hD
  set E := Real.exp (-(2 * c0Rate γ δ ℓ η * T)) * Real.exp (-(γ * y / 4)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hh0 := MinkowskiContent.Killed.harmonicH_nonneg γ hδ hy.le
  have hhs := exp_mul_harmonicH_sq_le hγ hδ hy.le
  -- `D² ≤ K² h²` with `K = C₄' A e^{−ρT}` (low heights) or `K = C₃ A` (high heights)
  obtain ⟨K, hDK, hKE⟩ : ∃ K : ℝ, |D| ≤ K * harmonicH γ δ y ∧
      K ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2))) ≤
        (8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 8 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 * E := by
    rcases le_or_gt y (T / 4) with hyT | hyT
    · refine ⟨c4Const' δ ℓ η * A * Real.exp (-(rhoRate δ ℓ η * T)),
        abs_potFun_sub_le' hδ hQ hℓ hη hm hmA hy.le hyT, ?_⟩
      have hρ : Real.exp (-(rhoRate δ ℓ η * T)) ^ 2 ≤ Real.exp (-(2 * c0Rate γ δ ℓ η * T)) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith
      have hγy : Real.exp (-(γ * y / 2)) ≤ Real.exp (-(γ * y / 4)) := by
        rw [Real.exp_le_exp]; nlinarith [mul_nonneg hγ.le hy.le]
      have hc3 : 0 ≤ 8 * c3Const δ ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E := by positivity
      calc (c4Const' δ ℓ η * A * Real.exp (-(rhoRate δ ℓ η * T))) ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2)))
          = 8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 * A ^ 2 * (Real.exp (-(rhoRate δ ℓ η * T)) ^ 2 *
              Real.exp (-(γ * y / 2))) := by ring
        _ ≤ 8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E :=
            mul_le_mul_of_nonneg_left (mul_le_mul hρ hγy (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
        _ ≤ (8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 8 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 * E := by nlinarith
    · refine ⟨c3Const δ ℓ η * A, ?_, ?_⟩
      · refine (abs_sub _ _).trans ((le_of_eq ?_).trans (abs_potFun_add_le hδ hQ hℓ hη hmA hy.le (T := T)))
        rw [abs_mul, abs_of_nonneg hh0]
      · have hγy : Real.exp (-(γ * y / 2)) ≤ E := by
          rw [hE, ← Real.exp_add, Real.exp_le_exp]; nlinarith
        have hc4 : 0 ≤ 8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E := by positivity
        calc (c3Const δ ℓ η * A) ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2)))
            = 8 * c3Const δ ℓ η ^ 2 / γ ^ 2 * A ^ 2 * Real.exp (-(γ * y / 2)) := by ring
          _ ≤ 8 * c3Const δ ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E := mul_le_mul_of_nonneg_left hγy (by positivity)
          _ ≤ (8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 8 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 * E := by nlinarith
  have hD2 : D ^ 2 ≤ K ^ 2 * harmonicH γ δ y ^ 2 := by rw [← mul_pow]; exact sq_le_sq_of_abs_le hDK
  calc Real.exp (γ * y) * D ^ 2 ≤ Real.exp (γ * y) * (K ^ 2 * harmonicH γ δ y ^ 2) :=
        mul_le_mul_of_nonneg_left hD2 (Real.exp_pos _).le
    _ = K ^ 2 * (Real.exp (γ * y) * harmonicH γ δ y ^ 2) := by ring
    _ ≤ K ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2))) := mul_le_mul_of_nonneg_left hhs (sq_nonneg _)
    _ ≤ _ := hKE

/-- The pointwise weighted bound of S3c: `e^{γy} g_T(y)² ≤ K A² e^{−2c₀T} e^{−γy/4}` (`y > 0`, `T ≥ 0`). -/
theorem exp_mul_gFun_sq_le {γ δ Q ℓ η A : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hQ : Q = γ + δ) (hℓ : 0 < ℓ)
    (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 < y) :
    Real.exp (γ * y) * gFun γ δ Q ℓ T m y ^ 2 ≤
      (2 + 16 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 16 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
        Real.exp (-(2 * c0Rate γ δ ℓ η * T)) * Real.exp (-(γ * y / 4)) := by
  rw [gFun_of_pos γ δ Q ℓ T m hy]
  set q := qFun γ T m y with hq
  set D := potFun δ Q ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH γ δ y with hD
  have h1 := exp_mul_qFun_sq_le hγ hδ hℓ hη hmA hT hy
  have h2 := exp_mul_potFun_sub_sq_le hγ hδ hQ hℓ hη hm hmA hT hy
  have hsq : (q + D) ^ 2 ≤ 2 * q ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (q - D)]
  calc Real.exp (γ * y) * (q + D) ^ 2 ≤ Real.exp (γ * y) * (2 * q ^ 2 + 2 * D ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = 2 * (Real.exp (γ * y) * q ^ 2) + 2 * (Real.exp (γ * y) * D ^ 2) := by ring
    _ ≤ 2 * (A ^ 2 * (Real.exp (-(2 * c0Rate γ δ ℓ η * T)) * Real.exp (-(γ * y / 4)))) +
          2 * ((8 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 8 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
            (Real.exp (-(2 * c0Rate γ δ ℓ η * T)) * Real.exp (-(γ * y / 4)))) := by linarith
    _ = (2 + 16 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 16 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
          Real.exp (-(2 * c0Rate γ δ ℓ η * T)) * Real.exp (-(γ * y / 4)) := by ring

/-- **S3c, weighted `L²` bound** ((11.5′), blueprint C.11.2): for `T ≥ 0`,
`∫ e^{γy} g_T(y)² dy ≤ C₆ A² e^{−2c₀T}` (`[0, ∞]` form; `g_T = 0` on `(−∞, 0]`). -/
theorem lintegral_exp_mul_gFun_sq_le {γ δ Q ℓ η A : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hQ : Q = γ + δ)
    (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y) * gFun γ δ Q ℓ T m y ^ 2) ≤
      ENNReal.ofReal (c6Const γ δ ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T))) := by
  set K := (2 + 16 * c4Const' δ ℓ η ^ 2 / γ ^ 2 + 16 * c3Const δ ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
    Real.exp (-(2 * c0Rate γ δ ℓ η * T)) with hK
  have hK0 : 0 ≤ K := by
    have := c4Const'_nonneg δ hℓ hη
    have := c3Const_nonneg δ hℓ hη
    positivity
  have hpt : ∀ y, ENNReal.ofReal (Real.exp (γ * y) * gFun γ δ Q ℓ T m y ^ 2) ≤
      (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(γ / 4 * y)))) y := by
    intro y
    rcases le_or_gt y 0 with hy | hy
    · rw [gFun_of_nonpos γ δ Q ℓ T m hy]; simp
    · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), ← ENNReal.ofReal_mul hK0]
      refine ENNReal.ofReal_le_ofReal ((exp_mul_gFun_sq_le hγ hδ hQ hℓ hη hm hmA hT hy).trans (le_of_eq ?_))
      rw [hK]; congr 2; ring
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y) * gFun γ δ Q ℓ T m y ^ 2)
      ≤ ∫⁻ y, (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(γ / 4 * y)))) y :=
        lintegral_mono hpt
    _ = ENNReal.ofReal K * ENNReal.ofReal (1 / (γ / 4)) := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul (f := fun y =>
          ENNReal.ofReal (Real.exp (-(γ / 4 * y)))) _ (Real.measurable_exp.comp
          (measurable_const.mul measurable_id).neg).ennreal_ofReal, lintegral_Ioi_exp_neg (by linarith)]
    _ = ENNReal.ofReal (c6Const γ δ ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ δ ℓ η * T))) := by
        rw [← ENNReal.ofReal_mul hK0, hK, c6Const]
        congr 1
        field_simp

end MinkowskiContent.Occupation
