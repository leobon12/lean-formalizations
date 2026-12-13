import CriticalCase.Chaos.Defs
import MinkowskiContent.Filtration.Kernel

/-!
# KC-K: the critical harmonic function `h₀` under the killed semigroup (packet CH-L101, plan `planning/PACKETS-MK.md`)

Source: MK (`source/minkowski-content-2026-11-24.pdf`) §10, l. 1336–1340 and 1379–1381 at `δ = 0`, `Q = γ = β`,
`β² = 2d`. Graph node `MK:lem10.1#harmonic-invariance` (contract: for all `y > 0`, `t ≥ 0`,
`e^{dt} E_y[h₀(Y_t); t < τ] = h₀(y)`), merged packet KC-K of MK-C (plan note A19). Reuses the δ-free kernel form of the
killed semigroup (`MinkowskiContent.Filtration.killedOpR_eq_integral_kernel`, K2 (a)) and `exp_mul_killedDriftDens_eq`
at `δ = 0`; the harmonic identity reduces to the first moment `∫_0^∞ z p⁺_t(y,z) dz = y` of the killed heat kernel
(oddness, `integral_Ioi_add_comp_neg`, and the Gaussian mean).

* `harmonicH0Pos β y = h₀(max(y, 0))`: bounded by `1/β`, continuous, `= h₀` on `(0, ∞)`, `= 0` on `(-∞, 0]`;
* `integral_mul_killedDens`: `∫_0^∞ z p⁺_t(y,z) dz = y` (`t > 0`);
* **`killedOpR_harmonicH0Pos`, `killedOpR_harmonicH0`** (KC-K / node `#harmonic-invariance`): `P_r h₀ = h₀` on `(0, ∞)`;
* `killedOpR_sq_harmonicH0Pos_le`: `(P_r h₀⁺²)(a) ≤ (2πr)^{-1/2} (2a/r) K₃(β)` (the δ = 0 kernel bound behind the `L²`
  estimate of Lemma 10.1; `K₃(β) = ∫_0^∞ z³ e^{−βz} dz`);
* **`integral_mul_occ_harmonicH0_eq`, `setIntegral_occ_harmonicH0_eq`** (KC-K): F4 (H) for `h₀`,
  `E[1_A H^a_t(w)] = E[1_A H^a_s(w)]` for `A ∈ 𝓕_s`, `0 ≤ s ≤ t`, integrable Borel `w`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Filtration

open CriticalCase.Chaos (harmonicH0)
open MinkowskiContent.Filtration
open MinkowskiContent.Field (filt)
open MinkowskiContent.Killed (killedDens heatDens killedDriftDens)

/-- `h₀(max(y, 0))`: bounded, continuous, `= h₀` on `[0, ∞)`, `= 0` on `(-∞, 0]`. -/
def harmonicH0Pos (β y : ℝ) : ℝ := harmonicH0 β (max y 0)

theorem continuous_harmonicH0Pos (β : ℝ) : Continuous (harmonicH0Pos β) := by
  unfold harmonicH0Pos harmonicH0; fun_prop

theorem measurable_harmonicH0Pos (β : ℝ) : Measurable (harmonicH0Pos β) :=
  (continuous_harmonicH0Pos β).measurable

theorem harmonicH0Pos_eq {β y : ℝ} (hy : 0 < y) : harmonicH0Pos β y = harmonicH0 β y := by
  rw [harmonicH0Pos, max_eq_left hy.le]

theorem harmonicH0Pos_of_nonpos (β : ℝ) {y : ℝ} (hy : y ≤ 0) : harmonicH0Pos β y = 0 := by
  rw [harmonicH0Pos, max_eq_right hy, harmonicH0, zero_mul]

theorem harmonicH0Pos_nonneg (β y : ℝ) : 0 ≤ harmonicH0Pos β y :=
  mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

/-- `h₀⁺ ≤ 1/β`. -/
theorem harmonicH0Pos_le {β : ℝ} (hβ : 0 < β) (y : ℝ) : harmonicH0Pos β y ≤ 1 / β := by
  have hu : 0 ≤ max y 0 := le_max_right _ _
  show max y 0 * Real.exp (-(β * max y 0)) ≤ 1 / β
  rw [le_div_iff₀ hβ]
  have h1 : β * max y 0 ≤ Real.exp (β * max y 0) := by linarith [Real.add_one_le_exp (β * max y 0)]
  calc max y 0 * Real.exp (-(β * max y 0)) * β = (β * max y 0) * Real.exp (-(β * max y 0)) := by ring
    _ ≤ Real.exp (β * max y 0) * Real.exp (-(β * max y 0)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem abs_harmonicH0Pos_le {β : ℝ} (hβ : 0 < β) (y : ℝ) : |harmonicH0Pos β y| ≤ 1 / β := by
  rw [abs_of_nonneg (harmonicH0Pos_nonneg β y)]; exact harmonicH0Pos_le hβ y

/-! ## The first moment of the killed kernel: `∫_0^∞ z p⁺_t(y, z) dz = y` -/

theorem integrable_mul_heatDens {t : ℝ} (ht : 0 < t) : Integrable fun v => v * heatDens t v := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / (2 * t)) (by positivity)).const_mul (√(2 * Real.pi * t))⁻¹
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [heatDens]
  have e : -(1 / (2 * t)) * v ^ 2 = -v ^ 2 / (2 * t) := by ring
  rw [e]; ring

theorem integral_mul_heatDens (t : ℝ) : ∫ v, v * heatDens t v = 0 := by
  have h := integral_neg_eq_self (fun v : ℝ => v * heatDens t v) volume
  simp only [MinkowskiContent.Killed.heatDens_neg, neg_mul, integral_neg] at h
  linarith

theorem integrable_mul_heatDens_sub {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable fun z => z * heatDens t (z - y) := by
  have h1 : Integrable fun z => (z - y) * heatDens t (z - y) := (integrable_mul_heatDens ht).comp_sub_right y
  have h2 := (MinkowskiContent.Killed.integrable_heatDens_sub ht y).const_mul y
  refine (h1.add h2).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]; ring

theorem integral_mul_heatDens_sub {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ z, z * heatDens t (z - y) = y := by
  have h1 : Integrable fun z => (z - y) * heatDens t (z - y) := (integrable_mul_heatDens ht).comp_sub_right y
  have h2 := (MinkowskiContent.Killed.integrable_heatDens_sub ht y).const_mul y
  have e : (fun z => z * heatDens t (z - y)) = fun z => (z - y) * heatDens t (z - y) + y * heatDens t (z - y) := by
    funext z; ring
  rw [e, integral_add h1 h2, integral_const_mul, MinkowskiContent.Killed.integral_heatDens_sub ht,
    integral_sub_right_eq_self (fun v => v * heatDens t v) y, integral_mul_heatDens t]
  ring

theorem mul_killedDens_eq (t y z : ℝ) :
    z * killedDens t y z = z * heatDens t (z - y) + -z * heatDens t (-z - y) := by
  have e : heatDens t (-z - y) = heatDens t (z + y) := by
    rw [← MinkowskiContent.Killed.heatDens_neg]; ring_nf
  rw [e, killedDens]
  ring

/-- `∫_0^∞ z p⁺_t(y,z) dz = y` (`t > 0`): `z` is harmonic for Brownian motion killed at `0`. -/
theorem integral_mul_killedDens {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ z in Ioi (0 : ℝ), z * killedDens t y z = y := by
  simp_rw [mul_killedDens_eq t y]
  rw [MinkowskiContent.Killed.integral_Ioi_add_comp_neg (F := fun z => z * heatDens t (z - y))
    (integrable_mul_heatDens_sub ht y), integral_mul_heatDens_sub ht]

theorem integrableOn_mul_killedDens {t : ℝ} (ht : 0 < t) (y : ℝ) :
    IntegrableOn (fun z => z * killedDens t y z) (Ioi 0) := by
  simp_rw [mul_killedDens_eq t y]
  exact MinkowskiContent.Killed.integrableOn_Ioi_add_comp_neg (F := fun z => z * heatDens t (z - y))
    (integrable_mul_heatDens_sub ht y)

/-! ## KC-K: `P_r h₀ = h₀` on `(0, ∞)` at `δ = 0` -/

/-- At `δ = 0` (`β² = 2d`) the discounted drifted kernel is `e^{β(z−y)} p⁺_r(y,z)`. -/
theorem exp_mul_killedDriftDens_crit {β : ℝ} {d : ℕ} (hβd : β ^ 2 = 2 * d) (r y z : ℝ) :
    Real.exp (d * r) * killedDriftDens β r y z = Real.exp (β * (z - y)) * killedDens r y z := by
  have h := MinkowskiContent.Killed.exp_mul_killedDriftDens_eq (δ := 0) (Q := β) (d := (d : ℝ))
    (by rw [hβd]; ring) r y z
  rw [h]; simp

/-- **KC-K** (`P_r h₀⁺ = h₀⁺` on `(0, ∞)`, `r ≥ 0`, `β² = 2d`; MK l. 1336–1340 at δ = 0). -/
theorem killedOpR_harmonicH0Pos {β : ℝ} {d : ℕ} (hβd : β ^ 2 = 2 * d) {y : ℝ} (hy : 0 < y) {r : ℝ}
    (hr : 0 ≤ r) : killedOpR d β r (harmonicH0Pos β) y = harmonicH0Pos β y := by
  rcases hr.lt_or_eq with hr | hr
  · rw [killedOpR_eq_integral_kernel d β hy.le hr (measurable_harmonicH0Pos β)]
    have e : ∀ z ∈ Ioi (0 : ℝ), Real.exp (d * r) * killedDriftDens β r y z * harmonicH0Pos β z =
        Real.exp (-(β * y)) * (z * killedDens r y z) := by
      intro z hz
      rw [exp_mul_killedDriftDens_crit hβd, harmonicH0Pos_eq hz, harmonicH0]
      have : Real.exp (β * (z - y)) * Real.exp (-(β * z)) = Real.exp (-(β * y)) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (β * (z - y)) * killedDens r y z * (z * Real.exp (-(β * z)))
          = (Real.exp (β * (z - y)) * Real.exp (-(β * z))) * (z * killedDens r y z) := by ring
        _ = _ := by rw [this]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_mul_killedDens hr,
      harmonicH0Pos_eq hy, harmonicH0]
    ring
  · subst hr
    have hfull : ∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, w ∈ survPath y β (0 : ℝ).toNNReal := by
      filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw u hu
      have hu0 : u = 0 := by simpa using hu
      subst hu0
      simp [hw, hy]
    rw [killedOpR, Measure.restrict_eq_self_of_ae_mem hfull]
    have h2 : ∫ w, harmonicH0Pos β (y + β * 0 + w (0 : ℝ).toNNReal) ∂BouRabeeGwynne.realWienerLaw =
        ∫ _w, harmonicH0Pos β y ∂BouRabeeGwynne.realWienerLaw := by
      refine integral_congr_ae ?_
      filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw
      simp [hw]
    rw [h2, integral_const, probReal_univ, one_smul, mul_zero, Real.exp_zero, one_mul]

/-- **KC-K** for `h₀` itself (`h₀` is unbounded below, but `P_r` only sees `(0, ∞)`). -/
theorem killedOpR_harmonicH0 {β : ℝ} {d : ℕ} (hβd : β ^ 2 = 2 * d) {y : ℝ} (hy : 0 < y) {r : ℝ}
    (hr : 0 ≤ r) : killedOpR d β r (harmonicH0 β) y = harmonicH0 β y := by
  rw [killedOpR_congr_pos d β r hr (fun y hy => (harmonicH0Pos_eq (β := β) hy).symm) y,
    killedOpR_harmonicH0Pos hβd hy hr, harmonicH0Pos_eq hy]

/-! ## The kernel bound behind the `L²` estimate: `(P_r h₀⁺²)(a) ≤ C a r^{-3/2}` -/

/-- `K₃(β) = ∫_0^∞ z³ e^{−βz} dz`. -/
def cubeMoment (β : ℝ) : ℝ := ∫ z in Ioi (0 : ℝ), z ^ 3 * Real.exp (-(β * z))

theorem integrableOn_cube_mul_exp {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun z : ℝ => z ^ 3 * Real.exp (-(β * z))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1) (b := β) (by norm_num) one_pos hβ
  refine h.congr_fun (fun z hz => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem cubeMoment_nonneg (β : ℝ) : 0 ≤ cubeMoment β :=
  setIntegral_nonneg measurableSet_Ioi fun _ hz => mul_nonneg (pow_nonneg (le_of_lt hz) 3) (Real.exp_pos _).le

/-- `p⁺_r(y, z) ≤ (2πr)^{-1/2} · 2yz/r` (`r > 0`, `y, z ≥ 0`). -/
theorem killedDens_le_mul {r : ℝ} (hr : 0 < r) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    killedDens r y z ≤ (√(2 * Real.pi * r))⁻¹ * (2 * y * z / r) := by
  rw [MinkowskiContent.Killed.killedDens_eq_mul hr]
  have h1 : heatDens r (z - y) ≤ (√(2 * Real.pi * r))⁻¹ := by
    unfold heatDens
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (z - y) ^ 2 / (2 * r) := by positivity
    rw [neg_div]; linarith
  have h2 : 1 - Real.exp (-(2 * y * z / r)) ≤ 2 * y * z / r := by
    linarith [Real.add_one_le_exp (-(2 * y * z / r))]
  have h3 : 0 ≤ 1 - Real.exp (-(2 * y * z / r)) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; positivity
  exact mul_le_mul h1 h2 h3 (by positivity)

/-- **The `δ = 0` kernel bound**: `(P_r h₀⁺²)(a) ≤ (2πr)^{-1/2} (2a/r) K₃(β)` (`r > 0`, `a ≥ 0`, `β² = 2d`). -/
theorem killedOpR_sq_harmonicH0Pos_le {β : ℝ} (hβ : 0 < β) {d : ℕ} (hβd : β ^ 2 = 2 * d) {a : ℝ} (ha : 0 ≤ a)
    {r : ℝ} (hr : 0 < r) :
    killedOpR d β r (fun y => harmonicH0Pos β y ^ 2) a ≤
      (√(2 * Real.pi * r))⁻¹ * (2 * a / r) * cubeMoment β := by
  rw [killedOpR_eq_integral_kernel d β ha hr ((measurable_harmonicH0Pos β).pow_const 2), cubeMoment,
    ← integral_const_mul]
  have hpt : ∀ z ∈ Ioi (0 : ℝ), Real.exp (d * r) * killedDriftDens β r a z * harmonicH0Pos β z ^ 2 =
      Real.exp (-(β * a)) * (z ^ 2 * Real.exp (-(β * z)) * killedDens r a z) := by
    intro z hz
    rw [exp_mul_killedDriftDens_crit hβd, harmonicH0Pos_eq hz, harmonicH0]
    have : Real.exp (β * (z - a)) * Real.exp (-(β * z)) ^ 2 = Real.exp (-(β * a)) * Real.exp (-(β * z)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (β * (z - a)) * killedDens r a z * (z * Real.exp (-(β * z))) ^ 2
        = (Real.exp (β * (z - a)) * Real.exp (-(β * z)) ^ 2) * (z ^ 2 * killedDens r a z) := by ring
      _ = _ := by rw [this]; ring
  refine integral_mono_of_nonneg ?_ ((integrableOn_cube_mul_exp hβ).const_mul _) ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_)
    simp only [Pi.zero_apply]
    rw [hpt z hz]
    have := MinkowskiContent.Killed.killedDens_nonneg r ha (le_of_lt hz)
    positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_)
    have hz0 : (0 : ℝ) < z := hz
    simp only
    rw [hpt z hz]
    have hk := killedDens_le_mul hr ha hz0.le
    have hk0 := MinkowskiContent.Killed.killedDens_nonneg r ha hz0.le
    have he : Real.exp (-(β * a)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    have hA : 0 ≤ z ^ 2 * Real.exp (-(β * z)) * killedDens r a z := by positivity
    calc Real.exp (-(β * a)) * (z ^ 2 * Real.exp (-(β * z)) * killedDens r a z)
        ≤ 1 * (z ^ 2 * Real.exp (-(β * z)) * killedDens r a z) := mul_le_mul_of_nonneg_right he hA
      _ ≤ 1 * (z ^ 2 * Real.exp (-(β * z)) * ((√(2 * Real.pi * r))⁻¹ * (2 * a * z / r))) := by
          gcongr
      _ = (√(2 * Real.pi * r))⁻¹ * (2 * a / r) * (z ^ 3 * Real.exp (-(β * z))) := by ring

/-! ## KC-K at the level of the occupation (F4 (H) for `h₀`) -/

section Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem occ_harmonicH0_eq_pos (β a : ℝ) {t : ℝ} (ht : 0 ≤ t) (w : Rd d → ℝ) (ω : Ω) :
    occ P W β a t (harmonicH0 β) w ω = occ P W β a t (harmonicH0Pos β) w ω :=
  occ_congr_pos β a ht (fun _ hy => (harmonicH0Pos_eq hy).symm) w ω

/-- F4 (H) for `h₀⁺`, weighted form. -/
theorem integral_mul_occ_harmonicH0Pos_eq (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w)
    {Z : Ω → ℝ} (hZ : Measurable[filt P W s] Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * occ P W β a t (harmonicH0Pos β) w ω ∂P = ∫ ω, Z ω * occ P W β a s (harmonicH0Pos β) w ω ∂P :=
  integral_mul_occ_eq_of_harmonic hW β a hs hst (measurable_harmonicH0Pos β) (abs_harmonicH0Pos_le hβ)
    (fun _ hy => killedOpR_harmonicH0Pos hβd hy (sub_nonneg.2 hst)) hwm hw hZ hK

/-- F4 (H) for `h₀⁺` on events. -/
theorem setIntegral_occ_harmonicH0Pos_eq (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w)
    {A : Set Ω} (hA : MeasurableSet[filt P W s] A) :
    ∫ ω in A, occ P W β a t (harmonicH0Pos β) w ω ∂P = ∫ ω in A, occ P W β a s (harmonicH0Pos β) w ω ∂P :=
  setIntegral_occ_eq_of_harmonic hW β a hs hst (measurable_harmonicH0Pos β) (abs_harmonicH0Pos_le hβ)
    (fun _ hy => killedOpR_harmonicH0Pos hβd hy (sub_nonneg.2 hst)) hwm hw hA

/-- **KC-K, F4 (H) for `h₀`** (weighted form): `E[Z H^a_t(w)] = E[Z H^a_s(w)]` for bounded `𝓕_s`-measurable `Z`. -/
theorem integral_mul_occ_harmonicH0_eq (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w)
    {Z : Ω → ℝ} (hZ : Measurable[filt P W s] Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, Z ω * occ P W β a t (harmonicH0 β) w ω ∂P = ∫ ω, Z ω * occ P W β a s (harmonicH0 β) w ω ∂P := by
  simp_rw [occ_harmonicH0_eq_pos (P := P) (W := W) β a (hs.trans hst),
    occ_harmonicH0_eq_pos (P := P) (W := W) β a hs]
  exact integral_mul_occ_harmonicH0Pos_eq hW hβ hβd a hs hst hwm hw hZ hK

/-- **KC-K, F4 (H) for `h₀`** on events: `E[1_A H^a_t(w)] = E[1_A H^a_s(w)]` for `A ∈ 𝓕_s`. -/
theorem setIntegral_occ_harmonicH0_eq (hW : IsWhiteNoise P W) {β : ℝ} (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    (a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w)
    {A : Set Ω} (hA : MeasurableSet[filt P W s] A) :
    ∫ ω in A, occ P W β a t (harmonicH0 β) w ω ∂P = ∫ ω in A, occ P W β a s (harmonicH0 β) w ω ∂P := by
  simp_rw [occ_harmonicH0_eq_pos (P := P) (W := W) β a (hs.trans hst),
    occ_harmonicH0_eq_pos (P := P) (W := W) β a hs]
  exact setIntegral_occ_harmonicH0Pos_eq hW hβ hβd a hs hst hwm hw hA

end Field

end CriticalCase.MK.Filtration
