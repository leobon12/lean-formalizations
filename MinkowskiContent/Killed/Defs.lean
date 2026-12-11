import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# One-dimensional killed Brownian motion: kernels and basic facts (blueprint C, §C.0)

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §6.1, §10, §11; blueprint `blueprint/C.md` §C.0
("Gaussian kernels") and §C.K. This file is the vocabulary of the killed Brownian motion toolkit shared by parts A, B
and C (ruling K4):

* `heatDens t v` — `p_t(v) = (2πt)^{-1/2} e^{-v²/(2t)}` (junk value `0` for `t ≤ 0`); it is Mathlib's
  `gaussianPDFReal` (`gaussianPDFReal_eq_heatDens`);
* `killedDens t y z` — `p⁺_t(y,z) = p_t(z-y) - p_t(z+y)` (the transition density of Brownian motion killed at `0`,
  `Killed.Reflection`); `killedDens_eq_mul`: `p⁺_t(y,z) = p_t(z-y)(1 - e^{-2yz/t})`;
* `killedDriftDens μ t y z` — `p^{μ,+}_t(y,z) = e^{μ(z-y) - μ²t/2} p⁺_t(y,z)` (drift `μ`, `Killed.Drift`);
* `driftDens μ t y z` — the free drifted kernel `p^μ_t(y,z) = p_t(z - y - μt) = e^{μ(z-y) - μ²t/2} p_t(z-y)`;
* `resolventR δ y z` — `R_δ(y,z) = (e^{-δ|z-y|} - e^{-δ(z+y)})/δ`;
* `harmonicH γ δ y` — `h_δ(y) = e^{-γy}(1 - e^{-2δy})/(2δ) = e^{-(γ+δ)y} sinh(δy)/δ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

/-! ### The Gaussian kernel -/

/-- The Gaussian (heat) kernel `p_t(v) = (2πt)^{-1/2} e^{-v²/(2t)}` ([MC] §6.1; blueprint C §C.0). For `t ≤ 0` its value
is the junk value `0`. -/
def heatDens (t v : ℝ) : ℝ := (√(2 * π * t))⁻¹ * exp (-v ^ 2 / (2 * t))

theorem heatDens_nonneg (t v : ℝ) : 0 ≤ heatDens t v :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (exp_pos _).le

theorem heatDens_pos {t : ℝ} (ht : 0 < t) (v : ℝ) : 0 < heatDens t v :=
  mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (exp_pos _)

theorem heatDens_of_nonpos {t : ℝ} (ht : t ≤ 0) (v : ℝ) : heatDens t v = 0 := by
  have : √(2 * π * t) = 0 := Real.sqrt_eq_zero'.2 (by nlinarith [pi_pos])
  simp [heatDens, this]

theorem heatDens_neg (t v : ℝ) : heatDens t (-v) = heatDens t v := by
  simp [heatDens]

theorem heatDens_abs (t v : ℝ) : heatDens t |v| = heatDens t v := by
  simp [heatDens, sq_abs]

theorem heatDens_sub_comm (t a b : ℝ) : heatDens t (a - b) = heatDens t (b - a) := by
  rw [← neg_sub, heatDens_neg]

/-- `p_t(x - μ)` is Mathlib's Gaussian density with mean `μ` and variance `t`. -/
theorem gaussianPDFReal_eq_heatDens (μ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    gaussianPDFReal μ t.toNNReal x = heatDens t (x - μ) := by
  simp [gaussianPDFReal, heatDens, Real.coe_toNNReal _ ht]

theorem measurable_heatDens_uncurry : Measurable fun p : ℝ × ℝ => heatDens p.1 p.2 := by
  unfold heatDens
  fun_prop

theorem measurable_heatDens (t : ℝ) : Measurable (heatDens t) :=
  measurable_heatDens_uncurry.comp (measurable_const.prodMk measurable_id)

theorem continuous_heatDens (t : ℝ) : Continuous (heatDens t) := by
  unfold heatDens
  fun_prop

/-- `p_t(v)` is decreasing in `|v|`. -/
theorem heatDens_le_heatDens_of_sq_le {t a b : ℝ} (ht : 0 < t) (h : a ^ 2 ≤ b ^ 2) :
    heatDens t b ≤ heatDens t a := by
  unfold heatDens
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right h (by linarith)

/-- **Time comparison** (blueprint C, proof of Lemma 11.1 (a′)): `p_t(v) ≤ √2 p_s(v)` for `0 < t ≤ s ≤ 2t`. -/
theorem heatDens_le_sqrt_two_mul {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 2 * t) (v : ℝ) :
    heatDens t v ≤ √2 * heatDens s v := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hts
  unfold heatDens
  have h1 : (√(2 * π * t))⁻¹ ≤ √2 * (√(2 * π * s))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), inv_mul_eq_div,
      div_le_iff₀ (Real.sqrt_pos.2 (by positivity)), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have h2 : exp (-v ^ 2 / (2 * t)) ≤ exp (-v ^ 2 / (2 * s)) := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  calc (√(2 * π * t))⁻¹ * exp (-v ^ 2 / (2 * t))
      ≤ (√2 * (√(2 * π * s))⁻¹) * exp (-v ^ 2 / (2 * s)) :=
        mul_le_mul h1 h2 (exp_pos _).le (by positivity)
    _ = √2 * ((√(2 * π * s))⁻¹ * exp (-v ^ 2 / (2 * s))) := by ring

/-! ### The killed kernel `p⁺` -/

/-- The killed kernel `p⁺_t(y,z) = p_t(z-y) - p_t(z+y)` (blueprint C §C.0; the density of Brownian motion started at
`y` and killed at `0`, theorem `setLIntegral_survSet_eq` of `Killed.Reflection`). -/
def killedDens (t y z : ℝ) : ℝ := heatDens t (z - y) - heatDens t (z + y)

/-- `p_t(z+y) = p_t(z-y) e^{-2yz/t}`. -/
theorem heatDens_add_eq_mul {t : ℝ} (ht : 0 < t) (y z : ℝ) :
    heatDens t (z + y) = heatDens t (z - y) * exp (-(2 * y * z / t)) := by
  unfold heatDens
  have e : -(z + y) ^ 2 / (2 * t) = -(z - y) ^ 2 / (2 * t) + -(2 * y * z / t) := by
    field_simp
    ring
  rw [e, exp_add]
  ring

/-- **The product form** `p⁺_t(y,z) = p_t(z-y)(1 - e^{-2yz/t})` (blueprint C §C.0). -/
theorem killedDens_eq_mul {t : ℝ} (ht : 0 < t) (y z : ℝ) :
    killedDens t y z = heatDens t (z - y) * (1 - exp (-(2 * y * z / t))) := by
  rw [killedDens, heatDens_add_eq_mul ht]
  ring

theorem killedDens_of_nonpos {t : ℝ} (ht : t ≤ 0) (y z : ℝ) : killedDens t y z = 0 := by
  simp [killedDens, heatDens_of_nonpos ht]

theorem killedDens_symm (t y z : ℝ) : killedDens t y z = killedDens t z y := by
  rw [killedDens, killedDens, heatDens_sub_comm, add_comm]

theorem killedDens_nonneg (t : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ killedDens t y z := by
  rcases le_or_gt t 0 with ht | ht
  · rw [killedDens_of_nonpos ht]
  rw [killedDens_eq_mul ht]
  refine mul_nonneg (heatDens_nonneg _ _) (sub_nonneg.2 ?_)
  rw [exp_le_one_iff, neg_nonpos]
  positivity

theorem killedDens_pos {t : ℝ} (ht : 0 < t) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : 0 < killedDens t y z := by
  rw [killedDens_eq_mul ht]
  refine mul_pos (heatDens_pos ht _) (sub_pos.2 ?_)
  rw [exp_lt_one_iff, neg_lt_zero]
  positivity

theorem killedDens_le_heatDens (t y z : ℝ) :
    killedDens t y z ≤ heatDens t (z - y) := by
  rw [killedDens]
  linarith [heatDens_nonneg t (z + y)]

theorem measurable_killedDens_uncurry :
    Measurable fun p : ℝ × ℝ × ℝ => killedDens p.1 p.2.1 p.2.2 := by
  unfold killedDens
  have h := measurable_heatDens_uncurry
  exact (h.comp (measurable_fst.prodMk (measurable_snd.snd.sub measurable_snd.fst))).sub
    (h.comp (measurable_fst.prodMk (measurable_snd.snd.add measurable_snd.fst)))

theorem measurable_killedDens (t y : ℝ) : Measurable (killedDens t y) :=
  measurable_killedDens_uncurry.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-! ### Drifted kernels -/

/-- The drifted killed kernel `p^{μ,+}_t(y,z) = e^{μ(z-y) - μ²t/2} p⁺_t(y,z)` (blueprint C §C.0; Brownian motion with
drift `μ` started at `y`, killed at `0`: `Killed.Drift`). -/
def killedDriftDens (μ t y z : ℝ) : ℝ := exp (μ * (z - y) - μ ^ 2 * t / 2) * killedDens t y z

@[simp] theorem killedDriftDens_zero (t y z : ℝ) : killedDriftDens 0 t y z = killedDens t y z := by
  simp [killedDriftDens]

theorem killedDriftDens_nonneg (μ t : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ killedDriftDens μ t y z :=
  mul_nonneg (exp_pos _).le (killedDens_nonneg t hy hz)

theorem killedDriftDens_pos (μ : ℝ) {t : ℝ} (ht : 0 < t) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    0 < killedDriftDens μ t y z :=
  mul_pos (exp_pos _) (killedDens_pos ht hy hz)

theorem measurable_killedDriftDens_uncurry (μ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ => killedDriftDens μ p.1 p.2.1 p.2.2 := by
  unfold killedDriftDens
  exact (Real.measurable_exp.comp ((measurable_const.mul (measurable_snd.snd.sub measurable_snd.fst)).sub
    ((measurable_const.mul measurable_fst).div_const _))).mul measurable_killedDens_uncurry

theorem measurable_killedDriftDens (μ t y : ℝ) : Measurable (killedDriftDens μ t y) :=
  (measurable_killedDriftDens_uncurry μ).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The free drifted kernel `p^μ_t(y,z) = p_t(z - y - μt)` (blueprint C §C.0). -/
def driftDens (μ t y z : ℝ) : ℝ := heatDens t (z - y - μ * t)

theorem driftDens_nonneg (μ t y z : ℝ) : 0 ≤ driftDens μ t y z := heatDens_nonneg _ _

/-- `p^μ_t(y,z) = e^{μ(z-y) - μ²t/2} p_t(z-y)`. -/
theorem driftDens_eq {t : ℝ} (ht : 0 < t) (μ y z : ℝ) :
    driftDens μ t y z = exp (μ * (z - y) - μ ^ 2 * t / 2) * heatDens t (z - y) := by
  unfold driftDens heatDens
  rw [mul_left_comm, ← exp_add]
  congr 2
  field_simp
  ring

/-! ### The resolvent kernel `R_δ` and the harmonic function `h_δ` -/

/-- `R_δ(y,z) = (e^{-δ|z-y|} - e^{-δ(z+y)})/δ` (blueprint C §C.0; `= ∫_0^∞ e^{-δ²t/2} p⁺_t(y,z) dt`, `Killed.Laplace`). -/
def resolventR (δ y z : ℝ) : ℝ := (exp (-(δ * |z - y|)) - exp (-(δ * (z + y)))) / δ

theorem resolventR_symm (δ y z : ℝ) : resolventR δ y z = resolventR δ z y := by
  rw [resolventR, resolventR, abs_sub_comm, add_comm]

theorem resolventR_nonneg {δ : ℝ} (hδ : 0 < δ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ resolventR δ y z := by
  refine div_nonneg (sub_nonneg.2 (exp_le_exp.2 ?_)) hδ.le
  rw [neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hδ.le
  rw [abs_le]
  constructor <;> linarith

/-- For `y ≤ z`: `R_δ(y,z) = e^{-δz} · 2 sinh(δy)/δ`. -/
theorem resolventR_eq_of_le {δ y z : ℝ} (hyz : y ≤ z) :
    resolventR δ y z = exp (-(δ * z)) * (2 * sinh (δ * y)) / δ := by
  rw [resolventR, abs_of_nonneg (sub_nonneg.2 hyz), sinh_eq]
  congr 1
  rw [show -(δ * (z - y)) = -(δ * z) + δ * y by ring, show -(δ * (z + y)) = -(δ * z) + -(δ * y) by ring,
    exp_add, exp_add]
  ring

theorem measurable_resolventR (δ y : ℝ) : Measurable (resolventR δ y) := by
  unfold resolventR
  fun_prop

/-- The harmonic function `h_δ(y) = e^{-γy}(1 - e^{-2δy})/(2δ)` of the killed drifted Brownian motion (blueprint C §C.0;
[MC] §10; harmonic identity `Killed.Harmonic`). -/
def harmonicH (γ δ y : ℝ) : ℝ := exp (-(γ * y)) * (1 - exp (-(2 * δ * y))) / (2 * δ)

/-- `h_δ(y) = e^{-(γ+δ)y} sinh(δy)/δ` (`Q = γ + δ`). -/
theorem harmonicH_eq_sinh (γ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (y : ℝ) :
    harmonicH γ δ y = exp (-((γ + δ) * y)) * sinh (δ * y) / δ := by
  rw [harmonicH, sinh_eq]
  field_simp
  rw [mul_sub, mul_sub, mul_one, ← exp_add, ← exp_add, ← exp_add]
  ring_nf

theorem harmonicH_nonneg (γ : ℝ) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) : 0 ≤ harmonicH γ δ y := by
  refine div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.2 ?_)) (by positivity)
  rw [exp_le_one_iff, neg_nonpos]
  positivity

theorem harmonicH_pos (γ : ℝ) {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y) : 0 < harmonicH γ δ y := by
  refine div_pos (mul_pos (exp_pos _) (sub_pos.2 ?_)) (by positivity)
  rw [exp_lt_one_iff, neg_lt_zero]
  positivity

theorem harmonicH_zero (γ δ : ℝ) : harmonicH γ δ 0 = 0 := by
  simp [harmonicH]

theorem continuous_harmonicH (γ δ : ℝ) : Continuous (harmonicH γ δ) := by
  unfold harmonicH
  fun_prop

theorem measurable_harmonicH (γ δ : ℝ) : Measurable (harmonicH γ δ) :=
  (continuous_harmonicH γ δ).measurable

end MinkowskiContent.Killed
