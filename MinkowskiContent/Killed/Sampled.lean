import MinkowskiContent.Killed.Laplace

/-!
# Sampled Green functions (blueprint C, Lemma 11.1 (a), (a′))

Source: [MC] §11, Lemma 11.1; blueprint `blueprint/C.md` §C.11.1, statements **(a)** and **(a′)**.

Fix `δ > 0`, a mesh `ℓ > 0`. For a phase `θ ≥ ℓ` (or a grid `t_n = t₀ + nℓ`, `t₀ ≥ 0`):

* `sampledGreen δ ℓ θ y z = Σ_{n≥0} e^{-δ²(θ+nℓ)/2} p⁺_{θ+nℓ}(y,z)` and **(a)** `sampledGreen_le`:
  `G^{(θ)}(y,z) ≤ C₁ R_δ(y,z)` with `C₁ = 2√2 e^{δ²ℓ/2}/ℓ` (`y, z ≥ 0`); in particular (`θ = ℓ`) the blueprint's
  `G_{δ,ℓ}(y,z) = Σ_{n≥1} e^{-δ²nℓ/2} p⁺_{nℓ}(y,z) ≤ C₁ R_δ(y,z)` (`sampledGreenOne_le`);
* **(a′)** `tsum_driftDens_le`: `Σ_{n≥0} p^δ_{θ+nℓ}(a,z) ≤ C_G = √2 e^{δ²ℓ/2}/(ℓδ)` for all real `a, z`, and the grid form
  `tsum_ite_driftDens_le`: `Σ_{n : t_n ≥ ℓ} p^δ_{t_n}(a,z) ≤ C_G` for every grid `t_n = t₀ + nℓ`, `t₀ ≥ 0`;
* summability of all these series.

Proof (blueprint C): for `ℓ ≤ t ≤ s ≤ t + ℓ` (so `s ≤ 2t`), `p_t(v) ≤ √2 p_s(v)` and, by concavity of `x ↦ 1 - e^{-x}`,
`p⁺_t ≤ 2√2 p⁺_s`; with `e^{-δ²t/2} ≤ e^{δ²ℓ/2} e^{-δ²s/2}` each term is at most `C/ℓ` times the integral of
`e^{-δ²s/2} p_s` over `[t, t+ℓ)`; these intervals are disjoint, and K3 evaluates the integral over `(0,∞)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace MinkowskiContent.Killed

/-! ### Elementary comparisons -/

/-- Concavity of `x ↦ 1 - e^{-x}`: `λ(1 - e^{-x}) ≤ 1 - e^{-λx}` for `0 ≤ λ ≤ 1`. -/
theorem mul_one_sub_exp_neg_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : ℝ) :
    lam * (1 - exp (-x)) ≤ 1 - exp (-(lam * x)) := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-x)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  have e : lam * -x = -(lam * x) := by ring
  rw [e] at h
  linarith

/-- `p⁺_t ≤ 2√2 p⁺_s` for `0 < t ≤ s ≤ 2t` and `y, z ≥ 0` (blueprint C, proof of Lemma 11.1 (a)). -/
theorem killedDens_le_two_sqrt_two_mul {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 2 * t) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    killedDens t y z ≤ 2 * √2 * killedDens s y z := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hts
  rw [killedDens_eq_mul ht, killedDens_eq_mul hs0]
  have hx : 0 ≤ 2 * y * z / t := by positivity
  have hlam0 : 0 ≤ t / s := by positivity
  have hlam1 : t / s ≤ 1 := (div_le_one hs0).2 hts
  have hconc := mul_one_sub_exp_neg_le hlam0 hlam1 (2 * y * z / t)
  have e : t / s * (2 * y * z / t) = 2 * y * z / s := by field_simp
  rw [e] at hconc
  have h2 : 1 - exp (-(2 * y * z / t)) ≤ 2 * (1 - exp (-(2 * y * z / s))) := by
    have hpos : 0 ≤ 1 - exp (-(2 * y * z / t)) := by
      rw [sub_nonneg, exp_le_one_iff, neg_nonpos]; exact hx
    have hlam : 1 / 2 ≤ t / s := by rw [le_div_iff₀ hs0]; linarith
    nlinarith
  have h1 := heatDens_le_sqrt_two_mul ht hts hs (z - y)
  have hA : 0 ≤ 1 - exp (-(2 * y * z / t)) := by
    rw [sub_nonneg, exp_le_one_iff, neg_nonpos]; exact hx
  calc heatDens t (z - y) * (1 - exp (-(2 * y * z / t)))
      ≤ (√2 * heatDens s (z - y)) * (2 * (1 - exp (-(2 * y * z / s)))) :=
        mul_le_mul h1 h2 hA (mul_nonneg (Real.sqrt_nonneg _) (heatDens_nonneg _ _))
    _ = 2 * √2 * (heatDens s (z - y) * (1 - exp (-(2 * y * z / s)))) := by ring

/-- `e^{-δ²t/2} ≤ e^{δ²ℓ/2} e^{-δ²s/2}` for `s ≤ t + ℓ`. -/
theorem exp_neg_le_exp_mul_exp_neg (δ : ℝ) {t s ℓ : ℝ} (hs : s ≤ t + ℓ) :
    exp (-(δ ^ 2 * t / 2)) ≤ exp (δ ^ 2 * ℓ / 2) * exp (-(δ ^ 2 * s / 2)) := by
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  nlinarith [sq_nonneg δ]

/-- Averaging: if `a ≤ c g(s)` on `[t, t + ℓ)`, then `a ≤ (c/ℓ) ∫_t^{t+ℓ} g`. -/
theorem ofReal_le_div_mul_setLIntegral_Ico {a c ℓ t : ℝ} (hℓ : 0 < ℓ) (hc : 0 ≤ c) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Ico t (t + ℓ), a ≤ c * g s) :
    ENNReal.ofReal a ≤ ENNReal.ofReal (c / ℓ) * ∫⁻ s in Ico t (t + ℓ), ENNReal.ofReal (g s) := by
  have h1 : ∫⁻ _s in Ico t (t + ℓ), ENNReal.ofReal a ≤ ∫⁻ s in Ico t (t + ℓ), ENNReal.ofReal c * ENNReal.ofReal (g s) := by
    refine setLIntegral_mono' measurableSet_Ico fun s hs => ?_
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hg s hs)
  rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  calc ENNReal.ofReal a = ENNReal.ofReal a * ENNReal.ofReal ℓ * ENNReal.ofReal ℓ⁻¹ := by
        rw [mul_assoc, ← ENNReal.ofReal_mul hℓ.le, mul_inv_cancel₀ hℓ.ne', ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal c * (∫⁻ s in Ico t (t + ℓ), ENNReal.ofReal (g s)) * ENNReal.ofReal ℓ⁻¹ :=
        mul_le_mul' h1 le_rfl
    _ = ENNReal.ofReal (c / ℓ) * ∫⁻ s in Ico t (t + ℓ), ENNReal.ofReal (g s) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hc]
        ring

/-! ### Summation over disjoint windows -/

theorem pairwise_disjoint_Ico_grid (t₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Pairwise (Function.onFun Disjoint fun n : ℕ => Ico (t₀ + n * ℓ) (t₀ + n * ℓ + ℓ)) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · have : ((m : ℝ) + 1) ≤ n := by exact_mod_cast h
    have := hx1.2
    have := hx2.1
    nlinarith
  · have : ((n : ℝ) + 1) ≤ m := by exact_mod_cast h
    have := hx1.1
    have := hx2.2
    nlinarith

/-- **Summation over the windows `[t_n, t_n + ℓ)`** of a grid `t_n = t₀ + nℓ`, `t₀ ≥ 0`: if every term with `t_n ≥ ℓ` is
at most `C ∫_{t_n}^{t_n+ℓ} F`, then `Σ_{t_n ≥ ℓ} a_n ≤ C ∫_0^∞ F`. -/
theorem tsum_ite_le_mul_setLIntegral {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {F : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    {a : ℕ → ℝ≥0∞} (ha : ∀ n : ℕ, ℓ ≤ t₀ + n * ℓ → a n ≤ C * ∫⁻ s in Ico (t₀ + n * ℓ) (t₀ + n * ℓ + ℓ), F s) :
    ∑' n : ℕ, (if ℓ ≤ t₀ + n * ℓ then a n else 0) ≤ C * ∫⁻ s in Ioi 0, F s := by
  have h1 : ∀ n : ℕ, (if ℓ ≤ t₀ + n * ℓ then a n else 0) ≤ C * ∫⁻ s in Ico (t₀ + n * ℓ) (t₀ + n * ℓ + ℓ), F s := by
    intro n
    by_cases h : ℓ ≤ t₀ + n * ℓ
    · simp only [h, ↓reduceIte]
      exact ha n h
    · simp only [h, ↓reduceIte]
      exact bot_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun n => measurableSet_Ico) (pairwise_disjoint_Ico_grid t₀ hℓ)]
  refine mul_le_mul' le_rfl ?_
  calc ∫⁻ s in ⋃ n : ℕ, Ico (t₀ + n * ℓ) (t₀ + n * ℓ + ℓ), F s ≤ ∫⁻ s in Ici 0, F s := by
        refine lintegral_mono_set ?_
        intro s hs
        obtain ⟨n, hn⟩ := mem_iUnion.1 hs
        have : 0 ≤ t₀ + n * ℓ := by positivity
        exact le_trans this hn.1
    _ = ∫⁻ s in Ioi 0, F s := setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- From an `ℝ≥0∞` bound to a real one: summability and the bound for a nonnegative real series. -/
theorem summable_and_tsum_le_of_ofReal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' n, ENNReal.ofReal (a n) ≤ ENNReal.ofReal B) : Summable a ∧ ∑' n, a n ≤ B := by
  have hfin : ∑' n, ENNReal.ofReal (a n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hs : Summable a := by
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (ha _)] using this
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_tsum_of_nonneg ha hs]
  exact h

/-! ### Lemma 11.1 (a) -/

/-- The sampled (phase-`θ`) killed Green function `G^{(θ)}(y,z) = Σ_{n≥0} e^{-δ²(θ+nℓ)/2} p⁺_{θ+nℓ}(y,z)`
(blueprint C §C.11.1). -/
def sampledGreen (δ ℓ θ y z : ℝ) : ℝ :=
  ∑' n : ℕ, exp (-(δ ^ 2 * (θ + n * ℓ) / 2)) * killedDens (θ + n * ℓ) y z

/-- One window of Lemma 11.1 (a): `e^{-δ²t/2} p⁺_t ≤ (C₁) ∫_t^{t+ℓ} e^{-δ²s/2} p⁺_s ds` for `t ≥ ℓ`. -/
theorem ofReal_exp_mul_killedDens_le {δ ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : ℓ ≤ t) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (exp (-(δ ^ 2 * t / 2)) * killedDens t y z) ≤
      ENNReal.ofReal (2 * √2 * exp (δ ^ 2 * ℓ / 2) / ℓ) *
        ∫⁻ s in Ico t (t + ℓ), ENNReal.ofReal (exp (-(δ ^ 2 * s / 2)) * killedDens s y z) := by
  refine ofReal_le_div_mul_setLIntegral_Ico hℓ (by positivity) fun s hs => ?_
  have ht0 : 0 < t := lt_of_lt_of_le hℓ ht
  have h1 := killedDens_le_two_sqrt_two_mul ht0 hs.1 (by linarith [hs.2]) hy hz
  have h2 := exp_neg_le_exp_mul_exp_neg δ (le_of_lt hs.2)
  calc exp (-(δ ^ 2 * t / 2)) * killedDens t y z
      ≤ (exp (δ ^ 2 * ℓ / 2) * exp (-(δ ^ 2 * s / 2))) * (2 * √2 * killedDens s y z) :=
        mul_le_mul h2 h1 (killedDens_nonneg _ hy hz) (by positivity)
    _ = 2 * √2 * exp (δ ^ 2 * ℓ / 2) * (exp (-(δ ^ 2 * s / 2)) * killedDens s y z) := by ring

/-- **Lemma 11.1 (a), grid form**: for every grid `t_n = t₀ + nℓ` (`t₀ ≥ 0`),
`Σ_{t_n ≥ ℓ} e^{-δ²t_n/2} p⁺_{t_n}(y,z) ≤ C₁ R_δ(y,z)` in `ℝ≥0∞`, `C₁ = 2√2 e^{δ²ℓ/2}/ℓ`. -/
theorem tsum_ite_ofReal_exp_mul_killedDens_le {δ ℓ t₀ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) {y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ∑' n : ℕ, (if ℓ ≤ t₀ + n * ℓ then
        ENNReal.ofReal (exp (-(δ ^ 2 * (t₀ + n * ℓ) / 2)) * killedDens (t₀ + n * ℓ) y z) else 0) ≤
      ENNReal.ofReal (2 * √2 * exp (δ ^ 2 * ℓ / 2) / ℓ * resolventR δ y z) := by
  refine (tsum_ite_le_mul_setLIntegral ht₀ hℓ fun n hn => ofReal_exp_mul_killedDens_le hℓ hn hy hz).trans ?_
  rw [lintegral_exp_mul_killedDens hδ hy hz, ← ENNReal.ofReal_mul (by positivity)]

/-- **Lemma 11.1 (a)** (blueprint C; [MC] §11): for a phase `θ ≥ ℓ` and `y, z ≥ 0`, the series `G^{(θ)}(y,z)` converges
and `G^{(θ)}(y,z) ≤ C₁ R_δ(y,z)`, `C₁ = 2√2 e^{δ²ℓ/2}/ℓ`. -/
theorem summable_and_sampledGreen_le {δ ℓ θ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) {y z : ℝ} (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    Summable (fun n : ℕ => exp (-(δ ^ 2 * (θ + n * ℓ) / 2)) * killedDens (θ + n * ℓ) y z) ∧
      sampledGreen δ ℓ θ y z ≤ 2 * √2 * exp (δ ^ 2 * ℓ / 2) / ℓ * resolventR δ y z := by
  have hθ0 : 0 ≤ θ := hℓ.le.trans hθ
  have h := tsum_ite_ofReal_exp_mul_killedDens_le hδ hℓ hθ0 hy hz
  have hall : ∀ n : ℕ, ℓ ≤ θ + n * ℓ := fun n => by
    have : (0 : ℝ) ≤ n * ℓ := by positivity
    linarith
  simp only [hall, ↓reduceIte] at h
  exact summable_and_tsum_le_of_ofReal (fun n => mul_nonneg (exp_pos _).le (killedDens_nonneg _ hy hz))
    (mul_nonneg (by positivity) (resolventR_nonneg hδ hy hz)) h

theorem sampledGreen_le {δ ℓ θ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sampledGreen δ ℓ θ y z ≤ 2 * √2 * exp (δ ^ 2 * ℓ / 2) / ℓ * resolventR δ y z :=
  (summable_and_sampledGreen_le hδ hℓ hθ hy hz).2

theorem sampledGreen_nonneg (δ ℓ θ : ℝ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ sampledGreen δ ℓ θ y z :=
  tsum_nonneg fun _ => mul_nonneg (exp_pos _).le (killedDens_nonneg _ hy hz)

/-- The blueprint's `G_{δ,ℓ}(y,z) = Σ_{n≥1} e^{-δ²nℓ/2} p⁺_{nℓ}(y,z)`. -/
def sampledGreenOne (δ ℓ y z : ℝ) : ℝ :=
  ∑' n : ℕ, exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z

theorem sampledGreenOne_eq (δ ℓ y z : ℝ) : sampledGreenOne δ ℓ y z = sampledGreen δ ℓ ℓ y z := by
  unfold sampledGreenOne sampledGreen
  congr 1
  funext n
  rw [show ((n : ℝ) + 1) * ℓ = ℓ + n * ℓ by ring]

/-- **Lemma 11.1 (a)**, the case `θ = ℓ`: `G_{δ,ℓ}(y,z) ≤ C₁ R_δ(y,z)`. -/
theorem sampledGreenOne_le {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sampledGreenOne δ ℓ y z ≤ 2 * √2 * exp (δ ^ 2 * ℓ / 2) / ℓ * resolventR δ y z := by
  rw [sampledGreenOne_eq]
  exact sampledGreen_le hδ hℓ le_rfl hy hz

/-! ### Lemma 11.1 (a′) -/

/-- One window of Lemma 11.1 (a′): `e^{-δ²t/2} p_t(v) ≤ (√2 e^{δ²ℓ/2}/ℓ) ∫_t^{t+ℓ} e^{-δ²s/2} p_s(v) ds` for `t ≥ ℓ`. -/
theorem ofReal_exp_mul_heatDens_le {δ ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : ℓ ≤ t) (v : ℝ) :
    ENNReal.ofReal (exp (-(δ ^ 2 * t / 2)) * heatDens t v) ≤
      ENNReal.ofReal (√2 * exp (δ ^ 2 * ℓ / 2) / ℓ) *
        ∫⁻ s in Ico t (t + ℓ), ENNReal.ofReal (exp (-(δ ^ 2 * s / 2)) * heatDens s v) := by
  refine ofReal_le_div_mul_setLIntegral_Ico hℓ (by positivity) fun s hs => ?_
  have ht0 : 0 < t := lt_of_lt_of_le hℓ ht
  have h1 := heatDens_le_sqrt_two_mul ht0 hs.1 (by linarith [hs.2]) v
  have h2 := exp_neg_le_exp_mul_exp_neg δ (le_of_lt hs.2)
  calc exp (-(δ ^ 2 * t / 2)) * heatDens t v
      ≤ (exp (δ ^ 2 * ℓ / 2) * exp (-(δ ^ 2 * s / 2))) * (√2 * heatDens s v) :=
        mul_le_mul h2 h1 (heatDens_nonneg _ _) (by positivity)
    _ = √2 * exp (δ ^ 2 * ℓ / 2) * (exp (-(δ ^ 2 * s / 2)) * heatDens s v) := by ring

/-- **Lemma 11.1 (a′), grid form** (blueprint C; [MC] §11, §12): for every grid `t_n = t₀ + nℓ` (`t₀ ≥ 0`) and all real
`a, z`, the series `Σ_{t_n ≥ ℓ} p^δ_{t_n}(a,z)` converges and is at most `C_G = √2 e^{δ²ℓ/2}/(ℓδ)`. -/
theorem summable_and_tsum_ite_driftDens_le {δ ℓ t₀ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) (a z : ℝ) :
    Summable (fun n : ℕ => if ℓ ≤ t₀ + n * ℓ then driftDens δ (t₀ + n * ℓ) a z else 0) ∧
      ∑' n : ℕ, (if ℓ ≤ t₀ + n * ℓ then driftDens δ (t₀ + n * ℓ) a z else 0) ≤
        √2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ) := by
  set v := z - a
  have hC : 0 ≤ √2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ) := by positivity
  -- the series without the drift factor
  have h := tsum_ite_le_mul_setLIntegral ht₀ hℓ
    (a := fun n : ℕ => ENNReal.ofReal (exp (-(δ ^ 2 * (t₀ + n * ℓ) / 2)) * heatDens (t₀ + n * ℓ) v))
    fun n hn => ofReal_exp_mul_heatDens_le hℓ hn v
  rw [lintegral_exp_mul_heatDens hδ v, ← ENNReal.ofReal_mul (by positivity)] at h
  -- termwise: `p^δ_t(a,z) = e^{δv} e^{-δ²t/2} p_t(v)` for `t > 0`
  have hterm : ∀ n : ℕ, ENNReal.ofReal (if ℓ ≤ t₀ + n * ℓ then driftDens δ (t₀ + n * ℓ) a z else 0) =
      ENNReal.ofReal (exp (δ * v)) * (if ℓ ≤ t₀ + n * ℓ then
        ENNReal.ofReal (exp (-(δ ^ 2 * (t₀ + n * ℓ) / 2)) * heatDens (t₀ + n * ℓ) v) else 0) := by
    intro n
    by_cases hn : ℓ ≤ t₀ + n * ℓ
    · simp only [hn, ↓reduceIte]
      rw [driftDens_eq (lt_of_lt_of_le hℓ hn), ← ENNReal.ofReal_mul (exp_pos _).le]
      congr 1
      rw [show δ * (z - a) - δ ^ 2 * (t₀ + n * ℓ) / 2 = δ * v + -(δ ^ 2 * (t₀ + n * ℓ) / 2) by ring, exp_add]
      ring
    · simp [hn]
  have hsum : ∑' n : ℕ, ENNReal.ofReal (if ℓ ≤ t₀ + n * ℓ then driftDens δ (t₀ + n * ℓ) a z else 0) ≤
      ENNReal.ofReal (√2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ)) := by
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvv : exp (δ * v) * exp (-(δ * |v|)) ≤ 1 := by
      rw [← exp_add, exp_le_one_iff]
      nlinarith [le_abs_self v]
    calc exp (δ * v) * (√2 * exp (δ ^ 2 * ℓ / 2) / ℓ * (exp (-(δ * |v|)) / δ))
        = (exp (δ * v) * exp (-(δ * |v|))) * (√2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ)) := by
          field_simp
      _ ≤ 1 * (√2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ)) := mul_le_mul_of_nonneg_right hvv hC
      _ = √2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ) := one_mul _
  refine summable_and_tsum_le_of_ofReal (fun n => ?_) hC hsum
  by_cases hn : ℓ ≤ t₀ + n * ℓ
  · simp only [hn, ↓reduceIte]
    exact driftDens_nonneg _ _ _ _
  · simp [hn]

theorem tsum_ite_driftDens_le {δ ℓ t₀ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) (a z : ℝ) :
    ∑' n : ℕ, (if ℓ ≤ t₀ + n * ℓ then driftDens δ (t₀ + n * ℓ) a z else 0) ≤ √2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ) :=
  (summable_and_tsum_ite_driftDens_le hδ hℓ ht₀ a z).2

/-- **Lemma 11.1 (a′), phase form**: for `θ ≥ ℓ` and all real `a, z`,
`Σ_{n≥0} p^δ_{θ+nℓ}(a,z) ≤ C_G = √2 e^{δ²ℓ/2}/(ℓδ)` (and the series converges). -/
theorem summable_and_tsum_driftDens_le {δ ℓ θ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) (a z : ℝ) :
    Summable (fun n : ℕ => driftDens δ (θ + n * ℓ) a z) ∧
      ∑' n : ℕ, driftDens δ (θ + n * ℓ) a z ≤ √2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ) := by
  have h := summable_and_tsum_ite_driftDens_le hδ hℓ (hℓ.le.trans hθ) a z
  have hall : ∀ n : ℕ, ℓ ≤ θ + n * ℓ := fun n => by
    have : (0 : ℝ) ≤ n * ℓ := by positivity
    linarith
  simp only [hall, ↓reduceIte] at h
  exact h

theorem tsum_driftDens_le {δ ℓ θ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) (a z : ℝ) :
    ∑' n : ℕ, driftDens δ (θ + n * ℓ) a z ≤ √2 * exp (δ ^ 2 * ℓ / 2) / (ℓ * δ) :=
  (summable_and_tsum_driftDens_le hδ hℓ hθ a z).2

end MinkowskiContent.Killed
