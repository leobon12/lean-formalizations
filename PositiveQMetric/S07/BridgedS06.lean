import PositiveQMetric.S07.BridgedS04
import PositiveQMetric.S06.BridgedSection7
import PositiveQMetric.Interfaces.I03Close
import PositiveQMetric.S04.SharpMoments

/-!
# §7's §6 inputs for the actual fields, and the identification `Q = annularQ K ξ`

§6 landed Corollary 6.3 for the sharp field with no input (`S06/BridgedSection7.lean`,
659eb48f0) at `Q = Q_p = (1+γ)/ξ`, `γ` the limit of the normalized log reference medians.
IF-03 landed Proposition 3.3 for the sharp field at §6's proximity constant (e296dae9c),
which makes §6's Proposition 6.2 (`Q_a = Q_p`) unconditional. This file:

* `s07_annularQ_eq_pointQ`: **Proposition 6.2 at the paper's standing assumption `Q > 0`**:
  for the actual sharp field, `γ` exists (§4's `sharp_point_quantile_tendsto`), and
  `annularQ K ξ = (1+γ)/ξ` (§6's `s06_proposition62_full_of_raw` with IF-03's
  `i03_s03SharpRawMeshInput`; `Q_p > 0` from `Q_a > 0` by §4's `annularQ_le_upperPointQ`).
  So the identification `hQa : Q = annularQ K ξ` of `BridgedS04.lean` is not an input: in the
  final statements `Q` *is* `annularQ K ξ`, the paper's `Q` (Proposition 4.4 and 6.2 agree);
* `s07_referenceMomentInput_sharp`, `s07_pointMomentRateInput_sharp_small`: the two §6 inputs at
  `Q = annularQ K ξ` for the sharp field `srcH Hs`;
* `s07_referenceMomentInput_conv`: `S06ReferenceMomentInput` for the **stationary convolution
  field** `srcX ρ Fd` (which §6 does not state): the sharp rate transfers in both directions by
  Hölder's inequality, using the pathwise comparison `D^φ ≤ e^{ξ sup|φ-ψ|} D^ψ` and the
  subexponential exponential moments of `sup_{B̄₂}|H_n - X_n|` (§4's `lfppDistOn_le_exp_sup_diff`,
  `sharp_stationary_sup_diff_exp_moment`); general lemmas `s07_holder_moment_le`,
  `s07_moment_rate_transfer`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP.DGZ (latPt obox cbox)
open scoped NNReal ENNReal

namespace PositiveQMetric

/-! ### Hölder transfer of moment rates -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Hölder step.** If `A ≤ e^{ξS} B` pathwise and `0 < p < p'`, then with
`r = (p'/p)'` (the conjugate exponent of `p'/p`),
`‖A‖_p ≤ (E e^{p r ξ S})^{1/(p r)} ‖B‖_{p'}`, and `A^p` is integrable. -/
theorem s07_holder_moment_le {A B S : Ω → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hSm : Measurable S) (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) {ξ : ℝ}
    (hpath : ∀ ω, A ω ≤ Real.exp (ξ * S ω) * B ω) {p p' : ℝ} (hp : 0 < p) (hpp' : p < p')
    (hBi : Integrable (fun ω => B ω ^ p') P)
    (hSi : Integrable (fun ω =>
      Real.exp (p * Real.conjExponent (p' / p) * ξ * S ω)) P) :
    Integrable (fun ω => A ω ^ p) P ∧
    (∫ ω, A ω ^ p ∂P) ^ (1 / p) ≤
      (∫ ω, Real.exp (p * Real.conjExponent (p' / p) * ξ * S ω) ∂P) ^
          (1 / (p * Real.conjExponent (p' / p))) *
        (∫ ω, B ω ^ p' ∂P) ^ (1 / p') := by
  set r' : ℝ := p' / p with hr'_def
  have hr' : 1 < r' := by rw [hr'_def, one_lt_div hp]; exact hpp'
  set r : ℝ := Real.conjExponent r' with hr_def
  have hconj : r.HolderConjugate r' := (Real.HolderConjugate.conjExponent hr').symm
  have hr0 : 0 < r := hconj.pos
  have hr'0 : 0 < r' := by linarith
  have hpr' : p * r' = p' := by rw [hr'_def]; field_simp
  set E₁ : ℝ := ∫ ω, Real.exp (p * r * ξ * S ω) ∂P with hE₁
  set E₂ : ℝ := ∫ ω, B ω ^ p' ∂P with hE₂
  have hE₁0 : 0 ≤ E₁ := integral_nonneg fun ω => (Real.exp_pos _).le
  have hE₂0 : 0 ≤ E₂ := integral_nonneg fun ω => Real.rpow_nonneg (hB0 ω) _
  let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * S ω)) ^ p
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (B ω) ^ p
  have hfm : AEMeasurable f P :=
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (hSm.const_mul ξ))).pow_const p).aemeasurable
  have hgm : AEMeasurable g P := ((ENNReal.measurable_ofReal.comp hBm).pow_const p).aemeasurable
  have hstep1 : ∫⁻ ω, ENNReal.ofReal (A ω) ^ p ∂P ≤ ∫⁻ ω, (f * g) ω ∂P := by
    apply lintegral_mono
    intro ω
    simp only [Pi.mul_apply, f, g]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpath ω)) hp.le
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hfm hgm
  have hf' : ∫⁻ ω, f ω ^ r ∂P = ENNReal.ofReal E₁ := by
    rw [hE₁, ofReal_integral_eq_lintegral_ofReal hSi (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    apply lintegral_congr
    intro ω
    simp only [f]
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
      (by positivity), ← Real.exp_mul]
    congr 2
    ring
  have hg' : ∫⁻ ω, g ω ^ r' ∂P = ENNReal.ofReal E₂ := by
    rw [hE₂, ofReal_integral_eq_lintegral_ofReal hBi
      (ae_of_all _ fun ω => Real.rpow_nonneg (hB0 ω) _)]
    apply lintegral_congr
    intro ω
    simp only [g]
    rw [← ENNReal.rpow_mul, hpr', ENNReal.ofReal_rpow_of_nonneg (hB0 ω) (by linarith)]
  rw [hf', hg'] at hH
  have hmain : ∫⁻ ω, ENNReal.ofReal (A ω) ^ p ∂P ≤
      ENNReal.ofReal (E₁ ^ (1 / r) * E₂ ^ (1 / r')) := by
    calc ∫⁻ ω, ENNReal.ofReal (A ω) ^ p ∂P ≤ ∫⁻ ω, (f * g) ω ∂P := hstep1
      _ ≤ _ := hH
      _ = ENNReal.ofReal (E₁ ^ (1 / r) * E₂ ^ (1 / r')) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hE₁0 (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hE₂0 (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hK0 : 0 ≤ E₁ ^ (1 / r) * E₂ ^ (1 / r') := by positivity
  obtain ⟨hint, hroot⟩ := moment_root_of_lintegral_le hAm hA0 hp hK0 hmain
  refine ⟨hint, hroot.trans (le_of_eq ?_)⟩
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hE₁0,
    ← Real.rpow_mul hE₂0]
  congr 2
  · field_simp
  · rw [← hpr']; field_simp

/-- **Transfer of moment rates.** Two families of positive random distances `D₁, D₂` that are
pathwise comparable up to `e^{ξ S_n}`, where `S_n` has subexponential exponential moments of
every order, have the same moment-root rate `L` at every order below `pmax`, if `D₂` has
it at every order below `pmax`. -/
theorem s07_moment_rate_transfer [IsProbabilityMeasure P] {D₁ D₂ S : ℕ → Ω → ℝ} {ξ L pmax : ℝ}
    (hξ : 0 < ξ) (h1m : ∀ n, Measurable (D₁ n)) (h2m : ∀ n, Measurable (D₂ n))
    (hSm : ∀ n, Measurable (S n)) (h1pos : ∀ n ω, 0 < D₁ n ω) (h2pos : ∀ n ω, 0 < D₂ n ω)
    (h12 : ∀ n ω, D₁ n ω ≤ Real.exp (ξ * S n ω) * D₂ n ω)
    (h21 : ∀ n ω, D₂ n ω ≤ Real.exp (ξ * S n ω) * D₁ n ω)
    (hS : ∀ u : ℝ, 0 < u → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ω => Real.exp (u * S n ω)) P ∧
      ∫ ω, Real.exp (u * S n ω) ∂P ≤ C * (2 : ℝ) ^ (ε * n))
    (h2 : ∀ q : ℝ, 0 < q → q < pmax →
      (∀ n, Integrable (fun ω => D₂ n ω ^ q) P) ∧
      Tendsto (fun n : ℕ => Real.log ((∫ ω, D₂ n ω ^ q ∂P) ^ (1 / q)) / n) atTop (𝓝 L))
    {p : ℝ} (hp : 0 < p) (hpmax : p < pmax) :
    (∀ n, Integrable (fun ω => D₁ n ω ^ p) P) ∧
    Tendsto (fun n : ℕ => Real.log ((∫ ω, D₁ n ω ^ p ∂P) ^ (1 / p)) / n) atTop (𝓝 L) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- positivity of moment roots
  have hroot_pos : ∀ (D : ℕ → Ω → ℝ), (∀ n ω, 0 < D n ω) → ∀ q : ℝ, 0 < q → ∀ n,
      Integrable (fun ω => D n ω ^ q) P → 0 < (∫ ω, D n ω ^ q ∂P) ^ (1 / q) := by
    intro D hD q hq n hi
    apply Real.rpow_pos_of_pos
    rw [integral_pos_iff_support_of_nonneg (fun ω => (Real.rpow_pos_of_pos (hD n ω) q).le) hi]
    have : Function.support (fun ω => D n ω ^ q) = univ :=
      Set.eq_univ_of_forall fun ω => Function.mem_support.mpr (Real.rpow_pos_of_pos (hD n ω) q).ne'
    rw [this, measure_univ]
    exact one_pos
  -- the order used for the upper bound
  set p' : ℝ := (p + pmax) / 2 with hp'_def
  have hpp' : p < p' := by rw [hp'_def]; linarith
  have hp'max : p' < pmax := by rw [hp'_def]; linarith
  have hp'0 : 0 < p' := hp.trans hpp'
  set r : ℝ := Real.conjExponent (p' / p) with hr_def
  have hr1 : 1 < p' / p := by rw [one_lt_div hp]; exact hpp'
  have hr0 : 0 < r := (Real.HolderConjugate.conjExponent hr1).symm.pos
  obtain ⟨h2i', h2t'⟩ := h2 p' hp'0 hp'max
  -- integrability at order p
  have h1i : ∀ n, Integrable (fun ω => D₁ n ω ^ p) P := by
    intro n
    obtain ⟨C, -, hC⟩ := hS (p * r * ξ) (by positivity) 1 one_pos
    exact (s07_holder_moment_le (h1m n) (h2m n) (hSm n) (fun ω => (h1pos n ω).le)
      (fun ω => (h2pos n ω).le) (h12 n) hp hpp' (h2i' n) (hC n).1).1
  refine ⟨h1i, ?_⟩
  -- the lower order used for the lower bound
  set q : ℝ := p / 2 with hq_def
  have hq0 : 0 < q := by rw [hq_def]; linarith
  have hqp : q < p := by rw [hq_def]; linarith
  set r₂ : ℝ := Real.conjExponent (p / q) with hr₂_def
  have hr₂1 : 1 < p / q := by rw [one_lt_div hq0]; exact hqp
  have hr₂0 : 0 < r₂ := (Real.HolderConjugate.conjExponent hr₂1).symm.pos
  obtain ⟨h2iq, h2tq⟩ := h2 q hq0 (hqp.trans hpmax)
  set f : ℕ → ℝ := fun n => Real.log ((∫ ω, D₁ n ω ^ p ∂P) ^ (1 / p)) / n with hf
  -- upper bound
  have hup : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, f n < L + δ := by
    intro δ hδ
    set ε : ℝ := δ * (p * r) / (2 * Real.log 2) with hε_def
    have hε : 0 < ε := by positivity
    obtain ⟨C, hC, hCb⟩ := hS (p * r * ξ) (by positivity) ε hε
    have e1 : ∀ᶠ n : ℕ in atTop,
        Real.log ((∫ ω, D₂ n ω ^ p' ∂P) ^ (1 / p')) / n < L + δ / 4 :=
      (tendsto_order.1 h2t').2 _ (by linarith)
    have e2 : ∀ᶠ n : ℕ in atTop, Real.log C / (p * r) / n < δ / 4 :=
      (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat (Real.log C / (p * r)))).2 _
        (by positivity)
    filter_upwards [e1, e2, eventually_ge_atTop 1] with n h1 h2' hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨-, hhol⟩ := s07_holder_moment_le (h1m n) (h2m n) (hSm n)
      (fun ω => (h1pos n ω).le) (fun ω => (h2pos n ω).le) (h12 n) hp hpp' (h2i' n) (hCb n).1
    set M₁ := (∫ ω, D₁ n ω ^ p ∂P) ^ (1 / p)
    set M₂ := (∫ ω, D₂ n ω ^ p' ∂P) ^ (1 / p')
    set E := ∫ ω, Real.exp (p * r * ξ * S n ω) ∂P
    have hM₁ : 0 < M₁ := hroot_pos D₁ h1pos p hp n (h1i n)
    have hM₂ : 0 < M₂ := hroot_pos D₂ h2pos p' hp'0 n (h2i' n)
    have hE0 : 0 ≤ E := integral_nonneg fun ω => (Real.exp_pos _).le
    have hCn : 0 < C * (2 : ℝ) ^ (ε * n) := by positivity
    have hEle : E ^ (1 / (p * r)) ≤ (C * (2 : ℝ) ^ (ε * n)) ^ (1 / (p * r)) :=
      Real.rpow_le_rpow hE0 (hCb n).2 (by positivity)
    have hM₁le : M₁ ≤ (C * (2 : ℝ) ^ (ε * n)) ^ (1 / (p * r)) * M₂ :=
      hhol.trans (mul_le_mul_of_nonneg_right hEle hM₂.le)
    have hlogC : Real.log ((C * (2 : ℝ) ^ (ε * n)) ^ (1 / (p * r))) =
        (1 / (p * r)) * (Real.log C + ε * n * Real.log 2) := by
      rw [Real.log_rpow hCn, Real.log_mul hC.ne' (by positivity),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hlog : Real.log M₁ ≤ (1 / (p * r)) * (Real.log C + ε * n * Real.log 2) +
        Real.log M₂ := by
      have := Real.log_le_log hM₁ hM₁le
      rw [Real.log_mul (by positivity) hM₂.ne', hlogC] at this
      exact this
    have hdiv : f n ≤ Real.log C / (p * r) / n + ε * Real.log 2 / (p * r) +
        Real.log M₂ / n := by
      simp only [hf]
      rw [div_le_iff₀ hn0]
      have : (Real.log C / (p * r) / n + ε * Real.log 2 / (p * r) + Real.log M₂ / n) * n =
          (1 / (p * r)) * (Real.log C + ε * n * Real.log 2) + Real.log M₂ := by
        field_simp
      rw [this]
      exact hlog
    have hεv : ε * Real.log 2 / (p * r) = δ / 2 := by
      rw [hε_def]; field_simp
    rw [hεv] at hdiv
    linarith
  -- lower bound
  have hlo : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, L - δ < f n := by
    intro δ hδ
    set ε : ℝ := δ * (q * r₂) / (2 * Real.log 2) with hε_def
    have hε : 0 < ε := by positivity
    obtain ⟨C, hC, hCb⟩ := hS (q * r₂ * ξ) (by positivity) ε hε
    have e1 : ∀ᶠ n : ℕ in atTop,
        L - δ / 4 < Real.log ((∫ ω, D₂ n ω ^ q ∂P) ^ (1 / q)) / n :=
      (tendsto_order.1 h2tq).1 _ (by linarith)
    have e2 : ∀ᶠ n : ℕ in atTop, Real.log C / (q * r₂) / n < δ / 4 :=
      (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat (Real.log C / (q * r₂)))).2 _
        (by positivity)
    filter_upwards [e1, e2, eventually_ge_atTop 1] with n h1 h2' hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨-, hhol⟩ := s07_holder_moment_le (h2m n) (h1m n) (hSm n)
      (fun ω => (h2pos n ω).le) (fun ω => (h1pos n ω).le) (h21 n) hq0 hqp (h1i n) (hCb n).1
    set M₁ := (∫ ω, D₁ n ω ^ p ∂P) ^ (1 / p)
    set M₂ := (∫ ω, D₂ n ω ^ q ∂P) ^ (1 / q)
    set E := ∫ ω, Real.exp (q * r₂ * ξ * S n ω) ∂P
    have hM₁ : 0 < M₁ := hroot_pos D₁ h1pos p hp n (h1i n)
    have hM₂ : 0 < M₂ := hroot_pos D₂ h2pos q hq0 n (h2iq n)
    have hE0 : 0 ≤ E := integral_nonneg fun ω => (Real.exp_pos _).le
    have hCn : 0 < C * (2 : ℝ) ^ (ε * n) := by positivity
    have hEle : E ^ (1 / (q * r₂)) ≤ (C * (2 : ℝ) ^ (ε * n)) ^ (1 / (q * r₂)) :=
      Real.rpow_le_rpow hE0 (hCb n).2 (by positivity)
    have hM₂le : M₂ ≤ (C * (2 : ℝ) ^ (ε * n)) ^ (1 / (q * r₂)) * M₁ :=
      hhol.trans (mul_le_mul_of_nonneg_right hEle hM₁.le)
    have hlogC : Real.log ((C * (2 : ℝ) ^ (ε * n)) ^ (1 / (q * r₂))) =
        (1 / (q * r₂)) * (Real.log C + ε * n * Real.log 2) := by
      rw [Real.log_rpow hCn, Real.log_mul hC.ne' (by positivity),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hlog : Real.log M₂ ≤ (1 / (q * r₂)) * (Real.log C + ε * n * Real.log 2) +
        Real.log M₁ := by
      have := Real.log_le_log hM₂ hM₂le
      rw [Real.log_mul (by positivity) hM₁.ne', hlogC] at this
      exact this
    have hdiv : Real.log M₂ / n ≤ Real.log C / (q * r₂) / n + ε * Real.log 2 / (q * r₂) +
        f n := by
      simp only [hf]
      rw [div_le_iff₀ hn0]
      have : (Real.log C / (q * r₂) / n + ε * Real.log 2 / (q * r₂) + Real.log M₁ / n) * n =
          (1 / (q * r₂)) * (Real.log C + ε * n * Real.log 2) + Real.log M₁ := by
        field_simp
      rw [this]
      exact hlog
    have hεv : ε * Real.log 2 / (q * r₂) = δ / 2 := by
      rw [hε_def]; field_simp
    rw [hεv] at hdiv
    linarith
  rw [tendsto_order]
  exact ⟨fun a ha => (hlo (L - a) (by linarith)).mono fun n hn => by linarith,
    fun a ha => (hup (a - L) (by linarith)).mono fun n hn => by linarith⟩

end Transfer

/-! ### Proposition 6.2 and the §6 inputs for the actual fields -/

section Fields

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {Hs : ℝ≥0 → Space d → Ω → ℝ}

/-- The parameter set of §6's statements for the data `(d, ξ, ρ)`. -/
def s07Params (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (ρ : Mollifier d) : Assembly.Parameters :=
  ⟨d, hd, ⟨ξ, hξ⟩, ρ⟩

/-- **Proposition 6.2 for the actual sharp field, at the standing assumption `Q > 0`.**
The point exponent `γ` exists, and `annularQ K ξ = (1+γ)/ξ`. -/
theorem s07_annularQ_eq_pointQ (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < annularQ K ξ) :
    ∃ γ : ℝ, Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
          (fun z => srcH Hs (fun k => (hH k).continuous) n ω z)) 2⁻¹) / Real.log 2 / n)
        atTop (𝓝 γ) ∧ annularQ K ξ = (1 + γ) / ξ := by
  have hY := sharp_isDyadicRealization hW hH
  obtain ⟨γ, hγall⟩ := sharp_point_quantile_tendsto hd K hξ
  obtain ⟨hb, hlam⟩ := hγall (q := 1 / 2) (by norm_num) (by norm_num) hY
  have hle := annularQ_le_upperPointQ hd K hξ (q := 1 / 2) (by norm_num) (by norm_num) hY
  have hup : upperPointExponent P (sharpPointField _ (dyadicRealization_continuous hY)) ξ
      (1 / 2) = γ := hb.limsup_eq
  rw [hup] at hle
  have hpos : 0 < (1 + γ) / ξ := lt_of_lt_of_le hQ hle
  refine ⟨γ, hlam, ?_⟩
  let Hr : ℝ → Space d → Ω → ℝ := fun t => Hs t.toNNReal
  have hHr : ∀ t : ℝ, 0 ≤ t → HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-t)) 1 (Hr t) := by
    intro t ht
    have h := hH t.toNNReal
    simp only [IsSharpVersion, dyadicScale, Real.coe_toNNReal t ht] at h
    exact h
  exact (s06_proposition62_full_of_raw (s07Params hd hξ ρ)
    (Interfaces.i03_s03SharpRawMeshInput hd) K hY Hr hHr hlam hpos).1

/-- **`S06ReferenceMomentInput` for the actual sharp field at `Q = annularQ K ξ`**, for
`0 < p < 2Q/ξ` (§6's Corollary 6.3 and Proposition 6.2). -/
theorem s07_referenceMomentInput_sharp (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < annularQ K ξ) {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * annularQ K ξ / ξ) :
    S06ReferenceMomentInput P (fun n x ω => srcH Hs (fun k => (hH k).continuous) n ω x) ξ p
      (annularQ K ξ) := by
  obtain ⟨γ, hγ, hQeq⟩ := s07_annularQ_eq_pointQ hd hW K hH ρ hξ hQ
  rw [hQeq] at hpQ ⊢
  exact s06_referenceMomentInput_sharp (s07Params hd hξ ρ) K (sharp_isDyadicRealization hW hH)
    hγ hp hpQ

/-- **`S06PointMomentRateInput` at `(0, e₁; (-3/2,3/2)ᵈ)` for the actual sharp field at
`Q = annularQ K ξ`**, for `0 < p < 2Q/ξ`. -/
theorem s07_pointMomentRateInput_sharp_small (hd : 3 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ρ : Mollifier d) {ξ : ℝ}
    (hξ : 0 < ξ) (hQ : 0 < annularQ K ξ) {p : ℝ} (hp : 0 < p)
    (hpQ : p < 2 * annularQ K ξ / ξ) :
    S06PointMomentRateInput P (srcH Hs (fun k => (hH k).continuous)) ξ p (annularQ K ξ)
      (obox (0 : Space d) (3 / 2)) 0 (HigherDimLFPP.e₁ d) := by
  obtain ⟨γ, hγ, hQeq⟩ := s07_annularQ_eq_pointQ hd hW K hH ρ hξ hQ
  rw [hQeq] at hpQ ⊢
  exact s06_pointMomentRateInput_sharp_small (s07Params hd hξ ρ) K
    (sharp_isDyadicRealization hW hH) hγ hp hpQ

/-- **`S06ReferenceMomentInput` for the actual stationary convolution field** `srcX ρ Fd` at
`Q = annularQ K ξ`, for `0 < p < 2Q/ξ`: the sharp field's rate (`s07_referenceMomentInput_sharp`
at every order below `2Q/ξ`) transfers by `s07_moment_rate_transfer`. -/
theorem s07_referenceMomentInput_conv [NeZero d] (hd : 3 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {ξ : ℝ} (hξ : 0 < ξ)
    (hQ : 0 < annularQ K ξ) {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * annularQ K ξ / ξ) :
    S06ReferenceMomentInput P (fun n x ω => srcX ρ Fd n ω x) ξ p (annularQ K ξ) := by
  have := hW.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  let D₁ : ℕ → Ω → ℝ := fun n ω => HigherDimLFPP.lfppDistance d ξ (fun x => srcX ρ Fd n ω x)
  let D₂ : ℕ → Ω → ℝ := fun n ω => HigherDimLFPP.lfppDistance d ξ
    (fun x => srcH Hs (fun k => (hH k).continuous) n ω x)
  let S : ℕ → Ω → ℝ := fun n ω => ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2,
    |Hs (n : ℝ≥0) z ω - stationaryField ρ (n : ℝ≥0) (Fd ω) z|
  have hcube : HigherDimLFPP.cube d ⊆ HigherDimLFPP.Osc.box (0 : Space d) 2 := by
    intro z hz i
    have := hz i
    simp only [PiLp.zero_apply, sub_zero]
    exact this.le
  have hXm : ∀ n x, Measurable (fun ω => srcX ρ Fd n ω x) := fun n x =>
    (ContinuousMap.measurable_eval x).comp (measurable_sourceStationary ρ hF.measurable _)
  have h1m : ∀ n, Measurable (D₁ n) := fun n =>
    HigherDimLFPP.measurable_lfppDistance (H := fun x ω => srcX ρ Fd n ω x)
      (fun ω => (srcX ρ Fd n ω).continuous) (hXm n) ξ
  have h2m : ∀ n, Measurable (D₂ n) := fun n =>
    HigherDimLFPP.measurable_lfppDistance (H := fun x ω => Hs (n : ℝ≥0) x ω)
      (fun ω => (hH (n : ℝ≥0)).continuous ω) (fun x => (hH (n : ℝ≥0)).measurable x) ξ
  have hSm : ∀ n, Measurable (S n) := by
    intro n
    let f : Ω → C(Space d, ℝ) := fun ω =>
      ⟨fun z => |Hs (n : ℝ≥0) z ω - stationaryField ρ (n : ℝ≥0) (Fd ω) z|,
        (((hH (n : ℝ≥0)).continuous ω).sub (continuous_stationaryField ρ _ _)).abs⟩
    exact measurable_iSup_box f (fun z => (((hH (n : ℝ≥0)).measurable z).sub
      ((measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const))).abs)
      0 (by norm_num)
  have h1pos : ∀ n ω, 0 < D₁ n ω := fun n ω =>
    HigherDimLFPP.lfppDistance_pos hd0 (srcX ρ Fd n ω).continuous
  have h2pos : ∀ n ω, 0 < D₂ n ω := fun n ω =>
    HigherDimLFPP.lfppDistance_pos hd0 (srcH Hs (fun k => (hH k).continuous) n ω).continuous
  have h21 : ∀ n ω, D₂ n ω ≤ Real.exp (ξ * S n ω) * D₁ n ω := by
    intro n ω
    simp only [D₁, D₂, HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    exact lfppDistOn_le_exp_sup_diff hξ.le (srcH Hs (fun k => (hH k).continuous) n ω)
      (srcX ρ Fd n ω) hcube _ _
  have h12 : ∀ n ω, D₁ n ω ≤ Real.exp (ξ * S n ω) * D₂ n ω := by
    intro n ω
    simp only [D₁, D₂, HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    have h := lfppDistOn_le_exp_sup_diff hξ.le (srcX ρ Fd n ω)
      (srcH Hs (fun k => (hH k).continuous) n ω) hcube 0 (HigherDimLFPP.e₁ d)
    have hS' : (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) 2,
        |srcX ρ Fd n ω z - srcH Hs (fun k => (hH k).continuous) n ω z|) = S n ω := by
      simp only [S]
      congr 1
      ext z
      rw [abs_sub_comm]
      rfl
    rwa [hS'] at h
  have hS : ∀ u : ℝ, 0 < u → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ω => Real.exp (u * S n ω)) P ∧
      ∫ ω, Real.exp (u * S n ω) ∂P ≤ C * (2 : ℝ) ^ (ε * n) := by
    intro u hu ε hε
    obtain ⟨C, hC, hb⟩ := sharp_stationary_sup_diff_exp_moment K ρ (R := 2) (by norm_num) hu hε
    exact ⟨C, hC, fun n => hb hW hF n (hH (n : ℝ≥0))⟩
  have h2 : ∀ q : ℝ, 0 < q → q < 2 * annularQ K ξ / ξ →
      (∀ n, Integrable (fun ω => D₂ n ω ^ q) P) ∧
      Tendsto (fun n : ℕ => Real.log ((∫ ω, D₂ n ω ^ q ∂P) ^ (1 / q)) / n) atTop
        (𝓝 (-(1 - ξ * annularQ K ξ) * Real.log 2)) :=
    fun q hq hqQ => s07_referenceMomentInput_sharp hd hW K hH ρ hξ hQ hq hqQ
  exact s07_moment_rate_transfer hξ h1m h2m hSm h1pos h2pos h12 h21 hS h2 hp hpQ

end Fields

end PositiveQMetric

#print axioms PositiveQMetric.s07_holder_moment_le
#print axioms PositiveQMetric.s07_moment_rate_transfer
#print axioms PositiveQMetric.s07_annularQ_eq_pointQ
#print axioms PositiveQMetric.s07_referenceMomentInput_sharp
#print axioms PositiveQMetric.s07_pointMomentRateInput_sharp_small
#print axioms PositiveQMetric.s07_referenceMomentInput_conv
