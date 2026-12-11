import PositiveQMetric.S10.FractionalBridge
import SupercriticalLQGUniqueness.B2.DG20Conc.LaneCTailMoment

/-!
# Uniform inverse crossing tails and moments at real cutoffs

SV-10.11, paper Theorem 11.1(2), text lines 2081–2087 and its proof
(2093–2121), PDF p. 39.

Write `t = n+θ`, `θ ∈ [0,1]`. Pointwise, every crossing of the fixed annulus at
cutoff `t` is at least `exp(ξ inf G_θ)/2` times the fine crossing of its `2^θ`
dilate at cutoff `n` ((2.10) with real coarse depth), and that fine crossing is
stochastically dominated from below by a crossing of one of two fixed thinner
annuli at cutoff `n`. A union bound separates failure of the fine crossing at
half the logarithmic threshold (Lemma 5.2 in `C_n` units, transferred through
`b_{n+θ} ≤ K_f b_n ≤ K_f K C_n`, SV-10.10/SV-10.8) from failure of the
bounded-depth coarse infimum (Gaussian tail, Lemma 2.5). Independence is not
used. The tail is stated in the (5.5) shape `exp(-c u²/log(u+2))` at threshold
`e^{-u} b_t`; with `T = e^u` this is `exp(-c (log T)²/log(log T+2))`, which for
`T ≥ e^e` is the paper's `exp(-c' (log T)²/log log T)` up to the constant.
The moments then follow from the tail by the same scalar adapter as SV-05.6,
here stated for an arbitrary index type so that it covers all real cutoffs
with one constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- The SV-05.6 scalar tail-to-moment adapter for an arbitrary index type
(the proof of `inverse_moment_of_crossing_tail`, `S05/InverseMoment.lean`,
does not use that the index is `ℕ`). -/
theorem s10_inverse_moment_of_tail {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (C : ι → ℝ) (T : ι → Ω → ℝ) (hCpos : ∀ n, 0 < C n)
    (hTpos : ∀ n ω, 0 < T n ω) (hT : ∀ n, Measurable (T n))
    {CA cA tA : ℝ} (hCA : 0 < CA) (hcA : 0 < cA) (_htA : 2 ≤ tA)
    (htail : ∀ n : ι, ∀ t : ℝ, tA ≤ t →
      P.real {ω | T n ω < Real.exp (-t) * C n} ≤
        CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)))
    {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ι,
      Integrable (fun ω => (C n / T n ω) ^ s) P ∧
        (∫ ω, (C n / T n ω) ^ s ∂P) ≤ M := by
  let Y := fun n ω => max 0 (Real.log (C n / T n ω))
  have hY0 : ∀ n ω, 0 ≤ Y n ω := fun n ω => le_max_left _ _
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    measurable_const.max ((measurable_const.div (hT n)).log)
  let xMin := max 4 (2 * tA)
  have hMin : 0 ≤ xMin := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hYtail (n : ι) (t : ℝ) (ht : xMin < t) :
      P {ω | t ≤ Y n ω} ≤
        ENNReal.ofReal (1 * CA * Real.exp (-(cA / 4) * t ^ 2 / Real.log t)) := by
    have ht4 : 4 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htA' : tA ≤ t / 2 := by
      have := lt_of_le_of_lt (le_max_right _ _) ht
      linarith
    have hsub : {ω | t ≤ Y n ω} ⊆ {ω | T n ω < Real.exp (-(t / 2)) * C n} := by
      intro ω hω
      have hlog : t ≤ Real.log (C n / T n ω) := by
        exact (le_max_iff.mp hω).resolve_left (by linarith)
      have hexp : Real.exp (t / 2) < C n / T n ω :=
        (Real.lt_log_iff_exp_lt (div_pos (hCpos n) (hTpos n ω))).mp (by linarith)
      have hd := (lt_div_iff₀ (hTpos n ω)).mp hexp
      rw [Real.exp_neg]
      apply (lt_inv_mul_iff₀ (Real.exp_pos (t / 2))).mpr
      nlinarith
    have hp := (measureReal_mono hsub).trans (htail n (t / 2) htA')
    have hlogpos : 0 < Real.log (t / 2 + 2) := Real.log_pos (by linarith)
    have hlogle : Real.log (t / 2 + 2) ≤ Real.log t :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    have hexple : -cA * (t / 2) ^ 2 / Real.log (t / 2 + 2) ≤
        -(cA / 4) * t ^ 2 / Real.log t := by
      have hh := div_le_div_of_nonneg_left
        (show 0 ≤ cA * (t / 2) ^ 2 by positivity) hlogpos hlogle
      calc
        _ = -(cA * (t / 2) ^ 2 / Real.log (t / 2 + 2)) := by ring
        _ ≤ -(cA * (t / 2) ^ 2 / Real.log t) := neg_le_neg hh
        _ = _ := by ring
    have hp' := hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexple) hCA.le)
    apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
    rw [one_mul, ENNReal.toReal_ofReal (by positivity)]
    exact hp'
  let M := Real.exp (s * max xMin
    (LQGMetric.DDDF.T20B.tailX0 s 1 CA (cA / 4))) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, fun n => ?_⟩
  have hb := SupercriticalLQGUniqueness.B2.DG20Conc.laneC_lintegral_exp_le_of_tail_logsq_above
    (P := P) (hY0 n) (hYm n).aemeasurable hs (by norm_num : (0 : ℝ) ≤ 1)
    hCA (by positivity : 0 < cA / 4) hMin (hYtail n)
  have hpoint (ω : Ω) : (C n / T n ω) ^ s ≤ Real.exp (s * Y n ω) := by
    rw [Real.rpow_def_of_pos (div_pos (hCpos n) (hTpos n ω))]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left
      (le_max_right 0 (Real.log (C n / T n ω))) hs.le
    simpa only [Y, mul_comm] using this
  have hnonneg : ∀ ω, 0 ≤ (C n / T n ω) ^ s := fun ω => Real.rpow_nonneg
    (div_pos (hCpos n) (hTpos n ω)).le _
  have hmeas : Measurable (fun ω => (C n / T n ω) ^ s) :=
    (measurable_const.div (hT n)).pow_const s
  have hlin : (∫⁻ ω, ENNReal.ofReal ((C n / T n ω) ^ s) ∂P) ≤ ENNReal.ofReal M :=
    (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpoint ω)).trans hb
  have hint : Integrable (fun ω => (C n / T n ω) ^ s) P := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)).mpr
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
    hmeas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
    (ENNReal.toReal_ofReal hM.le)

/-- **SV-10.11, tail.** Uniform lower tail of the crossing of a fixed annulus
at every real cutoff `n+θ`, in units of the point normalizer `b_{n+θ}`. -/
theorem s10_real_inverse_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℝ} (hξ : 0 < ξ)
    (cross : ℝ → Ω → ℝ) (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    (g : ℕ → ℝ → Ω → ℝ) (fine : ℕ → ℝ → Ω → ℝ)
    (hsplit : ∀ (n : ℕ) (θ : ℝ) (ω : Ω), 0 ≤ θ → θ ≤ 1 →
      Real.exp (ξ * g n θ ω) * fine n θ ω / 2 ≤ cross ((n : ℝ) + θ) ω)
    (thin : Fin 2 → ℕ → Ω → ℝ)
    (hdom : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∃ i : Fin 2, ∀ x : ℝ,
      μ {ω | fine n θ ω < x} ≤ μ {ω | thin i n ω < x})
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ i, S05InverseCrossingTailInput μ (thin i) Cn)
    (hgauss : ∃ Cg cg : ℝ, 0 < Cg ∧ 0 < cg ∧ ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      ∀ x : ℝ, 0 ≤ x → μ.real {ω | g n θ ω < -x} ≤ Cg * Real.exp (-cg * x ^ 2))
    {K Kf : ℝ} (hK : 0 < K) (hKf : 0 < Kf)
    (hbC : ∀ n : ℕ, b n ≤ K * Cn n)
    (hfrac : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → b ((n : ℝ) + θ) ≤ Kf * b n) :
    ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ u₀ ∧ ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      ∀ u : ℝ, u₀ ≤ u →
        μ.real {ω | cross ((n : ℝ) + θ) ω < Real.exp (-u) * b ((n : ℝ) + θ)} ≤
          C * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by
  obtain ⟨Cg, cg, hCg, hcg, hg⟩ := hgauss
  obtain ⟨CA₀, hCA₀, cA₀, hcA₀, tA₀, htA₀, h₀⟩ := htail 0
  obtain ⟨CA₁, hCA₁, cA₁, hcA₁, tA₁, htA₁, h₁⟩ := htail 1
  set L := Real.log (2 * Kf * K) with hL
  set CA := max CA₀ CA₁
  set cA := min cA₀ cA₁
  set tA := max tA₀ tA₁
  have hCA : 0 < CA := lt_max_of_lt_left hCA₀
  have hcA : 0 < cA := lt_min hcA₀ hcA₁
  have hthin : ∀ (i : Fin 2) (n : ℕ) (v : ℝ), tA ≤ v →
      μ.real {ω | thin i n ω < Real.exp (-v) * Cn n} ≤
        CA * Real.exp (-cA * v ^ 2 / Real.log (v + 2)) := by
    intro i n v hv
    have hlog : 0 < Real.log (v + 2) := Real.log_pos (by
      have := le_max_left tA₀ tA₁; linarith)
    have hexpo (c' : ℝ) (hc' : cA ≤ c') :
        Real.exp (-c' * v ^ 2 / Real.log (v + 2)) ≤
          Real.exp (-cA * v ^ 2 / Real.log (v + 2)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff_of_pos_right hlog]
      nlinarith [sq_nonneg v]
    fin_cases i
    · refine (h₀ n v ((le_max_left _ _).trans hv)).trans ?_
      exact mul_le_mul (le_max_left _ _) (hexpo cA₀ (min_le_left _ _))
        (Real.exp_pos _).le hCA.le
    · refine (h₁ n v ((le_max_right _ _).trans hv)).trans ?_
      exact mul_le_mul (le_max_right _ _) (hexpo cA₁ (min_le_right _ _))
        (Real.exp_pos _).le hCA.le
  set u₀ := max (max 2 (4 * tA)) (4 * |L| + 4) with hu₀
  set c := min (cA / 16) (cg / (4 * ξ ^ 2)) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨CA + Cg, c, u₀, by positivity, hcpos, (le_max_left _ _).trans (le_max_left _ _),
    fun n θ hθ0 hθ1 u hu => ?_⟩
  have hu2 : 2 ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hutA : 4 * tA ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have huL : 4 * |L| + 4 ≤ u := (le_max_right _ _).trans hu
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = u / 2 - L := ⟨_, rfl⟩
  have hvlow : u / 4 ≤ v := by have := le_abs_self L; rw [hv]; linarith
  have hvup : v ≤ u := by have := neg_abs_le L; rw [hv]; linarith
  have hvtA : tA ≤ v := by linarith
  obtain ⟨i, hi⟩ := hdom n θ hθ0 hθ1
  -- the inclusion of bad events
  have hsub : {ω | cross ((n : ℝ) + θ) ω < Real.exp (-u) * b ((n : ℝ) + θ)} ⊆
      {ω | g n θ ω < -(u / (2 * ξ))} ∪ {ω | fine n θ ω < Real.exp (-v) * Cn n} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hω
    obtain ⟨hgω, hfω⟩ := hnot
    have he : Real.exp (-(u / 2)) ≤ Real.exp (ξ * g n θ ω) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hgω hξ.le
      have h2 : ξ * -(u / (2 * ξ)) = -(u / 2) := by field_simp
      linarith
    have hev : Real.exp (-v) = Real.exp (-(u / 2)) * (2 * Kf * K) := by
      rw [hv, show -(u / 2 - L) = -(u / 2) + L by ring, Real.exp_add, hL,
        Real.exp_log (by positivity)]
    have hpos : 0 ≤ Real.exp (-v) * Cn n := by have := hCn n; positivity
    have h1 : Real.exp (-(u / 2)) * (Real.exp (-v) * Cn n) ≤
        Real.exp (ξ * g n θ ω) * fine n θ ω := mul_le_mul he hfω hpos (Real.exp_pos _).le
    have h2 := hsplit n θ ω hθ0 hθ1
    have h3 : Real.exp (-u) * b ((n : ℝ) + θ) ≤
        Real.exp (-(u / 2)) * (Real.exp (-v) * Cn n) / 2 := by
      rw [hev]
      have hb1 := hfrac n θ hθ0 hθ1
      have hb2 := hbC n
      have hexp2 : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp2]
      have hE : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
      have : b ((n : ℝ) + θ) ≤ Kf * K * Cn n := by nlinarith
      have : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) * b ((n : ℝ) + θ) ≤
          Real.exp (-(u / 2)) * Real.exp (-(u / 2)) * (Kf * K * Cn n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    linarith
  have hlogu : 1 ≤ Real.log (u + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hlogpos : 0 < Real.log (u + 2) := by linarith
  -- the two tails
  have hgt : μ.real {ω | g n θ ω < -(u / (2 * ξ))} ≤
      Cg * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by
    refine (hg n θ hθ0 hθ1 (u / (2 * ξ)) (by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCg.le
    apply Real.exp_le_exp.mpr
    have hsq : (u / (2 * ξ)) ^ 2 = u ^ 2 / (4 * ξ ^ 2) := by field_simp; ring
    rw [hsq]
    have hc2 : c ≤ cg / (4 * ξ ^ 2) := min_le_right _ _
    have hA : c * u ^ 2 / Real.log (u + 2) ≤ c * u ^ 2 := by
      rw [div_le_iff₀ hlogpos]
      have h0 : 0 ≤ c * u ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlogu h0]
    have hB : c * u ^ 2 ≤ cg * (u ^ 2 / (4 * ξ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hc2 (sq_nonneg u)
      calc c * u ^ 2 ≤ cg / (4 * ξ ^ 2) * u ^ 2 := this
        _ = _ := by ring
    have e1 : -c * u ^ 2 / Real.log (u + 2) = -(c * u ^ 2 / Real.log (u + 2)) := by ring
    have e2 : -cg * (u ^ 2 / (4 * ξ ^ 2)) = -(cg * (u ^ 2 / (4 * ξ ^ 2))) := by ring
    rw [e1, e2]; linarith
  have hft : μ.real {ω | fine n θ ω < Real.exp (-v) * Cn n} ≤
      CA * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by
    have hm : μ.real {ω | fine n θ ω < Real.exp (-v) * Cn n} ≤
        μ.real {ω | thin i n ω < Real.exp (-v) * Cn n} := by
      simp only [measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hi _)
    refine hm.trans ((hthin i n v hvtA).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hCA.le
    apply Real.exp_le_exp.mpr
    have hvpos : 0 < v := by linarith
    have hlogv : 0 < Real.log (v + 2) := Real.log_pos (by linarith)
    have hlogle : Real.log (v + 2) ≤ Real.log (u + 2) := Real.log_le_log (by linarith) (by linarith)
    have hv2 : u ^ 2 / 16 ≤ v ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hvlow 2
      have e : (u / 4) ^ 2 = u ^ 2 / 16 := by ring
      linarith
    have hc1 : c ≤ cA / 16 := min_le_left _ _
    have hX : c * u ^ 2 / Real.log (u + 2) ≤ cA * v ^ 2 / Real.log (v + 2) := by
      calc c * u ^ 2 / Real.log (u + 2) ≤ (cA / 16) * u ^ 2 / Real.log (u + 2) := by
            apply div_le_div_of_nonneg_right _ hlogpos.le
            exact mul_le_mul_of_nonneg_right hc1 (sq_nonneg u)
        _ ≤ cA * v ^ 2 / Real.log (u + 2) := by
            apply div_le_div_of_nonneg_right _ hlogpos.le
            have := mul_le_mul_of_nonneg_left hv2 hcA.le
            have e : cA / 16 * u ^ 2 = cA * (u ^ 2 / 16) := by ring
            linarith
        _ ≤ cA * v ^ 2 / Real.log (v + 2) :=
            div_le_div_of_nonneg_left (by positivity) hlogv hlogle
    have e1 : -c * u ^ 2 / Real.log (u + 2) = -(c * u ^ 2 / Real.log (u + 2)) := by ring
    have e2 : -cA * v ^ 2 / Real.log (v + 2) = -(cA * v ^ 2 / Real.log (v + 2)) := by ring
    rw [e1, e2]; linarith
  calc μ.real {ω | cross ((n : ℝ) + θ) ω < Real.exp (-u) * b ((n : ℝ) + θ)}
      ≤ μ.real ({ω | g n θ ω < -(u / (2 * ξ))} ∪ {ω | fine n θ ω < Real.exp (-v) * Cn n}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | g n θ ω < -(u / (2 * ξ))} +
        μ.real {ω | fine n θ ω < Real.exp (-v) * Cn n} := measureReal_union_le _ _
    _ ≤ Cg * Real.exp (-c * u ^ 2 / Real.log (u + 2)) +
        CA * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := add_le_add hgt hft
    _ = (CA + Cg) * Real.exp (-c * u ^ 2 / Real.log (u + 2)) := by ring

/-- **SV-10.11, moments.** For every `q'>0` the inverse crossing moment in
`b_t` units is bounded uniformly over all real cutoffs `t ≥ 0`. The tail
constants do not depend on `q'`. -/
theorem s10_real_inverse_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (cross : ℝ → Ω → ℝ) (hcross : ∀ t, Measurable (cross t))
    (hcrpos : ∀ t ω, 0 < cross t ω) (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    {C c u₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (hu₀ : 2 ≤ u₀)
    (htail : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ u : ℝ, u₀ ≤ u →
      μ.real {ω | cross ((n : ℝ) + θ) ω < Real.exp (-u) * b ((n : ℝ) + θ)} ≤
        C * Real.exp (-c * u ^ 2 / Real.log (u + 2)))
    {q' : ℝ} (hq' : 0 < q') :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      Integrable (fun ω => (b t / cross t ω) ^ q') μ ∧
      (∫ ω, (b t / cross t ω) ^ q' ∂μ) ≤ K := by
  obtain ⟨K, hK, hmom⟩ := s10_inverse_moment_of_tail (ι := {t : ℝ // 0 ≤ t}) μ
    (fun t => b t.1) (fun t => cross t.1) (fun t => hb t.1 t.2) (fun t ω => hcrpos t.1 ω)
    (fun t => hcross t.1) hC hc hu₀ (fun t u hu => by
      have ht := t.2
      have h := htail ⌊t.1⌋₊ (t.1 - ⌊t.1⌋₊) (by linarith [Nat.floor_le ht])
        (by linarith [Nat.lt_floor_add_one t.1]) u hu
      simpa only [add_sub_cancel] using h) hq'
  exact ⟨K, hK, fun t ht => hmom ⟨t, ht⟩⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10_inverse_moment_of_tail
#print axioms PositiveQMetric.s10_real_inverse_tail
#print axioms PositiveQMetric.s10_real_inverse_moments
