import PositiveQMetric.S10.Quantiles
import PositiveQMetric.S10.Inputs
import PositiveQMetric.S10.RealRatios
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Fractional cutoffs: SV-10.9 and SV-10.10

Paper Theorem 11.1(1) and its proof, text lines 2093–2121 (PDF p. 39);
blueprint steps SV-10.9 (real deletion depth) and SV-10.10 (fractional bridge
and all-real (11.1)).

**Route (SIMPLER than the blueprint's SV-10.9).** Instead of repeating the
whole first-exit argument of Lemma 7.1 at a real physical scale, the real-depth
large gap is obtained from the *integer* large gap (SV-07.4) and a fractional
lower bridge `c_{n+θ} ≥ k c_n` for the crossing quantile itself. That bridge
splits the field exactly at coarse depth `θ ∈ [0,1]` ((2.10) with a real
coarse depth): the fine part rescaled by `2^θ` has cutoff `n`, and the
reference shell becomes a dilate by `2^θ ∈ [1,2]`. Every crossing of such a
dilate crosses one of two *fixed* thinner annuli (radii `√2R,2R` for
`θ ≤ 1/2`, radii `2R,2√2R` for `θ ≥ 1/2`), whose crossings have Lemma 5.2's
uniform inverse tail in `C_n` units. Since `C_n` and `c_n` are comparable after
Theorem 10.3 / SV-10.8, a fixed positive multiple of `c_n` is a lower bound
with probability `> 1-p₀`. No real-cutoff Theorem 11.1 input is used.

The random variables are parameters: `cr t` is the reference shell crossing at
real cutoff `t`, `g n θ` the infimum (resp. `gs n θ` the supremum) of the
coarse field of depth `θ` over the fixed working region, `fine n θ` the fine
crossing of the dilated shell, and `thin i n` the crossing at cutoff `n` of the
fixed thin annulus `i`. Their pointwise relations (`hsplit`) are the
deterministic consequences of (2.10) and the scaling of LFPP lengths; their law
relations (`hdom`) are (2.10)'s fine-field law together with crossing
monotonicity under inclusion of annuli.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- The stretched-exponential tail is eventually below any positive level. -/
theorem s10_stretched_tail_small {CA cA tA ε : ℝ} (hCA : 0 < CA) (hcA : 0 < cA)
    (hε : 0 < ε) :
    ∃ t : ℝ, tA ≤ t ∧ 2 ≤ t ∧ CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2)) ≤ ε := by
  set t := max (max tA 2) (2 / cA * (|Real.log (CA / ε)| + 1)) with ht
  have ht2 : 2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨t, (le_max_left _ _).trans (le_max_left _ _), ht2, ?_⟩
  have htpos : 0 < t := by linarith
  have hlog : Real.log (t + 2) ≤ 2 * t := by
    have := Real.log_le_sub_one_of_pos (show 0 < t + 2 by linarith)
    linarith
  have hlogpos : 0 < Real.log (t + 2) := Real.log_pos (by linarith)
  have hfrac : t / 2 ≤ t ^ 2 / Real.log (t + 2) := by
    rw [le_div_iff₀ hlogpos]
    nlinarith
  have hbig : |Real.log (CA / ε)| + 1 ≤ cA * t / 2 := by
    have h := le_max_right (max tA 2) (2 / cA * (|Real.log (CA / ε)| + 1))
    rw [← ht] at h
    have : 2 / cA * (|Real.log (CA / ε)| + 1) * cA = 2 * (|Real.log (CA / ε)| + 1) := by
      field_simp
    nlinarith
  have hexp : -cA * t ^ 2 / Real.log (t + 2) ≤ -Real.log (CA / ε) := by
    have h1 : cA * (t / 2) ≤ cA * (t ^ 2 / Real.log (t + 2)) :=
      mul_le_mul_of_nonneg_left hfrac hcA.le
    have h2 : -cA * t ^ 2 / Real.log (t + 2) = -(cA * (t ^ 2 / Real.log (t + 2))) := by ring
    rw [h2]
    have := le_abs_self (Real.log (CA / ε))
    nlinarith
  calc CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2))
      ≤ CA * Real.exp (-Real.log (CA / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCA.le
    _ = ε := by
      rw [Real.exp_neg, Real.exp_log (div_pos hCA hε)]
      field_simp

/-- **Fractional lower bridge for the crossing quantile** (the key step of
the SIMPLER route to SV-10.9). With `c t` the lower `p₀`-quantile of the
reference shell crossing at real cutoff `t`, there is `k'>0` with
`k' c_n ≤ c_{n+θ}` for all `n ∈ ℕ`, `θ ∈ [0,1]`. -/
theorem s10_crossing_fractional_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (cr : ℝ → Ω → ℝ) (hcr : ∀ t, Measurable (cr t)) (hcr0 : ∀ t ω, 0 ≤ cr t ω)
    {p₀ : ℝ≥0∞} (hp0 : 0 < p₀) (hp1 : p₀ < 1) {ξ : ℝ} (hξ : 0 < ξ)
    (g : ℕ → ℝ → Ω → ℝ) (fine : ℕ → ℝ → Ω → ℝ)
    (hsplit : ∀ (n : ℕ) (θ : ℝ) (ω : Ω), 0 ≤ θ → θ ≤ 1 →
      Real.exp (ξ * g n θ ω) * fine n θ ω / 2 ≤ cr ((n : ℝ) + θ) ω)
    (thin : Fin 2 → ℕ → Ω → ℝ)
    (hdom : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∃ i : Fin 2, ∀ x : ℝ,
      μ {ω | fine n θ ω < x} ≤ μ {ω | thin i n ω < x})
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ i, S05InverseCrossingTailInput μ (thin i) Cn)
    (hcoarse : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      μ {ω | g n θ ω < -M} ≤ ENNReal.ofReal ε)
    {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ n : ℕ, k * LQGMetric.lowerQuantile (μ.map (cr n)) p₀ ≤ Cn n) :
    ∃ k' : ℝ, 0 < k' ∧ ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      k' * LQGMetric.lowerQuantile (μ.map (cr n)) p₀ ≤
        LQGMetric.lowerQuantile (μ.map (cr ((n : ℝ) + θ))) p₀ := by
  set ε := p₀.toReal / 4 with hεdef
  have hp0r : 0 < p₀.toReal := ENNReal.toReal_pos hp0.ne' (hp1.trans ENNReal.one_lt_top).ne
  have hε : 0 < ε := by positivity
  obtain ⟨M, hM⟩ := hcoarse ε hε
  -- a threshold for each thin annulus, then the larger one by monotonicity
  have hT : ∀ i : Fin 2, ∃ t : ℝ, ∀ n,
      μ {ω | thin i n ω < Real.exp (-t) * Cn n} ≤ ENNReal.ofReal ε := by
    intro i
    obtain ⟨CA, hCA, cA, hcA, tA, -, hti⟩ := htail i
    obtain ⟨t, htA, -, hsmall⟩ := s10_stretched_tail_small (tA := tA) hCA hcA hε
    refine ⟨t, fun n => ?_⟩
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((hti n t htA).trans hsmall)
  obtain ⟨t₀, ht₀⟩ := hT 0
  obtain ⟨t₁, ht₁⟩ := hT 1
  set t := max t₀ t₁ with htdef
  have hTt : ∀ (i : Fin 2) (n : ℕ),
      μ {ω | thin i n ω < Real.exp (-t) * Cn n} ≤ ENNReal.ofReal ε := by
    intro i n
    have hmono : ∀ s : ℝ, s ≤ t → {ω | thin i n ω < Real.exp (-t) * Cn n} ⊆
        {ω | thin i n ω < Real.exp (-s) * Cn n} := by
      intro s hs ω hω
      exact lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith)) (hCn n).le)
    fin_cases i
    · exact (measure_mono (hmono t₀ (le_max_left _ _))).trans (ht₀ n)
    · exact (measure_mono (hmono t₁ (le_max_right _ _))).trans (ht₁ n)
  set k' := Real.exp (-(ξ * M)) * Real.exp (-t) * k / 2 with hk'
  have hk'pos : 0 < k' := by positivity
  refine ⟨k', hk'pos, fun n θ hθ0 hθ1 => ?_⟩
  set c := LQGMetric.lowerQuantile (μ.map (cr n)) p₀ with hc
  have hc0 : 0 ≤ c := by
    apply s10_le_lowerQuantile_of_lt (hcr _) hp0 hp1
    have : {ω | cr (n : ℝ) ω < 0} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact hcr0 _ ω
    rw [this, measure_empty]; exact hp0
  apply s10_le_lowerQuantile_of_lt (hcr _) hp0 hp1
  obtain ⟨i, hi⟩ := hdom n θ hθ0 hθ1
  have hsub : {ω | cr ((n : ℝ) + θ) ω < k' * c} ⊆
      {ω | g n θ ω < -M} ∪ {ω | fine n θ ω < Real.exp (-t) * Cn n} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hω
    obtain ⟨hg, hf⟩ := hnot
    have he : Real.exp (-(ξ * M)) ≤ Real.exp (ξ * g n θ ω) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hf' : Real.exp (-t) * k * c ≤ fine n θ ω := by
      have := mul_le_mul_of_nonneg_left (hcomp n) (Real.exp_pos (-t)).le
      linarith
    have hkc : 0 ≤ Real.exp (-t) * k * c := by positivity
    have hsp := hsplit n θ ω hθ0 hθ1
    have : Real.exp (-(ξ * M)) * (Real.exp (-t) * k * c) ≤
        Real.exp (ξ * g n θ ω) * fine n θ ω :=
      mul_le_mul he hf' hkc (Real.exp_pos _).le
    have : k' * c ≤ cr ((n : ℝ) + θ) ω := by
      rw [hk']; nlinarith
    linarith
  have hbound : μ {ω | cr ((n : ℝ) + θ) ω < k' * c} ≤ ENNReal.ofReal (2 * ε) := by
    calc _ ≤ μ ({ω | g n θ ω < -M} ∪ {ω | fine n θ ω < Real.exp (-t) * Cn n}) :=
          measure_mono hsub
      _ ≤ μ {ω | g n θ ω < -M} + μ {ω | fine n θ ω < Real.exp (-t) * Cn n} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε :=
          add_le_add (hM n θ hθ0 hθ1) ((hi _).trans (hTt i n))
      _ = ENNReal.ofReal (2 * ε) := by
          rw [← ENNReal.ofReal_add hε.le hε.le]; ring_nf
  refine lt_of_le_of_lt hbound ?_
  have : 2 * ε < p₀.toReal := by rw [hεdef]; linarith
  calc ENNReal.ofReal (2 * ε) < ENNReal.ofReal p₀.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hp0r).mpr this
    _ = p₀ := ENNReal.ofReal_toReal (hp1.trans ENNReal.one_lt_top).ne

/-- **SV-10.9.** Real deletion depth: for each `δ'>0` there is an integer
`M ≥ 1` such that for every integer residual cutoff `s` and every real depth
`v ≥ M`, `c_{s+v} ≥ c_s 2^{-(χ+δ')v}`. Proved from the integer large gap
(SV-07.4, `S07CrossingLargeGapInput`) and the fractional lower bridge
`s10_crossing_fractional_lower`: writing `v = k+θ`, `k=⌊v⌋`, the integer gap at
slack `δ'/2` leaves a spare factor `2^{(δ'/2)k}` that absorbs both `k'` and the
fractional exponent `(χ+δ')θ`. -/
theorem s10_real_depth_large_gap (c : ℝ → ℝ) (hc : ∀ t, 0 ≤ t → 0 < c t) {χ : ℝ}
    (hgap : S07CrossingLargeGapInput (fun n : ℕ => c n) χ)
    {k' : ℝ} (hk' : 0 < k')
    (hbridge : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → k' * c n ≤ c ((n : ℝ) + θ)) :
    ∀ δ' : ℝ, 0 < δ' → ∃ M : ℕ, 1 ≤ M ∧ ∀ s : ℕ, ∀ v : ℝ, (M : ℝ) ≤ v →
      c s * pow2 (-(χ + δ') * v) ≤ c ((s : ℝ) + v) := by
  intro δ' hδ'
  obtain ⟨M₁, hM₁⟩ := hgap (δ' / 2) (by positivity)
  set L := |χ + δ'| + |Real.logb 2 k'| with hL
  set M₂ := ⌈2 * L / δ'⌉₊ with hM₂
  refine ⟨max (max M₁ M₂) 1, le_max_right _ _, fun s v hv => ?_⟩
  have hv0 : 0 ≤ v := le_trans (Nat.cast_nonneg _) hv
  set k := ⌊v⌋₊ with hkdef
  have hkv : (k : ℝ) ≤ v := Nat.floor_le hv0
  have hvk : v < (k : ℝ) + 1 := Nat.lt_floor_add_one v
  have hMk : max (max M₁ M₂) 1 ≤ k := Nat.le_floor hv
  have hM₁k : M₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hMk)
  have hM₂k : M₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hMk)
  set θ := v - k with hθ
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hcs := hc s (Nat.cast_nonneg s)
  -- the two comparisons
  have h1 : k' * c ((s + k : ℕ) : ℝ) ≤ c ((s : ℝ) + v) := by
    have := hbridge (s + k) θ hθ0 hθ1
    have he : ((s + k : ℕ) : ℝ) + θ = (s : ℝ) + v := by push_cast; rw [hθ]; ring
    rwa [he] at this
  have h2 : c s * pow2 (-(χ + δ' / 2) * k) ≤ c ((s + k : ℕ) : ℝ) := hM₁ s k hM₁k
  -- the exponent bookkeeping
  have hLk : 2 * L / δ' ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hM₂k)
  have hLk' : L ≤ δ' / 2 * k := by
    rw [div_le_iff₀ hδ'] at hLk; linarith
  have hexp : -(χ + δ') * v ≤ Real.logb 2 k' + -(χ + δ' / 2) * k := by
    have hθabs : -|χ + δ'| ≤ (χ + δ') * θ := by
      rcases le_or_gt 0 (χ + δ') with h | h
      · have := mul_nonneg h hθ0; have := abs_nonneg (χ + δ'); linarith
      · rw [abs_of_neg h]; nlinarith
    have hlog := neg_abs_le (Real.logb 2 k')
    have hv' : v = k + θ := by rw [hθ]; ring
    rw [hv']
    nlinarith
  have hpow : pow2 (-(χ + δ') * v) ≤ k' * pow2 (-(χ + δ' / 2) * k) := by
    calc pow2 (-(χ + δ') * v) ≤ pow2 (Real.logb 2 k' + -(χ + δ' / 2) * k) := pow2_mono hexp
      _ = k' * pow2 (-(χ + δ' / 2) * k) := by
        unfold pow2
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk']
  calc c s * pow2 (-(χ + δ') * v) ≤ c s * (k' * pow2 (-(χ + δ' / 2) * k)) :=
        mul_le_mul_of_nonneg_left hpow hcs.le
    _ = k' * (c s * pow2 (-(χ + δ' / 2) * k)) := by ring
    _ ≤ k' * c ((s + k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hk'.le
    _ ≤ _ := h1

/-- **SV-10.10, lower bridge.** With (5.1) at real cutoffs (`c_t ≤ J b_t`, the
same finite concatenation with the same `J`), Theorem 10.3 at integer cutoffs
(`κ b_n ≤ c_n`) and the fractional crossing bridge, `b_{n+θ} ≥ k_frac b_n`. -/
theorem s10_point_fractional_lower (b c : ℝ → ℝ) {J κ k' : ℝ} (hJ : 0 < J)
    (hk' : 0 < k')
    (h51 : ∀ t, 0 ≤ t → c t ≤ J * b t) (h103 : ∀ n : ℕ, κ * b n ≤ c n)
    (hbridge : ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → k' * c n ≤ c ((n : ℝ) + θ)) :
    ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → (k' * κ / J) * b n ≤ b ((n : ℝ) + θ) := by
  intro n θ hθ0 hθ1
  have h1 := h51 ((n : ℝ) + θ) (by positivity)
  have h2 := hbridge n θ hθ0 hθ1
  have h3 := mul_le_mul_of_nonneg_left (h103 n) hk'.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hJ]
  nlinarith

/-- A bad-event bound `P[Y > x] ≤ 1-q` gives `P[Y ≤ x] ≥ q`. -/
theorem s10_prob_le_of_bad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {x q : ℝ} (hq1 : q ≤ 1)
    (hbad : μ {ω | x < Y ω} ≤ ENNReal.ofReal (1 - q)) :
    ENNReal.ofReal q ≤ μ {ω | Y ω ≤ x} := by
  have hmeas : MeasurableSet {ω | x < Y ω} := measurableSet_lt measurable_const hY
  have hcompl : {ω | Y ω ≤ x} = {ω | x < Y ω}ᶜ := by ext ω; simp [not_lt]
  rw [hcompl, prob_compl_eq_one_sub hmeas]
  calc ENNReal.ofReal q = 1 - ENNReal.ofReal (1 - q) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring
    _ ≤ 1 - μ {ω | x < Y ω} := tsub_le_tsub_left hbad 1

/-- Markov on a `p`-th power in normalized units. -/
theorem s10_markov_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) {p B K T : ℝ}
    (hp : 0 < p) (hB : 0 < B) (hT : 0 < T)
    (hint : Integrable (fun ω => (Y ω / B) ^ p) μ)
    (hmom : (∫ ω, (Y ω / B) ^ p ∂μ) ≤ K) :
    μ.real {ω | T * B < Y ω} ≤ K / T ^ p := by
  have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => Real.rpow_nonneg (div_nonneg (hY0 ω) hB.le) p) hint (T ^ p)
  have hsub : {ω | T * B < Y ω} ⊆ {ω | T ^ p ≤ (Y ω / B) ^ p} := by
    intro ω hω
    apply Real.rpow_le_rpow hT.le _ hp.le
    rw [le_div_iff₀ hB]; exact le_of_lt hω
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hTp.le).trans (hmark.trans hmom)
  rw [le_div_iff₀ hTp]; linarith

/-- **SV-10.10, upper bridge.** Split at coarse depth `θ`: the point distance at
cutoff `n+θ` is at most `exp(ξ sup G_θ)` times the fine point distance, whose
law is that of `D_n` on a dilated point geometry from a compact family. The
uniform `p`-moment of the latter in `B_n` units ((7.4), compact family), the
comparison `B_n ≤ K₁ b_n` (SV-10.8) and the uniform coarse supremum tail
(Lemma 2.5 at depth `θ ≤ 1`) give `b_{n+θ} ≤ K_frac b_n`. -/
theorem s10_point_fractional_upper
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Dp : ℝ → Ω → ℝ) (hDp : ∀ t, Measurable (Dp t)) {q ξ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hξ : 0 < ξ)
    (gs : ℕ → ℝ → Ω → ℝ) (fineP : ℕ → ℝ → Ω → ℝ) (hfine0 : ∀ n θ ω, 0 ≤ fineP n θ ω)
    (hsplit : ∀ (n : ℕ) (θ : ℝ) (ω : Ω), 0 ≤ θ → θ ≤ 1 →
      Dp ((n : ℝ) + θ) ω ≤ Real.exp (ξ * gs n θ ω) * fineP n θ ω)
    (hcoarse : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      μ {ω | M < gs n θ ω} ≤ ENNReal.ofReal ε)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n) {p K₁ : ℝ} (hp : 0 < p) (hK₁ : 0 < K₁)
    (hBb : ∀ n : ℕ, B n ≤ K₁ * LQGMetric.lowerQuantile (μ.map (Dp n)) (ENNReal.ofReal q))
    (hmom : ∃ K : ℝ, ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      Integrable (fun ω => (fineP n θ ω / B n) ^ p) μ ∧
      (∫ ω, (fineP n θ ω / B n) ^ p ∂μ) ≤ K) :
    ∃ Kf : ℝ, 0 < Kf ∧ ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      LQGMetric.lowerQuantile (μ.map (Dp ((n : ℝ) + θ))) (ENNReal.ofReal q) ≤
        Kf * LQGMetric.lowerQuantile (μ.map (Dp n)) (ENNReal.ofReal q) := by
  obtain ⟨K, hK⟩ := hmom
  set ε := (1 - q) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨M, hM⟩ := hcoarse ε hεpos
  set T := (|K| / ε + 1) ^ (1 / p) with hT
  have hTpos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hTp : T ^ p = |K| / ε + 1 := by
    rw [hT, ← Real.rpow_mul (by positivity), show 1 / p * p = 1 by field_simp, Real.rpow_one]
  have hKT : K / T ^ p ≤ ε := by
    rw [hTp, div_le_iff₀ (by positivity)]
    have := le_abs_self K
    have : |K| = |K| / ε * ε := by field_simp
    nlinarith [abs_nonneg K]
  refine ⟨Real.exp (ξ * M) * T * K₁, by positivity, fun n θ hθ0 hθ1 => ?_⟩
  set bn := LQGMetric.lowerQuantile (μ.map (Dp n)) (ENNReal.ofReal q) with hbn
  apply s10_lowerQuantile_le_of_le (hDp _) (ENNReal.ofReal_pos.mpr hq0)
    (ENNReal.ofReal_lt_one.mpr hq1)
  apply s10_prob_le_of_bad (hDp _) hq1.le
  have hsub : {ω | Real.exp (ξ * M) * T * K₁ * bn < Dp ((n : ℝ) + θ) ω} ⊆
      {ω | M < gs n θ ω} ∪ {ω | T * B n < fineP n θ ω} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hω
    obtain ⟨hg, hf⟩ := hnot
    have h1 := hsplit n θ ω hθ0 hθ1
    have h2 : Real.exp (ξ * gs n θ ω) * fineP n θ ω ≤ Real.exp (ξ * M) * (T * B n) :=
      mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hf (hfine0 _ _ _) (Real.exp_pos _).le
    have h3 : Real.exp (ξ * M) * (T * B n) ≤ Real.exp (ξ * M) * T * K₁ * bn := by
      have := mul_le_mul_of_nonneg_left (hBb n) (mul_nonneg (Real.exp_pos (ξ * M)).le hTpos.le)
      nlinarith
    linarith
  have hfineB : μ {ω | T * B n < fineP n θ ω} ≤ ENNReal.ofReal ε := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((s10_markov_power (hfine0 n θ) hp (hB n) hTpos
      (hK n θ hθ0 hθ1).1 (hK n θ hθ0 hθ1).2).trans hKT)
  calc _ ≤ μ ({ω | M < gs n θ ω} ∪ {ω | T * B n < fineP n θ ω}) := measure_mono hsub
    _ ≤ μ {ω | M < gs n θ ω} + μ {ω | T * B n < fineP n θ ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add (hM n θ hθ0 hθ1) hfineB
    _ = ENNReal.ofReal (1 - q) := by
      rw [← ENNReal.ofReal_add hεpos.le hεpos.le, hε]; ring_nf

end PositiveQMetric

#print axioms PositiveQMetric.s10_stretched_tail_small
#print axioms PositiveQMetric.s10_crossing_fractional_lower
#print axioms PositiveQMetric.s10_real_depth_large_gap
#print axioms PositiveQMetric.s10_point_fractional_lower
#print axioms PositiveQMetric.s10_point_fractional_upper
