import PositiveQMetric.S10.CommonCore
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# SV-10.13: the uncapped common core at every real cutoff

Paper Theorem 11.1(4), text lines 2097–2099 and 2105–2121 (PDF p. 39);
blueprint step SV-10.13.

At a real cutoff `t = N+θ` the exact split (2.10) at coarse depth `θ` writes the
field as a bounded-depth coarse field `G_θ` plus a fine field which, rescaled by
`2^θ`, has cutoff `N`. Proposition 8.2 for the fine field (in `b_N ≍ B_N`
units, SV-10.8) gives at every mesh depth `L'` a core whose attachment
coefficient is `C 2^{-cL'}` **for the fine metric**. Transported to the actual
metric, lengths and distances change by factors between `2^{-θ}e^{ξ inf G}` and
`2^{-θ}e^{ξ sup G}`, so the transported coefficient is `C 2^{-cL'}e^{ξ osc G}` —
a random factor, which the blueprint forbids leaving in the conclusion.

**Route (the adaptive-depth adapter of XR-1's XR-F01 repair).** Choose the
fine mesh depth *after* seeing the coarse field and *before* any arm:
`L' = L + k(ω)` with `k(ω) = ⌈Gm(ω)/κ⌉`, `Gm = max(|sup G|,|inf G|)`,
`κ = c log 2/(2ξ)`. Then `C 2^{-cL'} e^{ξ osc} ≤ C 2^{-cL}` deterministically,
and the core variable `Y = K_b e^{ξ Gm} Y^f_{L+k(ω)}` has
`E Y^q ≤ exp(C'_q L)`: on `{k(ω)=k}` the weight is at most `e^{qξκk}`, the
Gaussian tail of `Gm` gives `P[k(ω)=k] ≤ G₀ e^{-βk²}`, and Cauchy–Schwarz
against `E (Y^f_{L+k})^{2q} ≤ e^{C_{2q}(L+k)}` leaves a summable series. This
replaces the blueprint's parameterization of the §8 construction by the
terminal residue θ (SIMPLER: no §8 internals are reopened); the deterministic
relative coefficient is preserved, as the blueprint requires.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- Completing the square: `e^{γk - βk²} ≤ e^{(γ+1)²/(4β)} e^{-k}`. -/
theorem s10_exp_quadratic_le {γ β x : ℝ} (hβ : 0 < β) :
    Real.exp (γ * x - β * x ^ 2) ≤ Real.exp ((γ + 1) ^ 2 / (4 * β)) * Real.exp (-x) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ (2 * β * x - (γ + 1)) ^ 2 / (4 * β) := by positivity
  have e : (2 * β * x - (γ + 1)) ^ 2 / (4 * β) =
      β * x ^ 2 - (γ + 1) * x + (γ + 1) ^ 2 / (4 * β) := by
    field_simp; ring
  linarith

/-- **The adaptive-depth moment estimate** behind SV-10.13. Let `Gm ≥ 0` have
a Gaussian tail, `k(ω) = ⌈Gm(ω)/κ⌉`, and let `W k` be nonnegative variables with
`E (W k)² ≤ e^{C₂(L+k)}`. Then
`E[e^{r Gm} W_{k(ω)}] ≤ c₀ e^{C₂ L/2}` with `c₀` independent of `L`. -/
theorem s10_adaptive_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {Cg cg κ r C₂ : ℝ} (hCg : 1 ≤ Cg) (hcg : 0 < cg) (hκ : 0 < κ) (hr : 0 ≤ r)
    (_hC₂ : 0 ≤ C₂) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Gm : Ω → ℝ), Measurable Gm →
      (∀ x : ℝ, 0 ≤ x → μ {ω | x < Gm ω} ≤ ENNReal.ofReal (Cg * Real.exp (-cg * x ^ 2))) →
      ∀ (L : ℝ) (W : ℕ → Ω → ℝ≥0∞), (∀ k, Measurable (W k)) →
      (∀ k : ℕ, (∫⁻ ω, W k ω ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (Real.exp (C₂ * (L + k)))) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (r * Gm ω)) * W ⌈Gm ω / κ⌉₊ ω ∂μ) ≤
        ENNReal.ofReal (c₀ * Real.exp (C₂ * L / 2)) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = cg * κ ^ 2 / 2 := ⟨_, rfl⟩
  have hβpos : 0 < β := by rw [hβ]; positivity
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, G₀ = Cg * Real.exp (cg * κ ^ 2) := ⟨_, rfl⟩
  have hG₀pos : 0 < G₀ := by rw [hG₀]; positivity
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = r * κ + C₂ / 2 := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 2 * Real.sqrt G₀ * Real.exp ((γ + 1) ^ 2 / (4 * (β / 2))) :=
    ⟨_, rfl⟩
  refine ⟨c₀, by rw [hc₀]; positivity, fun Gm hGm htail L W hW hW2 => ?_⟩
  set kf : Ω → ℕ := fun ω => ⌈Gm ω / κ⌉₊ with hkf
  have hkfm : Measurable kf := Nat.measurable_ceil.comp (hGm.div_const κ)
  set A : ℕ → Set Ω := fun k => kf ⁻¹' {k} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => hkfm (measurableSet_singleton k)
  -- probability of each depth level
  have hAprob : ∀ k : ℕ, μ (A k) ≤ ENNReal.ofReal (G₀ * Real.exp (-β * (k : ℝ) ^ 2)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.exp_zero, mul_one, hG₀]
      nlinarith [Real.one_le_exp (show 0 ≤ cg * κ ^ 2 by positivity)]
    · have hsub : A k ⊆ {ω | κ * ((k : ℝ) - 1) < Gm ω} := by
        intro ω hω
        simp only [hA, mem_preimage, mem_singleton_iff, hkf] at hω
        simp only [mem_ofPred_eq]
        have h1 := ((Nat.ceil_eq_iff (by omega)).mp hω).1
        rw [Nat.cast_sub (by omega), Nat.cast_one, lt_div_iff₀ hκ] at h1
        linarith
      have hx : 0 ≤ κ * ((k : ℝ) - 1) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      refine (measure_mono hsub).trans ((htail _ hx).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [hG₀, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : ((k : ℝ) - 1) ^ 2 ≥ (k : ℝ) ^ 2 / 2 - 1 := by nlinarith [sq_nonneg ((k : ℝ) - 2)]
      have : cg * κ ^ 2 * (((k : ℝ) - 1) ^ 2) ≥ cg * κ ^ 2 * ((k : ℝ) ^ 2 / 2 - 1) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      rw [hβ]
      nlinarith
  -- the pointwise decomposition along the depth levels
  set term : ℕ → Ω → ℝ≥0∞ := fun k =>
    (A k).indicator (fun ω => ENNReal.ofReal (Real.exp (r * κ * k)) * W k ω) with hterm
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (r * Gm ω)) * W (kf ω) ω ≤ ∑' k, term k ω := by
    intro ω
    refine le_trans ?_ (ENNReal.le_tsum (kf ω))
    have hmem : ω ∈ A (kf ω) := by simp [hA]
    simp only [hterm, indicator_of_mem hmem]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) bot_le
    have : Gm ω / κ ≤ (kf ω : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hκ] at this
    have h2 := mul_le_mul_of_nonneg_left this hr
    linarith
  have htm : ∀ k, Measurable (term k) := fun k =>
    ((measurable_const.mul (hW k))).indicator (hAm k)
  -- each level by Cauchy–Schwarz
  have hlevel : ∀ k : ℕ, (∫⁻ ω, term k ω ∂μ) ≤ ENNReal.ofReal (Real.sqrt G₀ *
      Real.exp (C₂ * L / 2) * (Real.exp ((γ + 1) ^ 2 / (4 * (β / 2))) * Real.exp (-(k : ℝ)))) := by
    intro k
    set f : Ω → ℝ≥0∞ := (A k).indicator 1 with hf
    set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (r * κ * k)) * W k ω with hg
    have hfg : term k = f * g := by
      ext ω
      by_cases hω : ω ∈ A k <;> simp [hterm, hf, hg, hω]
    have hfm : Measurable f := measurable_const.indicator (hAm k)
    have hgm : Measurable g := measurable_const.mul (hW k)
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hfm.aemeasurable hgm.aemeasurable
    rw [hfg]
    refine hH.trans ?_
    have hf2 : (∫⁻ ω, f ω ^ (2 : ℝ) ∂μ) = μ (A k) := by
      have : (fun ω => f ω ^ (2 : ℝ)) = (A k).indicator 1 := by
        ext ω; by_cases hω : ω ∈ A k <;> simp [hf, hω]
      rw [this, lintegral_indicator_one (hAm k)]
    have hg2 : (∫⁻ ω, g ω ^ (2 : ℝ) ∂μ) ≤
        ENNReal.ofReal (Real.exp (r * κ * k) ^ 2 * Real.exp (C₂ * (L + k))) := by
      have : (fun ω => g ω ^ (2 : ℝ)) =
          fun ω => ENNReal.ofReal (Real.exp (r * κ * k) ^ 2) * W k ω ^ (2 : ℝ) := by
        ext ω
        simp only [hg]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num)]
        norm_cast
      rw [this, lintegral_const_mul _ ((hW k).pow_const _), ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact hW2 k
    rw [hf2]
    calc μ (A k) ^ (1 / (2 : ℝ)) * (∫⁻ ω, g ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal (G₀ * Real.exp (-β * (k : ℝ) ^ 2)) ^ (1 / (2 : ℝ)) *
            ENNReal.ofReal (Real.exp (r * κ * k) ^ 2 * Real.exp (C₂ * (L + k))) ^ (1 / (2 : ℝ)) := by
          gcongr
          · exact hAprob k
      _ = ENNReal.ofReal ((G₀ * Real.exp (-β * (k : ℝ) ^ 2)) ^ (1 / (2 : ℝ)) *
            (Real.exp (r * κ * k) ^ 2 * Real.exp (C₂ * (L + k))) ^ (1 / (2 : ℝ))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (G₀ * Real.exp (-β * (k : ℝ) ^ 2)) ^ (1 / (2 : ℝ)) =
              Real.sqrt G₀ * Real.exp (-β * (k : ℝ) ^ 2 / 2) := by
            rw [Real.mul_rpow hG₀pos.le (Real.exp_pos _).le, ← Real.sqrt_eq_rpow,
              ← Real.exp_mul]
            ring_nf
          have h2 : (Real.exp (r * κ * k) ^ 2 * Real.exp (C₂ * (L + k))) ^ (1 / (2 : ℝ)) =
              Real.exp (r * κ * k + C₂ * (L + k) / 2) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_mul]
            ring_nf
          rw [h1, h2]
          have hq := s10_exp_quadratic_le (γ := γ) (x := (k : ℝ)) (show 0 < β / 2 by positivity)
          have e : Real.exp (-β * (k : ℝ) ^ 2 / 2) * Real.exp (r * κ * k + C₂ * (L + k) / 2) =
              Real.exp (C₂ * L / 2) * Real.exp (γ * k - β / 2 * (k : ℝ) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add, hγ]; ring_nf
          calc Real.sqrt G₀ * Real.exp (-β * (k : ℝ) ^ 2 / 2) *
                Real.exp (r * κ * k + C₂ * (L + k) / 2)
              = Real.sqrt G₀ * (Real.exp (C₂ * L / 2) * Real.exp (γ * k - β / 2 * (k : ℝ) ^ 2)) := by
                rw [mul_assoc, e]
            _ ≤ Real.sqrt G₀ * (Real.exp (C₂ * L / 2) *
                (Real.exp ((γ + 1) ^ 2 / (4 * (β / 2))) * Real.exp (-(k : ℝ)))) := by
                gcongr
            _ = _ := by ring
  -- sum the levels
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ,
      D₀ = Real.sqrt G₀ * Real.exp (C₂ * L / 2) * Real.exp ((γ + 1) ^ 2 / (4 * (β / 2))) :=
    ⟨_, rfl⟩
  have hD₀pos : 0 ≤ D₀ := by rw [hD₀]; positivity
  have he1 : ENNReal.ofReal (Real.exp (-1)) ≤ 2⁻¹ := by
    have : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    calc ENNReal.ofReal (Real.exp (-1)) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal this
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have hgeo : (∑' k : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ k) ≤ 2 := by
    rw [ENNReal.tsum_geometric]
    have h1 : (2⁻¹ : ℝ≥0∞) ≤ 1 - ENNReal.ofReal (Real.exp (-1)) := by
      rw [ENNReal.le_sub_iff_add_le_right (by finiteness) (he1.trans (by norm_num))]
      calc 2⁻¹ + ENNReal.ofReal (Real.exp (-1)) ≤ 2⁻¹ + 2⁻¹ := add_le_add le_rfl he1
        _ = 1 := ENNReal.inv_two_add_inv_two
    calc (1 - ENNReal.ofReal (Real.exp (-1)))⁻¹ ≤ (2⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr h1
      _ = 2 := inv_inv 2
  calc (∫⁻ ω, ENNReal.ofReal (Real.exp (r * Gm ω)) * W ⌈Gm ω / κ⌉₊ ω ∂μ)
      ≤ ∫⁻ ω, ∑' k, term k ω ∂μ := lintegral_mono hpt
    _ = ∑' k, ∫⁻ ω, term k ω ∂μ := lintegral_tsum fun k => (htm k).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal D₀ * ENNReal.ofReal (Real.exp (-1)) ^ k := by
        apply ENNReal.tsum_le_tsum
        intro k
        refine (hlevel k).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul hD₀pos,
          ← Real.exp_nat_mul, hD₀]
        congr 1; ring_nf
    _ = ENNReal.ofReal D₀ * ∑' k : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ k := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal D₀ * 2 := by gcongr
    _ = ENNReal.ofReal (c₀ * Real.exp (C₂ * L / 2)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hD₀pos, hD₀, hc₀]
        congr 1; ring

/-- **SV-10.13, adaptive-depth route** (uncapped core at real cutoffs, with a
deterministic relative coefficient). Index `i` runs over real cutoffs. For
each `i`, `htrans` is Proposition 8.2 for the fine field (cutoff `N`, units
`B_N`, core variable `Y^f_{i,L}` with (8.2)'s moments), transported to the
actual metric at cutoff `t = N+θ` by (2.10) and LFPP scaling: the transported
budget gains the factor `e^{ξ Gm}` and the coefficient the factor
`e^{2ξ Gm} ≥ e^{ξ osc}`. With `B_N ≤ K_b b_t` (SV-10.8/SV-10.10) and the
Gaussian tail of `Gm` (Lemma 2.5 at depth `θ ≤ 1`), the adaptive depth
`L + ⌈Gm/κ⌉` gives, for every `L ≥ L₀`, a core with coefficient `C 2^{-cL}` and
budget `≤ b_t Y_{t,L}` with `E Y^q ≤ exp(C'_q L)`, `C'_q` independent of `t,L`. -/
theorem s10_real_core_adaptive
    {ι Ω E Arm : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ι → Ω → ExtMetric E) (U : Set E) (armRange : Arm → Set U)
    (len : ι → Ω → Arm → ℝ≥0∞) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    {ξ C c : ℝ} (hξ : 0 < ξ) (hC : 0 ≤ C) (hc : 0 < c)
    (Gm : ι → Ω → ℝ) (hGm : ∀ i, Measurable (Gm i)) (hGm0 : ∀ i ω, 0 ≤ Gm i ω)
    {Cg cg : ℝ} (hCg : 1 ≤ Cg) (hcg : 0 < cg)
    (hGtail : ∀ i (x : ℝ), 0 ≤ x →
      μ {ω | x < Gm i ω} ≤ ENNReal.ofReal (Cg * Real.exp (-cg * x ^ 2)))
    {L₀ : ℕ} (Yf : ι → ℕ → Ω → ℝ≥0∞) (hYfm : ∀ i L, Measurable (Yf i L))
    (hYfmom : ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ i (L : ℕ), L₀ ≤ L →
      (∫⁻ ω, Yf i L ω ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (Cq * L)))
    (Bn : ι → ℝ) {Kb : ℝ} (hKb : 0 ≤ Kb) (hBn : ∀ i, 0 ≤ Bn i) (hBb : ∀ i, Bn i ≤ Kb * b i)
    (htrans : ∀ i ω (L : ℕ), L₀ ≤ L → ∃ K : S10Core (D i ω) U,
      K.budget ≤ ENNReal.ofReal (Bn i) * ENNReal.ofReal (Real.exp (ξ * Gm i ω)) * Yf i L ω ∧
      ∀ P, len i ω P < ⊤ → ∃ v ∈ K.eligible,
        (D i ω).internalSetDist U (armRange P) {K.loc v} ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-c * L) * Real.exp (2 * ξ * Gm i ω)) * len i ω P) :
    ∃ Cq' : ℝ → ℝ, ∀ L : ℕ, L₀ ≤ L → 1 ≤ L → ∀ i, ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
      (∀ q : ℝ, 0 < q → (∫⁻ ω, Y ω ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (Cq' q * L))) ∧
      ∀ ω, ∃ K : S10Core (D i ω) U,
        K.budget ≤ ENNReal.ofReal (b i) * Y ω ∧
        ∀ P, len i ω P < ⊤ → ∃ v ∈ K.eligible,
          (D i ω).internalSetDist U (armRange P) {K.loc v} ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (-c * L)) * len i ω P := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c * Real.log 2 / (2 * ξ) := ⟨_, rfl⟩
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκpos : 0 < κ := by rw [hκ]; positivity
  -- for each `q`, the constant of the adaptive moment lemma (uniform in `i, L`)
  have hconst : ∀ q : ℝ, 0 < q → ∃ Cq' : ℝ, ∀ L : ℕ, L₀ ≤ L → 1 ≤ L → ∀ i,
      (∫⁻ ω, (ENNReal.ofReal Kb * ENNReal.ofReal (Real.exp (ξ * Gm i ω)) *
        Yf i (L + ⌈Gm i ω / κ⌉₊) ω) ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (Cq' * L)) := by
    intro q hq
    obtain ⟨C₂, hC₂, hC₂mom⟩ := hYfmom (2 * q) (by positivity)
    obtain ⟨c₀, hc₀, hmom⟩ := s10_adaptive_moment (μ := μ) hCg hcg hκpos
      (show (0 : ℝ) ≤ q * ξ by positivity) hC₂
    set M := max 1 (Kb ^ q * c₀) with hM
    refine ⟨C₂ / 2 + Real.log M, fun L hL₀L hL1 i => ?_⟩
    have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hW : ∀ k, Measurable fun ω => Yf i (L + k) ω ^ q := fun k => (hYfm i _).pow_const q
    have hW2 : ∀ k : ℕ, (∫⁻ ω, (Yf i (L + k) ω ^ q) ^ (2 : ℝ) ∂μ) ≤
        ENNReal.ofReal (Real.exp (C₂ * ((L : ℝ) + k))) := by
      intro k
      have e : (fun ω => (Yf i (L + k) ω ^ q) ^ (2 : ℝ)) = fun ω => Yf i (L + k) ω ^ (2 * q) := by
        ext ω; rw [← ENNReal.rpow_mul]; ring_nf
      rw [e]
      have h := (hC₂mom i (L + k) (by omega))
      push_cast at h
      exact h
    have hm := hmom (Gm i) (hGm i) (hGtail i) L (fun k ω => Yf i (L + k) ω ^ q) hW hW2
    have hpt : ∀ ω, (ENNReal.ofReal Kb * ENNReal.ofReal (Real.exp (ξ * Gm i ω)) *
        Yf i (L + ⌈Gm i ω / κ⌉₊) ω) ^ q = ENNReal.ofReal (Kb ^ q) *
        (ENNReal.ofReal (Real.exp (q * ξ * Gm i ω)) * Yf i (L + ⌈Gm i ω / κ⌉₊) ω ^ q) := by
      intro ω
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ENNReal.ofReal_rpow_of_nonneg hKb hq.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul, mul_assoc]
      congr 3; ring
    simp_rw [hpt]
    rw [lintegral_const_mul _ (by
      have hk : Measurable fun ω => ⌈Gm i ω / κ⌉₊ := Nat.measurable_ceil.comp ((hGm i).div_const κ)
      have hF : Measurable fun p : Ω × ℕ => Yf i (L + p.2) p.1 ^ q :=
        measurable_from_prod_countable_left fun k =>
          show Measurable fun ω => Yf i (L + k) ω ^ q from (hYfm i (L + k)).pow_const q
      exact (Real.measurable_exp.comp (measurable_const.mul (hGm i))).ennreal_ofReal.mul
        (hF.comp (measurable_id.prodMk hk)))]
    calc ENNReal.ofReal (Kb ^ q) * ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ * Gm i ω)) *
          Yf i (L + ⌈Gm i ω / κ⌉₊) ω ^ q ∂μ
        ≤ ENNReal.ofReal (Kb ^ q) * ENNReal.ofReal (c₀ * Real.exp (C₂ * L / 2)) := by
          gcongr
      _ = ENNReal.ofReal (Kb ^ q * c₀ * Real.exp (C₂ * L / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (Real.exp ((C₂ / 2 + Real.log M) * L)) := by
          apply ENNReal.ofReal_le_ofReal
          have hM1 : 1 ≤ M := le_max_left _ _
          have hMpos : 0 < M := by linarith
          have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
          have h1 : Kb ^ q * c₀ ≤ Real.exp (Real.log M * L) := by
            calc Kb ^ q * c₀ ≤ M := le_max_right _ _
              _ = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
              _ ≤ Real.exp (Real.log M * L) := Real.exp_le_exp.mpr (by nlinarith)
          calc Kb ^ q * c₀ * Real.exp (C₂ * L / 2)
              ≤ Real.exp (Real.log M * L) * Real.exp (C₂ * L / 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add]; ring_nf
  choose Cq' hCq' using hconst
  refine ⟨fun q => if hq : 0 < q then Cq' q hq else 0, fun L hL₀L hL1 i => ?_⟩
  refine ⟨fun ω => ENNReal.ofReal Kb * ENNReal.ofReal (Real.exp (ξ * Gm i ω)) *
    Yf i (L + ⌈Gm i ω / κ⌉₊) ω, ?_, fun q hq => ?_, fun ω => ?_⟩
  · have hk : Measurable fun ω => ⌈Gm i ω / κ⌉₊ := Nat.measurable_ceil.comp ((hGm i).div_const κ)
    have hF : Measurable fun p : Ω × ℕ => Yf i (L + p.2) p.1 :=
      measurable_from_prod_countable_left fun k =>
        show Measurable fun ω => Yf i (L + k) ω from hYfm i (L + k)
    exact (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (hGm i))).ennreal_ofReal).mul (hF.comp (measurable_id.prodMk hk))
  · simp only [dif_pos hq]
    exact hCq' q hq L hL₀L hL1 i
  · set k := ⌈Gm i ω / κ⌉₊ with hk
    obtain ⟨K, hbud, hatt⟩ := htrans i ω (L + k) (by omega)
    refine ⟨K, hbud.trans ?_, fun P hP => ?_⟩
    · have hB : ENNReal.ofReal (Bn i) ≤ ENNReal.ofReal (b i) * ENNReal.ofReal Kb := by
        rw [← ENNReal.ofReal_mul (hb i).le]; exact ENNReal.ofReal_le_ofReal (by linarith [hBb i])
      calc ENNReal.ofReal (Bn i) * ENNReal.ofReal (Real.exp (ξ * Gm i ω)) * Yf i (L + k) ω
          ≤ ENNReal.ofReal (b i) * ENNReal.ofReal Kb * ENNReal.ofReal (Real.exp (ξ * Gm i ω)) *
              Yf i (L + k) ω := by gcongr
        _ = _ := by ring
    · obtain ⟨v, hv, hd⟩ := hatt P hP
      refine ⟨v, hv, hd.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)⟩
      -- `C 2^{-c(L+k)} e^{2ξ Gm} ≤ C 2^{-cL}`
      have hkge : Gm i ω / κ ≤ (k : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hκpos] at hkge
      have e1 : (2 : ℝ) ^ (-c * ((L + k : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-c * L) * Real.exp (-(c * Real.log 2 * k)) := by
        rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
          ← Real.exp_add]; push_cast; ring_nf
      have hgk : 2 * ξ * Gm i ω ≤ c * Real.log 2 * k := by
        have h := mul_le_mul_of_nonneg_left hkge (show 0 ≤ 2 * ξ by positivity)
        rw [hκ] at h
        have e : 2 * ξ * (k * (c * Real.log 2 / (2 * ξ))) = c * Real.log 2 * k := by
          field_simp
        linarith
      rw [e1]
      have hx : Real.exp (-(c * Real.log 2 * k)) * Real.exp (2 * ξ * Gm i ω) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
      have hpos : 0 ≤ C * (2 : ℝ) ^ (-c * L) := by positivity
      calc C * ((2 : ℝ) ^ (-c * L) * Real.exp (-(c * Real.log 2 * k))) * Real.exp (2 * ξ * Gm i ω)
          = (C * (2 : ℝ) ^ (-c * L)) *
              (Real.exp (-(c * Real.log 2 * k)) * Real.exp (2 * ξ * Gm i ω)) := by ring
        _ ≤ (C * (2 : ℝ) ^ (-c * L)) * 1 := mul_le_mul_of_nonneg_left hx hpos
        _ = _ := by ring

/-- **Envelope conversion for a shifted cutoff sequence** (used by SV-10.13
for the sequence `N+θ`): if the point moment is `≤ K₁ b'`, the crossing
quantile is between `k₁ b'` and `J b'`, and `b'` has the lower ratio bound of
(11.1) with the envelope slack, then the record ratio of (7.1) for this
sequence is bounded by `R₀ = max 1 (K₁/(k₁ c_η))` and `B' ≤ R₀ J b'`. This is
the blueprint's "replace `R_N` by `K_R` and `B_N` by a constant multiple of
`b_N`", for every fractional part at once. -/
theorem s10_envelope_bounded_of_comparisons {A' c' b' : ℕ → ℝ} (hb' : ∀ n, 0 < b' n)
    {K₁ k₁ J cη a : ℝ} (hK₁ : 0 ≤ K₁) (hk₁ : 0 < k₁) (hcη : 0 < cη)
    (hA : ∀ n, A' n ≤ K₁ * b' n) (hc₁ : ∀ n, k₁ * b' n ≤ c' n) (hcJ : ∀ n, c' n ≤ J * b' n)
    (hratio : ∀ i j : ℕ, i ≤ j → cη * pow2 (a * ((j : ℝ) - i)) ≤ b' i / b' j) :
    ∀ n, recordRatio A' (crossingEnvelope c' a) n ≤ max 1 (K₁ / (k₁ * cη)) ∧
      combinedEnvelope A' (crossingEnvelope c' a) n ≤ max 1 (K₁ / (k₁ * cη)) * J * b' n := by
  have hC : ∀ n, k₁ * cη * b' n ≤ crossingEnvelope c' a n := by
    intro n
    apply Finset.le_inf'
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hr := hratio j n hjn
    rw [le_div_iff₀ (hb' n)] at hr
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hjn
    rw [hcast]
    have hp : pow2 (a * ((n : ℝ) - j)) * pow2 (-a * ((n : ℝ) - j)) = 1 := by
      rw [← pow2_add]; ring_nf; simp [pow2]
    have hpos : 0 < pow2 (-a * ((n : ℝ) - j)) := pow2_pos _
    calc k₁ * cη * b' n = k₁ * (cη * pow2 (a * ((n : ℝ) - j)) * b' n) *
          pow2 (-a * ((n : ℝ) - j)) := by
          rw [show k₁ * (cη * pow2 (a * ((n : ℝ) - j)) * b' n) * pow2 (-a * ((n : ℝ) - j)) =
            k₁ * cη * b' n * (pow2 (a * ((n : ℝ) - j)) * pow2 (-a * ((n : ℝ) - j))) by ring, hp,
            mul_one]
      _ ≤ k₁ * b' j * pow2 (-a * ((n : ℝ) - j)) := by gcongr
      _ ≤ c' j * pow2 (-a * ((n : ℝ) - j)) := by gcongr; exact hc₁ j
  have hCpos : ∀ n, 0 < crossingEnvelope c' a n := fun n =>
    lt_of_lt_of_le (by have := hb' n; positivity) (hC n)
  have hR : ∀ n, recordRatio A' (crossingEnvelope c' a) n ≤ max 1 (K₁ / (k₁ * cη)) := by
    intro n
    apply max_le_max le_rfl
    apply Finset.sup'_le
    intro j _
    rw [div_le_div_iff₀ (hCpos j) (by positivity)]
    have h1 := hA j
    have h2 := hC j
    have e1 : A' j * (k₁ * cη) ≤ K₁ * b' j * (k₁ * cη) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e2 : K₁ * (k₁ * cη * b' j) ≤ K₁ * crossingEnvelope c' a j :=
      mul_le_mul_of_nonneg_left h2 hK₁
    have e3 : K₁ * b' j * (k₁ * cη) = K₁ * (k₁ * cη * b' j) := by ring
    linarith
  refine fun n => ⟨hR n, ?_⟩
  have hJ : 0 ≤ J := by
    have := (hc₁ n).trans (hcJ n)
    have hb := hb' n
    by_contra h; push Not at h; nlinarith
  calc combinedEnvelope A' (crossingEnvelope c' a) n
      = recordRatio A' (crossingEnvelope c' a) n * crossingEnvelope c' a n := rfl
    _ ≤ max 1 (K₁ / (k₁ * cη)) * c' n :=
        mul_le_mul (hR n) (crossingEnvelope_le c' a n) (hCpos n).le (by positivity)
    _ ≤ max 1 (K₁ / (k₁ * cη)) * (J * b' n) :=
        mul_le_mul_of_nonneg_left (hcJ n) (by positivity)
    _ = _ := by ring

/-- Producing step **SV-08.13** (Proposition 8.2 / (8.2)), in the form the
blueprint of SV-10.13 assigns to §8 as an incoming provider obligation:
the construction of Proposition 8.2 for the cutoff sequence `N+θ` (integer
deletions, terminal residue `θ ∈ [0,1)`), with the constants uniform in `θ`.
"All-outcomes single connected core for any finite arm collection; relative
cost `C R_N 2^{-cL}` sum arm lengths plus `B_N Y`; all fixed `Y` moments
`≤ exp(C_q L)`", where `R_N, B_N` are the (7.1) envelopes of the sequence `N+θ`
(`Aθ θ`, `cθ θ`) and the eligible vertices lie on the dyadic grids of depths
`L..M` once the first good depth is at most `M < t` (the vertex witness of the
proof of 8.2). Here `t = ⌊t⌋ + θ`. -/
def S08ResidualCommonCoreInput {Ω E Arm : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℝ → Ω → ExtMetric E) (U : Set E) (armRange : Arm → Set U)
    (len : ℝ → Ω → Arm → ℝ≥0∞) (Aθ cθ : ℝ → ℕ → ℝ) (a : ℝ) (L₀ : ℕ) (C c : ℝ)
    (Mdep : ℝ → ℕ → Ω → ℕ) (S : ℕ → ℕ → Set E) : Prop :=
  ∃ Cq : ℝ → ℝ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 ≤ t → ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
    (∀ q : ℝ, 0 < q → (∫⁻ ω, Y ω ^ q ∂μ) ≤ ENNReal.ofReal (Real.exp (Cq q * L))) ∧
    ∀ ω, ∃ K : S10Core (D t ω) U,
      K.budget ≤ ENNReal.ofReal (combinedEnvelope (Aθ (t - ⌊t⌋₊))
        (crossingEnvelope (cθ (t - ⌊t⌋₊)) a) ⌊t⌋₊) * Y ω ∧
      (∀ M : ℕ, Mdep t L ω ≤ M → (M : ℝ) < t → ∀ v ∈ K.eligible, (K.loc v : E) ∈ S L M) ∧
      ∀ P, len t ω P < ⊤ → ∃ v ∈ K.eligible,
        (D t ω).internalSetDist U (armRange P) {K.loc v} ≤
          ENNReal.ofReal (C * recordRatio (Aθ (t - ⌊t⌋₊))
            (crossingEnvelope (cθ (t - ⌊t⌋₊)) a) ⌊t⌋₊ * (2 : ℝ) ^ (-c * L)) * len t ω P

/-- **SV-10.13, menu-carrying form** (Theorem 11.1(4)): with the comparisons
of SV-10.8/10.10/10.12 at real cutoffs (`A ≤ K₁ b`, `k₁ b ≤ c ≤ J b`, and the
lower ratio of (11.1) with the envelope slack), the envelopes of every shifted
sequence are bounded, so the core estimate holds with `b_t` in place of `B_N`
and a bounded constant in place of `R_N`, keeping the dyadic vertex witnesses. -/
theorem s10_real_core_residual {Ω E Arm : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (D : ℝ → Ω → ExtMetric E) (U : Set E) (armRange : Arm → Set U)
    (len : ℝ → Ω → Arm → ℝ≥0∞) (Aθ cθ : ℝ → ℕ → ℝ) (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t)
    {a : ℝ} {L₀ : ℕ} {C c : ℝ} (hC : 0 ≤ C)
    (Mdep : ℝ → ℕ → Ω → ℕ) (S : ℕ → ℕ → Set E)
    (hres : S08ResidualCommonCoreInput μ D U armRange len Aθ cθ a L₀ C c Mdep S)
    {K₁ k₁ J cη : ℝ} (hK₁ : 0 ≤ K₁) (hk₁ : 0 < k₁) (hcη : 0 < cη)
    (hA : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * b (n + θ))
    (hc₁ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * b (n + θ) ≤ cθ θ n)
    (hcJ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * b (n + θ))
    (hratio : ∀ s t : ℝ, 0 ≤ s → s ≤ t → cη * pow2 (a * (t - s)) ≤ b s / b t) :
    ∃ (Cq : ℝ → ℝ) (Kb : ℝ), 0 ≤ Kb ∧ ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 ≤ t →
      ∃ Y : Ω → ℝ≥0∞, Measurable Y ∧
        (∀ q : ℝ, 0 < q → (∫⁻ ω, Y ω ^ q ∂μ) ≤
          ENNReal.ofReal (Kb ^ q) * ENNReal.ofReal (Real.exp (Cq q * L))) ∧
        ∀ ω, ∃ K : S10Core (D t ω) U,
          K.budget ≤ ENNReal.ofReal (b t) * Y ω ∧
          (∀ M : ℕ, Mdep t L ω ≤ M → (M : ℝ) < t → ∀ v ∈ K.eligible, (K.loc v : E) ∈ S L M) ∧
          ∀ P, len t ω P < ⊤ → ∃ v ∈ K.eligible,
            (D t ω).internalSetDist U (armRange P) {K.loc v} ≤
              ENNReal.ofReal (C * max 1 (K₁ / (k₁ * cη)) * (2 : ℝ) ^ (-c * L)) * len t ω P := by
  obtain ⟨Cq, hCq⟩ := hres
  set R₀ := max 1 (K₁ / (k₁ * cη)) with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hJ : 0 ≤ J := by
    have h := (hc₁ 0 le_rfl one_pos 0).trans (hcJ 0 le_rfl one_pos 0)
    have hb0 := hb ((0 : ℕ) + 0) (by positivity)
    by_contra hneg; push Not at hneg; nlinarith
  refine ⟨Cq, R₀ * J, by positivity, fun L hL t ht => ?_⟩
  set N := ⌊t⌋₊ with hN
  set θ := t - N with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le ht]
  have hθ1 : θ < 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one t]
  have hNt : (N : ℝ) + θ = t := by rw [hθ]; ring
  have henv := s10_envelope_bounded_of_comparisons (A' := Aθ θ) (c' := cθ θ)
    (b' := fun n => b (n + θ)) (fun n => hb _ (by positivity)) hK₁ hk₁ hcη (hA θ hθ0 hθ1)
    (hc₁ θ hθ0 hθ1) (hcJ θ hθ0 hθ1) (a := a) (fun i j hij => by
      have h := hratio ((i : ℝ) + θ) ((j : ℝ) + θ) (by positivity)
        (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
            linarith)
      convert h using 3; ring) N
  obtain ⟨Y, hYm, hYmom, hcore⟩ := hCq L hL t ht
  refine ⟨fun ω => ENNReal.ofReal (R₀ * J) * Y ω, measurable_const.mul hYm, fun q hq => ?_,
    fun ω => ?_⟩
  · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [lintegral_const_mul _ (hYm.pow_const q),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
    gcongr
    exact hYmom q hq
  · obtain ⟨K, hbud, hvert, hatt⟩ := hcore ω
    refine ⟨K, hbud.trans ?_, hvert, fun P hP => ?_⟩
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (hb t ht).le]
      gcongr
      have h2 := henv.2
      simp only [hNt] at h2
      show combinedEnvelope (Aθ θ) (crossingEnvelope (cθ θ) a) N ≤ b t * (R₀ * J)
      calc _ ≤ R₀ * J * b t := h2
        _ = _ := by ring
    · obtain ⟨v, hv, hd⟩ := hatt P hP
      refine ⟨v, hv, hd.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)⟩
      show C * recordRatio (Aθ θ) (crossingEnvelope (cθ θ) a) N * (2 : ℝ) ^ (-c * L) ≤ _
      have h1 := henv.1
      have hp : 0 ≤ (2 : ℝ) ^ (-c * L) := by positivity
      calc C * recordRatio (Aθ θ) (crossingEnvelope (cθ θ) a) N * (2 : ℝ) ^ (-c * L)
          ≤ C * R₀ * (2 : ℝ) ^ (-c * L) := by gcongr
        _ = _ := rfl

end PositiveQMetric

#print axioms PositiveQMetric.s10_exp_quadratic_le
#print axioms PositiveQMetric.s10_adaptive_moment
#print axioms PositiveQMetric.s10_real_core_adaptive
#print axioms PositiveQMetric.s10_envelope_bounded_of_comparisons
#print axioms PositiveQMetric.s10_real_core_residual
