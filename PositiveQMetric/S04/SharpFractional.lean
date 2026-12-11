import PositiveQMetric.S04.CutoffQuantiles
import PositiveQMetric.S04.FunctionalQuantileTransfer
import PositiveQMetric.S04.AlmostSuperadditiveProb
import PositiveQMetric.Prelim.E22Levels

/-!
# SV-04.4, (4.7) in the sharp model: bounded real cutoff shifts

Lemma 4.2, display (4.7), paper p. 19, source text lines 950–1002. For the
sharp field at real cutoffs `t ≥ 0` (versions `Hr t` of the band
`H_{2^{-t},1}`) and any positive functional whose logarithm is `|ξ|`-Lipschitz
for the supremum norm on the closed reference cube `[-2,2]^d` (for example the
reference point distance `D(0,e₁;B₂)` and the reference crossing),

`|log q_q(Φ(H_{n+u})) - log q_q(Φ(H_n))| ≤ C √(n+1)` for all `n ∈ ℕ`, `u ∈ [0,1]`.

The field error is the library's real-cutoff supremum bound
`HigherDimLFPP.exists_cutoff_diff_sup_tail`; quantiles move by
`functional_quantile_of_field_error`; the integer step `n → n+1` is SV-04.4's
proved short shift. The constant is chosen after the realization (it absorbs
the finitely many depth-zero values); this is the shape of §6's
`S04FractionalCutoffInput`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- SV-04.4, (4.7), sharp model: comparison with the next integer cutoff. -/
theorem sharp_fractional_to_next {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn (closure (cube d)) |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ (Hr : ℝ → Space d → Ω → ℝ),
      (∀ t : ℝ, 0 ≤ t → IsBandVersion P W K.1 ((2 : ℝ) ^ (-t)) 1 (Hr t)) →
      ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 →
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Hr ((n : ℝ) + u) z ω)
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Y (n + 1) z ω)
          (ENNReal.ofReal q))| ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨δ, lo, hi, hδ0, hδ1, hlo0, hlo1, hhi0, hhi1, hup, hlow⟩ :=
    e22_probability_margins (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  have hδtop : δ ≠ ∞ := (hδ1.trans ENNReal.one_lt_top).ne
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' hδtop
  obtain ⟨C₀, hC₀, htail⟩ := exists_cutoff_diff_sup_tail (d := d) K.2
  -- the Gaussian offset making each tail at most `δ/2`
  let u₀ : ℝ := Real.sqrt (2 * Real.log 2 * Real.log (4 / δ.toReal + 1))
  have hu₀ : 0 ≤ u₀ := Real.sqrt_nonneg _
  have hexp : 2 * Real.exp (-u₀ ^ 2 / (2 * Real.log 2)) ≤ δ.toReal / 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogδ : 0 ≤ Real.log (4 / δ.toReal + 1) := Real.log_nonneg (by
      have : 0 < 4 / δ.toReal := by positivity
      linarith)
    have hsq : u₀ ^ 2 = 2 * Real.log 2 * Real.log (4 / δ.toReal + 1) :=
      Real.sq_sqrt (by positivity)
    have : -u₀ ^ 2 / (2 * Real.log 2) = -Real.log (4 / δ.toReal + 1) := by
      rw [hsq]; field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    rw [show 2 * (4 / δ.toReal + 1)⁻¹ = 2 / (4 / δ.toReal + 1) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 * 2 ≤ δ.toReal * (4 / δ.toReal + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hδr.ne']; linarith
    linarith
  let Fq := quantileConst lo.toReal + quantileConst hi.toReal + 2 * quantileConst q
  have hFq : 0 ≤ Fq := by
    have := quantileConst_nonneg lo.toReal
    have := quantileConst_nonneg hi.toReal
    have := quantileConst_nonneg q
    dsimp [Fq]; positivity
  let M₀ : ℝ := 2 * (C₀ + u₀)
  refine ⟨ξ * M₀ + ξ * Real.sqrt (2 * Real.log 2) * Fq + 1, by positivity, ?_⟩
  intro Ω _ P W Y hY Hr hHr n u hu0 hu1
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hbandv := bandVersion_of_dyadicRealization hY
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hZ := hHr ((n : ℝ) + u) (by positivity)
  have hε1 : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ (2 : ℝ) ^ (-((n : ℝ) + u)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
    apply inv_anti₀ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have hε2 : (2 : ℝ) ^ (-((n : ℝ) + u)) ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
    apply inv_anti₀ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hE1 := (htail hW).1 n hε1 hε2 hZ (hbandv n) hu₀
  have hE2 := (htail hW).1 n (le_refl _) (by
    rw [pow_succ]; apply inv_anti₀ (by positivity); linarith [pow_pos (two_pos : (0:ℝ) < 2) n])
    (hbandv (n + 1)) (hbandv n) hu₀
  let V : Set (Space d) := closure (cube d)
  have hVc : IsCompact V := (isBounded_cube d).isCompact_closure
  let M : ℝ := M₀ * Real.sqrt ((n : ℝ) + 1)
  have hM : 0 ≤ M := by dsimp [M, M₀]; positivity
  have herr : P {ω | ∃ z ∈ V, M < |Hr ((n : ℝ) + u) z ω - Y (n + 1) z ω|} ≤ δ := by
    have hsub : {ω | ∃ z ∈ V, M < |Hr ((n : ℝ) + u) z ω - Y (n + 1) z ω|} ⊆
        {ω | ∃ z ∈ closure (cube d), C₀ * Real.sqrt ((n : ℝ) + 1) + u₀ <
          |Hr ((n : ℝ) + u) z ω - Y n z ω|} ∪
        {ω | ∃ z ∈ closure (cube d), C₀ * Real.sqrt ((n : ℝ) + 1) + u₀ <
          |Y (n + 1) z ω - Y n z ω|} := by
      intro ω ⟨z, hz, hlt⟩
      by_contra hcon
      simp only [mem_union, mem_setOf_eq, not_or, not_exists, not_and, not_lt] at hcon
      have h1 := hcon.1 z hz
      have h2 := hcon.2 z hz
      have htri : |Hr ((n : ℝ) + u) z ω - Y (n + 1) z ω| ≤
          |Hr ((n : ℝ) + u) z ω - Y n z ω| + |Y (n + 1) z ω - Y n z ω| := by
        have := abs_sub_le (Hr ((n : ℝ) + u) z ω) (Y n z ω) (Y (n + 1) z ω)
        rwa [abs_sub_comm (Y n z ω)] at this
      have : M ≥ 2 * (C₀ * Real.sqrt ((n : ℝ) + 1) + u₀) := by
        dsimp [M, M₀]; nlinarith
      linarith
    have hsum : ENNReal.ofReal (2 * Real.exp (-u₀ ^ 2 / (2 * Real.log 2))) +
        ENNReal.ofReal (2 * Real.exp (-u₀ ^ 2 / (2 * Real.log 2))) ≤ δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      calc ENNReal.ofReal (2 * Real.exp (-u₀ ^ 2 / (2 * Real.log 2)) +
            2 * Real.exp (-u₀ ^ 2 / (2 * Real.log 2))) ≤ ENNReal.ofReal δ.toReal :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = δ := ENNReal.ofReal_toReal hδtop
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add hE1 hE2).trans hsum))
  have ha : (0 : ℝ) < ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have ha1 : ((2 : ℝ) ^ (n + 1))⁻¹ < 1 :=
    (inv_lt_one₀ (by positivity)).mpr (one_lt_pow₀ one_lt_two (by omega))
  have htr := functional_quantile_of_field_error hW K ha ha1 (hbandv (n + 1)) hZ.continuous
    hZ.measurable hVc hξ Φ hΦ hpos hM herr
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1) hlo0 hlo1 hhi0 hhi1
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans hup)
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans_lt hlow)
  have hlog : Real.log (1 / ((2 : ℝ) ^ (n + 1))⁻¹) = ((n : ℝ) + 1) * Real.log 2 := by
    rw [one_div, inv_inv, Real.log_pow]; push_cast; ring
  rw [hlog, ENNReal.toReal_ofReal hq0.le] at htr
  refine htr.trans ?_
  have hsq : Real.sqrt (((n : ℝ) + 1) * Real.log 2) ≤
      Real.sqrt (2 * Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Nat.cast_nonneg (α := ℝ) n
    nlinarith
  have h1 : ξ * Real.sqrt (((n : ℝ) + 1) * Real.log 2) * Fq ≤
      ξ * Real.sqrt (2 * Real.log 2) * Fq * Real.sqrt ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hξ.le hFq)
    nlinarith
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  change ξ * M + ξ * Real.sqrt (((n : ℝ) + 1) * Real.log 2) * Fq ≤ _
  dsimp only [M]
  nlinarith

/-- SV-04.4, (4.7), sharp model, for every compact log-Lipschitz functional:
`|log q(Φ(H_{n+u})) - log q(Φ(H_n))| ≤ C √(n+1)` for all `n` and `u ∈ [0,1]`. -/
theorem sharp_fractional_cutoff_shift {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn (closure (cube d)) |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ : Space d → ℝ, Continuous φ → 0 < Φ φ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    (Hr : ℝ → Space d → Ω → ℝ)
    (hHr : ∀ t : ℝ, 0 ≤ t → IsBandVersion P W K.1 ((2 : ℝ) ^ (-t)) 1 (Hr t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 →
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Hr ((n : ℝ) + u) z ω)
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Y n z ω)
          (ENNReal.ofReal q))| ≤ C * Real.sqrt ((n : ℝ) + 1) := by
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, hC₁, h1⟩ := sharp_fractional_to_next hd K hξ Φ hΦ hpos hq0 hq1
  obtain ⟨C₂, hC₂, h2⟩ := sharp_functional_quantile_short_shift K
    (isBounded_cube d).isCompact_closure hξ Φ hΦ hpos hq0 hq1
  have hW := hY.whiteNoise
  have hsharp := isSharpVersion_of_dyadicRealization hY
  let b : ℕ → ℝ := fun n => Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => Φ fun z => Y n z ω) (ENNReal.ofReal q))
  let e₀ : ℝ := |b 1 - b 0|
  refine ⟨C₁ + C₂ * Real.sqrt 2 + e₀, by positivity, fun n u hu0 hu1 => ?_⟩
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 1 by
      have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have ha := h1 hY Hr hHr n u hu0 hu1
  have hstep : |b (n + 1) - b n| ≤ (C₂ * Real.sqrt 2 + e₀) * Real.sqrt ((n : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
      have : 0 ≤ C₂ * Real.sqrt 2 := by positivity
      change e₀ ≤ _; linarith
    · have hh := h2 hW Y hsharp n (n + 1) (by omega)
      rw [show n + 1 - n = 1 by omega] at hh
      have hsq : Real.sqrt (((1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) ≤
          Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by norm_num)]
        apply Real.sqrt_le_sqrt
        push_cast
        have := Nat.cast_nonneg (α := ℝ) n
        nlinarith
      change |b (n + 1) - b n| ≤ _ at hh
      have he₀ : 0 ≤ e₀ := abs_nonneg _
      calc |b (n + 1) - b n| ≤ C₂ * Real.sqrt (((1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) := hh
        _ ≤ C₂ * (Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsq hC₂.le
        _ ≤ (C₂ * Real.sqrt 2 + e₀) * Real.sqrt ((n : ℝ) + 1) := by
          nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
  have htri := abs_sub_le (Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => Φ fun z => Hr ((n : ℝ) + u) z ω) (ENNReal.ofReal q))) (b (n + 1)) (b n)
  change |_ - b (n + 1)| ≤ _ at ha
  change |_ - b n| ≤ _
  nlinarith

/-- SV-04.4, (4.7) for the sharp reference point quantile `b_t = q_q(D_t(0,e₁;B₂))`;
the shape of §6's `S04FractionalCutoffInput`. -/
theorem sharp_point_fractional_cutoff_shift {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ}
    (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    (Hr : ℝ → Space d → Ω → ℝ)
    (hHr : ∀ t : ℝ, 0 ≤ t → IsBandVersion P W K.1 ((2 : ℝ) ^ (-t)) 1 (Hr t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ), 0 ≤ u → u ≤ 1 →
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (fun z => Hr ((n : ℝ) + u) z ω) (cube d) 0 (e₁ d))
          (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (fun z => Y n z ω) (cube d) 0 (e₁ d))
          (ENNReal.ofReal q))| ≤ C * Real.sqrt ((n : ℝ) + 1) :=
  sharp_fractional_cutoff_shift hd K hξ (fun φ => lfppDistOn ξ φ (cube d) 0 (e₁ d))
    (isSupLipschitzOn_log_lfppDistOn ξ (zero_mem_cube d) (e₁ d) subset_closure)
    (fun φ hφ => lfppDistOn_pos hφ (by
      intro h
      have h0 : (e₁ d : Space d) ⟨0, by omega⟩ = (0 : Space d) ⟨0, by omega⟩ := by rw [← h]
      simp [HigherDimLFPP.e₁] at h0)
      (PcwJoined.of_convex (HigherDimLFPP.convex_cube d) (zero_mem_cube d) (e₁_mem_cube d)))
    hq0 hq1 hY Hr hHr

end PositiveQMetric

#print axioms PositiveQMetric.sharp_fractional_cutoff_shift
#print axioms PositiveQMetric.sharp_point_fractional_cutoff_shift

#print axioms PositiveQMetric.sharp_fractional_to_next
