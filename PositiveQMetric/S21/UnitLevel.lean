import PositiveQMetric.S21.ChainGauss

/-!
# SV-21.3: the unit-ratio failure at one level (Gaussian supremum tail)

At a window level `j`, the chain unit `u = s_r(c)` at a depth radius
`r ∈ [4·64^j, 256·64^j]` exceeds `Λ s_{64^j}(z)` for some site `z` of the cell
`‖z − c‖_∞ < 64^j` only if
`sup_{(t, y) ∈ [1,256] × B̄(0,√d)} |h_{64^j t}(64^j y + c) − h_{64^j}(c)| ≥ A`,
`A = (log Λ − ξQ log 256)/(2ξ)`; by the compact-block Gaussian supremum tail of the
field library (`l2a_exists_dyadic_block_tail`, uniform over dyadic scales and
centres) this has probability `≤ C₀ e^{−c₀A²}`, uniformly in `j`, `c`, `r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Per-level unit-ratio tail.** -/
theorem s21_unit_level_tail (p : Parameters) (hQ : 0 ≤ Q p) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ (j : ℤ) (c : Space p.d) (r Λ : ℝ), 0 < Λ →
      4 * (64 : ℝ) ^ j ≤ r → r ≤ 256 * (64 : ℝ) ^ j →
      p.ξ.1 * Q p * Real.log 256 ≤ Real.log Λ →
      normLGFLaw p.d {g | ¬ ∀ z : Space p.d, cubicalRadius (z - c) < (64 : ℝ) ^ j →
          s21Unit p r c g ≤ Λ * s21Unit p ((64 : ℝ) ^ j) z g} ≤
        ENNReal.ofReal (C₀ * Real.exp (-c₀ *
          ((Real.log Λ - p.ξ.1 * Q p * Real.log 256) / (2 * p.ξ.1)) ^ 2)) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set L : Set (ℝ × Space p.d) := Icc (1 : ℝ) 256 ×ˢ Metric.closedBall 0 (Real.sqrt p.d) with hL
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hL0 : ∀ q ∈ L, 0 < q.1 := fun q hq => lt_of_lt_of_le one_pos hq.1.1
  obtain ⟨c₀, C₀, hc₀, hC₀, htail⟩ := l2a_exists_dyadic_block_tail hd2 hLc hL0
  refine ⟨c₀, C₀, hc₀, hC₀, fun j c r Λ hΛ hr4 hr256 hlogΛ => ?_⟩
  set A := (Real.log Λ - p.ξ.1 * Q p * Real.log 256) / (2 * p.ξ.1) with hA
  have hA0 : 0 ≤ A := div_nonneg (by linarith) (by positivity)
  have h64 : (2 : ℝ) ^ (6 * j) = (64 : ℝ) ^ j := by
    rw [zpow_mul]; norm_num
  have hpos64 : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hr4
  have hT := htail (6 * j) c hnorm.1 A hA0
  rw [h64] at hT
  refine (measure_mono_ae ?_).trans hT
  filter_upwards [hnorm.1.ae_continuousOn_sphereAvg hd2] with g hg
  intro hfail
  push_neg at hfail
  obtain ⟨z, hz, hlt⟩ := hfail
  set f : ℝ × Space p.d → ℝ := fun q => |sphereAvg g ((64 : ℝ) ^ j * q.1) ((64 : ℝ) ^ j • q.2 + c) -
    sphereAvg g ((64 : ℝ) ^ j) c| with hf
  have hcs : ContinuousOn (fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) (Ioi 0 ×ˢ univ) := hg.2
  have hcont : ContinuousOn f L := by
    have hφ : Continuous fun q : ℝ × Space p.d => ((64 : ℝ) ^ j * q.1, (64 : ℝ) ^ j • q.2 + c) := by
      fun_prop
    have h1 := hcs.comp hφ.continuousOn (fun q hq => ⟨mul_pos hpos64 (hL0 q hq), mem_univ _⟩)
    exact (h1.sub continuousOn_const).abs
  have hbdd : BddAbove (range fun q : L => f q) := by
    rw [← Set.image_eq_range]; exact hLc.bddAbove_image hcont
  -- the two increments
  have hmemA : ((r / (64 : ℝ) ^ j, (0 : Space p.d)) : ℝ × Space p.d) ∈ L := by
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · rw [le_div_iff₀ hpos64]; linarith
    · rw [div_le_iff₀ hpos64]; linarith
  have hmemB : ((1 : ℝ), ((64 : ℝ) ^ j)⁻¹ • (z - c)) ∈ L := by
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos64)]
    have hn := norm_le_sqrt_mul_cubicalRadius (z - c)
    rw [inv_mul_le_iff₀ hpos64]
    nlinarith [Real.sqrt_nonneg (p.d : ℝ)]
  have hfA : f (r / (64 : ℝ) ^ j, 0) = |sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c| := by
    simp only [hf, smul_zero, zero_add, mul_div_cancel₀ _ hpos64.ne']
  have hfB : f (1, ((64 : ℝ) ^ j)⁻¹ • (z - c)) =
      |sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c| := by
    simp only [hf, mul_one, smul_smul, mul_inv_cancel₀ hpos64.ne', one_smul, sub_add_cancel]
  -- the logarithmic comparison
  have hdiff : 2 * A < sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z := by
    simp only [s21Unit, abs_of_pos hr, abs_of_pos hpos64] at hlt
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_mul hΛ.ne' (mul_pos (Real.rpow_pos_of_pos hpos64 _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hpos64 _).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hr _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_rpow hpos64, Real.log_rpow hr] at hlog
    have hlr : Real.log r ≤ Real.log 256 + Real.log ((64 : ℝ) ^ j) := by
      rw [← Real.log_mul (by norm_num) hpos64.ne']
      exact Real.log_le_log hr hr256
    have hξQ : 0 ≤ p.ξ.1 * Q p := mul_nonneg hξ.le hQ
    have h2 : p.ξ.1 * (2 * A) = Real.log Λ - p.ξ.1 * Q p * Real.log 256 := by
      rw [hA]; field_simp
    have h3 : p.ξ.1 * (2 * A) < p.ξ.1 * (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z) := by
      rw [h2]; nlinarith [mul_le_mul_of_nonneg_left hlr hξQ]
    exact lt_of_mul_lt_mul_left h3 hξ.le
  have hsplit : 2 * A < |sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c| +
      |sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c| := by
    have := abs_sub (sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c)
      (sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c)
    have h4 : sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) z ≤
        |(sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c) -
          (sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c)| := by
      refine le_trans (le_of_eq ?_) (le_abs_self _); ring
    linarith
  show A ≤ ⨆ q : L, f q
  rcases le_or_gt (|sphereAvg g ((64 : ℝ) ^ j) z - sphereAvg g ((64 : ℝ) ^ j) c|)
      (|sphereAvg g r c - sphereAvg g ((64 : ℝ) ^ j) c|) with hab | hab
  · refine le_ciSup_of_le hbdd ⟨_, hmemA⟩ ?_
    show A ≤ f (r / (64 : ℝ) ^ j, 0)
    rw [hfA]; linarith
  · refine le_ciSup_of_le hbdd ⟨_, hmemB⟩ ?_
    show A ≤ f (1, ((64 : ℝ) ^ j)⁻¹ • (z - c))
    rw [hfB]; linarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_unit_level_tail
