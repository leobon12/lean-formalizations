import PositiveQMetric.S15.T13CDFCov

/-!
# T13-CDF, part 2: one level — an integrable dominating variable for the level supremum

At a dyadic scale `s = 2^m` and centre `x`, every site `w` with `‖w - x‖ ≤ √d s` has
`h_{4s}(x) - h_s(w) ≤ Ψ` almost surely, where `Ψ` is measurable, nonnegative and
`E Ψ ≤ M` with `M` independent of `m`, `x` and the sites (`t13cdf_level_sup`). The tail of `Ψ` is
the compact-block Gaussian supremum tail of the field library (`l2a_exists_dyadic_block_tail`,
block `[1, 4] × B̄(0, √d)`), and the layer-cake formula turns it into the expectation bound
(`t13cdf_lintegral_le_of_tail`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S15

open HigherDimLQGMetric

/-- **Layer cake with a Gaussian tail**: a measurable `Y ≥ 0` with `P(Y ≥ A) ≤ C e^{-cA²}` for all
`A > 0` has `E Y ≤ C √(π/c)/2`. -/
theorem t13cdf_lintegral_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (htail : ∀ A : ℝ, 0 < A → P {ω | A ≤ Y ω} ≤ ENNReal.ofReal (C * Real.exp (-c * A ^ 2))) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≤ ENNReal.ofReal (C * (Real.sqrt (Real.pi / c) / 2)) := by
  rw [lintegral_eq_lintegral_meas_le P (ae_of_all _ hY0) hY.aemeasurable]
  have hint : Integrable (fun A : ℝ => C * Real.exp (-c * A ^ 2)) :=
    (integrable_exp_neg_mul_sq hc).const_mul C
  calc ∫⁻ A in Ioi 0, P {ω | A ≤ Y ω}
      ≤ ∫⁻ A in Ioi 0, ENNReal.ofReal (C * Real.exp (-c * A ^ 2)) :=
        setLIntegral_mono' measurableSet_Ioi fun A hA => htail A hA
    _ = ENNReal.ofReal (∫ A in Ioi 0, C * Real.exp (-c * A ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (ae_of_all _ fun A => mul_nonneg hC (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (C * (Real.sqrt (Real.pi / c) / 2)) := by
        rw [integral_const_mul, integral_gaussian_Ioi]

/-- `ω ↦ h_r(z)` is measurable for a measurable random distribution. -/
theorem t13cdf_measurable_sphereAvg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d}
    (hm : Measurable h) (r : ℝ) (z : Space d) :
    Measurable fun ω => sphereAvg (h ω) r z :=
  Measurable.comp (g := fun q : Ω × ℝ × HigherDimLFPP.Rd d => sphereAvg (h q.1) q.2.1 q.2.2)
    (f := fun ω : Ω => ((ω, r, z) : Ω × ℝ × HigherDimLFPP.Rd d))
    (measurable_sphereAvg_uncurry hm) (measurable_id.prodMk measurable_const)

/-- **One level: an integrable dominating variable** (`d ≥ 2`, any LGF). There is `M` such that
at every dyadic scale `s = 2^m`, centre `x` and family of sites `w i` with `‖w i - x‖ ≤ √d s`,
some measurable `Ψ ≥ 0` with `E Ψ ≤ M` has `h_{4s}(x) - h_s(w i) ≤ Ψ` for all `i`, a.s. -/
theorem t13cdf_level_sup {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ℤ) (x : Space d) (w : ℕ → Space d),
      (∀ i, ‖w i - x‖ ≤ Real.sqrt d * (2 : ℝ) ^ m) →
      ∃ Ψ : Ω → ℝ, Measurable Ψ ∧ (∀ ω, 0 ≤ Ψ ω) ∧
        ∫⁻ ω, ENNReal.ofReal (Ψ ω) ∂P ≤ ENNReal.ofReal M ∧
        ∀ᵐ ω ∂P, ∀ i, sphereAvg (h ω) (4 * (2 : ℝ) ^ m) x -
          sphereAvg (h ω) ((2 : ℝ) ^ m) (w i) ≤ Ψ ω := by
  set L : Set (ℝ × Space d) := Icc (1 : ℝ) 4 ×ˢ Metric.closedBall (0 : Space d) (Real.sqrt d)
    with hL
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hL0 : ∀ q ∈ L, 0 < q.1 := fun q hq => lt_of_lt_of_le one_pos hq.1.1
  obtain ⟨c₀, C₀, hc₀, hC₀, htail⟩ := l2a_exists_dyadic_block_tail hd hLc hL0
  have hc4 : 0 < c₀ / 4 := by positivity
  refine ⟨C₀ * (Real.sqrt (Real.pi / (c₀ / 4)) / 2), by positivity, fun m x w hw => ?_⟩
  set s : ℝ := (2 : ℝ) ^ m with hs
  have hs0 : 0 < s := zpow_pos (by norm_num) _
  set f : ℝ × Space d → Ω → ℝ := fun q ω =>
    |sphereAvg (h ω) (s * q.1) (s • q.2 + x) - sphereAvg (h ω) s x| with hf
  set qv : ℕ → ℝ × Space d := fun i => (1, s⁻¹ • (w i - x)) with hqv
  have hqvL : ∀ i, qv i ∈ L := by
    intro i
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs0), inv_mul_le_iff₀ hs0]
    have := hw i
    linarith
  have h4L : ((4 : ℝ), (0 : Space d)) ∈ L := by
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_self]
    exact Real.sqrt_nonneg _
  have hfm : ∀ q, Measurable (f q) := fun q =>
    ((t13cdf_measurable_sphereAvg hh.measurable _ _).sub
      (t13cdf_measurable_sphereAvg hh.measurable _ _)).abs
  set Ψ : Ω → ℝ := fun ω => 2 * ⨆ q : Option ℕ, f (q.elim (4, 0) qv) ω with hΨ
  have hΨm : Measurable Ψ := measurable_const.mul (Measurable.iSup fun q => hfm _)
  have hΨ0 : ∀ ω, 0 ≤ Ψ ω := fun ω =>
    mul_nonneg (by norm_num) (Real.iSup_nonneg fun q => abs_nonneg _)
  -- on the continuity event: every term is bounded by the block supremum
  have hblock : ∀ᵐ ω ∂P, BddAbove (range fun q : L => f q.1 ω) ∧
      ∀ q : Option ℕ, f (q.elim (4, 0) qv) ω ≤ ⨆ q : L, f q.1 ω := by
    filter_upwards [hh.ae_continuousOn_sphereAvg hd] with ω hω
    have hcs : ContinuousOn (fun q : ℝ × Space d => sphereAvg (h ω) q.1 q.2) (Ioi 0 ×ˢ univ) :=
      hω.2
    have hcont : ContinuousOn (fun q => f q ω) L := by
      have hφ : Continuous fun q : ℝ × Space d => (s * q.1, s • q.2 + x) := by fun_prop
      have h1 := hcs.comp hφ.continuousOn
        (fun q hq => ⟨mul_pos hs0 (hL0 q hq), mem_univ _⟩)
      exact (h1.sub continuousOn_const).abs
    have hbdd : BddAbove (range fun q : L => f q.1 ω) := by
      have := hLc.bddAbove_image hcont
      rw [Set.image_eq_range] at this
      exact this
    refine ⟨hbdd, fun q => ?_⟩
    rcases q with _ | i
    · exact le_ciSup hbdd ⟨_, h4L⟩
    · exact le_ciSup hbdd ⟨_, hqvL i⟩
  refine ⟨Ψ, hΨm, hΨ0, ?_, ?_⟩
  · refine t13cdf_lintegral_le_of_tail hΨm hΨ0 hc4 hC₀.le fun A hA => ?_
    have hT := htail m x hh (A / 2) (by positivity)
    refine (measure_mono_ae ?_).trans (hT.trans (le_of_eq ?_))
    · filter_upwards [hblock] with ω hω
      intro hAω
      have hAω' : A ≤ Ψ ω := hAω
      show A / 2 ≤ ⨆ q : L, |sphereAvg (h ω) ((2 : ℝ) ^ m * q.1.1)
        (((2 : ℝ) ^ m) • q.1.2 + x) - sphereAvg (h ω) ((2 : ℝ) ^ m) x|
      have hle : (⨆ q : Option ℕ, f (q.elim (4, 0) qv) ω) ≤ ⨆ q : L, f q.1 ω :=
        ciSup_le hω.2
      have : A ≤ 2 * ⨆ q : L, f q.1 ω := by
        calc A ≤ Ψ ω := hAω'
          _ ≤ 2 * ⨆ q : L, f q.1 ω := by
            simp only [hΨ]
            linarith
      simp only [hf] at this
      linarith
    · congr 2
      ring_nf
  · filter_upwards [hblock] with ω hω
    intro i
    have hbO : BddAbove (range fun q : Option ℕ => f (q.elim (4, 0) qv) ω) :=
      ⟨⨆ q : L, f q.1 ω, by rintro _ ⟨q, rfl⟩; exact hω.2 q⟩
    have h1 : f (4, 0) ω ≤ ⨆ q : Option ℕ, f (q.elim (4, 0) qv) ω :=
      le_ciSup (f := fun q : Option ℕ => f (q.elim (4, 0) qv) ω) hbO none
    have h2 : f (qv i) ω ≤ ⨆ q : Option ℕ, f (q.elim (4, 0) qv) ω :=
      le_ciSup (f := fun q : Option ℕ => f (q.elim (4, 0) qv) ω) hbO (some i)
    have e1 : f (4, 0) ω = |sphereAvg (h ω) (4 * s) x - sphereAvg (h ω) s x| := by
      simp only [hf, smul_zero, zero_add, mul_comm s 4]
    have e2 : f (qv i) ω = |sphereAvg (h ω) s (w i) - sphereAvg (h ω) s x| := by
      simp only [hf, hqv, mul_one, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, sub_add_cancel]
    rw [e1] at h1
    rw [e2] at h2
    have h3 : sphereAvg (h ω) (4 * s) x - sphereAvg (h ω) s (w i) ≤
        |sphereAvg (h ω) (4 * s) x - sphereAvg (h ω) s x| +
          |sphereAvg (h ω) s (w i) - sphereAvg (h ω) s x| := by
      have ha := le_abs_self (sphereAvg (h ω) (4 * s) x - sphereAvg (h ω) s x)
      have hb := neg_abs_le (sphereAvg (h ω) s (w i) - sphereAvg (h ω) s x)
      linarith
    simp only [hΨ]
    linarith

end PositiveQMetric.S15
