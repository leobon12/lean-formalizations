import ThickPoints.LaConc

/-!
# Almost sure exponents for the bands of a smooth kernel: the proof

`band_shell : StBandShell`, `band_sets : StBandSets`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox isOpen_obox)
open PositiveQMetric

namespace ThickPoints.La

universe u

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ}

/-- (a), for one realization. -/
theorem ae_tendsto_acrossDist (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (z : Space d) {r : ℝ} (hr : 0 < r) (hY : IsDyadicRealization K.1 P W Y) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun x => Y n x ω) z (2 * r) r) / (n * Real.log 2)) atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  haveI : IsProbabilityMeasure P := hY.whiteNoise.isProbabilityMeasure
  have hq := annulusQuantile_annularQ_limit hd K hξ hr z (q := 1 / 2) (by norm_num) (by norm_num) hY
  filter_upwards [ae_tendsto_sub_median (P := P) (fun n ω => acrossDist ξ (fun x => Y n x ω) z (2 * r) r)
    (fun n => measurable_acrossDist (hY.band n).continuous (hY.band n).measurable ξ z (2 * r) r)
    (fun n ω => acrossDist_pos (by omega) ((hY.band n).continuous ω) hr.le (by linarith)) _ hξ
    (fun n t ht => by
      have h := measure_abs_log_acrossDist_sub_ge_le K.2 hY.whiteNoise (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (hY.band n) ξ z (r₁ := 2 * r) (r₂ := r) (by linarith) ht
      rwa [log_one_div_pow] at h)] with ω h
  have := h.add hq
  rw [zero_add] at this
  refine this.congr fun n => ?_
  unfold annulusQuantile
  rw [div_div, mul_comm (Real.log 2) (n : ℝ), ← add_div, sub_add_cancel]

/-- Positivity of the distance in a convex domain. -/
theorem setDist_pos {ξ : ℝ} {φ : Space d → ℝ} (hφ : Continuous φ) {V A B : Set (Space d)} (hV : Convex ℝ V) (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty)
    (hAB : Disjoint A B) (hAV : A ⊆ V) (hBV : B ⊆ V) : 0 < lfppSetDist ξ φ V A B :=
  lfppSetDist_pos hφ hA hAn hB.isClosed hBn hAB fun _ hx _ hy => PcwJoined.of_convex hV (hAV hx) (hBV hy)

/-- A set with nonempty interior contains a cube. -/
theorem exists_cbox_subset {A : Set (Space d)} (h : (interior A).Nonempty) : ∃ p : Space d, ∃ ε > 0, cbox p ε ⊆ A := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨p, δ / (2 * (√d + 1)), by positivity, fun z hz => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖z - p‖ ≤ √d * (δ / (2 * (√d + 1))) := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ => (δ / (2 * (√d + 1))) ^ 2) fun i _ => ?_)).trans (le_of_eq ?_)
    · have := hz i
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using this) 2
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine h1.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- Upper bound for bounded `V`, in the form with `limsup`-order: for every number above the exponent. -/
theorem ae_setDistIn_upper (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B)
    {p₁ p₂ : Space d} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h₁ : cbox p₁ ε₁ ⊆ A) (h₂ : cbox p₂ ε₂ ⊆ B) {V : Set (Space d)} (hVo : IsOpen V) (hVc : Convex ℝ V) (hVb : Bornology.IsBounded V)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hball : Metric.closedBall p₁ (4 * √d * ‖p₂ - p₁‖) ⊆ V) (hY : IsDyadicRealization K.1 P W Y) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, lfppSetDist ξ (fun x => Y n x ω) V A B ≤ Real.exp ((-(1 - ξ * annularQ K ξ) + ε) * (n * Real.log 2)) := by
  haveI : IsProbabilityMeasure P := hY.whiteNoise.isProbabilityMeasure
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hAn : A.Nonempty := ⟨p₁, h₁ fun i => by simp [hε₁.le]⟩
  have hBn : B.Nonempty := ⟨p₂, h₂ fun i => by simp [hε₂.le]⟩
  have hpos : ∀ n ω, 0 < lfppSetDist ξ (fun x => Y n x ω) V A B := fun n ω => setDist_pos ((hY.band n).continuous ω) hVc hA hAn hB hBn hAB hAV hBV
  obtain ⟨up, hup, hle⟩ := setDistQuantile_upper_in hd K hξ hA hB.isClosed hAB hε₁ hε₂ h₁ h₂ (u := 1 / 2) (by norm_num) (by norm_num) hY hVo hVc.isPreconnected hAV hBV hball
  filter_upwards [ae_tendsto_sub_median (P := P) (fun n ω => lfppSetDist ξ (fun x => Y n x ω) V A B)
    (fun n => measurable_lfppSetDist (hY.band n).continuous (hY.band n).measurable hVo hVc.isPreconnected hAV hBV ξ) hpos _ hξ
    (fun n t ht => by
      have h := measure_abs_log_lfppSetDist_sub_ge_le K.2 hY.whiteNoise (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (hY.band n) ξ hVb.isCompact_closure subset_closure A B ht
      rwa [log_one_div_pow] at h)] with ω h ε hε
  have hs := h.add hup
  rw [zero_add] at hs
  filter_upwards [hs.eventually_lt_const (show -(1 - ξ * annularQ K ξ) < -(1 - ξ * annularQ K ξ) + ε by linarith), eventually_ge_atTop 1] with n hn hn1
  have ht : 0 < (n : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hn1) hl
  have hq : Real.log (LQGMetric.lowerQuantile (P.map fun ω => lfppSetDist ξ (fun x => Y n x ω) V A B) (ENNReal.ofReal (1 / 2))) ≤ up n := hle n hn1
  rw [div_div, mul_comm (Real.log 2) (n : ℝ), ← add_div, div_lt_iff₀ ht] at hn
  rw [← Real.log_le_iff_le_exp (hpos n ω)]
  linarith

/-- (a). -/
theorem band_shell : StBandShell.{u} := fun K _ hd hξ z _ hr _ _ _ _ _ hY => ae_tendsto_acrossDist hd K hξ z hr hY

/-- (b). -/
theorem band_sets : StBandSets.{u} := by
  intro d K ξ hd hξ A B hA hB hAB hAi hBi
  obtain ⟨p₁, ε₁, hε₁, h₁⟩ := exists_cbox_subset hAi
  obtain ⟨p₂, ε₂, hε₂, h₂⟩ := exists_cbox_subset hBi
  obtain ⟨R, hR⟩ := ((hA.union hB).isBounded.union (Metric.isBounded_closedBall (x := p₁) (r := 4 * √d * ‖p₂ - p₁‖))).subset_ball 0
  exact ⟨Metric.ball 0 R, Metric.isOpen_ball, convex_ball 0 R, Metric.isBounded_ball, subset_union_left.trans hR, fun P W Y hY =>
    ae_setDistIn_upper hd K hξ hA hB hAB hε₁ hε₂ h₁ h₂ Metric.isOpen_ball (convex_ball 0 R) Metric.isBounded_ball (fun x hx => hR (Or.inl (Or.inl hx)))
      (fun x hx => hR (Or.inl (Or.inr hx))) (fun x hx => hR (Or.inr hx)) hY⟩

end ThickPoints.La
