import PositiveQMetric.S04.AnnularExponent
import PositiveQMetric.S03.Exponent
import HigherDimLFPP.Exist.Prop31
import HigherDimLFPP.Field.Symmetry
import HigherDimLFPP.Paths.Compare
import HigherDimLFPP.Exist.Scaling

/-!
# SV-04.12: the finite point exponent and `Q_a ≤ Q_p` (sharp model)

Proposition 4.4, last assertion, and definition (4.3); paper pp. 17 and 21,
source text lines 876–890 and 1104–1112.

* `sharpPointField`: the sharp field as a `C(Space d, ℝ)`-valued process, so
  that §3's literal `pointDistance`/`pointQuantile`/`upperPointExponent`
  (`PositiveQMetric/S03/Quantile.lean`, `S03/Exponent.lean`) apply verbatim:
  `b_n = q_q(D_n(0,e₁;B₂))`, `γ_p = limsup log₂ b_n / n`.
* `sharp_point_quantile_tendsto`: for every fixed level `q ∈ (0,1)` the
  normalized `log₂ b_n / n` converges. This reuses the proved DGZ existence
  theorem `HigherDimLFPP.prop31` (point median, every `ξ>0`, no subcritical
  hypothesis) and DGZ Lemma 3.2 for the level change. In particular `γ_p` is
  a finite real number, as required in SV-04.4/SV-04.12, and the limsup is a
  limit (SIMPLER than the blueprint's linear-bound argument).
* `annularQ_le_upperPointQ`: `Q_a ≤ Q_p := (1+γ_p)/ξ`. The route is a single
  translated unit point geometry: `T_n ≤ D_n(e₁, 2e₁; e₁+B₂)`, which has the law
  of `D_n(0,e₁;B₂)` by translation invariance of the white noise
  (`IsBandVersion.comp_isometry`), so `ĉ_n ≤ λ_n` (lower medians). This is the
  blueprint's concatenation with `J = 1` (SIMPLER: the point `2e₁` already
  lies on the outer sphere).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ

namespace PositiveQMetric

universe u

/-- The sharp field of a realization, as a continuous-map-valued process. -/
def sharpPointField {d : ℕ} {Ω : Type*} (Y : ℕ → Space d → Ω → ℝ)
    (hc : ∀ n ω, Continuous fun z => Y n z ω) : ℕ → Ω → C(Space d, ℝ) :=
  fun n ω => ⟨fun z => Y n z ω, hc n ω⟩

theorem dyadicRealization_continuous {d : ℕ} {K : NoiseKernel d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    ∀ n ω, Continuous fun z => Y n z ω := fun n ω => (hY.band n).continuous ω

theorem e₁_ne_zero' {d : ℕ} (hd : 0 < d) : HigherDimLFPP.e₁ d ≠ 0 := by
  intro h
  have := e₁_mem_cube d
  have h0 : (HigherDimLFPP.e₁ d) ⟨0, hd⟩ = (0 : Space d) ⟨0, hd⟩ := by rw [h]
  simp [HigherDimLFPP.e₁] at h0

/-- `log b_n(q)` and `log λ_n` (the median of `lfppDistance`) differ by
`O(√(n+1))` (DGZ Lemma 3.2); stated for all `n`, with a realization-dependent
constant absorbing `n = 0`. -/
theorem sharp_point_quantile_level_window {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    ∃ C : ℝ, ∀ n : ℕ,
      |Real.log (pointQuantile P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q n) -
        Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹)| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
  have hW := hY.whiteNoise
  have hbandv := bandVersion_of_dyadicRealization hY
  let F : ℕ → ℝ := fun n =>
    |Real.log (pointQuantile P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q n) -
      Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹)|
  let C₀ := (quantileConst q + quantileConst (2⁻¹ : ℝ≥0∞).toReal) * ξ *
    Real.sqrt (Real.log 2)
  have hC₀ : 0 ≤ C₀ := by
    have := quantileConst_nonneg q
    have := quantileConst_nonneg (2⁻¹ : ℝ≥0∞).toReal
    dsimp [C₀]; positivity
  refine ⟨C₀ + F 0, fun n => ?_⟩
  have hF0 : 0 ≤ F 0 := abs_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
    change F 0 ≤ C₀ + F 0
    linarith
  · have ha1 : ((2 : ℝ) ^ n)⁻¹ < 1 :=
      (inv_lt_one₀ (by positivity)).mpr (one_lt_pow₀ one_lt_two (by omega))
    have h := (hbandv n).abs_log_lowerQuantile_lfppDistOn_sub_log_lowerQuantile_le K.2 hW
      (by positivity) ha1 hξ (isOpen_cube d) (isBounded_cube d) (HigherDimLFPP.convex_cube d)
      (zero_mem_cube d) (e₁_mem_cube d) (e₁_ne_zero' (by omega)).symm
      (p₁ := ENNReal.ofReal q) (p₂ := 2⁻¹) (ENNReal.ofReal_pos.mpr hq0)
      (ENNReal.ofReal_lt_one.mpr hq1) (by norm_num) (by norm_num)
    have hlog : Real.log (1 / ((2 : ℝ) ^ n)⁻¹) = (n : ℝ) * Real.log 2 := by
      rw [one_div, inv_inv, Real.log_pow]
    rw [hlog, ENNReal.toReal_ofReal hq0.le] at h
    have hsq : Real.sqrt ((n : ℝ) * Real.log 2) ≤
        Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
      rw [← Real.sqrt_mul (Real.log_nonneg (by norm_num))]
      apply Real.sqrt_le_sqrt
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      nlinarith
    have hpd : ∀ ω, HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω) =
        pointDistance ξ (sharpPointField Y (dyadicRealization_continuous hY)) n ω := by
      intro ω; rw [lfppDistance_eq_lfppDistOn]; rfl
    have hF : F n = |Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => lfppDistOn ξ (fun z => Y n z ω) (cube d) 0 (e₁ d)) (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => lfppDistOn ξ (fun z => Y n z ω) (cube d) 0 (e₁ d)) 2⁻¹)| := by
      dsimp only [F, pointQuantile]
      simp_rw [hpd]
      rfl
    change F n ≤ _
    rw [hF]
    refine h.trans ?_
    have hK : 0 ≤ (quantileConst q + quantileConst (2⁻¹ : ℝ≥0∞).toReal) * ξ := by
      have := quantileConst_nonneg q
      have := quantileConst_nonneg (2⁻¹ : ℝ≥0∞).toReal
      positivity
    calc (quantileConst q + quantileConst (2⁻¹ : ℝ≥0∞).toReal) * ξ *
          Real.sqrt ((n : ℝ) * Real.log 2)
        ≤ (quantileConst q + quantileConst (2⁻¹ : ℝ≥0∞).toReal) * ξ *
          (Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsq hK
      _ = C₀ * Real.sqrt ((n : ℝ) + 1) := by dsimp [C₀]; ring
      _ ≤ (C₀ + F 0) * Real.sqrt ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- The sharp point quantile exponent exists as a limit, with the same value
for every fixed level and every realization: `log₂ b_n(q)/n → γ_p`. -/
theorem sharp_point_quantile_tendsto {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ γ : ℝ, ∀ {q : ℝ}, 0 < q → q < 1 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
        {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y),
      Tendsto (fun n : ℕ => Real.log (pointQuantile P
          (sharpPointField Y (dyadicRealization_continuous hY)) ξ q n) / Real.log 2 / n)
        atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹) / Real.log 2 / n)
        atTop (𝓝 γ) := by
  obtain ⟨χ, hχ⟩ := HigherDimLFPP.prop31.{u} (by omega : 2 ≤ d) K.2 hξ
  refine ⟨χ / Real.log 2, fun {q} hq0 hq1 {Ω} _ {P W Y} hY => ?_⟩
  have hlam : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹) / Real.log 2 / n)
      atTop (𝓝 (χ / Real.log 2)) := by
    have h := (hχ hY.whiteNoise (fun n _ => bandVersion_of_dyadicRealization hY n)).div_const
      (Real.log 2)
    refine h.congr (fun n => by ring)
  obtain ⟨C, hC⟩ := sharp_point_quantile_level_window hd K hξ hq0 hq1 hY
  exact ⟨normalized_limit_of_sqrt_log_error hC hlam, hlam⟩

/-- The sharp crossing median is at most the sharp point median: `ĉ_n ≤ λ_n`.
One translated unit point geometry suffices, since `e₁ ∈ S₁`, `2e₁ ∈ S₂`. -/
theorem crossingMedian_le_pointMedian {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) (ξ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) (n : ℕ) :
    crossingMedian P ξ Y n ≤ LQGMetric.lowerQuantile
      (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹ := by
  have hW := hY.whiteNoise
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have h0 : 0 < d := by omega
  let e := HigherDimLFPP.e₁ d
  -- translated field and white noise
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  have hW' : IsWhiteNoise P (fun f => W (simL2 O e one_pos f)) := hW.comp_simL2 O e one_pos
  have hY' : IsBandVersion P (fun f => W (simL2 O e one_pos f)) K.1 ((2 : ℝ)⁻¹ ^ n) 1
      (fun z => Y n (e + z)) := by
    simpa [O] using (hY.band n).comp_isometry K.2 O e (by positivity)
  have hlaw : P.map (fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n (e + z) ω)) =
      P.map (fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) :=
    hY'.map_lfppDistance_eq (hY.band n) hW' hW ξ (measurable_lfppDistance_continuousMap ξ)
  -- pathwise domination
  let V : Set (Space d) := (fun w => -e + w) ⁻¹' cube d
  have hVc : Convex ℝ V := (HigherDimLFPP.convex_cube d).translate_preimage_right (-e)
  have hx : e + 0 ∈ V := by
    show -e + (e + 0) ∈ cube d
    simpa using zero_mem_cube d
  have hy : e + e ∈ V := by
    show -e + (e + e) ∈ cube d
    simpa using e₁_mem_cube d
  have hpre : (fun z => e + z) ⁻¹' V = cube d := by
    ext z; simp [V]
  have hxs : e + 0 ∈ lsph (0 : Space d) 1 := by
    simpa using add_smul_e₁_mem_lsph h0 (0 : Space d) (r := 1) zero_le_one
  have hys : e + e ∈ lsph (0 : Space d) 2 := by
    have := add_smul_e₁_mem_lsph h0 (0 : Space d) (r := 2) (by norm_num)
    rwa [zero_add, two_smul] at this
  have hdom : ∀ ω, crossingDistance ξ Y n ω ≤ HigherDimLFPP.lfppDistance d ξ (fun z => Y n (e + z) ω) := by
    intro ω
    have hc := (hY.band n).continuous ω
    calc crossingDistance ξ Y n ω
        = lfppSetDist ξ (fun z => Y n z ω) univ (lsph 0 1) (lsph 0 2) := rfl
      _ ≤ lfppDistOn ξ (fun z => Y n z ω) univ (e + 0) (e + e) := lfppSetDist_le hxs hys
      _ ≤ lfppDistOn ξ (fun z => Y n z ω) V (e + 0) (e + e) :=
          lfppDistOn_mono (subset_univ _) (PcwJoined.of_convex hVc hx hy)
      _ = lfppDistOn ξ (fun z => Y n (e + z) ω) ((fun z => e + z) ⁻¹' V) 0 e :=
          lfppDistOn_translate e ξ _ V 0 e
      _ = HigherDimLFPP.lfppDistance d ξ (fun z => Y n (e + z) ω) := by
          rw [hpre, lfppDistance_eq_lfppDistOn]
  -- quantile comparison
  set x := LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹
  have hmD : Measurable fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω) :=
    (hY.band n).measurable_comp (measurable_lfppDistance_continuousMap ξ)
  have hmD' : Measurable fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n (e + z) ω) :=
    hY'.measurable_comp (measurable_lfppDistance_continuousMap ξ)
  have hhalf : (2⁻¹ : ℝ≥0∞) ≤ P.map (fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) (Iic x) :=
    (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (by norm_num) (by norm_num)).2 le_rfl
  rw [← hlaw, Measure.map_apply hmD' measurableSet_Iic] at hhalf
  have hofReal : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  unfold crossingMedian crossingQuantile
  rw [hofReal]
  exact HigherDimLFPP.L33.lowerQuantile_le_of_le_on
    (measurable_crossingDistance ξ Y n (hY.band n).continuous (hY.band n).measurable)
    (by norm_num) (by norm_num) (G := (fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n (e + z) ω)) ⁻¹' Iic x)
    (fun ω hω => (hdom ω).trans hω) hhalf

/-- SV-04.12: `Q_a ≤ Q_p`, with `Q_p = (1+γ_p)/ξ` and `γ_p` §3's literal
`upperPointExponent` of the sharp model at any fixed level `q ∈ (0,1)`.
No positivity of `Q_a` is derived or assumed. -/
theorem annularQ_le_upperPointQ {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    annularQ K ξ ≤
      (1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ := by
  obtain ⟨γ, hγ⟩ := sharp_point_quantile_tendsto.{u} hd K hξ
  obtain ⟨hb, hlam⟩ := hγ hq0 hq1 hY
  have hup : upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q = γ :=
    hb.limsup_eq
  have hc := annularQ_spec hd K hξ hY
  haveI : IsProbabilityMeasure P := hY.whiteNoise.isProbabilityMeasure
  have hle : ∀ n : ℕ, crossingLogMedian P ξ Y n / Real.log 2 / n ≤
      Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹) / Real.log 2 / n := by
    intro n
    have hpos : 0 < crossingMedian P ξ Y n :=
      crossingQuantile_pos hd P ξ Y n (hY.band n).continuous (hY.band n).measurable
        (by norm_num) (by norm_num)
    have hl := Real.log_le_log hpos (crossingMedian_le_pointMedian hd K ξ hY n)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_right hl (Real.log_pos one_lt_two).le
  have hlim := le_of_tendsto_of_tendsto' hc hlam hle
  rw [hup, le_div_iff₀ hξ]
  linarith

/-- The `S04PointLimsupInput`-shaped form of (4.3) for the sharp model: the
normalized point quantile logarithms are bounded above and their limsup is
`-(1-ξQ_p)` with `Q_p = (1+γ_p)/ξ`. -/
theorem sharp_point_limsup {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    let b := fun n => pointQuantile P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q n
    let Qp := (1 + upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q) / ξ
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ))) ∧
      limsup (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ))) atTop = -(1 - ξ * Qp) := by
  intro b Qp
  obtain ⟨γ, hγ⟩ := sharp_point_quantile_tendsto.{u} hd K hξ
  obtain ⟨hb, -⟩ := hγ hq0 hq1 hY
  have he : (fun n : ℕ => Real.log (b n) / (Real.log 2 * (n : ℝ))) =
      fun n : ℕ => Real.log (b n) / Real.log 2 / n := by
    funext n; rw [div_div]
  rw [he]
  have hup : upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q = γ :=
    hb.limsup_eq
  refine ⟨hb.isBoundedUnder_le, ?_⟩
  rw [hb.limsup_eq]
  dsimp only [Qp]
  rw [hup]
  field_simp
  ring

end PositiveQMetric
