import PositiveQMetric.S04.AlmostSuperadditiveProb
import PositiveQMetric.S04.AnnularLimit
import HigherDimLFPP.Field.LawTransfer
import HigherDimLFPP.Field.Exists

/-!
# SV-04.8 (final form) and SV-04.9: the annular exponent `Q_a`

Proposition 4.4, (4.9) and the paragraph after it, paper p. 20, source text
lines 1038–1083.

* `crossingLogMedian_almost_superadd_log` and `crossingLogMedian_almost_superadd`:
  (4.9) for **all** positive integers `m,n`, first with the logarithmic error
  `C √((m+n) log(m+n+2))` and then with `C' (m+n)^{2/3}`.
* `existsUnique_annularQ_of_realization`: for each realization of the sharp
  fields, a unique real `Q_a` with `log₂ ĉ_n / n → -(1-ξQ_a)`.
* `crossingQuantile_eq_of_realizations`: the crossing quantiles do not depend
  on the realization (law transfer of the continuous field).
* `existsUnique_annularQ`, then `annularQ` (defined only from the unique-limit
  theorem) and its characterization `annularQ_spec`, valid on every probability
  space, together with the fixed-level version `crossingQuantile_annularQ_limit`.

The binary-block paragraph of the source is replaced (SIMPLER) by the proved
near-subadditive limit lemma `LQGMetric.DZZ.tendsto_div_of_near_subadd`, through
`exists_limit_of_two_thirds_almost_superadditive`. No positivity of `Q_a` is
asserted.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- SV-04.8, (4.9) with the logarithmic error, for all positive integers. -/
theorem crossingLogMedian_almost_superadd_log {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ m n : ℕ, 0 < m → 0 < n →
      crossingLogMedian P ξ Y m + crossingLogMedian P ξ Y n -
          C * Real.sqrt (((m + n : ℕ) : ℝ) * Real.log (((m + n : ℕ) : ℝ) + 2)) ≤
        crossingLogMedian P ξ Y (m + n) := by
  obtain ⟨CL, hCL, N₀, hN₀, hlarge⟩ := crossingLogMedian_superadd_large hd K hξ
  obtain ⟨Clin, hClin, hlin⟩ := sharp_crossing_log_median_linear hd K hξ
  let C : ℝ := CL + 2 * Clin * N₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W Y hY m n hm hn
  have hW := hY.whiteNoise
  have hsharp := isSharpVersion_of_dyadicRealization hY
  -- the claim for an ordered pair
  have key : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b →
      crossingLogMedian P ξ Y a + crossingLogMedian P ξ Y b -
          C * Real.sqrt (((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) + 2)) ≤
        crossingLogMedian P ξ Y (a + b) := by
    intro a b ha hb hab
    have hs1 : 1 ≤ Real.sqrt (((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) + 2)) :=
      sqrt_one_le_sqrt_mul_log (by omega)
    have hs0 : 0 ≤ Real.sqrt (((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) + 2)) :=
      Real.sqrt_nonneg _
    by_cases hbig : N₀ ≤ a + b
    · have h := hlarge hY a b hab hbig
      have : CL * Real.sqrt (((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) + 2)) ≤
          C * Real.sqrt (((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_right _ hs0
        dsimp [C]; have : 0 ≤ 2 * Clin * (N₀ : ℝ) := by positivity
        linarith
      linarith
    · push Not at hbig
      have h1 := abs_le.mp (hlin hW Y hsharp a)
      have h2 := abs_le.mp (hlin hW Y hsharp b)
      have h3 := abs_le.mp (hlin hW Y hsharp (a + b))
      have hsum : ((a : ℝ) + b + ((a + b : ℕ) : ℝ)) ≤ 2 * N₀ := by
        have : ((a + b : ℕ) : ℝ) ≤ N₀ := by exact_mod_cast hbig.le
        push_cast at this ⊢
        linarith
      have hlow : -(2 * Clin * N₀) ≤ crossingLogMedian P ξ Y (a + b) -
          crossingLogMedian P ξ Y a - crossingLogMedian P ξ Y b := by
        have : Clin * ((a : ℝ) + b + ((a + b : ℕ) : ℝ)) ≤ Clin * (2 * N₀) :=
          mul_le_mul_of_nonneg_left hsum hClin.le
        have e : Clin * ((a : ℝ) + b + ((a + b : ℕ) : ℝ)) =
            Clin * a + Clin * b + Clin * ((a + b : ℕ) : ℝ) := by ring
        linarith
      have : 2 * Clin * N₀ ≤
          C * Real.sqrt (((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) + 2)) := by
        have hle : 2 * Clin * (N₀ : ℝ) ≤ C := by dsimp [C]; linarith
        calc 2 * Clin * (N₀ : ℝ) = 2 * Clin * N₀ * 1 := by ring
          _ ≤ C * Real.sqrt (((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) + 2)) :=
            mul_le_mul hle hs1 (by norm_num) hC.le
      linarith
  rcases le_total m n with hmn | hnm
  · exact key m n hm hn hmn
  · have h := key n m hn hm hnm
    rw [Nat.add_comm n m] at h
    linarith

/-- SV-04.8, (4.9) in the form used by the numerical limit: error `C (m+n)^{2/3}`. -/
theorem crossingLogMedian_almost_superadd {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y → ∀ m n : ℕ, 0 < m → 0 < n →
      crossingLogMedian P ξ Y m + crossingLogMedian P ξ Y n -
          C * ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ crossingLogMedian P ξ Y (m + n) := by
  obtain ⟨C, hC, h⟩ := crossingLogMedian_almost_superadd_log hd K hξ
  refine ⟨3 * C, by positivity, ?_⟩
  intro Ω _ P W Y hY m n hm hn
  have h1 := h hY m n hm hn
  have h2 := sqrt_nat_mul_log_add_two_le_three_mul_rpow (m + n)
  have h3 := mul_le_mul_of_nonneg_left h2 hC.le
  linarith

/-- The reference crossing as a Borel functional of a continuous field. -/
theorem measurable_crossing_continuousMap {d : ℕ} (ξ : ℝ) :
    Measurable fun f : C(Space d, ℝ) => acrossDist ξ f (0 : Space d) 2 1 :=
  measurable_acrossDist (H := fun z (f : C(Space d, ℝ)) => f z) (fun f => f.continuous)
    (fun z => (ContinuousMap.measurable_iff_eval.1 measurable_id) z) ξ 0 2 1

/-- Law transfer: the crossing quantiles of two realizations coincide. -/
theorem crossingQuantile_eq_of_realizations {d : ℕ} {K : NoiseKernel d} {ξ : ℝ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {W : WhiteNoiseIndex d → Ω → ℝ} {W' : WhiteNoiseIndex d → Ω' → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} {Y' : ℕ → Space d → Ω' → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) (hY' : IsDyadicRealization K.1 P' W' Y')
    (q : ℝ) (n : ℕ) : crossingQuantile P ξ Y q n = crossingQuantile P' ξ Y' q n := by
  unfold crossingQuantile crossingDistance
  rw [(hY.band n).map_comp_eq_of_measurable (hY'.band n) hY.whiteNoise hY'.whiteNoise
    (G := fun f => acrossDist ξ f (0 : Space d) 2 1) (measurable_crossing_continuousMap ξ)]

theorem crossingLogMedian_eq_of_realizations {d : ℕ} {K : NoiseKernel d} {ξ : ℝ}
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {W : WhiteNoiseIndex d → Ω → ℝ} {W' : WhiteNoiseIndex d → Ω' → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} {Y' : ℕ → Space d → Ω' → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) (hY' : IsDyadicRealization K.1 P' W' Y') (n : ℕ) :
    crossingLogMedian P ξ Y n = crossingLogMedian P' ξ Y' n := by
  unfold crossingLogMedian crossingMedian
  rw [crossingQuantile_eq_of_realizations hY hY']

/-- A realization of the coherent sharp fields exists (on a space in `Type`). -/
theorem exists_dyadicRealization {d : ℕ} (hd : 1 ≤ d) (K : NoiseKernel d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ)
      (Y : ℕ → Space d → Ω → ℝ), IsDyadicRealization K.1 P W Y := by
  obtain ⟨Ω, hΩ, P, W, -, -, hW, -⟩ := (field_exists_impl d hd).2 K.1 K.2
  choose G hG using fun n : ℕ => exists_isBandVersion K.2 hW
    (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity) 1
  exact ⟨Ω, hΩ, P, W, G, ⟨hW, hG⟩⟩

/-- SV-04.9 for one realization: a unique real annular parameter. -/
theorem existsUnique_annularQ_of_realization {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) :
    ∃! Qa : ℝ, Tendsto (fun n : ℕ => crossingLogMedian P ξ Y n / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * Qa))) := by
  obtain ⟨C, hC, hsuper⟩ := crossingLogMedian_almost_superadd hd K hξ
  obtain ⟨A, hA, hlin⟩ := sharp_crossing_log_median_linear hd K hξ
  exact existsUnique_annularParameter_of_almost_superadditive
    (fun n => crossingLogMedian P ξ Y n) ξ A C hξ hC.le
    (hlin hY.whiteNoise Y (isSharpVersion_of_dyadicRealization hY))
    (hsuper hY)

/-- SV-04.9: the annular exponent is one deterministic real number for all
realizations (on probability spaces in `Type`), unique. -/
theorem existsUnique_annularQ {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃! Qa : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ} {Y : ℕ → Space d → Ω → ℝ},
      IsDyadicRealization K.1 P W Y →
      Tendsto (fun n : ℕ => crossingLogMedian P ξ Y n / Real.log 2 / n)
        atTop (𝓝 (-(1 - ξ * Qa))) := by
  obtain ⟨Ω₀, _, P₀, W₀, Y₀, hY₀⟩ := exists_dyadicRealization (by omega) K
  obtain ⟨Qa, hQa, huniq⟩ := existsUnique_annularQ_of_realization hd K hξ hY₀
  refine ⟨Qa, ?_, ?_⟩
  · intro Ω _ P W Y hY
    have he : (fun n : ℕ => crossingLogMedian P ξ Y n / Real.log 2 / n) =
        fun n : ℕ => crossingLogMedian P₀ ξ Y₀ n / Real.log 2 / n := by
      funext n; rw [crossingLogMedian_eq_of_realizations hY hY₀]
    rw [he]; exact hQa
  · intro Q hQ
    exact huniq Q (hQ hY₀)

/-- The annular exponent `Q_a`, defined only through `existsUnique_annularQ`
(and set to `0` outside the standing hypotheses `d ≥ 3`, `ξ > 0`). -/
def annularQ {d : ℕ} (K : NoiseKernel d) (ξ : ℝ) : ℝ :=
  if h : 3 ≤ d ∧ 0 < ξ then Classical.choose (existsUnique_annularQ h.1 K h.2).exists else 0

/-- Characterization of `annularQ` on every probability space (any universe). -/
theorem annularQ_spec {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    Tendsto (fun n : ℕ => crossingLogMedian P ξ Y n / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  have hdef : annularQ K ξ = Classical.choose (existsUnique_annularQ hd K hξ).exists := by
    unfold annularQ; rw [dif_pos ⟨hd, hξ⟩]
  obtain ⟨Ω₀, _, P₀, W₀, Y₀, hY₀⟩ := exists_dyadicRealization (by omega) K
  have he : (fun n : ℕ => crossingLogMedian P ξ Y n / Real.log 2 / n) =
      fun n : ℕ => crossingLogMedian P₀ ξ Y₀ n / Real.log 2 / n := by
    funext n; rw [crossingLogMedian_eq_of_realizations hY hY₀]
  rw [he, hdef]
  exact (Classical.choose_spec (existsUnique_annularQ hd K hξ).exists) hY₀

/-- Uniqueness: any real with the annular limit on some realization is `annularQ`. -/
theorem eq_annularQ_of_tendsto {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) {Q : ℝ}
    (hQ : Tendsto (fun n : ℕ => crossingLogMedian P ξ Y n / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * Q)))) : Q = annularQ K ξ := by
  have h := tendsto_nhds_unique hQ (annularQ_spec hd K hξ hY)
  have : ξ * Q = ξ * annularQ K ξ := by linarith
  exact mul_left_cancel₀ hξ.ne' this

/-- SV-04.9, last sentence: every fixed lower crossing quantile has the same
normalized limit, by the `O(√(n+1))` window of SV-04.3. -/
theorem crossingQuantile_annularQ_limit {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) :
    Tendsto (fun n : ℕ => Real.log (crossingQuantile P ξ Y u n) / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  have hW := hY.whiteNoise
  have hbandv := bandVersion_of_dyadicRealization hY
  let Cq := (quantileConst u + quantileConst (1 / 2)) * ξ * Real.sqrt (Real.log 2)
  have hCq : 0 ≤ Cq := by
    have := quantileConst_nonneg u
    have := quantileConst_nonneg (1 / 2)
    dsimp [Cq]; positivity
  refine normalized_limit_of_sqrt_log_error (a := fun n => crossingLogMedian P ξ Y n)
    (C := Cq) (fun n => ?_) (annularQ_spec hd K hξ hY)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : IsBandVersion P W K.1 1 1 (Y 0) := by simpa using hbandv 0
    rw [crossingQuantile_zero_band hd hW K ξ h0 hu0 hu1, crossingLogMedian_zero_band hd hW K ξ h0]
    simp only [Real.log_one, sub_zero, abs_zero]
    positivity
  · have h := crossingQuantile_levels hd hW K hξ hn (hbandv n) hu0 hu1
      (q := u) (u := 1 / 2) (by norm_num) (by norm_num)
    have hsq : Real.sqrt ((n : ℝ) * Real.log 2) ≤
        Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
      rw [← Real.sqrt_mul (Real.log_nonneg (by norm_num))]
      apply Real.sqrt_le_sqrt
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      nlinarith
    change |Real.log (crossingQuantile P ξ Y u n) - Real.log (crossingQuantile P ξ Y (1 / 2) n)|
      ≤ _
    refine h.trans ?_
    have hK : 0 ≤ (quantileConst u + quantileConst (1 / 2)) * ξ := by
      have := quantileConst_nonneg u
      have := quantileConst_nonneg (1 / 2)
      positivity
    calc (quantileConst u + quantileConst (1 / 2)) * ξ * Real.sqrt ((n : ℝ) * Real.log 2)
        ≤ (quantileConst u + quantileConst (1 / 2)) * ξ *
          (Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsq hK
      _ = Cq * Real.sqrt ((n : ℝ) + 1) := by dsimp [Cq]; ring

end PositiveQMetric

#print axioms PositiveQMetric.crossingLogMedian_almost_superadd_log
#print axioms PositiveQMetric.crossingLogMedian_almost_superadd
#print axioms PositiveQMetric.existsUnique_annularQ
#print axioms PositiveQMetric.annularQ_spec
#print axioms PositiveQMetric.eq_annularQ_of_tendsto
#print axioms PositiveQMetric.crossingQuantile_annularQ_limit
