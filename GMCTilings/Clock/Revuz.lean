import GMCTilings.Clock.RevuzApprox
import GMCTilings.Clock.Anchors

/-!
# The Revuz identity at finite time (T5 Lemma 6.H, anchor `ae_lintegral_clock`)

For `ν` with the decay condition and `f` continuous with compact support, `E_x clock (f ν) t = ∫ f(y) (∫_0^t p_s(x, y) ds) ν(dy)`, from every start `x`.

The mollified clock has this expectation for `f ν * ρ_ε` (`lintegral_clockApprox_eq`); the right side converges by domination (`|x-y|^{-(d-1)}` is `ν`-integrable since `δ < 1`); the left side converges by uniform integrability, from Kato's second moment bound (`lintegral_sq_clockApprox_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- Convergence of expectations under a bounded second moment. -/
theorem lintegral_eq_of_tendsto_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (hm : ∀ k, Measurable (X k)) (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω))) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h2 : ∀ k, ∫⁻ ω, X k ω ^ 2 ∂P ≤ B) {L : ℝ≥0∞} (hL : Tendsto (fun k => ∫⁻ ω, X k ω ∂P) atTop (𝓝 L)) : ∫⁻ ω, Y ω ∂P = L := by
  refine le_antisymm ?_ ?_
  · have h1 : ∫⁻ ω, Y ω ∂P = ∫⁻ ω, liminf (fun k => X k ω) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim] with ω hω
      exact hω.liminf_eq.symm
    rw [h1, ← hL.liminf_eq]
    exact lintegral_liminf_le hm
  · have hstep : ∀ n : ℕ, L ≤ ∫⁻ ω, Y ω ∂P + B / ((n : ℝ≥0∞) + 1) := by
      intro n
      set a : ℝ≥0∞ := (n : ℝ≥0∞) + 1 with ha
      have ha0 : a ≠ 0 := by simp [ha]
      have haT : a ≠ ⊤ := by simp [ha]
      have hpt : ∀ x : ℝ≥0∞, x ≤ min x a + x ^ 2 / a := by
        intro x
        by_cases hx : x ≤ a
        · rw [min_eq_left hx]
          exact le_self_add
        · rw [not_le] at hx
          refine le_trans ?_ le_add_self
          rw [ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl haT), sq]
          gcongr
      have hFm : ∀ k, Measurable fun ω => min (X k ω) a := fun k => (hm k).min measurable_const
      have hle : ∀ k, ∫⁻ ω, X k ω ∂P ≤ ∫⁻ ω, min (X k ω) a ∂P + B / a := by
        intro k
        calc ∫⁻ ω, X k ω ∂P ≤ ∫⁻ ω, (min (X k ω) a + X k ω ^ 2 / a) ∂P := lintegral_mono fun ω => hpt _
          _ = ∫⁻ ω, min (X k ω) a ∂P + ∫⁻ ω, X k ω ^ 2 / a ∂P := lintegral_add_left (hFm k) _
          _ ≤ _ := by
              gcongr
              calc ∫⁻ ω, X k ω ^ 2 / a ∂P = (∫⁻ ω, X k ω ^ 2 ∂P) / a := by
                    simp only [div_eq_mul_inv]
                    rw [lintegral_mul_const _ ((hm k).pow_const 2)]
                _ ≤ B / a := by gcongr; exact h2 k
      have hlimF : Tendsto (fun k => ∫⁻ ω, min (X k ω) a ∂P) atTop (𝓝 (∫⁻ ω, min (Y ω) a ∂P)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun _ => a) hFm (fun k => ae_of_all _ fun ω => min_le_right _ _) ?_ ?_
        · rw [lintegral_const, measure_univ, mul_one]
          exact haT
        · filter_upwards [hlim] with ω hω
          exact hω.min tendsto_const_nhds
      have h3 : L ≤ ∫⁻ ω, min (Y ω) a ∂P + B / a :=
        le_of_tendsto_of_tendsto' hL (hlimF.add tendsto_const_nhds) hle
      refine h3.trans ?_
      gcongr
      exact min_le_left _ _
    have hzero : Tendsto (fun n : ℕ => ∫⁻ ω, Y ω ∂P + B / ((n : ℝ≥0∞) + 1)) atTop (𝓝 (∫⁻ ω, Y ω ∂P + 0)) := by
      refine tendsto_const_nhds.add ?_
      simp only [div_eq_mul_inv]
      have h4 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp
      have h5 := ENNReal.Tendsto.const_mul (a := B) h4 (Or.inr hB)
      simpa using h5
    rw [add_zero] at hzero
    exact ge_of_tendsto' hzero hstep

theorem measure_singleton_eq_zero_of_globalDecay {μ : Measure (Euc d)} {A s : ℝ} (h : GlobalDecay μ A s) (hs : 0 < s) (z : Euc d) : μ {z} = 0 := by
  have hc : Continuous fun r : ℝ => ENNReal.ofReal (A * r ^ s) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (A * r ^ s)) (𝓝[>] 0) (𝓝 0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Real.zero_rpow hs.ne'] using this
  refine le_antisymm (ge_of_tendsto ht ?_) bot_le
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.2 (mem_ball_self hr))).trans (h z r hr)

/-- The Riesz potential of a finite measure with global decay is bounded. -/
theorem exists_forall_lintegral_rzE_le {μ : Measure (Euc d)} [IsFiniteMeasure μ] {A δ κ : ℝ} (hA : 0 < A) (h : GlobalDecay μ A ((d : ℝ) - δ)) (hκ0 : 0 ≤ κ)
    (hκ : κ < (d : ℝ) - δ) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ z : Euc d, ∫⁻ u, rzE κ (u - z) ∂μ ≤ B := by
  have hs : 0 < (d : ℝ) - δ := by linarith
  have hdec : HasDecayBound μ δ A := h
  refine ⟨ENNReal.ofReal (2 ^ κ * A / (1 - 2 ^ (-((d : ℝ) - δ - κ))) * 1 ^ ((d : ℝ) - δ - κ)) + μ univ,
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩, fun z => ?_⟩
  have hne : ∀ᵐ u ∂μ, u ≠ z := by
    rw [ae_iff]
    simpa using measure_singleton_eq_zero_of_globalDecay h hs z
  rw [← lintegral_add_compl _ (measurableSet_ball (x := z) (ε := 1))]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (hdec.lintegral_ball_rpow_le hA.le hκ0 hκ z one_pos)
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hne] with u hu
    rw [rzE_of_ne (sub_ne_zero.2 hu), norm_sub_rev]
  · calc ∫⁻ u in (ball z 1)ᶜ, rzE κ (u - z) ∂μ ≤ ∫⁻ u in (ball z 1)ᶜ, 1 ∂μ := by
          refine setLIntegral_mono' measurableSet_ball.compl fun u hu => ?_
          have hu1 : 1 ≤ ‖u - z‖ := by
            rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] at hu
            exact hu
          have hu0 : u - z ≠ 0 := norm_pos_iff.1 (by linarith)
          rw [rzE_of_ne hu0, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith))
      _ ≤ μ univ := by
          rw [setLIntegral_one]
          exact measure_mono (subset_univ _)

theorem rzE_sub_comm (κ : ℝ) (a b : Euc d) : rzE κ (a - b) = rzE κ (b - a) := by
  unfold rzE
  rw [enorm_sub_rev]

theorem moll_heatInt_le (hd : 2 ≤ d) {C₀ : ℝ}
    (hC : ∀ ε : ℝ, 0 < ε → ∀ a z : Euc d, ∫⁻ y, ENNReal.ofReal (mollTest ε a y) * rzE ((d : ℝ) - 1) (y - z) ≤ ENNReal.ofReal C₀ * rzE ((d : ℝ) - 1) (a - z))
    {r t : ℝ≥0} (hr : r ≤ t) {ε : ℝ} (hε : 0 < ε) (u z : Euc d) :
    ∫⁻ y, ENNReal.ofReal (mollTest ε u y) * heatInt r (z - y) ≤
      ENNReal.ofReal (heatC d) * halfInt t * (ENNReal.ofReal C₀ * rzE ((d : ℝ) - 1) (u - z)) := by
  set c := ENNReal.ofReal (heatC d) * halfInt t with hc
  have hcT : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (halfInt_ne_top t)
  calc ∫⁻ y, ENNReal.ofReal (mollTest ε u y) * heatInt r (z - y)
      ≤ ∫⁻ y, c * (ENNReal.ofReal (mollTest ε u y) * rzE ((d : ℝ) - 1) (y - z)) := by
        refine lintegral_mono fun y => ?_
        have h1 := heatInt_le hd r (z - y)
        rw [rzE_sub_comm] at h1
        have h2 : heatInt r (z - y) ≤ c * rzE ((d : ℝ) - 1) (y - z) := by
          refine h1.trans ?_
          rw [hc]
          gcongr
          exact halfInt_mono hr
        calc ENNReal.ofReal (mollTest ε u y) * heatInt r (z - y)
            ≤ ENNReal.ofReal (mollTest ε u y) * (c * rzE ((d : ℝ) - 1) (y - z)) := by gcongr
          _ = _ := by ring
    _ = c * ∫⁻ y, ENNReal.ofReal (mollTest ε u y) * rzE ((d : ℝ) - 1) (y - z) := lintegral_const_mul' _ _ hcT
    _ ≤ _ := by
        gcongr
        exact hC ε hε u z

/-- **The Revuz identity** for a finite measure with global decay. -/
theorem lintegral_clock_eq_of_globalDecay (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    (hμ : IsLocallyDecaying δ μ) {A : ℝ} (hA : 0 < A) (hg : GlobalDecay μ A ((d : ℝ) - δ)) (x : Euc d) (t : ℝ≥0) :
    ∫⁻ w, (clock μ (pathFrom x w) t : ℝ≥0∞) ∂euclideanWienerLaw d = ∫⁻ u, heatInt t (x - u) ∂μ := by
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨B, hBT, hB⟩ := exists_forall_lintegral_rzE_le (κ := (d : ℝ) - 1) hA hg (by linarith) (by linarith)
  obtain ⟨C₀, hC₀, hC⟩ := exists_lintegral_moll_rzE_le_single (d := d) (κ := (d : ℝ) - 1) (by omega) (by linarith) (by linarith)
  set c := ENNReal.ofReal (heatC d) * halfInt t with hc
  have hcT : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (halfInt_ne_top t)
  set D := c * (ENNReal.ofReal C₀ * B) with hD
  have hDT : D ≠ ⊤ := ENNReal.mul_ne_top hcT (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBT)
  have hint : ∀ z : Euc d, ∫⁻ u, c * (ENNReal.ofReal C₀ * rzE ((d : ℝ) - 1) (u - z)) ∂μ ≤ D := by
    intro z
    rw [lintegral_const_mul' _ _ hcT, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hB z))
  have hU : ∀ ε : ℝ, 0 < ε → ∀ r ≤ t, ∀ z, ∫⁻ ω, ENNReal.ofReal (clockApprox μ ε (pathFrom z ω) r) ∂euclideanWienerLaw d ≤ D := by
    intro ε hε r hr z
    rw [lintegral_clockApprox_eq μ hε z r]
    exact (lintegral_mono fun u => moll_heatInt_le hd hC hr hε u z).trans (hint z)
  set ε : ℕ → ℝ := fun k => (1 / 2) ^ k with hεdef
  have hε : ∀ k, 0 < ε k := dyadic_pos
  have hlimε : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hXm : ∀ k, Measurable fun ω : BrownianPath d => ENNReal.ofReal (clockApprox μ (ε k) (pathFrom x ω) t) := fun k =>
    ((measurable_clockApprox_path μ (hε k) t).comp (measurable_pathFrom x)).ennreal_ofReal
  have hXlim : ∀ᵐ ω ∂euclideanWienerLaw d,
      Tendsto (fun k => ENNReal.ofReal (clockApprox μ (ε k) (pathFrom x ω) t)) atTop (𝓝 (clock μ (pathFrom x ω) t : ℝ≥0∞)) := by
    filter_upwards [ae_clockExists hd hδ0 hμ x] with ω hω
    have h := ENNReal.tendsto_ofReal (hω.tendsto t)
    rwa [ENNReal.ofReal_coe_nnreal] at h
  have hX2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (clockApprox μ (ε k) (pathFrom x ω) t) ^ 2 ∂euclideanWienerLaw d ≤ 2 * (D * D) := fun k =>
    lintegral_sq_clockApprox_le μ (hε k) (hU (ε k) (hε k)) x
  have hH : Measurable fun y : Euc d => heatInt t (x - y) := (measurable_heatInt t).comp (measurable_const.sub measurable_id)
  have hne : ∀ᵐ u ∂μ, u ≠ x := by
    rw [ae_iff]
    simpa using measure_singleton_eq_zero_of_globalDecay hg (by linarith) x
  have hL : Tendsto (fun k => ∫⁻ ω, ENNReal.ofReal (clockApprox μ (ε k) (pathFrom x ω) t) ∂euclideanWienerLaw d) atTop
      (𝓝 (∫⁻ u, heatInt t (x - u) ∂μ)) := by
    refine Tendsto.congr (fun k => (lintegral_clockApprox_eq μ (hε k) x t).symm) ?_
    refine tendsto_lintegral_of_dominated_convergence (fun u => c * (ENNReal.ofReal C₀ * rzE ((d : ℝ) - 1) (u - x))) ?_ ?_ ?_ ?_
    · intro k
      exact ((measurable_ofReal_mollTest (hε k)).mul (hH.comp measurable_snd)).lintegral_prod_right'
    · exact fun k => ae_of_all _ fun u => moll_heatInt_le hd hC le_rfl (hε k) u x
    · exact ((hint x).trans_lt (lt_top_iff_ne_top.2 hDT)).ne
    · filter_upwards [hne] with u hu
      have hc1 : Tendsto (fun y : Euc d => heatInt t (x - y)) (𝓝 u) (𝓝 (heatInt t (x - u))) :=
        (tendsto_heatInt hd t (sub_ne_zero.2 (Ne.symm hu))).comp ((continuous_const.sub continuous_id).tendsto u)
      exact tendsto_moll_of_tendsto hc1 hε hlimε
  have h2T : 2 * (D * D) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hDT hDT)
  exact lintegral_eq_of_tendsto_of_sq_le hXm hXlim h2T hX2 hL

/-- **The Revuz identity** of a measure with the decay condition, against a continuous function of compact support (T5 Lemma 6.H). -/
theorem lintegral_clock_withDensity_eq (hd : 2 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν) (x : Euc d) (t : ℝ≥0) {f : Euc d → ℝ≥0}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫⁻ w, (clock (ν.withDensity fun y => (f y : ℝ≥0∞)) (pathFrom x w) t : ℝ≥0∞) ∂euclideanWienerLaw d =
      ∫⁻ y, (f y : ℝ≥0∞) * heatInt t (x - y) ∂ν := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ', hδ'0, hν'⟩ := hν.exists_pos hd1
  obtain ⟨-, -, hδ'1, -, -⟩ := hν' 0
  have hlf : IsLocallyFiniteMeasure ν := hν'.isLocallyFiniteMeasure
  have hfm : Measurable fun y => (f y : ℝ≥0∞) := hf.measurable.coe_nnreal_ennreal
  have hfr : Continuous fun y => (f y : ℝ) := NNReal.continuous_coe.comp hf
  have hfrc : HasCompactSupport fun y => (f y : ℝ) := hfc.comp_left (g := fun a : ℝ≥0 => (a : ℝ)) NNReal.coe_zero
  obtain ⟨M, hM⟩ := hfr.bounded_above_of_compact_support hfrc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfM : ∀ y, (f y : ℝ≥0∞) ≤ ENNReal.ofReal M := fun y => by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM y))
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_ball (0 : Euc d)
  set μ := ν.withDensity fun y => (f y : ℝ≥0∞) with hμ
  have hbound : ∀ S : Set (Euc d), MeasurableSet S → μ S ≤ ENNReal.ofReal M * ν S := by
    intro S hS
    rw [hμ, withDensity_apply _ hS]
    calc ∫⁻ y in S, (f y : ℝ≥0∞) ∂ν ≤ ∫⁻ _ in S, ENNReal.ofReal M ∂ν := lintegral_mono fun y => hfM y
      _ = _ := by rw [setLIntegral_const]
  have hzero : μ (ball 0 R)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_ball.compl]
    refine le_antisymm ?_ bot_le
    calc ∫⁻ y in (ball (0 : Euc d) R)ᶜ, (f y : ℝ≥0∞) ∂ν ≤ ∫⁻ _ in (ball (0 : Euc d) R)ᶜ, 0 ∂ν := by
          refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
          have hy' : y ∉ tsupport f := fun h => hy (hR h)
          rw [image_eq_zero_of_notMem_tsupport hy']
          simp
      _ = 0 := by simp
  have hdecμ : IsLocallyDecaying δ' μ := by
    intro R'
    obtain ⟨C', h0, h1, hC', hb⟩ := hν' R'
    refine ⟨(M + 1) * C', h0, h1, by positivity, fun z hz r hr0 hr1 => ?_⟩
    refine (hbound _ measurableSet_ball).trans ?_
    have hrp : 0 ≤ r ^ ((d : ℝ) - δ') := Real.rpow_nonneg hr0 _
    calc ENNReal.ofReal M * ν (ball z r) ≤ ENNReal.ofReal M * ENNReal.ofReal (C' * r ^ ((d : ℝ) - δ')) := by
          gcongr
          exact hb z hz r hr0 hr1
      _ = ENNReal.ofReal (M * (C' * r ^ ((d : ℝ) - δ'))) := (ENNReal.ofReal_mul hM0).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ C' * r ^ ((d : ℝ) - δ') := by positivity
          nlinarith
  obtain ⟨C'', hdc⟩ := hdecμ R
  obtain ⟨A, hA, hg⟩ := hdc.globalDecay hd1 isBounded_ball hzero
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [← measure_add_measure_compl (measurableSet_ball (x := (0 : Euc d)) (ε := R)), hzero, add_zero]
    refine (hbound _ measurableSet_ball).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact measure_ball_lt_top
  have hHm : Measurable fun u : Euc d => heatInt t (x - u) := (measurable_heatInt t).comp (measurable_const.sub measurable_id)
  rw [lintegral_clock_eq_of_globalDecay hd hδ'0 hδ'1 hdecμ hA hg x t, hμ]
  exact lintegral_withDensity_eq_lintegral_mul ν hfm hHm

/-- **Anchor `ae_lintegral_clock`.** -/
theorem ae_lintegral_clock_proof {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, AEMeasurable (lbmPath (gmc (alpha d γ) (h ω))) (euclideanWienerLaw d) ∧
      ∀ (x : Euc d) (t : ℝ≥0) (f : Euc d → ℝ≥0), Continuous f → HasCompactSupport f →
        ∫⁻ w, (clock ((gmc (alpha d γ) (h ω)).withDensity fun y => (f y : ℝ≥0∞))
            (ContinuousMap.const ℝ≥0 x + w) t : ℝ≥0∞) ∂euclideanWienerLaw d =
          ∫⁻ y, (f y : ℝ≥0∞) * (∫⁻ s in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * s))))
            ∂(gmc (alpha d γ) (h ω)) := by
  have hd : 2 ≤ d := by have := hγ.three_le; omega
  filter_upwards [ae_aemeasurable_lbmPath_cone hγ H, ae_mem_gmcGood_gamma_alpha hγ H] with ω h1 h2
  exact ⟨h1, fun x t f hf hfc => lintegral_clock_withDensity_eq hd (isLocallyDecaying_of_mem_gmcGood h2.2) x t hf hfc⟩

end GMCTilings
