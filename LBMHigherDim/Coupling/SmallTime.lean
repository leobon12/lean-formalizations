import LBMHigherDim.Coupling.Time
import LBMHigherDim.PCAF.RevuzExt
import LBMHigherDim.PCAF.Strict
import LBMHigherDim.Brownian.PCAFFacts

/-!
# Lemma L2.15: the clock is small at small times, uniformly on balls (blueprint L2)

For `ν ∈ 𝒦_pb` (`IsKatoPB`) and `d ≥ 2`: `lim_{η→0} sup_{x ∈ B̄(0,R)} E_x[min(F^ν_η, 1)] = 0` (`exists_lintegral_min_pcafClock_le`,
`tendsto_iSup_lintegral_min_pcafClock`). This is the deterministic form of Lemma L2.15 (it holds for every `ν ∈ 𝒦_pb`, in
particular for the GMC measure on its full-probability event).

Proof (the blueprint's): `E_x min(F_η, 1) ≤ P_x(B leaves B̄(x,1) before η) + E_x ∫_{(0,η]} 1_{B̄(x,1)}(B_t) dF_t`, and by the
Revuz formula (LBM-PCAF's `hasRevuzFormula_pcafClock_of`) the last term is `∫_{B̄(x,1)} ∫_0^η p_t(x,y) dt ν(dy)`. Near the
diagonal, `∫_0^1 p_t(x,y) dt ≤ C|x−y|^{−α}` (`α ∈ (d−2, a)`, LBM-PCAF's `exists_heatTime_le`) and the power ball bound of `ν`
(ParameterizedWalk's `lintegral_ball_rpow_le`); away from it `p_t(x,y) ≤ c r^{−d}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The heat potential of the unit ball around `x`, over the times `(0, η]`, is small for small `η`, uniformly in
`x ∈ B̄(0,R)` (the analytic part of Lemma L2.15). -/
theorem exists_heatTime_ball_le (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ} (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η : ℝ, η ≤ η₀ → ∀ x ∈ closedBall (0 : Euc d) R,
      ∫⁻ y in closedBall x 1, PCAF.heatTime 0 η x y ∂ν ≤ ENNReal.ofReal ε := by
  obtain ⟨hlf, a, ha, hpb⟩ := hν
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 ≤ a := by linarith
  set α : ℝ := ((d : ℝ) - 2 + a) / 2 with hαdef
  have hα : (d : ℝ) - 2 < α := by rw [hαdef]; linarith
  have hα0 : 0 < α := by linarith
  have hαa : α < a := by rw [hαdef]; linarith
  obtain ⟨C, hC0, hC⟩ := PCAF.exists_heatTime_le (d := d) hα hα0 1
  obtain ⟨A, hA0, hdec⟩ := PCAF.hasDecayBound_restrict ha0 hpb (R := R + 1) (by linarith)
  set σ := ν.restrict (closedBall (0 : Euc d) (R + 1)) with hσ
  have hδ : α < (d : ℝ) - ((d : ℝ) - a) := by linarith
  set b : ℝ := (d : ℝ) - ((d : ℝ) - a) - α with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  set K : ℝ := 2 ^ α * A / (1 - 2 ^ (-b)) with hKdef
  have hK0 : 0 ≤ K := by
    have : (2 : ℝ) ^ (-b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [hKdef]; exact div_nonneg (by positivity) (by linarith)
  -- choose `r`: the near part `C K r^b ≤ ε/2`
  have hlim : Tendsto (fun r : ℝ => C * K * r ^ b) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => r ^ b) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
      rwa [Real.zero_rpow hb.ne'] at this
    simpa using (h0.const_mul (C * K)).mono_left nhdsWithin_le_nhds
  have hev := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and (Ioc_mem_nhdsGT one_pos)).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
  obtain ⟨r, ⟨hrε, hr1'⟩, hr0⟩ := hev.exists
  have hr1 : r ≤ 1 := hr1'.2
  have hr0' : (0 : ℝ) < r := hr0
  -- the far part: `η K' r^{−d} M ≤ ε/2`
  set K' : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * ((d : ℝ) / 2)) ^ ((d : ℝ) / 2) with hK'def
  have hK'0 : 0 ≤ K' := by positivity
  set M : ℝ := (ν (closedBall (0 : Euc d) (R + 1))).toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hMfin : ν (closedBall (0 : Euc d) (R + 1)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set X : ℝ := K' * r ^ (-(d : ℝ)) * M with hXdef
  have hX0 : 0 ≤ X := by positivity
  set η₀ : ℝ := min 1 (ε / 2 / (X + 1)) with hη₀def
  have hη₀ : 0 < η₀ := lt_min one_pos (by positivity)
  refine ⟨η₀, hη₀, min_le_left _ _, fun η hη x hx => ?_⟩
  have hη1 : η ≤ 1 := hη.trans (min_le_left _ _)
  have hηX : η * X ≤ ε / 2 := by
    rcases le_or_gt η 0 with h | h
    · nlinarith
    · calc η * X ≤ ε / 2 / (X + 1) * X := by
            gcongr; exact hη.trans (min_le_right _ _)
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  -- split the ball
  have hsplit : closedBall x 1 ⊆ ball x r ∪ (closedBall x 1 \ ball x r) := by
    intro y hy; by_cases h : y ∈ ball x r
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have hball : ball x r ⊆ closedBall (0 : Euc d) (R + 1) := by
    intro y hy
    rw [mem_ball] at hy; rw [mem_closedBall] at hx ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ 1 + R := by linarith
      _ = R + 1 := by ring
  have hcball : closedBall x 1 ⊆ closedBall (0 : Euc d) (R + 1) := by
    intro y hy
    rw [mem_closedBall] at hy hx ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ 1 + R := by linarith
      _ = R + 1 := by ring
  -- near part
  have hnear : ∫⁻ y in ball x r, PCAF.heatTime 0 η x y ∂ν ≤ ENNReal.ofReal (ε / 2) := by
    have hsing : ν {x} = 0 := PCAF.measure_singleton_eq_zero (by linarith) hpb x
    have h1 : ∫⁻ y in ball x r, PCAF.heatTime 0 η x y ∂ν ≤
        ∫⁻ y in ball x r, ENNReal.ofReal C * ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂ν := by
      refine setLIntegral_mono_ae ((measurable_norm_sub_rpow x α).ennreal_ofReal.const_mul _).aemeasurable ?_
      have hae : ∀ᵐ y ∂ν, y ≠ x := by
        rw [ae_iff]; simpa using hsing
      filter_upwards [hae] with y hy _
      calc PCAF.heatTime 0 η x y ≤ PCAF.heatTime 0 1 x y :=
            lintegral_mono_set (Ioc_subset_Ioc_right hη1)
        _ ≤ ENNReal.ofReal (C * ‖x - y‖ ^ (-α)) := hC 0 le_rfl x y (Ne.symm hy)
        _ = _ := ENNReal.ofReal_mul hC0
    have h2 : ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂ν =
        ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ := by
      rw [hσ, Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hball]
    have h3 := hdec.lintegral_ball_rpow_le hA0 hα0.le hδ x hr0'
    rw [lintegral_const_mul _ (measurable_norm_sub_rpow x α).ennreal_ofReal, h2] at h1
    refine h1.trans ((mul_le_mul' le_rfl h3).trans ?_)
    rw [← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    have : C * (K * r ^ b) = C * K * r ^ b := by ring
    rw [← hKdef, ← hbdef, this]
    exact hrε.le
  -- far part
  have hfar : ∫⁻ y in closedBall x 1 \ ball x r, PCAF.heatTime 0 η x y ∂ν ≤ ENNReal.ofReal (ε / 2) := by
    have hpt : ∀ y ∈ closedBall x 1 \ ball x r, PCAF.heatTime 0 η x y ≤ ENNReal.ofReal (η * (K' * r ^ (-(d : ℝ)))) := by
      intro y hy
      have hry : r ≤ ‖x - y‖ := by
        have := hy.2; rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at this; exact this
      have hxy : x ≠ y := by
        intro h; rw [h, sub_self, norm_zero] at hry; linarith
      unfold PCAF.heatTime
      calc ∫⁻ t in Ioc 0 η, ENNReal.ofReal (heat t x y) ≤ ∫⁻ _t in Ioc 0 η, ENNReal.ofReal (K' * r ^ (-(d : ℝ))) := by
            refine setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal ?_
            have h := PCAF.heat_le_rpow (d := d) (α := d) (by linarith) ht.1 hxy
            rw [sub_self, Real.rpow_zero, mul_one] at h
            refine h.trans ?_
            rw [← hK'def]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr0' hry (neg_nonpos.mpr (Nat.cast_nonneg d))) hK'0
        _ = ENNReal.ofReal (K' * r ^ (-(d : ℝ))) * ENNReal.ofReal η := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal (η * (K' * r ^ (-(d : ℝ)))) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    calc ∫⁻ y in closedBall x 1 \ ball x r, PCAF.heatTime 0 η x y ∂ν
        ≤ ∫⁻ _y in closedBall x 1 \ ball x r, ENNReal.ofReal (η * (K' * r ^ (-(d : ℝ)))) ∂ν :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (η * (K' * r ^ (-(d : ℝ)))) * ν (closedBall x 1 \ ball x r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (η * (K' * r ^ (-(d : ℝ)))) * ENNReal.ofReal M := by
          gcongr
          rw [hMdef, ENNReal.ofReal_toReal hMfin]
          exact measure_mono (sdiff_subset.trans hcball)
      _ = ENNReal.ofReal (η * X) := by
          rcases le_or_gt η 0 with h | h
          · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (by positivity)),
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h hX0), zero_mul]
          · rw [← ENNReal.ofReal_mul (by positivity), hXdef]; ring_nf
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hηX
  calc ∫⁻ y in closedBall x 1, PCAF.heatTime 0 η x y ∂ν
      ≤ ∫⁻ y in ball x r ∪ (closedBall x 1 \ ball x r), PCAF.heatTime 0 η x y ∂ν := lintegral_mono_set hsplit
    _ ≤ ∫⁻ y in ball x r, PCAF.heatTime 0 η x y ∂ν + ∫⁻ y in closedBall x 1 \ ball x r, PCAF.heatTime 0 η x y ∂ν :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hnear hfar
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The event "the path leaves `B̄(x,1)` before `η`" is open. -/
theorem isOpen_exit_before (x : Euc d) (η : ℝ≥0) :
    IsOpen {ω : BrownianPath d | ∃ t ≤ η, 1 < dist (ω t) x} := by
  have hset : {ω : BrownianPath d | ∃ t ≤ η, 1 < dist (ω t) x} =
      (⋂ t ∈ Iic η, (fun ω : BrownianPath d => ω t) ⁻¹' closedBall x 1)ᶜ := by
    ext ω; simp [not_le]
  rw [hset, isOpen_compl_iff]
  exact isClosed_biInter fun t _ => isClosed_closedBall.preimage (continuous_eval_const t)

/-- Leaving the unit ball around the start before time `η` has small probability for small `η`, uniformly in the start. -/
theorem exists_bm_exit_le {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η₀ : ℝ≥0, 0 < η₀ ∧ ∀ η ≤ η₀, ∀ x : Euc d, bm x {ω | ∃ t ≤ η, 1 < dist (ω t) x} ≤ ε := by
  set W := euclideanWienerLaw d
  have htrans : ∀ (η : ℝ≥0) (x : Euc d),
      bm x {ω | ∃ t ≤ η, 1 < dist (ω t) x} = W {w | ∃ t ≤ η, 1 < dist (w t) 0} := by
    intro η x
    rw [bm_eq_map_pathFrom', Measure.map_apply (GMCTilings.measurable_pathFrom x) (isOpen_exit_before x η).measurableSet]
    congr 1
    ext w
    simp [dist_eq_norm]
  set s : ℕ → Set (BrownianPath d) := fun n => {w | ∃ t ≤ ((n : ℝ≥0) + 1)⁻¹, 1 < dist (w t) 0} with hs
  have hanti : Antitone s := by
    intro n n' hnn' w ⟨t, ht, h⟩
    refine ⟨t, ht.trans ?_, h⟩
    gcongr
  have hnull : W (⋂ n, s n) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.mp (ae_wiener_eval_zero (d := d)))
    intro hw0
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (w.continuous.continuousAt (x := 0)) 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨t, ht, h⟩ := mem_iInter.mp hw n
    have htδ : dist t 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
      refine lt_of_le_of_lt ?_ hn
      have : (t : ℝ) ≤ ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast ht
      simpa [one_div] using this
    have := hcont htδ
    rw [hw0] at this
    exact absurd h (not_lt.mpr this.le)
  have hlim := tendsto_measure_iInter_atTop (μ := W)
    (fun n => (isOpen_exit_before (0 : Euc d) _).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  refine ⟨((n : ℝ≥0) + 1)⁻¹, by positivity, fun η hη x => ?_⟩
  rw [htrans]
  refine (measure_mono fun w hw => ?_).trans hn.le
  obtain ⟨t, ht, h⟩ := hw
  exact ⟨t, ht.trans hη, h⟩

/-- **Revuz bound**: `E_x min(F_η, 1) ≤ P_x(leave B̄(x,1) before η) + ∫_{B̄(x,1)} ∫_0^η p_t(x,y) dt ν(dy)`. -/
theorem lintegral_min_pcafClock_le (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (x : Euc d) (η : ℝ≥0) :
    ∫⁻ ω, min (pcafClock ν ω η) 1 ∂(bm x) ≤
      bm x {ω | ∃ t ≤ η, 1 < dist (ω t) x} + ∫⁻ y in closedBall x 1, PCAF.heatTime 0 η x y ∂ν := by
  have := hν.1
  have hS := PCAF.isStrictPCAF_pcafClock_of hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν
  have hRev := PCAF.hasRevuzFormula_pcafClock_of hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν
  obtain ⟨Λ, -, hΛnull, -, hΛ⟩ := hS.defining
  set H : Set (BrownianPath d) := {ω | ∃ t ≤ η, 1 < dist (ω t) x} with hHdef
  have hHm : MeasurableSet H := (isOpen_exit_before x η).measurableSet
  set ι : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) η).indicator 1 with hιdef
  set f : Euc d → ℝ≥0∞ := (closedBall x 1).indicator 1 with hfdef
  have hι : Measurable ι := measurable_one.indicator measurableSet_Ioc
  have hf : Measurable f := measurable_one.indicator measurableSet_closedBall
  have hpt : ∀ ω ∈ Λ, min (pcafClock ν ω η) 1 ≤
      H.indicator 1 ω + ∫⁻ t, ι t * f (ω t.toNNReal) ∂(clockMeasure (pcafClock ν ω)) := by
    intro ω hω
    obtain ⟨h0, hmono, hcont, hfin, -⟩ := hΛ ω hω
    by_cases hH : ω ∈ H
    · rw [indicator_of_mem hH]
      exact (min_le_right _ _).trans le_self_add
    · have hin : ∀ t ≤ η, dist (ω t) x ≤ 1 := by
        intro t ht; by_contra h; exact hH ⟨t, ht, not_le.mp h⟩
      calc min (pcafClock ν ω η) 1 ≤ pcafClock ν ω η := min_le_left _ _
        _ = clockMeasure (pcafClock ν ω) (Ioc 0 η) := by
            rw [PCAF.clockMeasure_Ioc hmono hcont hfin]
            unfold PCAF.pathReal
            rw [Real.toNNReal_coe, Real.toNNReal_zero, h0, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal (hfin η)]
        _ = ∫⁻ t, (Ioc (0 : ℝ) η).indicator 1 t ∂(clockMeasure (pcafClock ν ω)) :=
            (lintegral_indicator_one measurableSet_Ioc).symm
        _ ≤ ∫⁻ t, ι t * f (ω t.toNNReal) ∂(clockMeasure (pcafClock ν ω)) := by
            refine lintegral_mono fun t => ?_
            by_cases ht : t ∈ Ioc (0 : ℝ) η
            · have htη : t.toNNReal ≤ η := (Real.toNNReal_le_iff_le_coe).mpr ht.2
              have hb : ω t.toNNReal ∈ closedBall x 1 := mem_closedBall.mpr (hin _ htη)
              simp [hιdef, hfdef, ht, hb]
            · simp [hιdef, ht]
        _ ≤ _ := le_add_self
  have hswap : ∫⁻ t in Ioi 0, ι t * ∫⁻ y, f y * ENNReal.ofReal (heat t x y) ∂ν =
      ∫⁻ y in closedBall x 1, PCAF.heatTime 0 η x y ∂ν := by
    have h1 : ∀ t, ι t * ∫⁻ y, f y * ENNReal.ofReal (heat t x y) ∂ν =
        (Ioc (0 : ℝ) η).indicator (fun t => ∫⁻ y in closedBall x 1, ENNReal.ofReal (heat t x y) ∂ν) t := by
      intro t
      have hg : ∫⁻ y, f y * ENNReal.ofReal (heat t x y) ∂ν =
          ∫⁻ y in closedBall x 1, ENNReal.ofReal (heat t x y) ∂ν := by
        rw [← lintegral_indicator measurableSet_closedBall]
        congr 1; funext y
        by_cases hy : y ∈ closedBall x 1 <;> simp [hfdef, hy]
      rw [hg]
      by_cases ht : t ∈ Ioc (0 : ℝ) η <;> simp [hιdef, ht]
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    unfold PCAF.heatTime
    exact lintegral_lintegral_swap (PCAF.measurable_heat_uncurry x).ennreal_ofReal.aemeasurable
  calc ∫⁻ ω, min (pcafClock ν ω η) 1 ∂(bm x)
      ≤ ∫⁻ ω, (H.indicator 1 ω + ∫⁻ t, ι t * f (ω t.toNNReal) ∂(clockMeasure (pcafClock ν ω))) ∂(bm x) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_iff.mpr (hΛnull x)] with ω hω using hpt ω hω
    _ = bm x H + ∫⁻ ω, ∫⁻ t, ι t * f (ω t.toNNReal) ∂(clockMeasure (pcafClock ν ω)) ∂(bm x) := by
        rw [lintegral_add_left (measurable_one.indicator hHm), lintegral_indicator_one hHm]
    _ = bm x H + ∫⁻ y in closedBall x 1, PCAF.heatTime 0 η x y ∂ν := by
        rw [hRev x ι f hι hf, hswap]

/-- **Lemma L2.15** (blueprint L2; deterministic form, for every `ν ∈ 𝒦_pb`): for every `R ≥ 0` and `ε > 0` there is
`η₀ > 0` with `E_x[min(F^ν_η, 1)] ≤ ε` for all `η ≤ η₀` and `x ∈ B̄(0,R)`. -/
theorem exists_lintegral_min_pcafClock_le (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {R : ℝ}
    (hR : 0 ≤ R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η₀ : ℝ≥0, 0 < η₀ ∧ ∀ η ≤ η₀, ∀ x ∈ closedBall (0 : Euc d) R,
      ∫⁻ ω, min (pcafClock ν ω η) 1 ∂(bm x) ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨e, he0, he, he2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε2
  have he' : 0 < e := ENNReal.ofReal_pos.mp he
  obtain ⟨η₁, hη₁, hexit⟩ := exists_bm_exit_le (d := d) hε2
  obtain ⟨η₂, hη₂, -, hheat⟩ := exists_heatTime_ball_le hd hν hR he'
  refine ⟨min η₁ η₂.toNNReal, lt_min hη₁ (Real.toNNReal_pos.mpr hη₂), fun η hη x hx => ?_⟩
  refine (lintegral_min_pcafClock_le hd hν x η).trans ?_
  have h1 := hexit η (hη.trans (min_le_left _ _)) x
  have hηη₂ : (η : ℝ) ≤ η₂ := (Real.le_toNNReal_iff_coe_le hη₂.le).mp (hη.trans (min_le_right _ _))
  have h2 := hheat η hηη₂ x hx
  calc _ ≤ ε / 2 + ε / 2 := add_le_add h1 (h2.trans he2.le)
    _ = ε := ENNReal.add_halves ε

/-- **Lemma L2.15**, limit form: `sup_{x ∈ B̄(0,R)} E_x[min(F^ν_η, 1)] → 0` as `η → 0`. -/
theorem tendsto_iSup_lintegral_min_pcafClock (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) (R : ℝ) :
    Tendsto (fun η : ℝ≥0 => ⨆ x ∈ closedBall (0 : Euc d) R, ∫⁻ ω, min (pcafClock ν ω η) 1 ∂(bm x))
      (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨η₀, hη₀, h⟩ := exists_lintegral_min_pcafClock_le hd hν (le_max_right R 0) hε
  filter_upwards [Iic_mem_nhds hη₀] with η hη
  refine iSup₂_le fun x hx => h η hη x (closedBall_subset_closedBall (le_max_left R 0) hx)

end LBMHigherDim
