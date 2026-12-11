import LBMHigherDim.LBM.Inputs
import LBMHigherDim.Coupling.SmallTime
import LBMHigherDim.Coupling.StrongFeller

/-!
# Transience of Brownian motion for `d ≥ 3` (`BMTransienceInput`; target (a7)(i), last clause)

Route (occupation times; no harmonic functions): for a bounded Borel `K`, `E_x ∫_0^∞ 1_K(B_u) du = ∫_0^∞ P_x(B_u ∈ K) du < ∞`
since `P_x(B_u ∈ K) ≤ |K| (2πu)^{-d/2}` and `d/2 > 1`; hence `E_x ∫_T^∞ 1_K(B_u) du → 0`. If `B` hits `B̄(0,M)` (at the exit
time `τ` of its complement), it then spends time `≥ η` in `K = B̄(0, M+1)` with probability `≥ 1/2` (LBM-COUPLE's small-time
exit bound), so by the strong Markov property `P_z(τ < ∞) ≤ (2/η) E_z ∫_0^∞ 1_K(B_u) du`; with the Markov property at time `T`,
`P_x(∃ t ≥ T, |B_t| ≤ M) ≤ (2/η) E_x ∫_T^∞ 1_K(B_u) du → 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The occupation time of `K` after time `a`: `∫_{(a,∞)} 1_K(B_u) du`. -/
noncomputable def occAfter (K : Set (Euc d)) (a : ℝ) (ω : BrownianPath d) : ℝ≥0∞ :=
  ∫⁻ u in Ioi a, K.indicator 1 (ω u.toNNReal)

theorem measurable_occ_integrand {K : Set (Euc d)} (hK : MeasurableSet K) :
    Measurable fun p : BrownianPath d × ℝ => K.indicator (1 : Euc d → ℝ≥0∞) (p.1 p.2.toNNReal) := by
  have heval : Measurable fun p : BrownianPath d × ℝ≥0 => p.1 p.2 := by fun_prop
  exact (measurable_one.indicator hK).comp (heval.comp (measurable_fst.prodMk
    (measurable_real_toNNReal.comp measurable_snd)))

theorem measurable_occAfter {K : Set (Euc d)} (hK : MeasurableSet K) (a : ℝ) : Measurable (occAfter K a) :=
  (measurable_occ_integrand hK).lintegral_prod_right'

/-- `∫_{(0,∞)} 1_K((θ_s B)_u) du = ∫_{(s,∞)} 1_K(B_u) du`. -/
theorem occAfter_shiftPath (K : Set (Euc d)) (s : ℝ≥0) (ω : BrownianPath d) :
    occAfter K 0 (shiftPath s ω) = occAfter K s ω := by
  unfold occAfter
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self (fun x : ℝ => (Ioi (s : ℝ)).indicator (fun u => K.indicator 1 (ω u.toNNReal)) x) (s : ℝ)]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 < x
  · have hx' : (s : ℝ) < s + x := by linarith
    rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), indicator_of_mem (show (s : ℝ) + x ∈ Ioi (s : ℝ) from hx')]
    have e : ((s : ℝ) + x).toNNReal = s + x.toNNReal := by
      rw [Real.toNNReal_add s.coe_nonneg hx.le, Real.toNNReal_coe]
    rw [e]
    rfl
  · have hx' : ¬ (s : ℝ) < s + x := by linarith
    rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
      indicator_of_notMem (show (s : ℝ) + x ∉ Ioi (s : ℝ) from hx')]

/-- Tonelli: `E_x occAfter K a = ∫_{(a,∞)} P_x(B_u ∈ K) du`. -/
theorem lintegral_occAfter {K : Set (Euc d)} (hK : MeasurableSet K) (a : ℝ) (x : Euc d) :
    ∫⁻ ω, occAfter K a ω ∂(bm x) = ∫⁻ u in Ioi a, bm x {ω | ω u.toNNReal ∈ K} := by
  unfold occAfter
  rw [lintegral_lintegral_swap (measurable_occ_integrand hK).aemeasurable]
  refine lintegral_congr fun u => ?_
  have hm : MeasurableSet {ω : BrownianPath d | ω u.toNNReal ∈ K} := (measurable_eval_path _) hK
  rw [← lintegral_indicator_one hm]
  rfl

/-- The heat-kernel bound `P_x(B_u ∈ K) ≤ |K| (2πu)^{-d/2}`. -/
theorem bm_eval_mem_le {K : Set (Euc d)} (hK : MeasurableSet K) (x : Euc d) {u : ℝ} (hu : 0 < u) :
    bm x {ω | ω u.toNNReal ∈ K} ≤ ENNReal.ofReal ((2 * Real.pi * u) ^ (-(d : ℝ) / 2)) * volume K := by
  have hu' : (0 : ℝ≥0) < u.toNNReal := Real.toNNReal_pos.2 hu
  rw [show {ω : BrownianPath d | ω u.toNNReal ∈ K} = (fun ω : BrownianPath d => ω u.toNNReal) ⁻¹' K from rfl,
    ← Measure.map_apply (measurable_eval_path _) hK, bm_map_eval_eq x hu', withDensity_apply _ hK,
    ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun y _ => ENNReal.ofReal_le_ofReal ?_
  rw [Real.coe_toNNReal _ hu.le]
  exact heat_le hu x y

/-- For `d ≥ 3` and `K` of finite volume: `E_x ∫_{(n,∞)} 1_K(B_u) du → 0`. -/
theorem tendsto_lintegral_occAfter (hd : 3 ≤ d) {K : Set (Euc d)} (hK : MeasurableSet K) (hKv : volume K ≠ ⊤)
    (x : Euc d) : Tendsto (fun n : ℕ => ∫⁻ ω, occAfter K n ω ∂(bm x)) atTop (𝓝 0) := by
  set f : ℝ → ℝ≥0∞ := fun u => bm x {ω | ω u.toNNReal ∈ K} with hfdef
  have e : ∀ n : ℕ, ∫⁻ ω, occAfter K n ω ∂(bm x) = ∫⁻ u in Ioi (n : ℝ), f u := fun n => lintegral_occAfter hK n x
  simp_rw [e]
  have hd2 : (2 : ℝ) < d := by exact_mod_cast hd
  set C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (volume K).toReal with hC
  have hC0 : 0 ≤ C := by positivity
  have hbound : ∀ u : ℝ, 0 < u → f u ≤ ENNReal.ofReal (C * u ^ (-(d : ℝ) / 2)) := by
    intro u hu
    refine (bm_eval_mem_le hK x hu).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_toReal hKv, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hu.le]
    congr 1; ring
  have hint : IntegrableOn (fun u : ℝ => C * u ^ (-(d : ℝ) / 2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C
  have hfin : ∫⁻ u in Ioi (0 : ℝ), f u ≠ ⊤ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc (0 : ℝ) 1, 1) ?_ (lintegral_mono fun u => prob_le_one)
      rw [setLIntegral_const, one_mul, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne ?_
      exact setLIntegral_mono' measurableSet_Ioi fun u hu => hbound u (lt_trans one_pos hu)
  set ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity f with hνdef
  have hν : ∀ n : ℕ, ∫⁻ u in Ioi (n : ℝ), f u = ν (Ioi (n : ℝ)) := by
    intro n
    rw [hνdef, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi n.cast_nonneg)]
  simp_rw [hν]
  have hanti : Antitone fun n : ℕ => Ioi (n : ℝ) := fun m n h => Ioi_subset_Ioi (by exact_mod_cast h)
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun n => measurableSet_Ioi.nullMeasurableSet) hanti
    ⟨0, by rw [← hν 0]; simpa using hfin⟩
  have hempty : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
    ext u
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge u
  rwa [hempty, measure_empty] at h

/-- The hitting time of `B̄(0,M)` (exit time of its complement). -/
noncomputable def hitBall (M : ℝ) : BrownianPath d → ℝ≥0∞ := continuousExitTime (closedBall (0 : Euc d) M)ᶜ 0

theorem isStoppingTime_hitBall (M : ℝ) : IsStoppingTime (pathFiltPlus d) (hitBall M) := by
  have h := isStoppingTime_continuousExitTime (isClosed_closedBall (x := (0 : Euc d)) (ε := M)).isOpen_compl
    (0 : Euc d)
  intro t
  exact (Filtration.le_rightCont _ t) _ (h t)

theorem measurable_hitBall (M : ℝ) : Measurable (hitBall (d := d) M) :=
  measurable_continuousExitTime (isClosed_closedBall (x := (0 : Euc d)) (ε := M)).isOpen_compl 0

theorem norm_le_of_hitBall_ne_top {M : ℝ} {ω : BrownianPath d} (h : hitBall M ω ≠ ⊤) :
    ‖ω (hitBall M ω).toNNReal‖ ≤ M := by
  have := continuousExitTime_not_mem (isClosed_closedBall (x := (0 : Euc d)) (ε := M)).isOpen_compl h
  simp only [zero_add, Set.mem_compl_iff, not_not, mem_closedBall, dist_zero_right] at this
  exact this

theorem hitBall_le {M : ℝ} {ω : BrownianPath d} {t : ℝ≥0} (h : ‖ω t‖ ≤ M) : hitBall M ω ≤ t :=
  continuousExitTime_le_of_not_mem (by simpa using h)

/-- The Markov property at a fixed time (LBM-BM's strong Markov property at a constant time). -/
theorem lintegral_bm_shift_eq (x : Euc d) (s : ℝ≥0) {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (shiftPath s ω) ∂(bm x) = ∫⁻ ω, ∫⁻ ω', F ω' ∂(bm (ω s)) ∂(bm x) := by
  have hτ : IsStoppingTime (pathFiltPlus d) (fun _ : BrownianPath d => ((s : ℝ≥0) : ℝ≥0∞)) := isStoppingTime_const _ _
  have h := lintegral_bm_strongMarkov x hτ (H := Unit) (hist := fun _ => ()) measurable_const
    (G := fun p : Unit × BrownianPath d => F p.2) (hF.comp measurable_snd)
  simpa using h

/-- After a time in `B̄(0,M)`, BM spends time `≥ η` in `B̄(0,M+1)` with probability `≥ 1/2`. -/
theorem le_lintegral_occ_Ioc {M : ℝ} {η : ℝ≥0}
    (hb : ∀ z : Euc d, bm z {ω | ∃ t ≤ η, 1 < dist (ω t) z} ≤ 1 / 2) {w : Euc d} (hw : ‖w‖ ≤ M) :
    ENNReal.ofReal (η / 2) ≤
      ∫⁻ ω', (∫⁻ u in Ioc (0 : ℝ) η, (closedBall (0 : Euc d) (M + 1)).indicator 1 (ω' u.toNNReal)) ∂(bm w) := by
  set bad : Set (BrownianPath d) := {ω | ∃ t ≤ η, 1 < dist (ω t) w}
  have hbad : MeasurableSet bad := (isOpen_exit_before w η).measurableSet
  have hpt : ∀ ω' : BrownianPath d, badᶜ.indicator (fun _ => ENNReal.ofReal η) ω' ≤
      ∫⁻ u in Ioc (0 : ℝ) η, (closedBall (0 : Euc d) (M + 1)).indicator 1 (ω' u.toNNReal) := by
    intro ω'
    by_cases hω : ω' ∈ badᶜ
    · rw [indicator_of_mem hω]
      have hin : ∀ u ∈ Ioc (0 : ℝ) η, (closedBall (0 : Euc d) (M + 1)).indicator (1 : Euc d → ℝ≥0∞) (ω' u.toNNReal) = 1 := by
        intro u hu
        refine indicator_of_mem ?_ _
        have hle : u.toNNReal ≤ η := by
          rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
        have h1 : dist (ω' u.toNNReal) w ≤ 1 := by
          by_contra hc; exact hω ⟨_, hle, lt_of_not_ge hc⟩
        rw [mem_closedBall, dist_zero_right]
        calc ‖ω' u.toNNReal‖ ≤ ‖ω' u.toNNReal - w‖ + ‖w‖ := norm_le_norm_sub_add _ _
          _ ≤ 1 + M := by rw [← dist_eq_norm]; linarith
          _ = M + 1 := by ring
      rw [setLIntegral_congr_fun measurableSet_Ioc hin, setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
    · rw [indicator_of_notMem hω]; exact zero_le
  calc ENNReal.ofReal (η / 2) = ENNReal.ofReal η * (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos two_pos, div_eq_mul_one_div, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal η * bm w badᶜ := by
        gcongr
        rw [prob_compl_eq_one_sub hbad]
        have := hb w
        calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
          _ ≤ 1 - bm w bad := tsub_le_tsub_left this 1
    _ = ∫⁻ ω', badᶜ.indicator (fun _ => ENNReal.ofReal η) ω' ∂(bm w) :=
        (lintegral_indicator_const hbad.compl _).symm
    _ ≤ _ := lintegral_mono hpt

/-- **Hitting bound** (strong Markov at the hitting time): `P_z(τ < ∞) · η/2 ≤ E_z ∫_0^∞ 1_K(B_u) du`. -/
theorem bm_hitBall_mul_le {M : ℝ} {η : ℝ≥0} (hb : ∀ z : Euc d, bm z {ω | ∃ t ≤ η, 1 < dist (ω t) z} ≤ 1 / 2)
    (z : Euc d) :
    bm z {ω | hitBall M ω < ⊤} * ENNReal.ofReal (η / 2) ≤
      ∫⁻ ω, occAfter (closedBall (0 : Euc d) (M + 1)) 0 ω ∂(bm z) := by
  set K := closedBall (0 : Euc d) (M + 1) with hKdef
  have hK : MeasurableSet K := measurableSet_closedBall
  have hτ := isStoppingTime_hitBall (d := d) M
  set G : Unit × BrownianPath d → ℝ≥0∞ := fun p => ∫⁻ u in Ioc (0 : ℝ) η, K.indicator 1 (p.2 u.toNNReal) with hGdef
  have hG : Measurable G :=
    ((measurable_occ_integrand hK).lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) η))).comp measurable_snd
  have hSM := lintegral_bm_strongMarkov z hτ (H := Unit) (hist := fun _ => ()) measurable_const hG
  have hset : MeasurableSet {ω : BrownianPath d | hitBall M ω < ⊤} :=
    measurableSet_lt (measurable_hitBall M) measurable_const
  have hshift : ∀ ω : BrownianPath d, G ((), shiftPath (hitBall M ω).toNNReal ω) ≤ occAfter K 0 ω := by
    intro ω
    calc G ((), shiftPath (hitBall M ω).toNNReal ω) ≤ occAfter K 0 (shiftPath (hitBall M ω).toNNReal ω) :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = occAfter K (hitBall M ω).toNNReal ω := occAfter_shiftPath K _ ω
      _ ≤ occAfter K 0 ω := lintegral_mono_set (Ioi_subset_Ioi (NNReal.coe_nonneg _))
  calc bm z {ω | hitBall M ω < ⊤} * ENNReal.ofReal (η / 2)
      = ∫⁻ ω in {ω | hitBall M ω < ⊤}, ENNReal.ofReal (η / 2) ∂(bm z) := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ ω in {ω | hitBall M ω < ⊤}, ∫⁻ ω', G ((), ω') ∂(bm (ω (hitBall M ω).toNNReal)) ∂(bm z) :=
        setLIntegral_mono' hset fun ω hω => le_lintegral_occ_Ioc hb (norm_le_of_hitBall_ne_top hω.ne)
    _ = ∫⁻ ω in {ω | hitBall M ω < ⊤}, G ((), shiftPath (hitBall M ω).toNNReal ω) ∂(bm z) := hSM.symm
    _ ≤ ∫⁻ ω, G ((), shiftPath (hitBall M ω).toNNReal ω) ∂(bm z) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ ω, occAfter K 0 ω ∂(bm z) := lintegral_mono hshift

/-- **Transience** (`d ≥ 3`): `|B_t| → ∞`, `P_x`-a.s. for every `x`. -/
theorem bmTransienceInput (d : ℕ) : BMTransienceInput d := by
  intro hd x
  obtain ⟨η, hη, hexit⟩ := exists_bm_exit_le (d := d) (ε := 1 / 2) (by norm_num)
  have hb : ∀ z : Euc d, bm z {ω | ∃ t ≤ η, 1 < dist (ω t) z} ≤ 1 / 2 := hexit η le_rfl
  have hc0 : ENNReal.ofReal ((η : ℝ) / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂(bm x), ∃ n : ℕ, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → (M : ℝ) < ‖ω t‖ := by
    intro M
    set K := closedBall (0 : Euc d) ((M : ℝ) + 1) with hKdef
    have hK : MeasurableSet K := measurableSet_closedBall
    have hset : MeasurableSet {ω' : BrownianPath d | hitBall (M : ℝ) ω' < ⊤} :=
      measurableSet_lt (measurable_hitBall _) measurable_const
    set S : ℕ → Set (BrownianPath d) := fun n => {ω | hitBall (M : ℝ) (shiftPath n ω) < ⊤} with hSdef
    have hS : ∀ n : ℕ, bm x (S n) * ENNReal.ofReal ((η : ℝ) / 2) ≤ ∫⁻ ω, occAfter K n ω ∂(bm x) := by
      intro n
      have hF : Measurable ({ω' : BrownianPath d | hitBall (M : ℝ) ω' < ⊤}.indicator (1 : BrownianPath d → ℝ≥0∞)) :=
        measurable_one.indicator hset
      have h1 : bm x (S n) = ∫⁻ ω, bm (ω n) {ω' | hitBall (M : ℝ) ω' < ⊤} ∂(bm x) := by
        have := lintegral_bm_shift_eq x n hF
        simp only [lintegral_indicator_one hset] at this
        rw [← this]
        have hSm : MeasurableSet (S n) := (measurable_shiftPath_const (n : ℝ≥0)) hset
        rw [← lintegral_indicator_one hSm]
        rfl
      calc bm x (S n) * ENNReal.ofReal ((η : ℝ) / 2)
          = ∫⁻ ω, bm (ω n) {ω' | hitBall (M : ℝ) ω' < ⊤} * ENNReal.ofReal ((η : ℝ) / 2) ∂(bm x) := by
            rw [h1, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ ω, (∫⁻ ω', occAfter K 0 ω' ∂(bm (ω n))) ∂(bm x) := lintegral_mono fun ω => bm_hitBall_mul_le hb (ω n)
        _ = ∫⁻ ω, occAfter K 0 (shiftPath n ω) ∂(bm x) := (lintegral_bm_shift_eq x n (measurable_occAfter hK 0)).symm
        _ = ∫⁻ ω, occAfter K n ω ∂(bm x) := by
            refine lintegral_congr fun ω => ?_
            rw [occAfter_shiftPath, NNReal.coe_natCast]
    have hlim : Tendsto (fun n => bm x (S n)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.div_const (tendsto_lintegral_occAfter hd hK measure_closedBall_lt_top.ne x)
        (Or.inr hc0)
      rw [ENNReal.zero_div] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
      exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).2 (hS n)
    have hsub : ∀ n : ℕ, {ω : BrownianPath d | ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧ ‖ω t‖ ≤ M} ⊆ S n := by
      rintro n ω ⟨t, hnt, ht⟩
      show hitBall (M : ℝ) (shiftPath n ω) < ⊤
      refine lt_of_le_of_lt (hitBall_le (t := t - n) ?_) ENNReal.coe_lt_top
      show ‖ω (n + (t - n))‖ ≤ M
      rwa [add_tsub_cancel_of_le hnt]
    have hnull : bm x (⋂ n : ℕ, {ω : BrownianPath d | ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧ ‖ω t‖ ≤ M}) = 0 :=
      le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n =>
        measure_mono ((iInter_subset _ n).trans (hsub n)))) bot_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
    simp only [mem_iInter, not_forall] at hω
    obtain ⟨n, hn⟩ := hω
    exact ⟨n, fun t ht => lt_of_not_ge fun hc => hn ⟨t, ht, hc⟩⟩
  filter_upwards [ae_all_iff.2 hM] with ω hω
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨n, hn⟩ := hω ⌈b⌉₊
  exact ⟨n, fun t ht => (Nat.le_ceil b).trans (hn t ht).le⟩

end LBMHigherDim
