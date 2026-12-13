import CriticalCase.CD.Radial.CritLaw
import CriticalCase.Prob.LaplaceFwdY

/-!
# PASTSUP — the inward path of `P_*` is bounded above (step PASTSUP of `planning/PLAN-CD-ENDGAME.md`, ruling CR28)

Source: CD Lemma 7.1 (l. 1066–1139) uses `P_* = P_*|_{⋃_L {M < L}}` without proof (flaw G-PLAN-1); (7.4) l. 1128 gives
the past path `X_s = B_s − (2/ξ) log(1 + q A_s)`, `A_s = ∫_0^s e^{ξ B}`, `q ∼ Exp(2/ξ²)` independent of `B`.

Headline: `CriticalCase.CD.Radial.ae_bddAbove_critPastLaw`: `∀ᵐ X ∂(critPastLaw ξ), ∃ m, ∀ s, X s ≤ m`.

Proof (direct; no 0–1 law, no use of `κ > 0`). Let `σ_k` be the hitting time of level `k ≥ 1` by `B` and
`ε_k = e^{−ξk/2}`. By the strong Markov property at `σ_k` (`realWiener_map_hist_shift`), the probability that the fresh
path `B(σ_k + ·) − k` leaves `(−1, 1)` before time `ε_k` is at most `W(σ_1 ≤ ε_k) + W(κ_1 ≤ ε_k) ≤ 4 ε_k`, where
`W(σ_1 ≤ ε) ≤ e^{−1/(2ε)} ≤ 2ε` comes from optional stopping of the exponential martingale `e^{λB − λ²t/2}` at
`σ_1` with `λ = 1/ε` (`lintegral_expMart_stopped_le`) and `κ_1` (the hitting time of `−1`) is `σ_1 ∘ (−·)`. These bounds
are summable, so by Borel–Cantelli, almost surely for all large `k` the fresh path stays in `(−1, 1)` on `[0, ε_k]`.
Then every `s` with `B_s ≥ k + 1` satisfies `s > σ_k + ε_k`, hence `A_s ≥ ε_k e^{ξ(k−1)} = e^{ξ(k/2 − 1)}`, and with
`k = ⌊B_s⌋ − 1`: `B_s − (2/ξ) log A_s ≤ 4`. So `X_s ≤ max(N + 2, 4 − (2/ξ) log q)` for all `s` (`q > 0` a.s.).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial

namespace PastSup

open LBMHigherDim LBMHigherDim.DMS MinkowskiContent.Killed CriticalCase.Prob

/-! ### Small-time tail of the hitting time of `±1` -/

/-- `W(σ_1 ≤ ε) ≤ 2ε` for the hitting time `σ_1 = hitUp 1` of level `1` (exponential martingale at `σ_1`). -/
theorem measure_hitUp_one_le {ε : ℝ≥0} (hε : 0 < ε) :
    BouRabeeGwynne.realWienerLaw {w | hitUp 1 w ≤ ε} ≤ ENNReal.ofReal (2 * ε) := by
  set W := BouRabeeGwynne.realWienerLaw
  have hε' : (0 : ℝ) < ε := hε
  set lam : ℝ := (ε : ℝ)⁻¹ with hlam
  have hlam0 : 0 < lam := inv_pos.2 hε'
  have hlε : lam * ε = 1 := inv_mul_cancel₀ hε'.ne'
  have hσ := isStoppingTime_hitUp 1
  have hσm : Measurable (hitUp 1) := hσ.measurable'
  have hfin : ∀ᵐ V ∂(driftBMLaw 0 0), hitUp 1 V ≠ ⊤ := by
    rw [driftBMLaw_zero_zero, ae_iff]
    simpa only [ne_eq, not_not] using measure_hitUp_eq_top (m := 1) one_pos
  have hE := lintegral_expMart_stopped_le 0 lam hσ hfin
  rw [driftBMLaw_zero_zero] at hE
  set S : Set C(ℝ≥0, ℝ) := {w | hitUp 1 w ≤ ε}
  have hS : MeasurableSet S := measurableSet_le hσm measurable_const
  set c : ℝ := Real.exp (lam / 2)
  have hc : 0 < c := Real.exp_pos _
  -- pointwise: on `S` (and `w 0 = 0`) the stopped martingale is `≥ c`
  have hpt : ∀ᵐ w ∂W, S.indicator (fun _ => ENNReal.ofReal c) w ≤
      ENNReal.ofReal (expMart 0 lam (hitUp 1 w).toNNReal w) := by
    filter_upwards [ae_realWiener_zero] with w h0
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      have hle : hitUp 1 w ≤ ε := hw
      have hne : hitUp 1 w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
      have hv := eval_hitUp one_pos h0 hne
      have hτ : ((hitUp 1 w).toNNReal : ℝ) ≤ ε := by
        have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
        rw [ENNReal.toNNReal_coe] at this
        exact_mod_cast this
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [hv]
      unfold expRate
      have h1 : lam ^ 2 / 2 * ((hitUp 1 w).toNNReal : ℝ) ≤ lam ^ 2 / 2 * ε :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      have h2 : lam ^ 2 / 2 * (ε : ℝ) = lam / 2 := by
        have : lam ^ 2 / 2 * (ε : ℝ) = lam * (lam * ε) / 2 := by ring
        rw [this, hlε, mul_one]
      nlinarith
    · rw [indicator_of_notMem hw]
      exact zero_le
  have hmark : ENNReal.ofReal c * W S ≤ 1 := by
    calc ENNReal.ofReal c * W S = ∫⁻ w, S.indicator (fun _ => ENNReal.ofReal c) w ∂W := by
          rw [lintegral_indicator_const hS]
      _ ≤ ∫⁻ w, ENNReal.ofReal (expMart 0 lam (hitUp 1 w).toNNReal w) ∂W := lintegral_mono_ae hpt
      _ ≤ 1 := hE
  have hWS : W S ≤ ENNReal.ofReal c⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.le_inv_iff_mul_le, mul_comm]
    exact hmark
  refine hWS.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `e^{−λ/2} ≤ 1/(λ/2 + 1) ≤ 2/λ = 2ε`
  have h1 : lam / 2 + 1 ≤ c := Real.add_one_le_exp _
  have h2 : c⁻¹ ≤ (lam / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have h3 : (lam / 2)⁻¹ = 2 * ε := by
    rw [hlam]; field_simp
  linarith

theorem measurable_hitUp (m : ℝ) : Measurable (hitUp m) := (isStoppingTime_hitUp m).measurable'

theorem negPath_negPath (w : C(ℝ≥0, ℝ)) : negPath (negPath w) = w := by
  ext t; simp

/-- `W(κ_1 ≤ ε) ≤ 2ε` for the hitting time `κ_1 = killTime 1` of level `−1` (sign symmetry). -/
theorem measure_killTime_one_le {ε : ℝ≥0} (hε : 0 < ε) :
    BouRabeeGwynne.realWienerLaw {w | killTime 1 w ≤ ε} ≤ ENNReal.ofReal (2 * ε) := by
  have hS : MeasurableSet {w : C(ℝ≥0, ℝ) | hitUp 1 w ≤ ε} :=
    measurableSet_le (measurable_hitUp 1) measurable_const
  have e : {w : C(ℝ≥0, ℝ) | killTime 1 w ≤ ε} = negPath ⁻¹' {w | hitUp 1 w ≤ ε} := by
    ext w
    simp only [mem_ofPred_eq, mem_preimage, hitUp_eq, negPath_negPath]
  rw [e, ← Measure.map_apply measurable_negPath hS, map_negPath_realWienerLaw]
  exact measure_hitUp_one_le hε

/-! ### The strong Markov step -/

/-- On `{σ < ∞}`, the fresh path after a stopping time `σ` falls in `S` with probability at most `W(S)`. -/
theorem measure_inter_realShift_le {σ : C(ℝ≥0, ℝ) → ℝ≥0∞} (hσ : IsStoppingTime realFilt σ)
    {S : Set C(ℝ≥0, ℝ)} (hS : MeasurableSet S) :
    BouRabeeGwynne.realWienerLaw ({w | σ w < ⊤} ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S) ≤
      BouRabeeGwynne.realWienerLaw S := by
  set W := BouRabeeGwynne.realWienerLaw
  have hσm : Measurable σ := hσ.measurable'
  set Ω₀ : Set C(ℝ≥0, ℝ) := {w | σ w < ⊤}
  have hsh : Measurable fun w => realShift (σ w).toNNReal w := measurable_realShift_toNNReal hσm
  have hmark := realWiener_map_hist_shift hσ (hist := fun _ => ()) measurable_const
  have hmap : (W.restrict Ω₀).map (fun w => realShift (σ w).toNNReal w) = W Ω₀ • W := by
    have e := congrArg (fun μ : Measure (Unit × C(ℝ≥0, ℝ)) => μ.map Prod.snd) hmark
    rw [Measure.map_map measurable_snd (measurable_const.prodMk hsh), Measure.map_snd_prod] at e
    calc (W.restrict Ω₀).map (fun w => realShift (σ w).toNNReal w) = _ := e
      _ = W Ω₀ • W := by
        rw [Measure.map_apply measurable_const MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  rw [inter_comm, ← Measure.restrict_apply (hsh hS), ← Measure.map_apply hsh hS, hmap]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le prob_le_one

/-! ### The pathwise bound -/

/-- Before the hitting time of `k` the path is `< k`; so `w s ≥ k` forces `hitUp k w ≤ s`. -/
theorem hitUp_le_of_le {k : ℝ} {w : C(ℝ≥0, ℝ)} {s : ℝ≥0} (hs : k ≤ w s) : hitUp k w ≤ s := by
  by_contra h
  have h' := (lt_killTime_iff k s (negPath w)).1 (not_le.1 h) s le_rfl
  rw [negPath_apply] at h'
  linarith

/-- **Pathwise bound.** If after the hitting time `σ` of `k > 0` the fresh path stays in `(−1, 1)` up to time `ε`,
then `A_s(w) ≥ ε e^{ξ(k−1)}` at every `s` with `w s ≥ k + 1`. -/
theorem fwdA_ge_of_fresh {ξ : ℝ} (hξ : 0 < ξ) {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) {k : ℝ} (hk : 0 < k)
    {ε : ℝ≥0} (hg1 : (ε : ℝ≥0∞) < hitUp 1 (realShift (hitUp k w).toNNReal w))
    (hg2 : (ε : ℝ≥0∞) < killTime 1 (realShift (hitUp k w).toNNReal w))
    {s : ℝ≥0} (hs : k + 1 ≤ w s) :
    (ε : ℝ) * Real.exp (ξ * (k - 1)) ≤ fwdA ξ w s := by
  have hσs : hitUp k w ≤ s := hitUp_le_of_le (by linarith)
  have hne : hitUp k w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hσs
  set σ : ℝ≥0 := (hitUp k w).toNNReal with hσdef
  have hσs' : σ ≤ s := by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hσs
    rwa [ENNReal.toNNReal_coe] at this
  have hσk : w σ = k := eval_hitUp hk h0 hne
  -- the fresh path stays in `(−1, 1)` on `[0, ε]`
  have hup : ∀ u : ℝ≥0, u ≤ ε → w (σ + u) < k + 1 := by
    intro u hu
    have h := (lt_killTime_iff 1 ε (negPath (realShift σ w))).1 hg1 u hu
    rw [negPath_apply, realShift_apply, hσk] at h
    linarith
  have hlo : ∀ u : ℝ≥0, u ≤ ε → k - 1 < w (σ + u) := by
    intro u hu
    have h := (lt_killTime_iff 1 ε (realShift σ w)).1 hg2 u hu
    rw [realShift_apply, hσk] at h
    linarith
  -- hence `s > σ + ε`
  have hlt : σ + ε < s := by
    by_contra hle
    have hle : s ≤ σ + ε := not_lt.1 hle
    have hu : s - σ ≤ ε := tsub_le_iff_left.2 hle
    have := hup (s - σ) hu
    rw [add_tsub_cancel_of_le hσs'] at this
    linarith
  -- `A_s ≥ A_{σ+ε} − A_σ = ∫_σ^{σ+ε} e^{ξ w} ≥ ε e^{ξ(k−1)}`
  have hint : (ε : ℝ) * Real.exp (ξ * (k - 1)) ≤
      ∫ r in (σ : ℝ)..(σ : ℝ) + ε, Real.exp (ξ * w r.toNNReal) := by
    have e1 := intervalIntegral.integral_comp_add_right (fun r : ℝ => Real.exp (ξ * w r.toNNReal)) (σ : ℝ)
      (a := 0) (b := ε)
    simp only [zero_add] at e1
    rw [show (σ : ℝ) + ε = ε + σ from add_comm _ _, ← e1]
    have hmono : ∫ _ in (0 : ℝ)..(ε : ℝ), Real.exp (ξ * (k - 1)) ≤
        ∫ r in (0 : ℝ)..(ε : ℝ), Real.exp (ξ * w (r + σ).toNNReal) := by
      have hcont : Continuous fun r : ℝ => Real.exp (ξ * w (r + σ).toNNReal) :=
        (continuous_expFwd ξ w).comp (continuous_id.add continuous_const)
      refine intervalIntegral.integral_mono_on ε.2 intervalIntegrable_const (hcont.intervalIntegrable _ _)
        fun r hr => ?_
      have hr0 : 0 ≤ r := hr.1
      have e2 : (r + (σ : ℝ)).toNNReal = σ + r.toNNReal := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_add, Real.coe_toNNReal _ hr0]
        ring
      have hru : r.toNNReal ≤ ε := by
        rw [Real.toNNReal_le_iff_le_coe]; exact hr.2
      rw [e2]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hlo _ hru).le hξ.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have hsub := fwdA_sub ξ w σ ((σ : ℝ) + ε)
  have hA0 : 0 ≤ fwdA ξ w σ := fwdA_nonneg ξ w σ.2
  have hmono : fwdA ξ w ((σ : ℝ) + ε) ≤ fwdA ξ w s := by
    refine fwdA_mono ξ w ?_
    exact_mod_cast hlt.le
  linarith

/-! ### Borel–Cantelli -/

/-- `ε_n = e^{−ξ(n+1)/2}`, the window after the hitting time of level `n + 1`. -/
def win (ξ : ℝ) (n : ℕ) : ℝ≥0 := (Real.exp (-(ξ * ((n : ℝ) + 1) / 2))).toNNReal

theorem coe_win (ξ : ℝ) (n : ℕ) : (win ξ n : ℝ) = Real.exp (-(ξ * ((n : ℝ) + 1) / 2)) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem win_pos (ξ : ℝ) (n : ℕ) : 0 < win ξ n := by
  rw [← NNReal.coe_pos, coe_win]; exact Real.exp_pos _

/-- The bad event at level `n + 1`: the level is hit and the fresh path leaves `(−1, 1)` before time `ε_n`. -/
def bad (ξ : ℝ) (n : ℕ) : Set C(ℝ≥0, ℝ) :=
  {w | hitUp ((n : ℝ) + 1) w < ⊤} ∩ (fun w => realShift (hitUp ((n : ℝ) + 1) w).toNNReal w) ⁻¹'
    ({V | hitUp 1 V ≤ win ξ n} ∪ {V | killTime 1 V ≤ win ξ n})

theorem measure_bad_le (ξ : ℝ) (n : ℕ) :
    BouRabeeGwynne.realWienerLaw (bad ξ n) ≤ ENNReal.ofReal (4 * Real.exp (-(ξ * ((n : ℝ) + 1) / 2))) := by
  have hS : MeasurableSet ({V : C(ℝ≥0, ℝ) | hitUp 1 V ≤ win ξ n} ∪ {V | killTime 1 V ≤ win ξ n}) :=
    (measurableSet_le (measurable_hitUp 1) measurable_const).union
      (measurableSet_le (measurable_killTime 1) measurable_const)
  refine (measure_inter_realShift_le (isStoppingTime_hitUp _) hS).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_hitUp_one_le (win_pos ξ n)) (measure_killTime_one_le (win_pos ξ n))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), coe_win]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem tsum_measure_bad_ne_top {ξ : ℝ} (hξ : 0 < ξ) :
    ∑' n, BouRabeeGwynne.realWienerLaw (bad ξ n) ≠ ⊤ := by
  have hsum : Summable fun n : ℕ => 4 * Real.exp (-(ξ * ((n : ℝ) + 1) / 2)) := by
    have hg : Summable fun n : ℕ => Real.exp ((n : ℝ) * (-(ξ / 2))) :=
      Real.summable_exp_nat_mul_iff.2 (by linarith)
    refine (hg.mul_left (4 * Real.exp (-(ξ / 2)))).congr fun n => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (measure_bad_le ξ))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
  exact ENNReal.ofReal_ne_top

/-- Almost surely, the path starts at `0` and, for all large `n`, the bad event at level `n + 1` fails. -/
theorem ae_good {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, w 0 = 0 ∧ ∀ᶠ n in atTop, w ∉ bad ξ n := by
  filter_upwards [ae_realWiener_zero, ae_eventually_notMem (tsum_measure_bad_ne_top hξ)] with w h0 h
  exact ⟨h0, h⟩

/-- **Brownian bound.** On the good event, `B_s ≥ N + 2` implies `B_s − (2/ξ) log A_s ≤ 4`, with `A_s > 0`. -/
theorem fwdA_bound {ξ : ℝ} (hξ : 0 < ξ) {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) {N : ℕ}
    (hN : ∀ n, N ≤ n → w ∉ bad ξ n) {s : ℝ≥0} (hs : (N : ℝ) + 2 ≤ w s) :
    0 < fwdA ξ w s ∧ w s - (2 / ξ) * Real.log (fwdA ξ w s) ≤ 4 := by
  have hws0 : 0 ≤ w s := le_trans (by positivity) hs
  set j : ℕ := ⌊w s⌋₊
  have hj1 : (j : ℝ) ≤ w s := Nat.floor_le hws0
  have hj2 : w s < j + 1 := Nat.lt_floor_add_one _
  have hjN : N + 2 ≤ j := Nat.le_floor (by exact_mod_cast hs)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hjN
  set n : ℕ := N + c
  have hjn : (j : ℝ) = (n : ℝ) + 2 := by
    rw [hc]; simp only [n]; push_cast; ring
  have hgood := hN n (Nat.le_add_right N c)
  -- level `k = n + 1`
  set k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by positivity
  have hσs : hitUp k w ≤ s := hitUp_le_of_le (by rw [hjn] at hj1; linarith)
  have hlt : hitUp k w < ⊤ := lt_of_le_of_lt hσs ENNReal.coe_lt_top
  have hfresh : ¬ (hitUp 1 (realShift (hitUp k w).toNNReal w) ≤ win ξ n ∨
      killTime 1 (realShift (hitUp k w).toNNReal w) ≤ win ξ n) := fun h => hgood ⟨hlt, h⟩
  push Not at hfresh
  have hA := fwdA_ge_of_fresh hξ h0 hk hfresh.1 hfresh.2 (s := s) (by rw [hjn] at hj1; linarith)
  rw [coe_win, ← Real.exp_add] at hA
  have hApos : 0 < fwdA ξ w s := lt_of_lt_of_le (Real.exp_pos _) hA
  refine ⟨hApos, ?_⟩
  have hlog : -(ξ * ((n : ℝ) + 1) / 2) + ξ * (k - 1) ≤ Real.log (fwdA ξ w s) := by
    rw [← Real.exp_le_exp, Real.exp_log hApos]; exact hA
  have hlog' : (n : ℝ) - 1 ≤ (2 / ξ) * Real.log (fwdA ξ w s) := by
    have e : (2 / ξ) * (-(ξ * ((n : ℝ) + 1) / 2) + ξ * (k - 1)) = (n : ℝ) - 1 := by
      simp only [k]; field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  rw [hjn] at hj2
  linarith

end PastSup

open PastSup in
/-- **PASTSUP** (plan step; repair of flaw G-PLAN-1 of CD Lemma 7.1): under `P_*^- = critPastLaw ξ`, the inward path
`X = B − (2/ξ) log(1 + q A)` of (7.4) is bounded above almost surely. -/
theorem ae_bddAbove_critPastLaw {ξ : ℝ} (hξ : 0 < ξ) : ∀ᵐ X ∂(critPastLaw ξ), ∃ m : ℝ, ∀ s, X s ≤ m := by
  have := isProbabilityMeasure_qLaw hξ
  have hmeas : MeasurableSet {X : C(ℝ≥0, ℝ) | ∃ m : ℝ, ∀ s, X s ≤ m} := by
    have e : {X : C(ℝ≥0, ℝ) | ∃ m : ℝ, ∀ s, X s ≤ m} = ⋃ n : ℕ, ⋂ s : ℝ≥0, {X : C(ℝ≥0, ℝ) | X s ≤ (n : ℝ)} := by
      ext X
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨n, hn⟩ := exists_nat_ge m
        exact ⟨n, fun s => (hm s).trans hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, hn⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => (isClosed_iInter fun s =>
      isClosed_le (continuous_eval_const s) continuous_const).measurableSet
  rw [critPastLaw, ae_map_iff (measurable_critPast ξ).aemeasurable hmeas]
  have hq : ∀ᵐ p ∂((qLaw ξ).prod BouRabeeGwynne.realWienerLaw), 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_pos_qLaw hξ)
  have hw : ∀ᵐ p ∂((qLaw ξ).prod BouRabeeGwynne.realWienerLaw),
      p.2 0 = 0 ∧ ∀ᶠ n in atTop, p.2 ∉ bad ξ n :=
    Measure.quasiMeasurePreserving_snd.ae (ae_good hξ)
  filter_upwards [hq, hw] with p hp1 hp2
  obtain ⟨q, w⟩ := p
  obtain ⟨h0, hev⟩ := hp2
  simp only at hp1 h0 hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max ((N : ℝ) + 2) (4 - (2 / ξ) * Real.log q), fun s => ?_⟩
  have hlog0 : 0 ≤ Real.log (max 1 (1 + q * fwdA ξ w s)) := Real.log_nonneg (le_max_left _ _)
  have hX : critPast ξ q w s = w s - (2 / ξ) * Real.log (max 1 (1 + q * fwdA ξ w s)) := rfl
  rw [hX]
  by_cases hs : (N : ℝ) + 2 ≤ w s
  · obtain ⟨hApos, hbd⟩ := fwdA_bound hξ h0 hN hs
    have hqA : 0 < q * fwdA ξ w s := mul_pos hp1 hApos
    have hle : Real.log (q * fwdA ξ w s) ≤ Real.log (max 1 (1 + q * fwdA ξ w s)) :=
      Real.log_le_log hqA ((lt_add_of_pos_left _ one_pos).le.trans (le_max_right _ _))
    rw [Real.log_mul hp1.ne' hApos.ne'] at hle
    have h2 : (2 / ξ) * (Real.log q + Real.log (fwdA ξ w s)) ≤
        (2 / ξ) * Real.log (max 1 (1 + q * fwdA ξ w s)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    refine le_trans ?_ (le_max_right _ _)
    nlinarith
  · refine le_trans ?_ (le_max_left _ _)
    have : 0 ≤ (2 / ξ) * Real.log (max 1 (1 + q * fwdA ξ w s)) := mul_nonneg (by positivity) hlog0
    push Not at hs
    linarith

end CriticalCase.CD.Radial
