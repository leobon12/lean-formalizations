import ConformalDimension.Radial.FreshStartHitting
import ConformalDimension.Radial.FreshStartMartingale
import MinkowskiContent.Killed.Reflection
import LBMHigherDim.Frozen.CopyTwoSidedPath
import LBMHigherDim.DMS.RealWiener
import Mathlib.Probability.Distributions.Exponential

/-!
# R1: the critical objects at `a = 0` (packet P-CD-R1 of `planning/PACKETS-CD.md`; blueprint CD-R §R1)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, (3.5)–(3.7) (l. 400–445) and (7.4) (l. 1125–1136).

* **R1.3** `CriticalCase.Prob.ae_fwdA_tendsto_top` (recurrence): under the Wiener law, `A_t(V) = ∫_0^t e^{ξV} → ∞`.
  Route: the reflection identity (MinkowskiContent `setLIntegral_killTime_le_reflect`) gives
  `W(max_{[0,t]} V < m) ≤ 2m/√(2πt)`, so every level is hit; the strong Markov property at the hitting time of `m`
  (LBMHigherDim `realWiener_map_hist_shift`) gives `A_∞ ≥ e^{ξm} Z`, `Z =_d A_1 > 0`; let `m → ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Generic probability: recurrence of the exponential functional (R1.3) -/

namespace CriticalCase.Prob

open LBMHigherDim.DMS MinkowskiContent.Killed ConformalDimension.Radial

/-- Gaussian small ball: `W(w_t ∈ [−y, y)) ≤ 2y/√(2πt)`. -/
theorem measure_eval_mem_Ico_le {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    BouRabeeGwynne.realWienerLaw {w : C(ℝ≥0, ℝ) | w t ∈ Ico (-y) y} ≤
      ENNReal.ofReal ((√(2 * Real.pi * t))⁻¹ * (2 * y)) := by
  set S : Set ℝ := Ico (-y) y
  have hS : MeasurableSet S := measurableSet_Ico
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => w t := (continuous_eval_const t).measurable
  have h1 : BouRabeeGwynne.realWienerLaw {w : C(ℝ≥0, ℝ) | w t ∈ S} =
      ∫⁻ w, S.indicator (1 : ℝ → ℝ≥0∞) (w t) ∂BouRabeeGwynne.realWienerLaw := by
    exact (lintegral_indicator_one (hev hS)).symm
  rw [h1, lintegral_eval_realWienerLaw ht (measurable_one.indicator hS)]
  have hb : ∀ x : ℝ, heatDens t x ≤ (√(2 * Real.pi * t))⁻¹ := by
    intro x
    unfold heatDens
    refine mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity)
  calc ∫⁻ x, ENNReal.ofReal (heatDens t x) * S.indicator 1 x
      ≤ ∫⁻ x, ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ * S.indicator 1 x :=
        lintegral_mono fun x => by gcongr; exact hb x
    _ = ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ * ENNReal.ofReal (2 * y) := by
        rw [lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS, Real.volume_Ico]
        congr 2; ring
    _ = ENNReal.ofReal ((√(2 * Real.pi * t))⁻¹ * (2 * y)) :=
        (ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))).symm

/-- Survival up to time `t` (before `w ≤ −y`) has probability `≤ 2y/√(2πt)` (reflection principle). -/
theorem measure_lt_killTime_le {y : ℝ} (hy : 0 < y) {t : ℝ≥0} (ht : 0 < t) :
    BouRabeeGwynne.realWienerLaw {w | (t : ℝ≥0∞) < killTime y w} ≤
      ENNReal.ofReal ((√(2 * Real.pi * t))⁻¹ * (2 * y)) := by
  set W := BouRabeeGwynne.realWienerLaw
  set τ := killTime y
  have hτm : Measurable τ := measurable_killTime y
  have hev : Measurable fun w : C(ℝ≥0, ℝ) => w t := (continuous_eval_const t).measurable
  set A : Set C(ℝ≥0, ℝ) := {w | 0 < y + w t}
  set B : Set C(ℝ≥0, ℝ) := {w | τ w ≤ t}
  set N : Set C(ℝ≥0, ℝ) := {w | w t < -y}
  set T : Set C(ℝ≥0, ℝ) := {w | (t : ℝ≥0∞) < τ w}
  set I : Set C(ℝ≥0, ℝ) := {w | w t ∈ Ico (-y) y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_const.add hev)
  have hB : MeasurableSet B := measurableSet_le hτm measurable_const
  have hN : MeasurableSet N := measurableSet_lt hev measurable_const
  have hNB : N ⊆ B := fun w (hw : w t < -y) => by
    show killTime y w ≤ t
    exact hitLeAfter_le (V := id) (S := fun _ => ((0 : ℝ≥0) : ℝ≥0∞)) (by simp) hw.le
  -- the reflection identity with `g = 1_{(-∞,0)}`
  have hg : Measurable ((Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iio
  have hrefl := setLIntegral_killTime_le_reflect hy t hg
  have hL : ∫⁻ w in B, (Iio (0 : ℝ)).indicator 1 (y + w t) ∂W = W N := by
    have e : ∀ w : C(ℝ≥0, ℝ), (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (y + w t) = N.indicator 1 w := by
      intro w
      by_cases h : w t < -y
      · rw [indicator_of_mem (show y + w t ∈ Iio (0 : ℝ) from show y + w t < 0 by linarith),
          indicator_of_mem (show w ∈ N from h)]
        rfl
      · rw [indicator_of_notMem (show y + w t ∉ Iio (0 : ℝ) from fun h' => h (by
            have : y + w t < 0 := h'
            linarith)), indicator_of_notMem (show w ∉ N from h)]
    simp_rw [e]
    rw [lintegral_indicator_one hN, Measure.restrict_apply hN, inter_eq_left.2 hNB]
  have hR : ∫⁻ w in B, (Iio (0 : ℝ)).indicator 1 (-(y + w t)) ∂W = W (A ∩ B) := by
    have e : ∀ w : C(ℝ≥0, ℝ), (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (-(y + w t)) = A.indicator 1 w := by
      intro w
      by_cases h : 0 < y + w t
      · rw [indicator_of_mem (show -(y + w t) ∈ Iio (0 : ℝ) from show -(y + w t) < 0 by linarith),
          indicator_of_mem (show w ∈ A from h)]
        rfl
      · rw [indicator_of_notMem (show -(y + w t) ∉ Iio (0 : ℝ) from fun h' => h (by
            have : -(y + w t) < 0 := h'
            linarith)), indicator_of_notMem (show w ∉ A from h)]
    simp_rw [e]
    rw [lintegral_indicator_one hA, Measure.restrict_apply hA]
  rw [hL, hR] at hrefl
  -- `A = (A ∩ B) ⊔ T`
  have hAT : A \ B = T := by
    ext w
    simp only [A, B, T, Set.mem_sdiff, mem_ofPred_eq, not_le]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have := (lt_killTime_iff y t w).1 h t le_rfl
      linarith
  have h1 : W A = W N + W T := by
    rw [← measure_inter_add_sdiff A hB, hAT, hrefl]
  -- symmetry: `W A = W {w_t < y}`
  have h2 : W A = W {w | w t < y} := by
    have hC : MeasurableSet {w : C(ℝ≥0, ℝ) | w t < y} := measurableSet_lt hev measurable_const
    have hW : W.map negPath = W := map_negPath_realWienerLaw
    conv_rhs => rw [← hW, Measure.map_apply measurable_negPath hC]
    congr 1
    ext w
    simp only [A, mem_preimage, mem_ofPred_eq, negPath_apply]
    constructor <;> intro h <;> linarith
  have h3 : W {w | w t < y} = W N + W I := by
    rw [← measure_inter_add_sdiff {w : C(ℝ≥0, ℝ) | w t < y} hN]
    congr 2
    · ext w
      simp only [N, mem_inter_iff, mem_ofPred_eq]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by linarith, h⟩
    · ext w
      simp only [N, I, Set.mem_sdiff, mem_ofPred_eq, mem_Ico, not_lt]
      constructor
      · exact fun h => ⟨h.2, h.1⟩
      · exact fun h => ⟨h.2, h.1⟩
  have h4 : W T = W I := by
    have := h1.symm.trans (h2.trans h3)
    exact (ENNReal.add_right_inj (measure_ne_top W N)).1 this
  rw [h4]
  exact measure_eval_mem_Ico_le ht y

/-- Every negative level is hit: `W(killTime y = ∞) = 0` (`y > 0`). -/
theorem measure_killTime_eq_top {y : ℝ} (hy : 0 < y) :
    BouRabeeGwynne.realWienerLaw {w | killTime y w = ⊤} = 0 := by
  set W := BouRabeeGwynne.realWienerLaw
  have hle : ∀ n : ℕ, W {w | killTime y w = ⊤} ≤
      ENNReal.ofReal ((√(2 * Real.pi * ((n : ℝ) + 1)))⁻¹ * (2 * y)) := by
    intro n
    have ht : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    refine (measure_mono fun w (hw : killTime y w = ⊤) => ?_).trans (measure_lt_killTime_le hy ht)
    show (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) < killTime y w
    rw [hw]; exact ENNReal.coe_lt_top
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((√(2 * Real.pi * ((n : ℝ) + 1)))⁻¹ * (2 * y)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).mul_const (2 * y)
    simpa using h2
  exact le_antisymm (ge_of_tendsto' hlim hle) zero_le

/-- The first time the path is `≥ m`, as an entrance time of `−w` into `(−∞, −m]`. -/
def hitUp (m : ℝ) : C(ℝ≥0, ℝ) → ℝ≥0∞ := hitLeAfter negPath (-m) fun _ => ((0 : ℝ≥0) : ℝ≥0∞)

theorem hitUp_eq (m : ℝ) (w : C(ℝ≥0, ℝ)) : hitUp m w = killTime m (negPath w) := rfl

theorem isStoppingTime_hitUp (m : ℝ) : IsStoppingTime realFilt (hitUp m) :=
  isStoppingTime_hitLeAfter (fun _ => (measurable_eval_realFilt le_rfl).neg) (-m) (isStoppingTime_const realFilt 0)

/-- Every positive level is hit. -/
theorem measure_hitUp_eq_top {m : ℝ} (hm : 0 < m) :
    BouRabeeGwynne.realWienerLaw {w | hitUp m w = ⊤} = 0 := by
  have hmeas : MeasurableSet {w : C(ℝ≥0, ℝ) | killTime m w = ⊤} :=
    measurableSet_eq_fun (measurable_killTime m) measurable_const
  have h := measure_killTime_eq_top hm
  rw [← map_negPath_realWienerLaw, Measure.map_apply measurable_negPath hmeas] at h
  exact h

/-- At a finite hitting time of `m > 0` the path equals `m` (paths start at `0`). -/
theorem eval_hitUp {m : ℝ} (hm : 0 < m) {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) (hne : hitUp m w ≠ ⊤) :
    w (hitUp m w).toNNReal = m := by
  have h := eval_killTime hm (show negPath w 0 = 0 by simp [h0]) hne
  rw [← hitUp_eq, negPath_apply] at h
  linarith

/-- After the hitting time of `m`: `A_{σ+1}(w) ≥ e^{ξm} A_1(w(σ + ·) − w(σ))`. -/
theorem fwdA_hitUp_add_one_ge {ξ m : ℝ} (hm : 0 < m) {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) (hne : hitUp m w ≠ ⊤) :
    Real.exp (ξ * m) * fwdA ξ (realShift (hitUp m w).toNNReal w) 1 ≤
      fwdA ξ w ((hitUp m w).toNNReal + 1) := by
  set σ : ℝ≥0 := (hitUp m w).toNNReal
  have hσm : w σ = m := eval_hitUp hm h0 hne
  have hcont : Continuous fun s : ℝ => Real.exp (ξ * w s.toNNReal) := by fun_prop
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => Real.exp (ξ * w s.toNNReal)) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hsplit : fwdA ξ w ((σ : ℝ) + 1) = fwdA ξ w σ + ∫ s in (σ : ℝ)..(σ : ℝ) + 1, Real.exp (ξ * w s.toNNReal) :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have hnn : 0 ≤ fwdA ξ w σ :=
    intervalIntegral.integral_nonneg σ.2 fun s _ => (Real.exp_pos _).le
  have hshift : ∫ s in (σ : ℝ)..(σ : ℝ) + 1, Real.exp (ξ * w s.toNNReal) =
      Real.exp (ξ * m) * fwdA ξ (realShift σ w) 1 := by
    have e1 := intervalIntegral.integral_comp_add_right (fun s : ℝ => Real.exp (ξ * w s.toNNReal)) (σ : ℝ)
      (a := 0) (b := 1)
    simp only [zero_add] at e1
    rw [show (σ : ℝ) + 1 = 1 + σ from add_comm _ _, ← e1, fwdA, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    have hr0 : 0 ≤ r := hr.1
    have e2 : (r + (σ : ℝ)).toNNReal = σ + r.toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_add, Real.coe_toNNReal _ hr0]
      ring
    simp only [e2, realShift_apply, ← Real.exp_add]
    congr 1
    rw [hσm]
    ring
  rw [hsplit, hshift]
  linarith

/-- `W(A_1 ≤ c) → 0` as `c ↓ 0` along `c_n = K e^{−ξ(n+1)}`. -/
theorem tendsto_measure_fwdA_one_le {ξ : ℝ} (hξ : 0 < ξ) (K : ℝ) :
    Tendsto (fun n : ℕ => BouRabeeGwynne.realWienerLaw
      {V : C(ℝ≥0, ℝ) | fwdA ξ V 1 ≤ K * Real.exp (-(ξ * ((n : ℝ) + 1)))}) atTop (𝓝 0) := by
  set S : ℕ → Set C(ℝ≥0, ℝ) := fun n => {V | fwdA ξ V 1 ≤ K * Real.exp (-(ξ * ((n : ℝ) + 1)))}
  rcases le_or_gt K 0 with hK | hK
  · have hS : ∀ n, S n = ∅ := by
      intro n
      ext V
      simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hK (Real.exp_pos _).le) (fwdA_pos ξ V one_pos)
    simp only [S] at hS
    simp [hS]
  have hmeas : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le (measurable_fwdA ξ 1) measurable_const
  have hanti : Antitone S := by
    intro i j hij V (hV : fwdA ξ V 1 ≤ _)
    show fwdA ξ V 1 ≤ _
    refine hV.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have hinter : (⋂ n, S n) = ∅ := by
    ext V
    simp only [S, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    have hlim : Tendsto (fun n : ℕ => K * Real.exp (-(ξ * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ξ * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop hξ (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K
    obtain ⟨n, hn⟩ := ((hlim.eventually (gt_mem_nhds (fwdA_pos ξ V one_pos))).exists)
    exact ⟨n, hn⟩
  have h := tendsto_measure_iInter_atTop (μ := BouRabeeGwynne.realWienerLaw)
    (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at h

/-- **R1.3 (recurrence)**: under the Wiener law, `A_t(V) = ∫_0^t e^{ξ V_s} ds → ∞` as `t → ∞` (blueprint CD-R R1.3;
replaces the subcritical `ae_hitsLevel`, which used the drift `a > 0`). -/
theorem ae_fwdA_tendsto_top {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ V ∂BouRabeeGwynne.realWienerLaw, Tendsto (ConformalDimension.Radial.fwdA ξ V) atTop atTop := by
  set W := BouRabeeGwynne.realWienerLaw
  -- `E_K = {∀ n, A_n ≤ K}` is null for every `K`
  have hE : ∀ K : ℕ, W {w | ∀ n : ℕ, fwdA ξ w n ≤ K} = 0 := by
    intro K
    refine le_antisymm (ge_of_tendsto' (tendsto_measure_fwdA_one_le hξ (K : ℝ)) fun n => ?_) zero_le
    set m : ℝ := (n : ℝ) + 1
    have hm : 0 < m := by positivity
    set σ := hitUp m
    have hσ : IsStoppingTime realFilt σ := isStoppingTime_hitUp m
    have hσm : Measurable σ := hσ.measurable'
    set Ω₀ : Set C(ℝ≥0, ℝ) := {w | σ w < ⊤}
    have hΩ₀ : MeasurableSet Ω₀ := measurableSet_lt hσm measurable_const
    set c : ℝ := (K : ℝ) * Real.exp (-(ξ * m))
    set S : Set C(ℝ≥0, ℝ) := {V | fwdA ξ V 1 ≤ c}
    have hS : MeasurableSet S := measurableSet_le (measurable_fwdA ξ 1) measurable_const
    have hsh : Measurable fun w => realShift (σ w).toNNReal w := measurable_realShift_toNNReal hσm
    -- inclusion
    have hsub : {w | ∀ n : ℕ, fwdA ξ w n ≤ K} ⊆
        {w | σ w = ⊤} ∪ {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} ∪ (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S) := by
      intro w hw
      by_cases hne : σ w = ⊤
      · exact Or.inl (Or.inl hne)
      by_cases h0 : w 0 = 0
      swap
      · exact Or.inl (Or.inr h0)
      refine Or.inr ⟨lt_top_iff_ne_top.2 hne, ?_⟩
      show fwdA ξ (realShift (σ w).toNNReal w) 1 ≤ c
      have h1 := fwdA_hitUp_add_one_ge (ξ := ξ) hm h0 hne
      obtain ⟨k, hk⟩ := exists_nat_ge (((σ w).toNNReal : ℝ) + 1)
      have h2 : fwdA ξ w (((σ w).toNNReal : ℝ) + 1) ≤ K :=
        ((fwdA_strictMono ξ w).monotone hk).trans (hw k)
      have h3 : Real.exp (ξ * m) * fwdA ξ (realShift (σ w).toNNReal w) 1 ≤ K := h1.trans h2
      have hpos := Real.exp_pos (ξ * m)
      show fwdA ξ (realShift (σ w).toNNReal w) 1 ≤ (K : ℝ) * Real.exp (-(ξ * m))
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith
    -- the strong Markov property: the shifted path has the Wiener law on `{σ < ∞}`
    have hmark := realWiener_map_hist_shift hσ (hist := fun _ => ()) measurable_const
    have hmap : (W.restrict Ω₀).map (fun w => realShift (σ w).toNNReal w) = W Ω₀ • W := by
      have e := congrArg (fun μ : Measure (Unit × C(ℝ≥0, ℝ)) => μ.map Prod.snd) hmark
      rw [Measure.map_map measurable_snd (measurable_const.prodMk hsh), Measure.map_snd_prod] at e
      calc (W.restrict Ω₀).map (fun w => realShift (σ w).toNNReal w) = _ := e
        _ = W Ω₀ • W := by
          rw [Measure.map_apply measurable_const MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    have h3 : W (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S) ≤ W S := by
      rw [inter_comm, ← Measure.restrict_apply (hsh hS), ← Measure.map_apply hsh hS, hmap]
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left zero_le prob_le_one
    have h0 : W {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} = 0 := by
      have := ae_realWiener_zero
      rwa [ae_iff] at this
    calc W {w | ∀ n : ℕ, fwdA ξ w n ≤ K}
        ≤ W ({w | σ w = ⊤} ∪ {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} ∪
            (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S)) := measure_mono hsub
      _ ≤ W {w | σ w = ⊤} + W {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} +
            W (Ω₀ ∩ (fun w => realShift (σ w).toNNReal w) ⁻¹' S) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ 0 + 0 + W S := by
          rw [measure_hitUp_eq_top hm, h0]
          gcongr
      _ = W S := by simp
  have hae : ∀ᵐ w ∂W, ∀ K : ℕ, ¬ ∀ n : ℕ, fwdA ξ w n ≤ K := by
    rw [ae_all_iff]
    intro K
    exact measure_eq_zero_iff_ae_notMem.1 (hE K)
  filter_upwards [hae] with w hw
  refine tendsto_atTop_atTop_of_monotone (fwdA_strictMono ξ w).monotone fun b => ?_
  obtain ⟨K, hK⟩ := exists_nat_ge b
  obtain ⟨n, hn⟩ := not_forall.1 (hw K)
  exact ⟨n, hK.trans (not_le.1 hn).le⟩

end CriticalCase.Prob

/-! ### Radial objects at `a = 0` (CD-R R1.1; definitions verbatim from `planning/drafts/PLAN-CD/ProbeR.lean`) -/

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric

variable {d : ℕ}

/-- (7.4): `X_s = B_s − (2/ξ) log(1 + q A_s(B))` (the `max 1` is a junk guard; equal for `q ≥ 0`). -/
def critPast (ξ q : ℝ) (B : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun s => B s - (2 / ξ) * Real.log (max 1 (1 + q * fwdA ξ B s)), by
    have hA : Continuous fun s : ℝ≥0 => fwdA ξ B s := (continuous_fwdA ξ B).comp NNReal.continuous_coe
    have hm : Continuous fun s : ℝ≥0 => max 1 (1 + q * fwdA ξ B s) :=
      continuous_const.max (continuous_const.add (continuous_const.mul hA))
    exact B.continuous.sub (continuous_const.mul
      (hm.log fun s => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'))⟩

/-- The law of `q = ξ² Y₀`: density `(2/ξ²) e^{−2q/ξ²}` on `(0, ∞)` (CD l. 1134–1136). -/
def qLaw (ξ : ℝ) : Measure ℝ := expMeasure (2 / ξ ^ 2)

/-- The law of the past path `X` of (7.4), with `q ∼ qLaw ξ` independent of the Brownian motion `B`. -/
def critPastLaw (ξ : ℝ) : Measure C(ℝ≥0, ℝ) :=
  ((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).map (fun p => critPast ξ p.1 p.2)

/-- Glue (forward path, past path, residual, phase) into an environment. -/
def glueEnv (p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) : envSpace d :=
  (LBMHigherDim.Copy.twoSidedPath p.1, p.2)

/-- The critical inward law `P_*` (CD-R R1.1). -/
def critLaw (d : ℕ) (ξ : ℝ) (μG : Measure (DistRd d)) : Measure (envSpace d) :=
  ((BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw)).map glueEnv

/-- The good set at `a = 0`: `w(0) = 0`, `w` sublinear, `J_0 < ∞` and `J_t → ∞`. -/
def critGood (d : ℕ) (ξ : ℝ) : Set (envSpace d) :=
  goodSet d 0 ∩ {ω | IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Iic 0)} ∩
    {ω | ¬ IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Ici 0)}

/-- The barrier environment law `glue_*(W ⊗ Q ⊗ μG ⊗ Haar)` (CD-R R3.7). -/
def barrierEnvLaw (d : ℕ) (Q : Measure C(ℝ≥0, ℝ)) (μG : Measure (DistRd d)) : Measure (envSpace d) :=
  ((BouRabeeGwynne.realWienerLaw.prod Q).prod (μG.prod circleLaw)).map glueEnv

/-- The past half of a two-sided path, `s ↦ w(−s)`. -/
def pastHalf (w : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) := ⟨fun s => w (-(s : ℝ)), by fun_prop⟩

/-! #### Measurability and the product form of `critLaw` -/

theorem continuous_twoSidedPath : Continuous LBMHigherDim.Copy.twoSidedPath := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hev : Continuous fun q : C(ℝ≥0, ℝ) × ℝ≥0 => q.1 q.2 := continuous_eval
  show Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ =>
    p.1.1 p.2.toNNReal - p.1.1 0 + (p.1.2 (-p.2).toNNReal - p.1.2 0)
  have h1 : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ => p.1.1 p.2.toNNReal :=
    hev.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_real_toNNReal.comp continuous_snd))
  have h2 : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ => p.1.1 0 :=
    hev.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)
  have h3 : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ => p.1.2 (-p.2).toNNReal :=
    hev.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_real_toNNReal.comp continuous_snd.neg))
  have h4 : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × ℝ => p.1.2 0 :=
    hev.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)
  exact (h1.sub h2).add (h3.sub h4)

theorem measurable_glueEnv : Measurable (glueEnv (d := d)) :=
  (continuous_twoSidedPath.measurable.comp measurable_fst).prodMk measurable_snd

theorem continuous_critPast (ξ : ℝ) : Continuous fun p : ℝ × C(ℝ≥0, ℝ) => critPast ξ p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hev : Continuous fun q : C(ℝ≥0, ℝ) × ℝ≥0 => q.1 q.2 := continuous_eval
  have hB : Continuous fun z : (ℝ × C(ℝ≥0, ℝ)) × ℝ≥0 => z.1.2 z.2 :=
    hev.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hA : Continuous fun z : (ℝ × C(ℝ≥0, ℝ)) × ℝ≥0 => fwdA ξ z.1.2 z.2 :=
    (continuous_fwdA_uncurry ξ).comp
      ((continuous_snd.comp continuous_fst).prodMk (NNReal.continuous_coe.comp continuous_snd))
  have hm : Continuous fun z : (ℝ × C(ℝ≥0, ℝ)) × ℝ≥0 => max 1 (1 + z.1.1 * fwdA ξ z.1.2 z.2) :=
    continuous_const.max (continuous_const.add ((continuous_fst.comp continuous_fst).mul hA))
  exact hB.sub (continuous_const.mul (hm.log fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'))

theorem measurable_critPast (ξ : ℝ) : Measurable fun p : ℝ × C(ℝ≥0, ℝ) => critPast ξ p.1 p.2 :=
  (continuous_critPast ξ).measurable

theorem measurable_pastHalf : Measurable pastHalf :=
  ContinuousMap.measurable_iff_eval.2 fun s => (continuous_eval_const (-(s : ℝ))).measurable

theorem isProbabilityMeasure_qLaw {ξ : ℝ} (hξ : 0 < ξ) : IsProbabilityMeasure (qLaw ξ) :=
  isProbabilityMeasure_expMeasure (by positivity)

theorem isProbabilityMeasure_critPastLaw {ξ : ℝ} (hξ : 0 < ξ) : IsProbabilityMeasure (critPastLaw ξ) := by
  have := isProbabilityMeasure_qLaw hξ
  unfold critPastLaw; infer_instance

theorem isProbabilityMeasure_critLaw {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    IsProbabilityMeasure (critLaw d ξ μG) := by
  have := isProbabilityMeasure_critPastLaw hξ
  unfold critLaw; infer_instance

/-- The input law `W ⊗ (qLaw ⊗ W) ⊗ (μG ⊗ Haar)` of `(B⁺, (q, B⁻), (g, ϑ))`. -/
def critInput (d : ℕ) (ξ : ℝ) (μG : Measure (DistRd d)) :
    Measure ((C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) :=
  (BouRabeeGwynne.realWienerLaw.prod ((qLaw ξ).prod BouRabeeGwynne.realWienerLaw)).prod (μG.prod circleLaw)

/-- The glue map from the inputs: `(B⁺, (q, B⁻), x) ↦ glue(B⁺, critPast ξ q B⁻, x)`. -/
def critGlue (d : ℕ) (ξ : ℝ) (p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle)) : envSpace d :=
  glueEnv ((p.1.1, critPast ξ p.1.2.1 p.1.2.2), p.2)

theorem measurable_critGlue (ξ : ℝ) : Measurable (critGlue d ξ) :=
  measurable_glueEnv.comp ((((measurable_fst.comp measurable_fst).prodMk
    ((measurable_critPast ξ).comp (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)

theorem isProbabilityMeasure_critInput {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    IsProbabilityMeasure (critInput d ξ μG) := by
  have := isProbabilityMeasure_qLaw hξ
  unfold critInput; infer_instance

/-- `P_* = (critGlue)_*(W ⊗ (qLaw ⊗ W) ⊗ (μG ⊗ Haar))`. -/
theorem critLaw_eq_map {ξ : ℝ} (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    critLaw d ξ μG = (critInput d ξ μG).map (critGlue d ξ) := by
  have := isProbabilityMeasure_qLaw hξ
  have hc := measurable_critPast ξ
  have h1 : BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ) =
      (BouRabeeGwynne.realWienerLaw.prod ((qLaw ξ).prod BouRabeeGwynne.realWienerLaw)).map
        (Prod.map id fun p => critPast ξ p.1 p.2) := by
    rw [critPastLaw, ← Measure.map_prod_map _ _ measurable_id hc, Measure.map_id]
  have h2 : (BouRabeeGwynne.realWienerLaw.prod (critPastLaw ξ)).prod (μG.prod circleLaw) =
      (critInput d ξ μG).map (Prod.map (Prod.map id fun p => critPast ξ p.1 p.2) id) := by
    rw [h1, critInput, ← Measure.map_prod_map _ _ (measurable_id.prodMap hc) measurable_id, Measure.map_id]
  rw [critLaw, h2, Measure.map_map measurable_glueEnv ((measurable_id.prodMap hc).prodMap measurable_id)]
  rfl

/-! #### Pathwise facts about (7.4) (CD-R R1.2 (a)) -/

section Pathwise

variable {ξ q : ℝ}

theorem one_add_mul_fwdA_pos (hq : 0 ≤ q) (B : C(ℝ≥0, ℝ)) {s : ℝ} (hs : 0 ≤ s) : 0 < 1 + q * fwdA ξ B s := by
  have := mul_nonneg hq (fwdA_nonneg ξ B hs); linarith

theorem critPast_apply_of_nonneg (hq : 0 ≤ q) (B : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    critPast ξ q B s = B s - (2 / ξ) * Real.log (1 + q * fwdA ξ B s) := by
  show B s - (2 / ξ) * Real.log (max 1 (1 + q * fwdA ξ B s)) = _
  congr 3
  exact max_eq_right (le_add_of_nonneg_right (mul_nonneg hq (fwdA_nonneg ξ B s.2)))

@[simp] theorem critPast_zero (ξ q : ℝ) (B : C(ℝ≥0, ℝ)) : critPast ξ q B 0 = B 0 := by
  show B 0 - (2 / ξ) * Real.log (max 1 (1 + q * fwdA ξ B ((0 : ℝ≥0) : ℝ))) = B 0
  simp [fwdA_zero]

theorem exp_critPast (hξ : 0 < ξ) (hq : 0 ≤ q) (B : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    Real.exp (ξ * critPast ξ q B s) = Real.exp (ξ * B s) / (1 + q * fwdA ξ B s) ^ 2 := by
  have hpos := one_add_mul_fwdA_pos (ξ := ξ) hq B s.2
  have e : ξ * (B s - 2 / ξ * Real.log (1 + q * fwdA ξ B s)) =
      ξ * B s - Real.log ((1 + q * fwdA ξ B s) ^ 2) := by
    rw [Real.log_pow]; field_simp; ring
  rw [critPast_apply_of_nonneg hq, e, Real.exp_sub, Real.exp_log (by positivity)]

/-- **(7.4), the exponential integral**: `∫_0^t e^{ξ X_s} ds = A_t(B)/(1 + q A_t(B))`. -/
theorem fwdA_critPast (hξ : 0 < ξ) (hq : 0 ≤ q) (B : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    fwdA ξ (critPast ξ q B) t = fwdA ξ B t / (1 + q * fwdA ξ B t) := by
  have hderiv : ∀ x ∈ uIcc 0 t, HasDerivAt (fun x => fwdA ξ B x / (1 + q * fwdA ξ B x))
      (Real.exp (ξ * critPast ξ q B x.toNNReal)) x := by
    intro x hx
    rw [uIcc_of_le ht] at hx
    have hA := hasDerivAt_fwdA ξ B x
    have hp := one_add_mul_fwdA_pos (ξ := ξ) hq B hx.1
    have h1 : HasDerivAt (fun x => fwdA ξ B x / (1 + q * fwdA ξ B x))
        ((Real.exp (ξ * B x.toNNReal) * (1 + q * fwdA ξ B x) - fwdA ξ B x * (q * Real.exp (ξ * B x.toNNReal))) /
          (1 + q * fwdA ξ B x) ^ 2) x := hA.div ((hA.const_mul q).const_add 1) hp.ne'
    refine h1.congr_deriv ?_
    rw [exp_critPast hξ hq, Real.coe_toNNReal _ hx.1]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => Real.exp (ξ * critPast ξ q B x.toNNReal)) volume 0 t :=
    (continuous_expFwd ξ (critPast ξ q B)).intervalIntegrable _ _
  rw [fwdA, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, fwdA_zero]
  simp

theorem fwdA_critPast_lt (hξ : 0 < ξ) (hq : 0 < q) (B : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    fwdA ξ (critPast ξ q B) t < 1 / q := by
  rw [fwdA_critPast hξ hq.le B ht, div_lt_div_iff₀ (one_add_mul_fwdA_pos hq.le B ht) hq]
  linarith

/-- **(7.4) solves the drift equation** `dX = dB − (2q/ξ) e^{ξX}/(1 − q A^X) dt` (CD l. 1125–1126). -/
theorem critPast_drift (hξ : 0 < ξ) (hq : 0 ≤ q) (B : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    critPast ξ q B t = B t - ∫ s in (0 : ℝ)..t,
      2 * q / ξ * Real.exp (ξ * critPast ξ q B s.toNNReal) / (1 - q * fwdA ξ (critPast ξ q B) s) := by
  set g : ℝ → ℝ := fun s => 2 * q / ξ * Real.exp (ξ * B s.toNNReal) / (1 + q * fwdA ξ B s)
  have hcongr : ∫ s in (0 : ℝ)..t, 2 * q / ξ * Real.exp (ξ * critPast ξ q B s.toNNReal) /
      (1 - q * fwdA ξ (critPast ξ q B) s) = ∫ s in (0 : ℝ)..t, g s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hp := one_add_mul_fwdA_pos (ξ := ξ) hq B hs.1
    simp only [g]
    rw [fwdA_critPast hξ hq B hs.1, exp_critPast hξ hq, Real.coe_toNNReal _ hs.1]
    have e : 1 - q * (fwdA ξ B s / (1 + q * fwdA ξ B s)) = 1 / (1 + q * fwdA ξ B s) := by
      field_simp; ring
    rw [e]
    field_simp
  have hderiv : ∀ x ∈ uIcc 0 (t : ℝ), HasDerivAt (fun x => 2 / ξ * Real.log (1 + q * fwdA ξ B x)) (g x) x := by
    intro x hx
    rw [uIcc_of_le t.coe_nonneg] at hx
    have hp := one_add_mul_fwdA_pos (ξ := ξ) hq B hx.1
    have h1 : HasDerivAt (fun x => 2 / ξ * Real.log (1 + q * fwdA ξ B x))
        (2 / ξ * ((q * Real.exp (ξ * B x.toNNReal)) / (1 + q * fwdA ξ B x))) x :=
      ((((hasDerivAt_fwdA ξ B x).const_mul q).const_add 1).log hp.ne').const_mul (2 / ξ)
    refine h1.congr_deriv ?_
    simp only [g]
    field_simp
  have hcont : ContinuousOn g (uIcc 0 (t : ℝ)) := by
    rw [uIcc_of_le t.coe_nonneg]
    refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun x hx =>
      (one_add_mul_fwdA_pos hq B hx.1).ne'
    · exact continuous_const.mul (continuous_expFwd ξ B)
    · exact continuous_const.add (continuous_const.mul (continuous_fwdA ξ B))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    critPast_apply_of_nonneg hq, fwdA_zero]
  simp

end Pathwise

/-! #### Sublinear bounds -/

section Sublinear

variable {ξ q : ℝ}

/-- A continuous path with `B_t/t → 0` satisfies `|B_s| ≤ ε s + C`. -/
theorem exists_abs_le_of_tendsto_div {B : C(ℝ≥0, ℝ)}
    (hB : Tendsto (fun t : ℝ => B t.toNNReal / t) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ≥0, |B s| ≤ ε * s + C := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hB.eventually (Metric.ball_mem_nhds 0 hε))
  set T' : ℝ := max T 1
  have hT'0 : 0 ≤ T' := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T'.toNNReal)).exists_bound_of_continuousOn
    B.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  have hεs : 0 ≤ ε * s := mul_nonneg hε.le s.coe_nonneg
  by_cases hs : (s : ℝ) ≤ T'
  · have h1 := hC s ⟨zero_le, (Real.le_toNNReal_iff_coe_le hT'0).2 hs⟩
    rw [Real.norm_eq_abs] at h1
    linarith [le_max_left C 0]
  · have hs' : T ≤ (s : ℝ) := le_trans (le_max_left _ _) (le_of_not_ge hs)
    have hspos : 0 < (s : ℝ) := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_of_not_ge hs))
    have h := hT s hs'
    rw [Real.toNNReal_coe, Real.dist_eq, sub_zero, abs_div, abs_of_pos hspos,
      div_lt_iff₀ hspos] at h
    linarith [le_max_right C 0]

/-- `log(1 + q A_s(B)) ≤ log(1 + q/δ) + δ s + ξ(ε₁ s + C₁)` when `B ≤ ε₁ · + C₁`. -/
theorem log_one_add_fwdA_le (hξ : 0 < ξ) (hq : 0 ≤ q) {B : C(ℝ≥0, ℝ)} {ε₁ C₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hC₁ : 0 ≤ C₁) (hB : ∀ s : ℝ≥0, B s ≤ ε₁ * s + C₁) {δ : ℝ} (hδ : 0 < δ) (s : ℝ≥0) :
    Real.log (1 + q * fwdA ξ B s) ≤ Real.log (1 + q / δ) + δ * s + ξ * (ε₁ * s + C₁) := by
  set E := Real.exp (ξ * (ε₁ * s + C₁))
  have hE1 : 1 ≤ E := Real.one_le_exp (by have := s.coe_nonneg; positivity)
  have hA : fwdA ξ B s ≤ s * E := by
    have h : fwdA ξ B s ≤ ∫ _r in (0 : ℝ)..s, E := by
      refine intervalIntegral.integral_mono_on s.2 ((continuous_expFwd ξ B).intervalIntegrable _ _)
        intervalIntegrable_const fun r hr => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hξ.le)
      have h1 := hB r.toNNReal
      rw [Real.coe_toNNReal _ hr.1] at h1
      nlinarith [hr.2]
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  have hqδ : 0 ≤ q / δ := div_nonneg hq hδ.le
  have h1 : 1 + q * fwdA ξ B s ≤ (1 + q / δ) * (1 + δ * s) * E := by
    have h2 : 1 + q * fwdA ξ B s ≤ (1 + q * s) * E := by
      nlinarith [mul_le_mul_of_nonneg_left hA hq, s.coe_nonneg]
    have h3 : 1 + q * s ≤ (1 + q / δ) * (1 + δ * s) := by
      have e : (1 + q / δ) * (1 + δ * s) = 1 + q * s + δ * s + q / δ := by field_simp; ring
      rw [e]; nlinarith [s.coe_nonneg]
    calc 1 + q * fwdA ξ B s ≤ (1 + q * s) * E := h2
      _ ≤ (1 + q / δ) * (1 + δ * s) * E := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hpos := one_add_mul_fwdA_pos (ξ := ξ) hq B s.coe_nonneg
  have hδs : 0 < 1 + δ * s := by have := s.coe_nonneg; positivity
  calc Real.log (1 + q * fwdA ξ B s) ≤ Real.log ((1 + q / δ) * (1 + δ * s) * E) := Real.log_le_log hpos h1
    _ = Real.log (1 + q / δ) + Real.log (1 + δ * s) + ξ * (ε₁ * s + C₁) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_exp]
    _ ≤ Real.log (1 + q / δ) + δ * s + ξ * (ε₁ * s + C₁) := by
        have := Real.log_le_sub_one_of_pos hδs; linarith

theorem twoSidedPath_apply' (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (t : ℝ) :
    LBMHigherDim.Copy.twoSidedPath p t = p.1 t.toNNReal - p.1 0 + (p.2 (-t).toNNReal - p.2 0) := rfl

theorem twoSidedPath_of_nonneg (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    LBMHigherDim.Copy.twoSidedPath p t = p.1 t.toNNReal - p.1 0 := by
  rw [twoSidedPath_apply', Real.toNNReal_of_nonpos (by linarith : -t ≤ 0)]; ring

theorem twoSidedPath_of_nonpos (p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) {t : ℝ} (ht : t ≤ 0) :
    LBMHigherDim.Copy.twoSidedPath p t = p.2 (-t).toNNReal - p.2 0 := by
  rw [twoSidedPath_apply', Real.toNNReal_of_nonpos ht]; ring

/-- The glued path `twoSidedPath (B⁺, X)` with `X = (7.4)` is sublinear (CD-R R1.2 (f)). -/
theorem isSublinear_glue (hξ : 0 < ξ) (hq : 0 ≤ q) {B₁ B₂ : C(ℝ≥0, ℝ)}
    (h₁ : Tendsto (fun t : ℝ => B₁ t.toNNReal / t) atTop (𝓝 0))
    (h₂ : Tendsto (fun t : ℝ => B₂ t.toNNReal / t) atTop (𝓝 0)) :
    GMCTilings.Cone.IsSublinear (LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂)) := by
  intro ε hε
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_le_of_tendsto_div h₁ (show 0 < ε / 6 by positivity)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_le_of_tendsto_div h₂ (show 0 < ε / 6 by positivity)
  have hδ : 0 < ε * ξ / 6 := by positivity
  have hlog0 : 0 ≤ Real.log (1 + q / (ε * ξ / 6)) :=
    Real.log_nonneg (by have := div_nonneg hq hδ.le; linarith)
  refine ⟨2 * C₁ + 4 * C₂ + 2 / ξ * Real.log (1 + q / (ε * ξ / 6)), fun t => ?_⟩
  have hL0 : 0 ≤ 2 / ξ * Real.log (1 + q / (ε * ξ / 6)) := mul_nonneg (by positivity) hlog0
  rcases le_or_gt 0 t with ht | ht
  · rw [twoSidedPath_of_nonneg _ ht, abs_of_nonneg ht]
    have h1 := hC₁ t.toNNReal
    have h2 := hC₁ 0
    rw [Real.coe_toNNReal _ ht] at h1
    simp only [NNReal.coe_zero, mul_zero, zero_add] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  · rw [twoSidedPath_of_nonpos _ ht.le, abs_of_neg ht]
    have es : (((-t).toNNReal : ℝ≥0) : ℝ) = -t := Real.coe_toNNReal _ (by linarith)
    rw [critPast_zero, critPast_apply_of_nonneg hq]
    have hlogle := log_one_add_fwdA_le hξ hq (ε₁ := ε / 6) (C₁ := C₂) (by positivity) hC₂0
      (fun r => (le_abs_self _).trans (hC₂ r)) hδ (-t).toNNReal
    have hlognn : 0 ≤ Real.log (1 + q * fwdA ξ B₂ (((-t).toNNReal : ℝ≥0) : ℝ)) :=
      Real.log_nonneg (by
        have := mul_nonneg hq (fwdA_nonneg ξ B₂ (NNReal.coe_nonneg (-t).toNNReal)); linarith)
    have h1 := hC₂ (-t).toNNReal
    have h2 := hC₂ 0
    simp only [NNReal.coe_zero, mul_zero, zero_add] at h2
    rw [es] at h1 hlogle hlognn ⊢
    have hL : 2 / ξ * Real.log (1 + q * fwdA ξ B₂ (-t)) ≤
        2 / ξ * Real.log (1 + q / (ε * ξ / 6)) + ε / 3 * (-t) + ε / 3 * (-t) + 2 * C₂ := by
      have h := mul_le_mul_of_nonneg_left hlogle (show 0 ≤ 2 / ξ by positivity)
      have e : 2 / ξ * (Real.log (1 + q / (ε * ξ / 6)) + ε * ξ / 6 * (-t) + ξ * (ε / 6 * (-t) + C₂)) =
          2 / ξ * Real.log (1 + q / (ε * ξ / 6)) + ε / 3 * (-t) + ε / 3 * (-t) + 2 * C₂ := by
        field_simp; ring
      linarith
    have hLnn : 0 ≤ 2 / ξ * Real.log (1 + q * fwdA ξ B₂ (-t)) := mul_nonneg (by positivity) hlognn
    have hεt : 0 ≤ ε * -t := mul_nonneg hε.le (by linarith)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith

end Sublinear

/-! #### Twins of the `J`, `u`, `t` facts on `critGood` (CD-R R1.1: `a = 0`) -/

section CritGood

variable {ξ : ℝ} {ω : envSpace d}

theorem integrableOn_expPath_Iic_crit (hω : ω ∈ critGood d ξ) (t : ℝ) :
    IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Iic t) := by
  have h0 := hω.1.2
  rcases le_or_gt t 0 with ht | ht
  · exact h0.mono_set (Iic_subset_Iic.2 ht)
  · have h1 : IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Icc 0 t) :=
      (continuous_expPath ξ ω).continuousOn.integrableOn_Icc
    refine (h0.union h1).mono_set fun v (hv : v ≤ t) => ?_
    rcases le_or_gt v 0 with hv0 | hv0
    · exact Or.inl hv0
    · exact Or.inr ⟨hv0.le, hv⟩

theorem jInt_eq_add_crit (hω : ω ∈ critGood d ξ) (s t : ℝ) :
    jInt ξ ω t = jInt ξ ω s + ∫ v in s..t, Real.exp (ξ * ω.1 v) := by
  rw [← intervalIntegral.integral_Iic_sub_Iic (integrableOn_expPath_Iic_crit hω s)
    (integrableOn_expPath_Iic_crit hω t), jInt, jInt]
  ring

theorem jInt_pos_crit (hω : ω ∈ critGood d ξ) (t : ℝ) : 0 < jInt ξ ω t := by
  rw [jInt, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun v => (Real.exp_pos _).le)
    (integrableOn_expPath_Iic_crit hω t)]
  have hs : Function.support (fun v => Real.exp (ξ * ω.1 v)) = univ :=
    Function.support_eq_univ fun v => (Real.exp_pos _).ne'
  rw [hs, univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

theorem strictMono_jInt_crit (hω : ω ∈ critGood d ξ) : StrictMono (jInt ξ ω) := by
  intro s t hst
  rw [jInt_eq_add_crit hω s t]
  have : 0 < ∫ v in s..t, Real.exp (ξ * ω.1 v) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_expPath ξ ω).intervalIntegrable _ _)
      (fun v _ => Real.exp_pos _) hst
  linarith

theorem strictMono_uClock_crit (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : StrictMono (uClock ξ 0 ω) := by
  intro s t hst
  rw [uClock_of_mem hω.1.1, uClock_of_mem hω.1.1]
  have h0 := jInt_pos_crit hω 0
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos (jInt_pos_crit hω s) h0) ?_) (inv_pos.2 hξ)
  exact div_lt_div_of_pos_right (strictMono_jInt_crit hω hst) h0

/-- On `critGood`, `t(·)` inverts `u(·)` (twin of `tClock_uClock` at `a = 0`). -/
theorem tClock_eq_of_uClock_eq_crit (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) {u t : ℝ}
    (h : uClock ξ 0 ω t = u) : tClock ξ 0 ω u = t := by
  have e : {t' | u ≤ uClock ξ 0 ω t'} = Ici t := by
    ext t'
    simp only [mem_ofPred_eq, mem_Ici, ← h]
    exact (strictMono_uClock_crit hξ hω).le_iff_le
  rw [tClock, e, csInf_Ici]

theorem tClock_zero_crit (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : tClock ξ 0 ω 0 = 0 :=
  tClock_eq_of_uClock_eq_crit hξ hω (uClock_zero ξ 0 ω)

/-- `Y₀ = q(0)/ξ² = 1/(ξ² J₀)` on `critGood`. -/
theorem yProc_zero_crit (hξ : 0 < ξ) (hω : ω ∈ critGood d ξ) : yProc ξ 0 ω 0 = qProc ξ ω 0 / ξ ^ 2 := by
  rw [yProc, tClock_zero_crit hξ hω]

/-- Translation of an integrability domain: `∫_{S} g(v + s) dv` versus `∫_{S + s} g`. -/
theorem integrableOn_comp_add_right_iff {g : ℝ → ℝ} (s : ℝ) (S : Set ℝ) :
    IntegrableOn (fun v => g (v + s)) ((· + s) ⁻¹' S) ↔ IntegrableOn g S :=
  (measurePreserving_add_right (volume : Measure ℝ) s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s)

/-- **`critGood` is `θ`-invariant** (CD-R R1.1). -/
theorem envFlow_mem_critGood (hω : ω ∈ critGood d ξ) (s : ℝ) : envFlow s ω ∈ critGood d ξ := by
  have hfun : (fun v => Real.exp (ξ * (envFlow s ω).1 v)) =
      fun v => Real.exp (-(ξ * ω.1 s)) * Real.exp (ξ * ω.1 (v + s)) := by
    funext v
    rw [envFlow_fst, pathShift_apply', ← Real.exp_add, add_comm s v]
    ring_nf
  have hpre : ∀ b : ℝ, (· + s) ⁻¹' Iic (b + s) = Iic b := fun b => by ext v; simp
  have hpre' : ∀ b : ℝ, (· + s) ⁻¹' Ici (b + s) = Ici b := fun b => by ext v; simp
  refine ⟨⟨envFlow_mem_goodSet hω.1.1 s, ?_⟩, ?_⟩
  · show IntegrableOn (fun v => Real.exp (ξ * (envFlow s ω).1 v)) (Iic 0)
    rw [hfun]
    refine Integrable.const_mul ?_ _
    have h := (integrableOn_comp_add_right_iff (g := fun v => Real.exp (ξ * ω.1 v)) s (Iic (0 + s))).2
      (by rw [zero_add]; exact integrableOn_expPath_Iic_crit hω s)
    rwa [hpre] at h
  · intro hint
    apply hω.2
    have h1 : IntegrableOn (fun v => Real.exp (ξ * ω.1 (v + s))) (Ici 0) := by
      have h : IntegrableOn (fun v => Real.exp (ξ * ω.1 s) * Real.exp (ξ * (envFlow s ω).1 v)) (Ici 0) :=
        hint.const_mul _
      refine IntegrableOn.congr_fun h (fun v _ => ?_) measurableSet_Ici
      simp only [envFlow_fst, pathShift_apply', ← Real.exp_add, add_comm s v]
      ring_nf
    have h2 : IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) (Ici s) := by
      rw [← hpre' 0] at h1
      have := (integrableOn_comp_add_right_iff (g := fun v => Real.exp (ξ * ω.1 v)) s (Ici (0 + s))).1 h1
      rwa [zero_add] at this
    rcases le_or_gt s 0 with hs | hs
    · exact h2.mono_set (Ici_subset_Ici.2 hs)
    · refine ((continuous_expPath ξ ω).continuousOn.integrableOn_Icc (a := 0) (b := s)).union h2
        |>.mono_set fun v (hv : 0 ≤ v) => ?_
      rcases le_or_gt v s with hvs | hvs
      · exact Or.inl ⟨hv, hvs⟩
      · exact Or.inr hvs.le

theorem measurableSet_integrableOn_expPath (ξ : ℝ) (s : Set ℝ) :
    MeasurableSet {ω : envSpace d | IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) s} := by
  have e : {ω : envSpace d | IntegrableOn (fun v => Real.exp (ξ * ω.1 v)) s} =
      {ω | ∫⁻ v in s, ENNReal.ofReal (Real.exp (ξ * ω.1 v)) < ⊤} := by
    ext ω
    simp only [mem_ofPred_eq]
    have hpos : 0 ≤ᵐ[volume.restrict s] fun v => Real.exp (ξ * ω.1 v) :=
      ae_of_all _ fun v => (Real.exp_pos _).le
    constructor
    · intro h
      exact (hasFiniteIntegral_iff_ofReal hpos).1 h.2
    · intro h
      exact ⟨(continuous_expPath ξ ω).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).2 h⟩
  rw [e]
  refine measurableSet_lt ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp ((measurable_expPath_uncurry ξ).comp measurable_swap)).lintegral_prod_right'

theorem measurableSet_critGood (ξ : ℝ) : MeasurableSet (critGood d ξ) :=
  ((measurableSet_goodSet 0).inter (measurableSet_integrableOn_expPath ξ (Iic 0))).inter
    (measurableSet_integrableOn_expPath ξ (Ici 0)).compl

end CritGood

/-! #### The glued environment (CD-R R1.2) -/

/-- The almost-sure properties of a Brownian path used below: `B₀ = 0`, `B_t/t → 0`, `A_t(B) → ∞` (R1.3). -/
structure IsGoodPath (ξ : ℝ) (B : C(ℝ≥0, ℝ)) : Prop where
  zero : B 0 = 0
  sublinear : Tendsto (fun t : ℝ => B t.toNNReal / t) atTop (𝓝 0)
  recurrent : Tendsto (fwdA ξ B) atTop atTop

theorem ae_isGoodPath {ξ : ℝ} (hξ : 0 < ξ) : ∀ᵐ B ∂BouRabeeGwynne.realWienerLaw, IsGoodPath ξ B := by
  filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero, LBMHigherDim.DMS.ae_tendsto_div_realWiener,
    CriticalCase.Prob.ae_fwdA_tendsto_top hξ] with B h0 h1 h2 using ⟨h0, h1, h2⟩

section Glue

variable {ξ q : ℝ} {B₁ B₂ : C(ℝ≥0, ℝ)}

theorem integral_glue_neg {X : C(ℝ≥0, ℝ)} (hX : X 0 = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∫ v in (-s)..0, Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B₁, X) v) = fwdA ξ X s := by
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := s)
    (fun v => Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B₁, X) v))
  rw [neg_zero] at e
  rw [← e, fwdA]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hs] at hx
  rw [twoSidedPath_of_nonpos _ (by linarith [hx.1] : -x ≤ 0), neg_neg, hX, sub_zero]

theorem integral_glue_pos {X : C(ℝ≥0, ℝ)} (h1 : B₁ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v in (0 : ℝ)..t, Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B₁, X) v) = fwdA ξ B₁ t := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le ht] at hx
  rw [twoSidedPath_of_nonneg _ hx.1, h1, sub_zero]

/-- **The glued environment is good**: `glue(B⁺, critPast ξ q B⁻, x) ∈ critGood` (CD-R R1.2 (f)). -/
theorem glue_mem_critGood (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) : glueEnv ((B₁, critPast ξ q B₂), x) ∈ critGood d ξ := by
  have hX0 : critPast ξ q B₂ 0 = 0 := by rw [critPast_zero, h₂.zero]
  have hcont : Continuous fun v => Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) v) :=
    Real.continuous_exp.comp (continuous_const.mul (ContinuousMap.continuous _))
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · show LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) 0 = 0
    rw [twoSidedPath_apply']
    simp
  · have h := isSublinear_glue hξ hq.le h₁.sublinear h₂.sublinear
    have e : driftAdd (-0) (LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂)) =
        LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) := by
      ext t; simp
    show GMCTilings.Cone.IsSublinear (driftAdd (-0) (LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂)))
    rw [e]; exact h
  · show IntegrableOn (fun v => Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) v)) (Iic 0)
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (1 / q) 0 (a := fun n : ℕ => -(n : ℝ))
      (l := atTop) (fun i => hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) (Eventually.of_forall fun n => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [integral_glue_neg hX0 (Nat.cast_nonneg n)]
    exact (fwdA_critPast_lt hξ hq B₂ (Nat.cast_nonneg n)).le
  · intro hint
    have hint' := hint.mono_set (Ioi_subset_Ici_self (a := (0 : ℝ)))
    have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint' tendsto_id
    have hrec : Tendsto (fun t => ∫ v in (0 : ℝ)..t,
        Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) v)) atTop atTop := by
      refine h₁.recurrent.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (integral_glue_pos h₁.zero ht).symm
    exact not_tendsto_nhds_of_tendsto_atTop hrec _ hlim

/-- **`J₀ = 1/q`** (CD-R R1.2 (a)). -/
theorem jInt_glue_zero (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) : jInt ξ (glueEnv ((B₁, critPast ξ q B₂), x)) 0 = 1 / q := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  have hX0 : critPast ξ q B₂ 0 = 0 := by rw [critPast_zero, h₂.zero]
  have hlim := intervalIntegral_tendsto_integral_Iic (a := fun r : ℝ => -r) 0 hω.1.2 tendsto_neg_atTop_atBot
  have hlim2 : Tendsto (fun r : ℝ => ∫ v in (-r)..0,
      Real.exp (ξ * LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) v)) atTop (𝓝 (1 / q)) := by
    have h1 : Tendsto (fun r => ((fwdA ξ B₂ r)⁻¹ + q)⁻¹) atTop (𝓝 ((0 + q)⁻¹)) :=
      ((tendsto_inv_atTop_zero.comp h₂.recurrent).add_const q).inv₀ (by simpa using hq.ne')
    rw [zero_add, ← one_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [integral_glue_neg hX0 hr.le, fwdA_critPast hξ hq.le B₂ hr.le]
    have hA := fwdA_pos ξ B₂ hr
    field_simp
  exact tendsto_nhds_unique hlim hlim2

/-- **`J_{−s} = 1/(q(1 + q A_s(B⁻)))`** for `s ≥ 0` (CD-R R1.2 (a)). -/
theorem jInt_glue_neg (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {s : ℝ} (hs : 0 ≤ s) :
    jInt ξ (glueEnv ((B₁, critPast ξ q B₂), x)) (-s) = 1 / (q * (1 + q * fwdA ξ B₂ s)) := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  have hX0 : critPast ξ q B₂ 0 = 0 := by rw [critPast_zero, h₂.zero]
  have h := jInt_eq_add_crit hω (-s) 0
  rw [jInt_glue_zero hξ hq h₁ h₂ x] at h
  have h2 : ∫ v in (-s)..0, Real.exp (ξ * (glueEnv ((B₁, critPast ξ q B₂), x)).1 v) =
      fwdA ξ B₂ s / (1 + q * fwdA ξ B₂ s) := by
    rw [← fwdA_critPast hξ hq.le B₂ hs]
    exact integral_glue_neg hX0 hs
  rw [h2] at h
  have hp := one_add_mul_fwdA_pos (ξ := ξ) hq.le B₂ hs
  have e : jInt ξ (glueEnv ((B₁, critPast ξ q B₂), x)) (-s) = 1 / q - fwdA ξ B₂ s / (1 + q * fwdA ξ B₂ s) := by
    linarith
  rw [e]
  field_simp
  ring

/-- **`J_t = 1/q + A_t(B⁺)`** for `t ≥ 0`. -/
theorem jInt_glue_pos (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {t : ℝ} (ht : 0 ≤ t) :
    jInt ξ (glueEnv ((B₁, critPast ξ q B₂), x)) t = 1 / q + fwdA ξ B₁ t := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  rw [jInt_eq_add_crit hω 0 t, jInt_glue_zero hξ hq h₁ h₂ x]
  congr 1
  exact integral_glue_pos h₁.zero ht

theorem hitsLevel_of_tendsto {y : ℝ} {V : C(ℝ≥0, ℝ)} (hξ : ξ ≠ 0) (hy : 0 < y)
    (hV : Tendsto (fwdA ξ V) atTop atTop) (ℓ : ℝ) : HitsLevel ξ y V ℓ := by
  have hc : 0 < ξ ^ 2 * y := by positivity
  obtain ⟨t, ht⟩ := (((hV.const_mul_atTop hc).eventually (eventually_ge_atTop (Real.exp (ξ * ℓ) - 1))).and
    (eventually_ge_atTop 0)).exists
  exact ⟨t, ht.2, ht.1⟩

theorem one_add_mul_fwdA_fwdTau (hξ : 0 < ξ) (hq : 0 < q) {V : C(ℝ≥0, ℝ)} (hV : Tendsto (fwdA ξ V) atTop atTop)
    {u : ℝ} (hu : 0 ≤ u) : 1 + q * fwdA ξ V (fwdTau ξ (q / ξ ^ 2) V u) = Real.exp (ξ * u) := by
  have hτ := fwdTau_eq hξ (hitsLevel_of_tendsto (y := q / ξ ^ 2) hξ.ne' (by positivity) hV u) hu
  have hq' : ξ ^ 2 * (q / ξ ^ 2) = q := by field_simp
  rw [hq'] at hτ
  linarith

/-- **Mirror identity, times**: `t(−u) = −τ_u(Y₀, B⁻)` for `u ≥ 0` (CD-R R1.2 (c)). -/
theorem tClock_glue_neg (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    tClock ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) (-u) = -fwdTau ξ (q / ξ ^ 2) B₂ u := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  refine tClock_eq_of_uClock_eq_crit hξ hω ?_
  rw [uClock_of_mem hω.1.1, jInt_glue_neg hξ hq h₁ h₂ x fwdTau_nonneg, jInt_glue_zero hξ hq h₁ h₂ x,
    one_add_mul_fwdA_fwdTau hξ hq h₂.recurrent hu]
  have e2 : 1 / (q * Real.exp (ξ * u)) / (1 / q) = Real.exp (-(ξ * u)) := by
    rw [Real.exp_neg]; field_simp
  rw [e2, Real.log_exp]
  field_simp

/-- **Mirror identity** `Y_{−u} = fwdY ξ Y₀ B⁻ u` for `u ≥ 0` (CD-R R1.2 (c)): the backward `u`-time process is the
same fresh-start functional of `(Y₀, B⁻)` as the forward one is of `(Y₀, B⁺)`. -/
theorem yProc_neg_eq_fwdY (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    yProc ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) (-u) = fwdY ξ (q / ξ ^ 2) B₂ u := by
  have hτ0 : 0 ≤ fwdTau ξ (q / ξ ^ 2) B₂ u := fwdTau_nonneg
  have hw : (glueEnv ((B₁, critPast ξ q B₂), x)).1 (-fwdTau ξ (q / ξ ^ 2) B₂ u) =
      critPast ξ q B₂ (fwdTau ξ (q / ξ ^ 2) B₂ u).toNNReal := by
    show LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) (-fwdTau ξ (q / ξ ^ 2) B₂ u) = _
    rw [twoSidedPath_of_nonpos _ (by linarith), neg_neg, critPast_zero, h₂.zero, sub_zero]
  rw [yProc, tClock_glue_neg hξ hq h₁ h₂ x hu, qProc, jInt_glue_neg hξ hq h₁ h₂ x hτ0, fwdY, hw,
    exp_critPast hξ hq.le, Real.coe_toNNReal _ hτ0, one_add_mul_fwdA_fwdTau hξ hq h₂.recurrent hu, mul_sub,
    Real.exp_sub]
  field_simp

/-- **Forward fresh start, times**: `t(u) = τ_u(Y₀, B⁺)` for `u ≥ 0` (CD-R R1.2 (b)). -/
theorem tClock_glue_pos (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    tClock ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) u = fwdTau ξ (q / ξ ^ 2) B₁ u := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  refine tClock_eq_of_uClock_eq_crit hξ hω ?_
  rw [uClock_of_mem hω.1.1, jInt_glue_pos hξ hq h₁ h₂ x fwdTau_nonneg, jInt_glue_zero hξ hq h₁ h₂ x]
  have e2 : (1 / q + fwdA ξ B₁ (fwdTau ξ (q / ξ ^ 2) B₁ u)) / (1 / q) = Real.exp (ξ * u) := by
    rw [← one_add_mul_fwdA_fwdTau hξ hq h₁.recurrent hu]; field_simp
  rw [e2, Real.log_exp]
  field_simp

/-- **Forward fresh start** `Y_u = fwdY ξ Y₀ B⁺ u` for `u ≥ 0` (CD-R R1.2 (b)). -/
theorem yProc_glue_eq_fwdY (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    yProc ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) u = fwdY ξ (q / ξ ^ 2) B₁ u := by
  have hτ0 : 0 ≤ fwdTau ξ (q / ξ ^ 2) B₁ u := fwdTau_nonneg
  have hw : (glueEnv ((B₁, critPast ξ q B₂), x)).1 (fwdTau ξ (q / ξ ^ 2) B₁ u) =
      B₁ (fwdTau ξ (q / ξ ^ 2) B₁ u).toNNReal := by
    show LBMHigherDim.Copy.twoSidedPath (B₁, critPast ξ q B₂) (fwdTau ξ (q / ξ ^ 2) B₁ u) = _
    rw [twoSidedPath_of_nonneg _ hτ0, h₁.zero, sub_zero]
  have hE := one_add_mul_fwdA_fwdTau hξ hq h₁.recurrent hu
  have hJ : 1 / q + fwdA ξ B₁ (fwdTau ξ (q / ξ ^ 2) B₁ u) = Real.exp (ξ * u) / q := by
    rw [← hE]; field_simp
  rw [yProc, tClock_glue_pos hξ hq h₁ h₂ x hu, qProc, jInt_glue_pos hξ hq h₁ h₂ x hτ0, fwdY, hw, hJ, mul_sub,
    Real.exp_sub]
  field_simp

/-- `Y₀ = q/ξ²` on the glued environment. -/
theorem yProc_glue_zero (hξ : 0 < ξ) (hq : 0 < q) (h₁ : IsGoodPath ξ B₁) (h₂ : IsGoodPath ξ B₂)
    (x : DistRd d × UnitAddCircle) : yProc ξ 0 (glueEnv ((B₁, critPast ξ q B₂), x)) 0 = q / ξ ^ 2 := by
  have hω := glue_mem_critGood hξ hq h₁ h₂ x
  rw [yProc_zero_crit hξ hω, qProc_zero_eq hω.1.1, jInt_glue_zero hξ hq h₁ h₂ x]
  field_simp

end Glue

/-! #### Almost-sure statements under `critLaw` -/

section Law

variable {ξ : ℝ} {μG : Measure (DistRd d)}

theorem ae_pos_qLaw (hξ : 0 < ξ) : ∀ᵐ q ∂(qLaw ξ), 0 < q := by
  have := isProbabilityMeasure_qLaw hξ
  have h : qLaw ξ (Iic 0) = 0 := by
    rw [← ofReal_cdf]
    unfold qLaw
    rw [cdf_expMeasure_eq (by positivity)]
    simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with q hq
  simpa using hq

/-- The inputs are good almost surely: `q > 0` and both Brownian paths satisfy `IsGoodPath`. -/
theorem ae_critInput (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    ∀ᵐ p ∂(critInput d ξ μG), 0 < p.1.2.1 ∧ IsGoodPath ξ p.1.1 ∧ IsGoodPath ξ p.1.2.2 := by
  have := isProbabilityMeasure_qLaw hξ
  have hq := ae_pos_qLaw hξ
  have hW := ae_isGoodPath hξ
  have h2 : ∀ᵐ y ∂((qLaw ξ).prod BouRabeeGwynne.realWienerLaw), 0 < y.1 ∧ IsGoodPath ξ y.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq, Measure.quasiMeasurePreserving_snd.ae hW]
      with y h1 h2 using ⟨h1, h2⟩
  have h3 : ∀ᵐ z ∂(BouRabeeGwynne.realWienerLaw.prod ((qLaw ξ).prod BouRabeeGwynne.realWienerLaw)),
      IsGoodPath ξ z.1 ∧ 0 < z.2.1 ∧ IsGoodPath ξ z.2.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW, Measure.quasiMeasurePreserving_snd.ae h2]
      with z h1 h2 using ⟨h1, h2.1, h2.2⟩
  unfold critInput
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h3] with p hp using ⟨hp.2.1, hp.1, hp.2.2⟩

/-- **R1 headline** (CD-R R1.2 (f)): `P_*` is a probability measure and `P_*(critGood) = 1`. -/
theorem ae_critGood_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    IsProbabilityMeasure (critLaw d ξ μG) ∧ ∀ᵐ ω ∂(critLaw d ξ μG), ω ∈ critGood d ξ := by
  refine ⟨isProbabilityMeasure_critLaw hξ μG, ?_⟩
  rw [critLaw_eq_map hξ μG, ae_map_iff (p := fun ω => ω ∈ critGood d ξ) (measurable_critGlue ξ).aemeasurable
    (measurableSet_critGood ξ)]
  filter_upwards [ae_critInput hξ μG] with p hp
  exact glue_mem_critGood hξ hp.1 hp.2.1 hp.2.2 p.2

/-- The `(q, B⁻)` marginal of the inputs. -/
theorem map_qB_critInput (hξ : 0 < ξ) (μG : Measure (DistRd d)) [IsProbabilityMeasure μG] :
    (critInput d ξ μG).map (fun p => p.1.2) = (qLaw ξ).prod BouRabeeGwynne.realWienerLaw := by
  have := isProbabilityMeasure_qLaw hξ
  have e : (fun p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => p.1.2) =
      Prod.snd ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map measurable_snd measurable_fst, critInput, Measure.map_fst_prod, Measure.map_smul,
    Measure.map_snd_prod]
  all_goals first | simp | exact measurable_snd.aemeasurable

/-- `(q/ξ²)_* qLaw = Exp(2)`: `Y₀ = q/ξ² ∼ π₀`. -/
theorem map_div_qLaw (hξ : 0 < ξ) : (qLaw ξ).map (fun q => q / ξ ^ 2) = expMeasure 2 := by
  have := isProbabilityMeasure_qLaw hξ
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 2 by norm_num)
  have hm : Measurable fun q : ℝ => q / ξ ^ 2 := measurable_id.div_const _
  have hξ2 : 0 < ξ ^ 2 := by positivity
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  have h1 : cdf ((qLaw ξ).map fun q => q / ξ ^ 2) x = cdf (qLaw ξ) (x * ξ ^ 2) := by
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, Measure.map_apply hm measurableSet_Iic]
    congr 2
    ext q
    simp only [mem_preimage, mem_Iic]
    exact div_le_iff₀ hξ2
  rw [h1]
  unfold qLaw
  rw [cdf_expMeasure_eq (by positivity), cdf_expMeasure_eq (by norm_num)]
  have e : 2 / ξ ^ 2 * (x * ξ ^ 2) = 2 * x := by field_simp
  rw [e]
  by_cases hx : 0 ≤ x
  · have : 0 ≤ x * ξ ^ 2 := by positivity
    simp [hx, this]
  · have : ¬ 0 ≤ x * ξ ^ 2 := fun h => hx (nonneg_of_mul_nonneg_left h hξ2)
    simp [hx, this]

/-- **R1.4: `Y₀ ∼ Exp(2)` under `P_*`** (CD-R R1.2 (b), R1.4; CD l. 1134–1136: `q = ξ² Y₀` has density
`(2/ξ²) e^{−2q/ξ²}`). -/
theorem map_yProc_zero_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => yProc ξ 0 ω 0) = expMeasure 2 := by
  have hae : (fun ω => yProc ξ 0 ω 0) =ᵐ[critLaw d ξ μG] fun ω => qProc ξ ω 0 / ξ ^ 2 := by
    filter_upwards [(ae_critGood_critLaw (μG := μG) hξ).2] with ω hω
    exact yProc_zero_crit hξ hω
  rw [Measure.map_congr hae, critLaw_eq_map hξ μG,
    Measure.map_map ((measurable_qProc ξ 0).div_const _) (measurable_critGlue ξ)]
  have hae2 : (fun ω => qProc ξ ω 0 / ξ ^ 2) ∘ critGlue d ξ =ᵐ[critInput d ξ μG] fun p => p.1.2.1 / ξ ^ 2 := by
    filter_upwards [ae_critInput hξ μG] with p hp
    simp only [Function.comp]
    rw [critGlue, qProc_zero_eq (glue_mem_critGood hξ hp.1 hp.2.1 hp.2.2 p.2).1.1,
      jInt_glue_zero hξ hp.1 hp.2.1 hp.2.2 p.2]
    field_simp
  rw [Measure.map_congr hae2]
  have e : (fun p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => p.1.2.1 / ξ ^ 2) =
      (fun q : ℝ => q / ξ ^ 2) ∘ Prod.fst ∘ fun p => p.1.2 := rfl
  have hm2 : Measurable fun p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => p.1.2 :=
    measurable_snd.comp measurable_fst
  have := isProbabilityMeasure_qLaw hξ
  have hdiv : Measurable fun q : ℝ => q / ξ ^ 2 := measurable_id.div_const _
  rw [e, ← Measure.map_map hdiv (measurable_fst.comp hm2),
    ← Measure.map_map measurable_fst hm2, map_qB_critInput hξ μG, Measure.map_fst_prod, measure_univ,
    one_smul, map_div_qLaw hξ]

/-- The law of `(q, X) = (1/J₀, (w(−s))_{s ≥ 0})` under `P_*`. -/
theorem map_q_past_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => ((jInt ξ ω 0)⁻¹, pastHalf ω.1)) =
      ((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).map (fun p => (p.1, critPast ξ p.1 p.2)) := by
  have hG : Measurable fun ω : envSpace d => ((jInt ξ ω 0)⁻¹, pastHalf ω.1) :=
    (measurable_jInt ξ 0).inv.prodMk (measurable_pastHalf.comp measurable_fst)
  have hH : Measurable fun p : ℝ × C(ℝ≥0, ℝ) => (p.1, critPast ξ p.1 p.2) :=
    measurable_fst.prodMk (measurable_critPast ξ)
  have hm2 : Measurable fun p : (C(ℝ≥0, ℝ) × ℝ × C(ℝ≥0, ℝ)) × (DistRd d × UnitAddCircle) => p.1.2 :=
    measurable_snd.comp measurable_fst
  rw [critLaw_eq_map hξ μG, Measure.map_map hG (measurable_critGlue ξ), ← map_qB_critInput hξ μG,
    Measure.map_map hH hm2]
  refine Measure.map_congr ?_
  filter_upwards [ae_critInput hξ μG] with p hp
  simp only [Function.comp]
  rw [critGlue, jInt_glue_zero hξ hp.1 hp.2.1 hp.2.2 p.2, one_div, inv_inv]
  congr 1
  ext s
  show LBMHigherDim.Copy.twoSidedPath (p.1.1, critPast ξ p.1.2.1 p.1.2.2) (-(s : ℝ)) = _
  rw [twoSidedPath_of_nonpos _ (by simp), neg_neg, Real.toNNReal_coe, critPast_zero, hp.2.2.zero, sub_zero]

/-- The `J`-marginal: `1/J₀ = q ∼ qLaw ξ = Exp(2/ξ²)` under `P_*` (CD l. 1134–1136). -/
theorem map_inv_jInt_critLaw (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => (jInt ξ ω 0)⁻¹) = expMeasure (2 / ξ ^ 2) := by
  have hG : Measurable fun ω : envSpace d => ((jInt ξ ω 0)⁻¹, pastHalf ω.1) :=
    (measurable_jInt ξ 0).inv.prodMk (measurable_pastHalf.comp measurable_fst)
  have hH : Measurable fun p : ℝ × C(ℝ≥0, ℝ) => (p.1, critPast ξ p.1 p.2) :=
    measurable_fst.prodMk (measurable_critPast ξ)
  have h := congrArg (fun μ : Measure (ℝ × C(ℝ≥0, ℝ)) => μ.map Prod.fst) (map_q_past_critLaw (d := d) (μG := μG) hξ)
  rw [Measure.map_map measurable_fst hG, Measure.map_map measurable_fst hH] at h
  have := isProbabilityMeasure_qLaw hξ
  have e : Prod.fst ∘ (fun p : ℝ × C(ℝ≥0, ℝ) => (p.1, critPast ξ p.1 p.2)) = Prod.fst := rfl
  rw [e, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

/-- **Node `cd.lem.7.1#eq7.4`** (contract `cd.lem.7.1#eq7.4@crit-1`; CD l. 1125–1136, Lemma 7.1 proof step (7.4)).
Under the critical inward law `P_*`:
* the past path `X = (w(−s))_{s ≥ 0}` and `q = 1/J` have the joint law
  `q ∼ (2/ξ²) e^{−2q/ξ²} dq` and, given `q`, `X = (7.4)` driven by a Brownian motion `B` independent of `q`;
* in particular `q = 1/J` has the exponential law `Exp(2/ξ²)`;
* pathwise, for every `q > 0` and every continuous `B`, (7.4) solves the drift equation
  `X_t = B_t − ∫_0^t (2q/ξ) e^{ξX_s}/(1 − q A^X_s) ds` (endpoint logarithmic derivative of the conditional prefix
  density), and its exponential integral is `A^X_t = A^B_t/(1 + q A^B_t) < 1/q`, so the solution is global.
`P_*` is *defined* by (7.4) (`critLaw`, CD-R R1.1): the node holds by construction (plan §5.2); the source's route
through the prefix density and the Girsanov h-transform is bypassed (GCR-B4). -/
theorem critLaw_eq74 (hξ : 0 < ξ) [IsProbabilityMeasure μG] :
    (critLaw d ξ μG).map (fun ω => ((jInt ξ ω 0)⁻¹, pastHalf ω.1)) =
        ((qLaw ξ).prod BouRabeeGwynne.realWienerLaw).map (fun p => (p.1, critPast ξ p.1 p.2)) ∧
      (critLaw d ξ μG).map (fun ω => (jInt ξ ω 0)⁻¹) = expMeasure (2 / ξ ^ 2) ∧
      ∀ q : ℝ, 0 < q → ∀ (B : C(ℝ≥0, ℝ)) (t : ℝ≥0),
        critPast ξ q B t = B t - ∫ s in (0 : ℝ)..t,
            2 * q / ξ * Real.exp (ξ * critPast ξ q B s.toNNReal) / (1 - q * fwdA ξ (critPast ξ q B) s) ∧
        fwdA ξ (critPast ξ q B) t = fwdA ξ B t / (1 + q * fwdA ξ B t) ∧
        fwdA ξ (critPast ξ q B) t < 1 / q :=
  ⟨map_q_past_critLaw hξ, map_inv_jInt_critLaw hξ, fun _ hq B t =>
    ⟨critPast_drift hξ hq.le B t, fwdA_critPast hξ hq.le B t.coe_nonneg, fwdA_critPast_lt hξ hq B t.coe_nonneg⟩⟩

end Law

end CriticalCase.CD.Radial
