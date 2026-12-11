import LBMHigherDim.ConeLBM.Covariant.LocGMC
import GMCTilings.Rerooting.ClockR

/-!
# Translation covariance of the covariant local limit (blueprint L6, Lemma L6.4 (c))

`covLim (transR z ∘ μs) = transR z (covLim μs)` (**`covLim_transR`**; GMCTilings' `transR z ν = ν(· + z)`), given the
measurability of the windows' limits in their centre: every step of the construction commutes with the translation
(`locSeq_transR`, `vagueLim_transR`, `winWeight_transR`, `winAvg_transR`, `atomFree_transR`, `locFinPart_transR`), the window
centres being shifted by `z` (a change of variables in `dy`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Rerooting
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `y ↦ y − z` as a measurable equivalence. -/
def trE (z : Rd d) : Rd d ≃ᵐ Rd d := (Homeomorph.subRight z).toMeasurableEquiv

@[simp] theorem trE_apply (z y : Rd d) : trE z y = y - z := rfl

theorem transR_eq_map (z : Rd d) (ν : Measure (Rd d)) : transR z ν = ν.map (trE z) := rfl

theorem withDensity_map_equiv (e : Rd d ≃ᵐ Rd d) (ν : Measure (Rd d)) (f : Rd d → ℝ≥0∞) :
    (ν.map e).withDensity f = (ν.withDensity (f ∘ e)).map e := by
  ext A hA
  rw [withDensity_apply _ hA, e.map_apply, withDensity_apply _ (e.measurable hA), e.restrict_map,
    lintegral_map_equiv]
  rfl

theorem transR_zero_measure (z : Rd d) : transR z (0 : Measure (Rd d)) = 0 := Measure.map_zero _

theorem transR_smul (z : Rd d) (c : ℝ≥0∞) (ν : Measure (Rd d)) : transR z (c • ν) = c • transR z ν := by
  rw [transR_eq_map, transR_eq_map, Measure.map_smul]
  exact (trE z).measurable.aemeasurable

theorem transR_neg_transR (z : Rd d) (ν : Measure (Rd d)) : transR (-z) (transR z ν) = ν := by
  rw [transR_eq_map, transR_eq_map, Measure.map_map (trE (-z)).measurable (trE z).measurable]
  have : (trE (-z)) ∘ (trE z) = id := by
    funext y
    simp
  rw [this, Measure.map_id]

theorem transR_transR_neg (z : Rd d) (ν : Measure (Rd d)) : transR z (transR (-z) ν) = ν := by
  have := transR_neg_transR (-z) ν
  rwa [neg_neg] at this

theorem transR_apply (z : Rd d) (ν : Measure (Rd d)) (A : Set (Rd d)) : transR z ν A = ν ((trE z) ⁻¹' A) := by
  rw [transR_eq_map, MeasurableEquiv.map_apply]

theorem isLocallyFiniteMeasure_transR (ν : Measure (Rd d)) [IsLocallyFiniteMeasure ν] (z : Rd d) :
    IsLocallyFiniteMeasure (transR z ν) := by
  refine ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
  rw [transR_apply]
  have : (trE z) ⁻¹' ball x 1 = ball (x + z) 1 := by
    ext y
    simp only [mem_preimage, trE_apply, mem_ball, dist_eq_norm]
    rw [show y - z - x = y - (x + z) by abel]
  rw [this]
  exact measure_ball_lt_top

theorem integral_transR (z : Rd d) (ν : Measure (Rd d)) (ψ : Rd d → ℝ) :
    ∫ x, ψ x ∂(transR z ν) = ∫ x, ψ (x - z) ∂ν := by
  rw [transR_eq_map, integral_map_equiv]
  rfl

theorem isVagueLimitSeq_transR {νs : ℕ → Measure (Rd d)} {ν : Measure (Rd d)} (h : IsVagueLimitSeq νs ν) (z : Rd d) :
    IsVagueLimitSeq (fun k => transR z (νs k)) (transR z ν) := by
  have := h.1
  refine ⟨isLocallyFiniteMeasure_transR ν z, fun ψ hψ hψc => ?_⟩
  have hc : HasCompactSupport fun x => ψ (x - z) := hψc.comp_homeomorph (Homeomorph.subRight z)
  rw [integral_transR]
  exact (h.2 _ (hψ.comp (continuous_id.sub continuous_const)) hc).congr fun k => (integral_transR z _ ψ).symm

theorem exists_isVagueLimitSeq_transR_iff (νs : ℕ → Measure (Rd d)) (z : Rd d) :
    (∃ ν, IsVagueLimitSeq (fun k => transR z (νs k)) ν) ↔ ∃ ν, IsVagueLimitSeq νs ν := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨transR (-z) ν, ?_⟩
    have := isVagueLimitSeq_transR hν (-z)
    simpa only [transR_neg_transR] using this
  · rintro ⟨ν, hν⟩
    exact ⟨_, isVagueLimitSeq_transR hν z⟩

theorem vagueLim_transR (νs : ℕ → Measure (Rd d)) (z : Rd d) :
    vagueLim (fun k => transR z (νs k)) = transR z (vagueLim νs) := by
  by_cases h : ∃ ν, IsVagueLimitSeq νs ν
  · exact vagueLim_eq (isVagueLimitSeq_transR (isVagueLimitSeq_vagueLim h) z)
  · rw [vagueLim_of_not h, vagueLim_of_not (by rwa [exists_isVagueLimitSeq_transR_iff]), transR_zero_measure]

/-! ### The construction commutes with translations -/

section Transl

variable (μs : ℕ → Measure (Rd d)) (z : Rd d)

theorem locSeq_transR (y : Rd d) (j k : ℕ) :
    locSeq (fun k => transR z (μs k)) y j k = transR z (locSeq μs (y + z) j k) := by
  simp only [locSeq, transR_eq_map, withDensity_map_equiv]
  congr 2
  funext x
  simp only [Function.comp_apply, trE_apply, winCut_sub]

theorem locLim_transR (y : Rd d) (j : ℕ) :
    locLim (fun k => transR z (μs k)) y j = transR z (locLim μs (y + z) j) := by
  simp only [locLim]
  rw [← vagueLim_transR]
  congr 1
  funext k
  exact locSeq_transR μs z y j k

theorem mem_winGood_transR (y : Rd d) (j : ℕ) :
    y ∈ winGood (fun k => transR z (μs k)) j ↔ y + z ∈ winGood μs j := by
  simp only [winGood, mem_setOf_eq]
  have e : locSeq (fun k => transR z (μs k)) y j = fun k => transR z (locSeq μs (y + z) j k) :=
    funext fun k => locSeq_transR μs z y j k
  rw [e, exists_isVagueLimitSeq_transR_iff]

theorem winWeight_transR (x : Rd d) : winWeight (fun k => transR z (μs k)) x = winWeight μs (x + z) := by
  simp only [winWeight]
  refine tsum_congr fun j => ?_
  have e : ∀ y : Rd d, (winGood (fun k => transR z (μs k)) j).indicator (fun y => ENNReal.ofReal (winCut y j x)) y =
      (fun y' => (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j (x + z))) y') (y + z) := by
    intro y
    show _ = (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j (x + z))) (y + z)
    by_cases hy : y + z ∈ winGood μs j
    · rw [indicator_of_mem ((mem_winGood_transR μs z y j).2 hy), indicator_of_mem hy, ← winCut_sub,
        add_sub_cancel_right]
    · rw [indicator_of_notMem (fun h => hy ((mem_winGood_transR μs z y j).1 h)), indicator_of_notMem hy]
  simp_rw [e]
  exact lintegral_add_right_eq_self _ z

theorem winAvg_transR (hm : ∀ j, Measurable fun y => locLim μs y j) :
    winAvg (fun k => transR z (μs k)) = transR z (winAvg μs) := by
  have hm' : ∀ j, Measurable fun y => locLim (fun k => transR z (μs k)) y j := by
    intro j
    simp_rw [locLim_transR, transR_eq_map]
    exact (Measure.measurable_map _ (trE z).measurable).comp ((hm j).comp (measurable_id.add_const z))
  ext A hA
  rw [transR_apply, winAvg, winAvg, Measure.sum_apply _ hA, Measure.sum_apply _ ((trE z).measurable hA)]
  refine tsum_congr fun j => ?_
  rw [Measure.bind_apply hA (hm' j).aemeasurable, Measure.bind_apply ((trE z).measurable hA) (hm j).aemeasurable]
  simp_rw [locLim_transR, transR_apply]
  exact lintegral_add_right_eq_self (fun y => locLim μs y j ((trE z) ⁻¹' A)) z

theorem locGlue_transR (hm : ∀ j, Measurable fun y => locLim μs y j) :
    locGlue (fun k => transR z (μs k)) = transR z (locGlue μs) := by
  rw [locGlue, locGlue, winAvg_transR μs z hm]
  simp_rw [winWeight_transR, transR_eq_map, withDensity_map_equiv]
  congr 2
  funext x
  simp

theorem atomFree_transR (ν : Measure (Rd d)) : atomFree (transR z ν) = transR z (atomFree ν) := by
  rw [atomFree, atomFree, transR_eq_map, transR_eq_map, MeasurableEquiv.restrict_map]
  congr 2
  ext x
  simp only [mem_preimage, mem_setOf_eq, MeasurableEquiv.map_apply]
  have : (trE z) ⁻¹' {trE z x} = {x} := by
    ext y
    simp
  rw [← this]

theorem locFinPart_transR (ν : Measure (Rd d)) : locFinPart (transR z ν) = transR z (locFinPart ν) := by
  have key : (∀ m : ℕ, transR z ν (ball 0 m) < ⊤) ↔ ∀ m : ℕ, ν (ball 0 m) < ⊤ := by
    have hball : ∀ (w : Rd d) (r : ℝ), (trE w) ⁻¹' ball 0 r = ball w r := by
      intro w r
      ext y
      simp [dist_eq_norm]
    constructor
    · intro h m
      obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) + ‖z‖)
      have h1 := h n
      rw [transR_apply, hball] at h1
      refine lt_of_le_of_lt (measure_mono fun y hy => ?_) h1
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
        _ < n := by rw [← sub_zero y]; linarith
    · intro h m
      rw [transR_apply, hball]
      obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) + ‖z‖)
      refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (h n)
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y - 0‖ = ‖(y - z) + z‖ := by rw [sub_zero, sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ < n := by linarith
  unfold locFinPart
  by_cases h : ∀ m : ℕ, ν (ball 0 m) < ⊤
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h, transR_zero_measure]

/-- **Exact translation covariance** of the covariant local limit. -/
theorem covLim_transR (hm : ∀ j, Measurable fun y => locLim μs y j) :
    covLim (fun k => transR z (μs k)) = transR z (covLim μs) := by
  rw [covLim, covLim, locGlue_transR μs z hm, atomFree_transR, locFinPart_transR]

end Transl

/-! ### The construction commutes with positive scalars -/

section Scale

variable (μs : ℕ → Measure (Rd d)) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
include hc0 hct

theorem isVagueLimitSeq_smul {νs : ℕ → Measure (Rd d)} {ν : Measure (Rd d)} (h : IsVagueLimitSeq νs ν) :
    IsVagueLimitSeq (fun k => c • νs k) (c • ν) := by
  have := h.1
  refine ⟨?_, fun ψ hψ hψc => ?_⟩
  · refine ⟨fun x => ?_⟩
    obtain ⟨s, hs, hfin⟩ := (IsLocallyFiniteMeasure.finiteAtNhds (μ := ν) x)
    exact ⟨s, hs, by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hct.lt_top hfin⟩
  · simp only [integral_smul_measure, smul_eq_mul]
    exact (h.2 ψ hψ hψc).const_mul _

theorem exists_isVagueLimitSeq_smul_iff (νs : ℕ → Measure (Rd d)) :
    (∃ ν, IsVagueLimitSeq (fun k => c • νs k) ν) ↔ ∃ ν, IsVagueLimitSeq νs ν := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨c⁻¹ • ν, ?_⟩
    have := isVagueLimitSeq_smul (ENNReal.inv_ne_zero.2 hct) (ENNReal.inv_ne_top.2 hc0) hν
    simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul] using this
  · rintro ⟨ν, hν⟩
    exact ⟨_, isVagueLimitSeq_smul hc0 hct hν⟩

theorem vagueLim_smul (νs : ℕ → Measure (Rd d)) : vagueLim (fun k => c • νs k) = c • vagueLim νs := by
  by_cases h : ∃ ν, IsVagueLimitSeq νs ν
  · exact vagueLim_eq (isVagueLimitSeq_smul hc0 hct (isVagueLimitSeq_vagueLim h))
  · rw [vagueLim_of_not h, vagueLim_of_not (by rwa [exists_isVagueLimitSeq_smul_iff hc0 hct]), smul_zero]

theorem locSeq_smul (y : Rd d) (j k : ℕ) : locSeq (fun k => c • μs k) y j k = c • locSeq μs y j k := by
  simp only [locSeq, withDensity_smul_measure]

theorem locLim_smul (y : Rd d) (j : ℕ) : locLim (fun k => c • μs k) y j = c • locLim μs y j := by
  simp only [locLim]
  rw [← vagueLim_smul hc0 hct]
  congr 1
  funext k
  exact locSeq_smul μs hc0 hct y j k

theorem winGood_smul (j : ℕ) : winGood (fun k => c • μs k) j = winGood μs j := by
  ext y
  simp only [winGood, mem_setOf_eq]
  have e : locSeq (fun k => c • μs k) y j = fun k => c • locSeq μs y j k := funext fun k => locSeq_smul μs hc0 hct y j k
  rw [e, exists_isVagueLimitSeq_smul_iff hc0 hct]

theorem atomFree_smul (ν : Measure (Rd d)) : atomFree (c • ν) = c • atomFree ν := by
  rw [atomFree, atomFree, Measure.restrict_smul]
  congr 2
  ext x
  simp only [mem_setOf_eq, Measure.smul_apply, smul_eq_mul, mul_eq_zero, hc0, false_or]

theorem locFinPart_smul (ν : Measure (Rd d)) : locFinPart (c • ν) = c • locFinPart ν := by
  have key : (∀ m : ℕ, (c • ν) (ball 0 m) < ⊤) ↔ ∀ m : ℕ, ν (ball 0 m) < ⊤ := by
    simp only [Measure.smul_apply, smul_eq_mul]
    constructor
    · intro h m
      have := ENNReal.mul_lt_top (ENNReal.inv_ne_top.2 hc0).lt_top (h m)
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at this
    · intro h m
      exact ENNReal.mul_lt_top hct.lt_top (h m)
  unfold locFinPart
  by_cases h : ∀ m : ℕ, ν (ball 0 m) < ⊤
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h, smul_zero]

/-- **Exact covariance under positive scalars** (the additive constants of the field). -/
theorem covLim_smul (hm : ∀ j, Measurable fun y => locLim μs y j) :
    covLim (fun k => c • μs k) = c • covLim μs := by
  have hW : winWeight (fun k => c • μs k) = winWeight μs := by
    funext x
    simp only [winWeight, winGood_smul μs hc0 hct]
  have hm' : ∀ j, Measurable fun y => locLim (fun k => c • μs k) y j := by
    intro j
    simp_rw [locLim_smul μs hc0 hct]
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hA).comp (hm j)).const_mul c
  have hA : winAvg (fun k => c • μs k) = c • winAvg μs := by
    ext A hA
    simp only [winAvg, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [Measure.bind_apply hA (hm' j).aemeasurable, Measure.bind_apply hA (hm j).aemeasurable]
    simp_rw [locLim_smul μs hc0 hct, Measure.smul_apply, smul_eq_mul]
    exact lintegral_const_mul _ ((Measure.measurable_coe hA).comp (hm j))
  rw [covLim, covLim, locGlue, locGlue, hA, hW, withDensity_smul_measure, atomFree_smul hc0 hct,
    locFinPart_smul hc0 hct]

end Scale

end LBMHigherDim
