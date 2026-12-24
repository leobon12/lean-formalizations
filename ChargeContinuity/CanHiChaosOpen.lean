import LBMHigherDim.GMC.VagueSeq

/-!
# Vague limits and open sets

`vague_open_le`: if `μ_n → μ` vaguely and `U` is a bounded open set, then `μ(U) ≤ liminf μ_n(U)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open LBMHigherDim
open HigherDimLFPP (Rd)
open scoped ENNReal

namespace ChargeContinuity.CanHi

variable {d : ℕ}

theorem vague_open_le {μs : ℕ → Measure (Rd d)} (hlf : ∀ n, IsLocallyFiniteMeasure (μs n)) {μ : Measure (Rd d)} (h : IsVagueLimitSeq μs μ) {U : Set (Rd d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) : μ U ≤ liminf (fun n => μs n U) atTop := by
  have := h.1
  refine hU.measure_eq_iSup_isCompact μ ▸ iSup₂_le fun C hC => iSup_le fun hCc => ?_
  obtain ⟨f, hf1, hf0, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact hCc hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hC)
  have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hUb.isCompact_closure fun x hx => subset_closure (by_contra fun hn => hx (hf0 hn))
  have h1 : ∀ ν : Measure (Rd d), IsLocallyFiniteMeasure ν → ENNReal.ofReal (∫ x, f x ∂ν) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν := fun ν _ =>
    ofReal_integral_eq_lintegral_ofReal (integrable_of_cc f.continuous hs) (ae_of_all _ fun x => (hf x).1)
  have h2 : Tendsto (fun n => ENNReal.ofReal (∫ x, f x ∂(μs n))) atTop (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) := ENNReal.tendsto_ofReal (h.2 f f.continuous hs)
  calc μ C = ∫⁻ x, C.indicator 1 x ∂μ := (lintegral_indicator_one hCc.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := lintegral_mono fun x => by
        by_cases hx : x ∈ C
        · rw [indicator_of_mem hx, hf1 hx]; simp
        · rw [indicator_of_notMem hx]; exact zero_le
    _ = liminf (fun n => ENNReal.ofReal (∫ x, f x ∂(μs n))) atTop := by rw [← h1 μ this, h2.liminf_eq]
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n => by
        rw [h1 _ (hlf n), ← lintegral_indicator_one hU.measurableSet]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_one.2 (hf x).2
        · rw [hf0 hx]; simp)

end ChargeContinuity.CanHi
