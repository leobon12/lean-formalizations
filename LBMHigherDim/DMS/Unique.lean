import LBMHigherDim.DMS.CondLaw

/-!
# The conditioned law of [DMS21, Remark 4.4]: uniqueness (block DMS)

Blueprint L5B, Theorem L5B.8(a). If `µ` satisfies (C1)–(C3), then `τ_ε → 0` `µ`-a.s. as `ε → 0`, so
`ϑ_{τ_ε} w → w` pointwise, and for bounded continuous `g` of finitely many coordinates
`∫ g dµ = lim ∫ g ∘ ϑ_{τ_{ε_n}} dµ = lim ∫ g d𝐂^{ε_n}_κ`, a limit that does not depend on `µ`. Equal finite-dimensional laws
give equal laws on `C([0, ∞))` (`ext_law_nnreal`, the `ℝ≥0` version of GMCTilings' `ext_continuousMap_law`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim
namespace DMS

/-- A law on `C([0, ∞))` is determined by its finite-dimensional marginals. -/
theorem ext_law_nnreal {μ ν : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I : Finset ℝ≥0, μ.map (fun f : C(ℝ≥0, ℝ) => I.restrict f) = ν.map (fun f : C(ℝ≥0, ℝ) => I.restrict f)) :
    μ = ν := by
  let c : C(ℝ≥0, ℝ) → (ℝ≥0 → ℝ) := fun f => f
  have hc : Measurable c := measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have hmeas : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap c MeasurableSpace.pi := by
    show borel C(ℝ≥0, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rw [← BorelSpace.measurable_eq (α := ℝ), ← measurable_iff_comap_le]
    exact (measurable_pi_apply t).comp (comap_measurable c)
  have : IsProbabilityMeasure (ν.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hmap : μ.map c = ν.map c := by
    refine IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 => (ν.map c).map I.restrict)
      (fun I => ?_) (fun _ => rfl)
    show (μ.map c).map I.restrict = (ν.map c).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hc, Measure.map_map (Finset.measurable_restrict I) hc]
    exact h I
  ext s hs
  obtain ⟨t, ht, rfl⟩ := hmeas s hs
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht, hmap]

variable {κ : ℝ}

/-- The level `ε` is hit before `δ` once `ε < w(δ)` (intermediate values; `w(0) = 0`). -/
theorem hitTime_le_of_lt {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0} (hδ : ε < w δ) :
    hitTime ε w ≤ δ := by
  have hmem : ε ∈ Icc (w 0) (w δ) := ⟨by rw [h0]; exact hε.le, hδ.le⟩
  obtain ⟨s, hs, hws⟩ := intermediate_value_Icc (zero_le (a := δ)) w.continuous.continuousOn hmem
  exact (iInf₂_le s hws).trans (by exact_mod_cast hs.2)

theorem tendsto_hitTime_toNNReal {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) (hpos : ∀ t, 0 < t → 0 < w t) :
    Tendsto (fun n : ℕ => (hitTime (1 / ((n : ℝ) + 1)) w).toNNReal) atTop (𝓝 0) := by
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt.2 bot_le), fun a ha => ?_⟩
  have hδ : 0 < a / 2 := half_pos ha
  filter_upwards [hε0.eventually (gt_mem_nhds (hpos (a / 2) hδ))] with n hn
  have hle := hitTime_le_of_lt h0 (by positivity) hn
  have hne := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  calc (hitTime (1 / ((n : ℝ) + 1)) w).toNNReal ≤ a / 2 := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]; exact hle
    _ < a := half_lt_self ha

theorem eventually_shiftAtHit_eq {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) (hpos : ∀ t, 0 < t → 0 < w t) :
    ∀ᶠ n : ℕ in atTop, shiftAtHit (1 / ((n : ℝ) + 1)) w = shiftNN (hitTime (1 / ((n : ℝ) + 1)) w).toNNReal w := by
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hε0.eventually (gt_mem_nhds (hpos 1 one_pos))] with n hn
  have hle := hitTime_le_of_lt h0 (by positivity) hn
  have hlt : hitTime (1 / ((n : ℝ) + 1)) w < ⊤ := lt_of_le_of_lt hle ENNReal.coe_lt_top
  simp only [shiftAtHit, hlt, ↓reduceIte]

/-- Along `ε_n = 1/(n+1)`, `ϑ_{τ_{ε_n}} w → w` at every time, for a path of (C1). -/
theorem tendsto_shiftAtHit {w : C(ℝ≥0, ℝ)} (h0 : w 0 = 0) (hpos : ∀ t, 0 < t → 0 < w t) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => shiftAtHit (1 / ((n : ℝ) + 1)) w t) atTop (𝓝 (w t)) := by
  have h1 : Tendsto (fun n : ℕ => w ((hitTime (1 / ((n : ℝ) + 1)) w).toNNReal + t)) atTop (𝓝 (w t)) := by
    have h := (w.continuous.tendsto (0 + t)).comp ((tendsto_hitTime_toNNReal h0 hpos).add_const t)
    rw [zero_add] at h
    exact h
  refine h1.congr' ?_
  filter_upwards [eventually_shiftAtHit_eq h0 hpos] with n hn
  rw [hn]; rfl

theorem measurable_finsetRestrict (I : Finset ℝ≥0) : Measurable fun f : C(ℝ≥0, ℝ) => (I.restrict f : I → ℝ) :=
  measurable_pi_iff.2 fun t => (continuous_eval_const (t : ℝ≥0)).measurable

/-- For `µ` of (C1)–(C3), `∫ g(w|_I) dµ = lim_n ∫ g(w|_I) d𝐂^{ε_n}_κ`. -/
theorem tendsto_integral_condDriftLaw {μ : Measure C(ℝ≥0, ℝ)} (hμ : IsDMSConditionedLaw κ μ) (I : Finset ℝ≥0)
    (g : (I → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ f, g (I.restrict f) ∂(condDriftLaw κ (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (∫ f, g (I.restrict f) ∂μ)) := by
  have := hμ.isProb
  have hgr : Measurable fun f : C(ℝ≥0, ℝ) => g (I.restrict f) :=
    g.continuous.measurable.comp (measurable_finsetRestrict I)
  have e : ∀ n : ℕ, ∫ f, g (I.restrict f) ∂(condDriftLaw κ (1 / ((n : ℝ) + 1))) =
      ∫ w, g (I.restrict (shiftAtHit (1 / ((n : ℝ) + 1)) w)) ∂μ := by
    intro n
    rw [← hμ.after _ (by positivity), integral_map (measurable_shiftAtHit _).aemeasurable hgr.aestronglyMeasurable]
  simp_rw [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (hgr.comp (measurable_shiftAtHit _)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun w => g.norm_coe_le_norm _) ?_
  filter_upwards [hμ.start_pos] with w hw
  exact (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_shiftAtHit hw.1 hw.2 i)

/-- **Theorem L5B.8(a)** (blueprint L5B; [DMS21, Remark 4.4], uniqueness): (C1)–(C3) determine the law. -/
theorem isDMSConditionedLaw_unique {μ ν : Measure C(ℝ≥0, ℝ)} (hμ : IsDMSConditionedLaw κ μ)
    (hν : IsDMSConditionedLaw κ ν) : μ = ν := by
  have := hμ.isProb
  have := hν.isProb
  refine ext_law_nnreal fun I => ?_
  have hr := measurable_finsetRestrict I
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hr.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hr.aemeasurable g.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (tendsto_integral_condDriftLaw hμ I g) (tendsto_integral_condDriftLaw hν I g)

/-- **(F1) of Theorem LBM-F** (blueprint L5B, Theorem L5B.8 and Lemma L5B.6; [DMS21, Remark 4.4]), for every `κ > 0`, in the
exact form of the (F1) conjunct of the prototype `theoremF`. -/
theorem dms_F1 (hκ : 0 < κ) :
    (∀ ε : ℝ, 0 < ε → 0 < driftBMLaw κ ε posPaths) ∧
      (∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, BddAbove {t : ℝ≥0 | w t + κ * t = 0}) ∧
      AEMeasurable (postLastZero κ) BouRabeeGwynne.realWienerLaw ∧
      IsDMSConditionedLaw κ (dmsCondLaw κ) ∧
      ∀ μ : Measure C(ℝ≥0, ℝ), IsDMSConditionedLaw κ μ → μ = dmsCondLaw κ :=
  ⟨fun _ hε => driftBMLaw_posPaths_pos hκ hε, ae_bddAbove_lastZero hκ, (measurable_postLastZero κ).aemeasurable,
    isDMSConditionedLaw_dmsCondLaw hκ, fun _ hμ => isDMSConditionedLaw_unique hμ (isDMSConditionedLaw_dmsCondLaw hκ)⟩

end DMS
end LBMHigherDim
