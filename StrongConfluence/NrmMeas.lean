import StrongConfluence.NrmNode

/-!
# The normal form, clause (b) for all fields which occur: measurability of the normal form

* `aemeasurable_nrm_field`: `ω ↦ D̃(h(ω))` is a.e. measurable for the whole-space field with any measurable additive constant; so also for `h(z + r·)`, `k_{z,r}` (`aemeasurable_nrm_loc`).
* `aemeasurable_nrm_shift`: the same for `h + f`, `f ∈ C_c^∞`.
* `map_nrm_loc`: the metric in the coordinates `z + r·`, divided by `s_r(z)`, has the same law as the metric pinned by `ρ₀`: the law of `D̃(k_{z,r})` does not depend on `z`, `r`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance
open HigherDimLQGMetric (affineComp)
open StrongConfluence.Lfp (repin pair)
open scoped Distributions ENNReal

namespace StrongConfluence.Nrm

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)}

/-- `(c, M) ↦ c M` is continuous on `(0,∞) × metrics`. -/
theorem continuous_scaleR : Continuous fun p : Ioi (0 : ℝ) × LSCMetric (Space d) => p.2.scaleR (l := p.1) p.1.2 := by
  refine LSCMetric.isEmbedding_toEpigraph.continuous_iff.2 (continuous_iff_continuousAt.2 fun p => ?_)
  exact NonposCharge.Proofs.tendsto_scaleE p.1.2 ((continuous_subtype_val.comp continuous_fst).tendsto p) ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_snd).tendsto p)

theorem secondCountable_metrics : SecondCountableTopology (LSCMetric (Space d)) := by
  have h := Appendix.epigraph_topology (Space d × Space d)
  have := h.1
  have := h.2.1
  let _ := metrizableSpaceMetric (Appendix.EpigraphFun (Space d × Space d))
  exact LSCMetric.isEmbedding_toEpigraph.secondCountableTopology

theorem measurable_scaleR : Measurable fun p : Ioi (0 : ℝ) × LSCMetric (Space d) => p.2.scaleR (l := p.1) p.1.2 := by
  have := secondCountable_metrics (d := d)
  have : OpensMeasurableSpace (Ioi (0 : ℝ) × LSCMetric (Space d)) := inferInstance
  exact continuous_scaleR.measurable

theorem aemeasurable_scaleR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → ℝ} (hc : Measurable c) (hpos : ∀ ω, 0 < c ω) {M : Ω → LSCMetric (Space d)} (hM : AEMeasurable M P) :
    AEMeasurable (fun ω => (M ω).scaleR (hpos ω)) P :=
  measurable_scaleR.comp_aemeasurable ((hc.subtype_mk (h := hpos)).aemeasurable.prodMk hM)

theorem aemeasurable_nrm_field (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P) :
    AEMeasurable (fun ω => nrm ξ ρ D (h ω)) P :=
  aemeasurable_scaleR (((HigherDimLQGMetric.measurable_distOn_apply ρ.toFun).comp (Pin.field_iff.1 hh).measurable).const_mul ξ).exp (fun _ => Real.exp_pos _)
    (hD.measurable P _ (Pin.isPinnedField_repin ρ hh))

/-- for `D̃` under the law of the field with any pin -/
theorem aemeasurable_nrm_law (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) (ρ' : PinDensity (Space d)) : AEMeasurable (nrm ξ ρ D) (law ρ') := by
  have := isProb_law hd ρ'
  exact aemeasurable_nrm_field hD (law ρ') id (pinned_law hd ρ').field

theorem aemeasurable_nrm_loc (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P)
    {r : ℝ} (hr : 0 < r) (z : Space d) : AEMeasurable (fun ω => nrm ξ ρ D (loc (h ω) r z)) P := aemeasurable_nrm_field hD P _ (isPinned_loc hh hr z).field

theorem aemeasurable_nrm_shift (hd : 2 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsPinnedField ρ h P)
    (f : Test d) : AEMeasurable (fun ω => nrm ξ ρ D (addF (h ω) f)) P := by
  let F : C(Space d, ℝ) := ⟨f, f.contDiff.continuous⟩
  have hT : Measurable fun g : Dist (Space d) => addF (addF g f) fun _ => -pair ρ f :=
    HigherDimLQGMetric.measurable_addFun.comp ((HigherDimLQGMetric.measurable_addFun.comp (measurable_id.prodMk (measurable_const (a := F)))).prodMk (measurable_const (a := ContinuousMap.const _ (-pair ρ f))))
  have h1 : AEMeasurable (nrm ξ ρ D) (P.map h) := by rw [map_eq_law (by omega) hh]; exact aemeasurable_nrm_law (by omega) hD ρ
  have h2 := (h1.mono_ac (Lfp.shift_ac hd ρ f hh)).comp_aemeasurable (hT.comp (measurable_field hh)).aemeasurable
  have h3 := aemeasurable_scaleR (measurable_const (a := Real.exp (ξ * pair ρ f))) (fun _ => Real.exp_pos _) h2
  refine h3.congr (Eventually.of_forall fun ω => lsc_ext fun x => ?_)
  have e : (addF (addF (addF (h ω) f) fun _ => -pair ρ f) fun _ => pair ρ f) = addF (h ω) f := by rw [Lfp.addF_add_const, neg_add_cancel, Lfp.addF_zero]
  have h4 := nrm_addC (ξ := ξ) (ρ := ρ) (D := D) (addF (addF (h ω) f) fun _ => -pair ρ f) (pair ρ f) x
  rw [e] at h4; exact h4.symm

/-- **The law of `D̃(k_{z,r})` does not depend on `z`, `r`.** -/
theorem map_nrm_loc (hd : 1 ≤ d) (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d)) (hh : IsWholeSpaceField h P)
    {r : ℝ} (hr : 0 < r) (z : Space d) : P.map (fun ω => nrm ξ ρ D (loc (h ω) r z)) = (law (rho0 d)).map (nrm ξ ρ D) := by
  have h1 := map_loc hd hh hr z
  have h2 : AEMeasurable (nrm ξ ρ D) (P.map fun ω => loc (h ω) r z) := by rw [h1]; exact aemeasurable_nrm_law hd hD _
  rw [← h1, AEMeasurable.map_map_of_aemeasurable h2 (measurable_field (isPinned_loc hh hr z)).aemeasurable]; rfl

end StrongConfluence.Nrm
