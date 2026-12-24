import AlmostSureLFPP.NzrMetric
import PositiveQMetric.S01.Epigraph
import SupercriticalLQGUniqueness.B2.LscTop.Metrizable

/-!
# Step B6n: `g ↦ D_g` is Borel, for `d = 2` too

The planar library has its own topology on the lsc metrics of `ℂ`. The passage from `ℂ` to `ℝ²` is continuous for the two topologies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge
open scoped ENNReal

namespace AlmostSureLFPP.Lim
variable {d : ℕ}

/-- a planar metric as a metric on `ℝ²` -/
def ofPl (M : SupercriticalLQGUniqueness.LSCMetric) : LSCMetric (Space 2) := ofPlane (fun _ => M) 0

theorem continuous_ofPl : Continuous ofPl := by
  refine continuous_iff_seqContinuous.2 fun F D hF => ?_
  have h1 : Tendsto (fun n => (F n).toLSCFun) atTop (𝓝 D.toLSCFun) := (continuous_induced_dom.tendsto D).comp hF
  obtain ⟨h2, h3⟩ := SupercriticalLQGUniqueness.LSCFun.lscTendsto_of_tendsto h1
  refine (PositiveQMetric.LSCMetric.tendsto_iff_epigraphCriterion _ _).2 ⟨fun p q hp => ?_, fun q => ?_⟩
  · let p' : ℕ → ℂ × ℂ := fun n => (planeIso.symm (p n).1, planeIso.symm (p n).2)
    have hp' : Tendsto p' atTop (𝓝 (planeIso.symm q.1, planeIso.symm q.2)) := ((planeIso.symm.continuous.tendsto _).comp hp.fst_nhds).prodMk_nhds ((planeIso.symm.continuous.tendsto _).comp hp.snd_nhds)
    have h4 : (((D (planeIso.symm q.1, planeIso.symm q.2) : ℝ≥0∞)) : EReal) ≤ liminf (fun n => ((F n (p' n) : ℝ≥0∞) : EReal)) atTop := h2 p' _ hp'
    have hm : Monotone fun x : ℝ≥0∞ => (x : EReal) := fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.2 h
    have h5 := hm.map_liminf_of_continuousAt (F := atTop) (fun n => F n (p' n)) continuous_coe_ennreal_ereal.continuousAt
    exact EReal.coe_ennreal_le_coe_ennreal_iff.1 (h4.trans h5.ge)
  · obtain ⟨p, hp, h4⟩ := h3 (planeIso.symm q.1, planeIso.symm q.2)
    refine ⟨fun n => (planeIso (p n).1, planeIso (p n).2), ?_, ?_⟩
    · have := ((planeIso.continuous.tendsto _).comp hp.fst_nhds).prodMk_nhds ((planeIso.continuous.tendsto _).comp hp.snd_nhds)
      simpa using this
    · have h5 := EReal.isEmbedding_coe_ennreal.tendsto_nhds_iff.2 h4
      have e : ∀ n, ofPl (F n) (planeIso (p n).1, planeIso (p n).2) = F n (p n) := fun n => by
        change F n (planeIso.symm (planeIso (p n).1), planeIso.symm (planeIso (p n).2)) = _
        rw [planeIso.symm_apply_apply, planeIso.symm_apply_apply]
      exact h5.congr fun n => (e n).symm

/-- **`g ↦ D_g` is Borel**, `d ≥ 2`. -/
theorem measurable_D {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : Measurable D := by
  cases hD with
  | plane _ hD => exact (continuous_ofPl.borel_measurable).comp (hD.1.comp Nzr.measurable_toPlane)
  | higher _ _ hD => exact hD.strong.measurable

theorem measurable_of_toEpi {Ω : Type*} [MeasurableSpace Ω] {f : Ω → LSCMetric (Space d)} (h : @Measurable Ω (LSC d) _ (borel _) fun ω => (f ω).toEpigraph) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := LSCMetric.isEmbedding_toEpigraph.isOpen_iff.1 hU
  exact h (MeasurableSpace.measurableSet_generateFrom hV)

end AlmostSureLFPP.Lim
