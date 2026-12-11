import GMCTilings.Cone.Discharged
import GMCTilings.Voronoi.WalkKernel
import GMCTilings.Poisson.Rain

/-!
# Tools for the specification anchors on the cone (worker GST-SPEC)

* **Universe transfer** (`Spec.ae_mem_of_forall_type`). The named inputs of `Interfaces/Inputs.lean` quantify over cones on
  `Ω : Type`, while the companion anchors 11, 13, A, B, D quantify over `Ω : Type*`. An almost-sure property of the field given by a
  **measurable** set of fields passes from the first to the second: a `Type` cone exists (GST-W2), and all cones have one law
  (`Cone.IsAlphaQuantumCone_map_eq_final`). For a non-measurable set this argument fails, because an outer-measure null set of `Ω` need
  not be null for the law of `h` (GST-SA SA#09).
* **Cones under measure-preserving maps** (`Spec.IsAlphaQuantumCone.comp`): the cone predicate passes to `h ∘ π` when `π` preserves
  the measure, e.g. to the first marginal of `P ⊗ₘ κ`.
* **`gmc` is locally finite and σ-finite for every field** (from GST-W5's `Voronoi.gmc_closedBall_ne_top`), and the intensities
  `c • gmc β` are measurable families once `gmc β` is measurable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

namespace Spec

/-- **Universe transfer.** A measurable event of the field which holds almost surely for every cone on a `Type`-valued probability
space holds almost surely for every cone. -/
theorem ae_mem_of_forall_type (hd : 3 ≤ d) {α κ : ℝ} (hκ : 0 < κ) {E : Set (DistRd d)} (hE : MeasurableSet E)
    (H0 : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d α κ h P → ∀ᵐ ω ∂P, h ω ∈ E)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d α κ h P) : ∀ᵐ ω ∂P, h ω ∈ E := by
  obtain ⟨Ω₀, m₀, P₀, hP₀, h₀, H₀⟩ := Cone.exists_isAlphaQuantumCone_final (α := α) hd hκ
  have h0 : P₀ (h₀ ⁻¹' Eᶜ) = 0 := ae_iff.1 (H0 Ω₀ m₀ P₀ hP₀ h₀ H₀)
  have hlaw : P.map h = P₀.map h₀ := Cone.IsAlphaQuantumCone_map_eq_final hd H H₀
  have h1 : (P.map h) Eᶜ = 0 := by
    rw [hlaw, Measure.map_apply H₀.measurable hE.compl]
    exact h0
  rw [Measure.map_apply H.measurable hE.compl] at h1
  exact ae_iff.2 h1

/-- The cone predicate passes along measure-preserving maps. -/
theorem IsAlphaQuantumCone.comp {α κ : ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q] {h : Ω → DistRd d} (H : IsAlphaQuantumCone d α κ h P)
    {π : Ω' → Ω} (hπ : MeasurePreserving π Q P) : IsAlphaQuantumCone d α κ (h ∘ π) Q := by
  have hc : AEMeasurable (fun ω => conePath α (h ω)) P := Cone.IsAlphaQuantumCone.aemeasurable_conePath H
  have hs : Measurable fun ω => sphericalPart (h ω) := Cone.measurable_sphericalPart.comp H.measurable
  have hc' : AEMeasurable (fun ω => conePath α (h ω)) (Q.map π) := by rwa [hπ.map_eq]
  have hs' : AEMeasurable (fun ω => sphericalPart (h ω)) (Q.map π) := by rw [hπ.map_eq]; exact hs.aemeasurable
  have hcπ : AEMeasurable (fun ω' => conePath α (h (π ω'))) Q := hc'.comp_aemeasurable hπ.measurable.aemeasurable
  have hsπ : AEMeasurable (fun ω' => sphericalPart (h (π ω'))) Q := (hs.comp hπ.measurable).aemeasurable
  have hmapc : Q.map (fun ω' => conePath α (h (π ω'))) = P.map (fun ω => conePath α (h ω)) := by
    rw [← hπ.map_eq, AEMeasurable.map_map_of_aemeasurable hc' hπ.measurable.aemeasurable]
    rfl
  have hmaps : Q.map (fun ω' => sphericalPart (h (π ω'))) = P.map (fun ω => sphericalPart (h ω)) := by
    rw [← hπ.map_eq, AEMeasurable.map_map_of_aemeasurable hs' hπ.measurable.aemeasurable]
    rfl
  refine ⟨H.measurable.comp hπ.measurable, hπ.quasiMeasurePreserving.ae H.continuous_radial, ?_, ?_, ?_⟩
  · exact hmapc.trans H.radial_law
  · exact hmaps.trans H.spherical_law
  · have hpair : AEMeasurable (fun ω => (conePath α (h ω), sphericalPart (h ω))) (Q.map π) := hc'.prodMk hs'
    have hj : Q.map (fun ω' => (conePath α (h (π ω')), sphericalPart (h (π ω')))) =
        P.map (fun ω => (conePath α (h ω), sphericalPart (h ω))) := by
      rw [← hπ.map_eq, AEMeasurable.map_map_of_aemeasurable hpair hπ.measurable.aemeasurable]
      rfl
    show (fun ω' => conePath α (h (π ω'))) ⟂ᵢ[Q] fun ω' => sphericalPart (h (π ω'))
    rw [indepFun_iff_map_prod_eq_prod_map_map hcπ hsπ, hj, hmapc, hmaps]
    exact (indepFun_iff_map_prod_eq_prod_map_map hc hs.aemeasurable).1 H.indep

/-- `gmc β f` is locally finite, for every `f` (it is a limit, or the junk value `0`). -/
theorem isLocallyFiniteMeasure_gmc (β : ℝ) (f : DistRd d) : IsLocallyFiniteMeasure (gmc β f : Measure (Euc d)) := by
  refine ⟨fun x => ⟨Metric.closedBall 0 ((⌈‖x‖⌉₊ + 1 : ℕ) : ℝ), Metric.closedBall_mem_nhds_of_mem ?_,
    (Voronoi.gmc_closedBall_ne_top β f _).lt_top⟩⟩
  rw [mem_ball_zero_iff]
  push_cast
  linarith [Nat.le_ceil ‖x‖]

theorem sigmaFinite_gmc (β : ℝ) (f : DistRd d) : SigmaFinite (gmc β f : Measure (Euc d)) := by
  have := isLocallyFiniteMeasure_gmc β f
  exact sigmaFinite_of_locallyFinite

theorem sigmaFinite_smul_gmc (β c : ℝ) (f : DistRd d) : SigmaFinite (ENNReal.ofReal c • gmc β f : Measure (Euc d)) := by
  have := sigmaFinite_gmc β f
  exact Poisson.sigmaFinite_ofReal_smul _ c

/-- A measurable `gmc β` gives measurable intensities `c • gmc β`. -/
theorem measurable_smul_gmc {β : ℝ} (hg : Measurable (gmc β : DistRd d → Measure (Euc d))) (c : ℝ≥0∞) :
    Measurable fun f : DistRd d => (c • gmc β f : Measure (Euc d)) :=
  Measure.measurable_of_measurable_coe _ fun _ hs => ((Measure.measurable_coe hs).comp hg).const_mul c

end Spec

end GMCTilings
