import ParameterizedWalk.Path.PathSpaceTopology
import ParameterizedWalk.Frozen.PathSpaceProkhorovDist
import ParameterizedWalk.Frozen.StoppedPath
import BouRabeeGwynne.StoppedBrownianMeasurable

/-!
# Laws on the path space: couplings, stopping, determination by evaluations (PW-WP4A)

Facts about laws on `C([0,∞), ℝ^d)` used by the assembly of Theorems 1.8–1.10 (blueprint W1 Setup 1.4(h),
W4 Theorem 7.D(b)):

* **coupling ⇒ `d^Pr` bound** (`levyProkhorovEDist_map_le_of_coupling`): if two random elements of a
  pseudo-emetric space are defined on one probability space and `P[ρ(Y, Z) > η] ≤ η`, then the
  Lévy–Prokhorov distance of their laws is at most `η`; for `PathSpace d` also in the form of blueprint
  Setup 1.4(h): `P[sup_t ‖Y_t - Z_t‖ ≥ ε] ≤ η` gives `d^Pr ≤ max(ε, η)`
  (`PathSpace.prokhorovDist_map_le_of_sup_coupling`);
* **stopping is measurable**: `(y, τ) ↦ stopAt y τ` is jointly measurable (`measurable_stopAt`), the exit
  time `pathExitTime U` of an open set is measurable (BRG's `measurable_continuousExitTime`), hence so is
  `stoppedPath U` (`measurable_stoppedPath`);
* **laws are determined by the evaluations**: a measure on `C(ℝ≥0, Euc d)` is determined by its image in
  the product space `ℝ≥0 → Euc d` (`measure_eq_of_map_coeFn_eq`), and a finite measure by its
  finite-dimensional distributions (`measure_eq_of_forall_map_restrict_eq`); the same for `PathSpace d`.
  These are the inputs of the law transfer between versions (ruling W16, packet WP4b).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne

/-! ## Couplings bound the Lévy–Prokhorov distance -/

section Coupling

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [PseudoEMetricSpace E]

/-- One half of `levyProkhorovEDist_map_le_of_coupling`. -/
lemma map_apply_le_map_thickening_add_of_coupling {P : Measure Ω} {Y Z : Ω → E}
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) {η ε : ℝ≥0∞}
    (h : P {ω | η < edist (Y ω) (Z ω)} ≤ η) (hηε : η < ε) (hε : ε < ∞) {B : Set E}
    (hB : MeasurableSet B) :
    P.map Y B ≤ P.map Z (Metric.thickening ε.toReal B) + ε := by
  rw [Measure.map_apply_of_aemeasurable hY hB]
  have hsub : Y ⁻¹' B ⊆
      Z ⁻¹' (Metric.thickening ε.toReal B) ∪ {ω | η < edist (Y ω) (Z ω)} := by
    intro ω hω
    by_cases hle : edist (Y ω) (Z ω) ≤ η
    · left
      change Z ω ∈ Metric.thickening ε.toReal B
      rw [Metric.mem_thickening_iff_infEDist_lt, ENNReal.ofReal_toReal hε.ne]
      calc Metric.infEDist (Z ω) B ≤ edist (Z ω) (Y ω) := Metric.infEDist_le_edist_of_mem hω
        _ = edist (Y ω) (Z ω) := edist_comm _ _
        _ ≤ η := hle
        _ < ε := hηε
    · exact Or.inr (not_le.1 hle)
  calc P (Y ⁻¹' B)
      ≤ P (Z ⁻¹' (Metric.thickening ε.toReal B) ∪ {ω | η < edist (Y ω) (Z ω)}) := measure_mono hsub
    _ ≤ P (Z ⁻¹' (Metric.thickening ε.toReal B)) + P {ω | η < edist (Y ω) (Z ω)} :=
        measure_union_le _ _
    _ ≤ P.map Z (Metric.thickening ε.toReal B) + ε :=
        add_le_add (Measure.le_map_apply hZ _) (h.trans hηε.le)

/-- **A coupling bounds the Lévy–Prokhorov distance.** If `Y, Z` live on one probability space and
`P[ρ(Y, Z) > η] ≤ η` (outer measure; the event need not be measurable), then `d^Pr(law Y, law Z) ≤ η`. -/
theorem levyProkhorovEDist_map_le_of_coupling {P : Measure Ω} {Y Z : Ω → E}
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) {η : ℝ≥0∞}
    (h : P {ω | η < edist (Y ω) (Z ω)} ≤ η) :
    levyProkhorovEDist (P.map Y) (P.map Z) ≤ η := by
  refine levyProkhorovEDist_le_of_forall _ _ η fun ε B hηε hε hB => ⟨?_, ?_⟩
  · exact map_apply_le_map_thickening_add_of_coupling hY hZ h hηε hε hB
  · refine map_apply_le_map_thickening_add_of_coupling hZ hY ?_ hηε hε hB
    simpa only [edist_comm] using h

/-- **A coupling given as a measure on a product space bounds the Lévy–Prokhorov distance**: if `Q` has
marginals `P₁`, `P₂` and `Q[ρ(Y₁, Y₂) > η] ≤ η`, then `d^Pr(P₁.map Y₁, P₂.map Y₂) ≤ η`. -/
theorem levyProkhorovEDist_map_le_of_coupling_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Q : Measure (Ω₁ × Ω₂)}
    (hQ₁ : Q.map Prod.fst = P₁) (hQ₂ : Q.map Prod.snd = P₂) {Y₁ : Ω₁ → E} {Y₂ : Ω₂ → E}
    (h₁ : AEMeasurable Y₁ P₁) (h₂ : AEMeasurable Y₂ P₂) {η : ℝ≥0∞}
    (h : Q {p | η < edist (Y₁ p.1) (Y₂ p.2)} ≤ η) :
    levyProkhorovEDist (P₁.map Y₁) (P₂.map Y₂) ≤ η := by
  subst hQ₁ hQ₂
  have e₁ : (Q.map Prod.fst).map Y₁ = Q.map (fun p => Y₁ p.1) :=
    AEMeasurable.map_map_of_aemeasurable h₁ measurable_fst.aemeasurable
  have e₂ : (Q.map Prod.snd).map Y₂ = Q.map (fun p => Y₂ p.2) :=
    AEMeasurable.map_map_of_aemeasurable h₂ measurable_snd.aemeasurable
  rw [e₁, e₂]
  exact levyProkhorovEDist_map_le_of_coupling (h₁.comp_aemeasurable measurable_fst.aemeasurable)
    (h₂.comp_aemeasurable measurable_snd.aemeasurable) h

/-- Almost surely equal random elements have the same law, so `d^Pr` between their laws is `0`. -/
lemma levyProkhorovEDist_map_eq_zero_of_ae_eq {P : Measure Ω} {Y Z : Ω → E} (h : Y =ᵐ[P] Z) :
    levyProkhorovEDist (P.map Y) (P.map Z) = 0 := by
  rw [Measure.map_congr h, levyProkhorovEDist_self]

end Coupling

namespace PathSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The coupling bound for laws on `C([0,∞), ℝ^d)`: `P[ρ(Y, Z) > η] ≤ η ⇒ d^Pr ≤ η`. -/
theorem prokhorovDist_map_le_of_coupling {P : Measure Ω} {Y Z : Ω → PathSpace d}
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) {η : ℝ≥0∞}
    (h : P {ω | η < edist (Y ω) (Z ω)} ≤ η) :
    prokhorovDist (P.map Y) (P.map Z) ≤ η :=
  levyProkhorovEDist_map_le_of_coupling hY hZ h

/-- **Blueprint Setup 1.4(h).** A coupling with `P[sup_t ‖Y_t - Z_t‖ ≥ ε] ≤ η` gives
`d^Pr ≤ max(ε, η)`, since `ρ ≤ min(1, sup_t ‖· - ·‖)`. -/
theorem prokhorovDist_map_le_of_sup_coupling {P : Measure Ω} {Y Z : Ω → PathSpace d}
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) {ε η : ℝ≥0∞}
    (h : P {ω | ε ≤ ⨆ t : ℝ≥0, edist ((Y ω).path t) ((Z ω).path t)} ≤ η) :
    prokhorovDist (P.map Y) (P.map Z) ≤ max ε η := by
  refine prokhorovDist_map_le_of_coupling hY hZ ((measure_mono fun ω hω => ?_).trans
    (h.trans (le_max_right _ _)))
  have h1 : max ε η < edist (Y ω) (Z ω) := hω
  have h2 := (h1.trans_le (edist_le_min_one_iSup (Y ω) (Z ω))).trans_le (min_le_right _ _)
  exact ((le_max_left ε η).trans h2.le)

/-- **Blueprint Setup 1.4(h), coupling on a product space**: if `Q` has marginals `P₁`, `P₂` and
`Q[sup_t ‖Y₁_t - Y₂_t‖ ≥ ε] ≤ η`, then `d^Pr(P₁.map Y₁, P₂.map Y₂) ≤ max(ε, η)` (the form of W4
Theorem 7.D(b)). -/
theorem prokhorovDist_map_le_of_sup_coupling_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Q : Measure (Ω₁ × Ω₂)}
    (hQ₁ : Q.map Prod.fst = P₁) (hQ₂ : Q.map Prod.snd = P₂) {Y₁ : Ω₁ → PathSpace d}
    {Y₂ : Ω₂ → PathSpace d} (h₁ : AEMeasurable Y₁ P₁) (h₂ : AEMeasurable Y₂ P₂) {ε η : ℝ≥0∞}
    (h : Q {p | ε ≤ ⨆ t : ℝ≥0, edist ((Y₁ p.1).path t) ((Y₂ p.2).path t)} ≤ η) :
    prokhorovDist (P₁.map Y₁) (P₂.map Y₂) ≤ max ε η := by
  refine levyProkhorovEDist_map_le_of_coupling_prod hQ₁ hQ₂ h₁ h₂
    ((measure_mono fun p hp => ?_).trans (h.trans (le_max_right _ _)))
  have h1 : max ε η < edist (Y₁ p.1) (Y₂ p.2) := hp
  have h2 := (h1.trans_le (edist_le_min_one_iSup (Y₁ p.1) (Y₂ p.2))).trans_le (min_le_right _ _)
  exact ((le_max_left ε η).trans h2.le)

/-- The triangle inequality for `d^Pr`. -/
lemma prokhorovDist_triangle (μ ν κ : Measure (PathSpace d)) :
    prokhorovDist μ κ ≤ prokhorovDist μ ν + prokhorovDist ν κ :=
  levyProkhorovEDist_triangle μ ν κ

lemma prokhorovDist_comm (μ ν : Measure (PathSpace d)) : prokhorovDist μ ν = prokhorovDist ν μ :=
  levyProkhorovEDist_comm μ ν

@[simp] lemma prokhorovDist_self (μ : Measure (PathSpace d)) : prokhorovDist μ μ = 0 :=
  levyProkhorovEDist_self μ

end PathSpace

/-! ## Stopping at exit times is measurable -/

section Stopping

variable {d : ℕ}

lemma stopAt_apply (y : C(ℝ≥0, Euc d)) (τ : ℝ≥0∞) (t : ℝ≥0) :
    stopAt y τ t = if τ = ∞ then y t else y (min t τ.toNNReal) := by
  unfold stopAt
  split_ifs <;> rfl

@[simp] lemma stopAt_top (y : C(ℝ≥0, Euc d)) : stopAt y ∞ = y := by
  simp [stopAt]

lemma stopAt_coe_apply (y : C(ℝ≥0, Euc d)) (s t : ℝ≥0) : stopAt y s t = y (min t s) := by
  simp [stopAt_apply]

/-- Before the stopping time the stopped path is the path. -/
lemma stopAt_apply_of_le (y : C(ℝ≥0, Euc d)) {τ : ℝ≥0∞} {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ τ) :
    stopAt y τ t = y t := by
  rw [stopAt_apply]
  split_ifs with hτ
  · rfl
  · congr 1
    refine min_eq_left ?_
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ]
    exact ht

/-- After the stopping time the stopped path is frozen. -/
lemma stopAt_apply_of_ge (y : C(ℝ≥0, Euc d)) {s t : ℝ≥0} (ht : s ≤ t) :
    stopAt y s t = y s := by
  rw [stopAt_coe_apply, min_eq_right ht]

/-- **Stopping is jointly measurable**: `(y, τ) ↦ stopAt y τ` on `C(ℝ≥0, Euc d) × [0, ∞]`. -/
theorem measurable_stopAt :
    Measurable fun p : C(ℝ≥0, Euc d) × ℝ≥0∞ => stopAt p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp_rw [stopAt_apply]
  refine Measurable.ite (measurable_snd (measurableSet_singleton ∞)) ?_ ?_
  · exact (continuous_eval_const t).measurable.comp measurable_fst
  · have hc : Continuous fun q : C(ℝ≥0, Euc d) × ℝ≥0 => q.1 q.2 := continuous_eval
    exact hc.measurable.comp (measurable_fst.prodMk
      (measurable_const.min (ENNReal.measurable_toNNReal.comp measurable_snd)))

/-- Measurability of a stopped random path. -/
theorem measurable_stopAt_comp {α : Type*} [MeasurableSpace α] {Y : α → C(ℝ≥0, Euc d)}
    {τ : α → ℝ≥0∞} (hY : Measurable Y) (hτ : Measurable τ) :
    Measurable fun a => stopAt (Y a) (τ a) :=
  measurable_stopAt.comp (hY.prodMk hτ)

/-- A.e.-measurability of a stopped random path. -/
theorem aemeasurable_stopAt_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y : α → C(ℝ≥0, Euc d)} {τ : α → ℝ≥0∞} (hY : AEMeasurable Y μ) (hτ : AEMeasurable τ μ) :
    AEMeasurable (fun a => stopAt (Y a) (τ a)) μ :=
  measurable_stopAt.comp_aemeasurable (hY.prodMk hτ)

/-- The first exit time of a continuous path from an open set is measurable. -/
theorem measurable_pathExitTime {U : Set (Euc d)} (hU : IsOpen U) :
    Measurable (pathExitTime U : C(ℝ≥0, Euc d) → ℝ≥0∞) :=
  measurable_continuousExitTime hU 0

/-- The path stopped at its first exit from an open set is a measurable function of the path. -/
theorem measurable_stoppedPath {U : Set (Euc d)} (hU : IsOpen U) :
    Measurable (stoppedPath U : C(ℝ≥0, Euc d) → PathSpace d) :=
  PathSpace.measurable_mk.comp (measurable_stopAt_comp measurable_id (measurable_pathExitTime hU))

end Stopping

/-! ## Laws on the path space are determined by the evaluations -/

section Determination

variable {d : ℕ}

/-- The σ-algebra of `C(ℝ≥0, Euc d)` is pulled back from the product σ-algebra of `ℝ≥0 → Euc d`. -/
theorem continuousMap_measurableSpace_eq_comap_coeFn :
    (inferInstance : MeasurableSpace C(ℝ≥0, Euc d)) =
      MeasurableSpace.comap (fun f : C(ℝ≥0, Euc d) => ⇑f) MeasurableSpace.pi := by
  have h : (inferInstance : MeasurableSpace C(ℝ≥0, Euc d)) = borel C(ℝ≥0, Euc d) := rfl
  have hE : (inferInstance : MeasurableSpace (Euc d)) = borel (Euc d) := BorelSpace.measurable_eq
  rw [h, ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp, hE]
  rfl

/-- The coercion `C(ℝ≥0, Euc d) → (ℝ≥0 → Euc d)` is measurable for the product σ-algebra. -/
lemma measurable_coeFn : Measurable (fun f : C(ℝ≥0, Euc d) => ⇑f) :=
  measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable

/-- **A measure on `C(ℝ≥0, Euc d)` is determined by its image in the product space.** -/
theorem measure_eq_of_map_coeFn_eq {μ ν : Measure C(ℝ≥0, Euc d)}
    (h : μ.map (fun f : C(ℝ≥0, Euc d) => ⇑f) = ν.map (fun f : C(ℝ≥0, Euc d) => ⇑f)) : μ = ν := by
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap (fun f : C(ℝ≥0, Euc d) => ⇑f)
      MeasurableSpace.pi] S := by
    rw [← continuousMap_measurableSpace_eq_comap_coeFn]
    exact hS
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS'
  rw [← Measure.map_apply measurable_coeFn hT, ← Measure.map_apply measurable_coeFn hT, h]

/-- **A finite measure on `C(ℝ≥0, Euc d)` is determined by its finite-dimensional distributions.** -/
theorem measure_eq_of_forall_map_restrict_eq {μ ν : Measure C(ℝ≥0, Euc d)} [IsFiniteMeasure μ]
    (h : ∀ J : Finset ℝ≥0, μ.map (fun f : C(ℝ≥0, Euc d) => J.restrict ⇑f) =
      ν.map (fun f : C(ℝ≥0, Euc d) => J.restrict ⇑f)) : μ = ν := by
  refine measure_eq_of_map_coeFn_eq ?_
  set P : (J : Finset ℝ≥0) → Measure ((j : J) → Euc d) :=
    fun J => μ.map (fun f : C(ℝ≥0, Euc d) => J.restrict ⇑f) with hP
  have hμ : IsProjectiveLimit (μ.map (fun f : C(ℝ≥0, Euc d) => ⇑f)) P := by
    intro J
    rw [Measure.map_map (Finset.measurable_restrict J) measurable_coeFn]
    rfl
  have hν : IsProjectiveLimit (ν.map (fun f : C(ℝ≥0, Euc d) => ⇑f)) P := by
    intro J
    rw [Measure.map_map (Finset.measurable_restrict J) measurable_coeFn, hP]
    exact (h J).symm
  have : ∀ J, IsFiniteMeasure (P J) := fun J => by rw [hP]; infer_instance
  exact hμ.unique hν

namespace PathSpace

/-- **A measure on `PathSpace d` is determined by its image in the product space.** -/
theorem measure_eq_of_map_eval_eq {μ ν : Measure (PathSpace d)}
    (h : μ.map (fun f : PathSpace d => ⇑f.path) = ν.map (fun f : PathSpace d => ⇑f.path)) :
    μ = ν := by
  have h' : (μ.map PathSpace.path).map (fun f : C(ℝ≥0, Euc d) => ⇑f) =
      (ν.map PathSpace.path).map (fun f : C(ℝ≥0, Euc d) => ⇑f) := by
    rw [Measure.map_map measurable_coeFn measurable_path,
      Measure.map_map measurable_coeFn measurable_path]
    exact h
  have h'' := measure_eq_of_map_coeFn_eq h'
  have hμ : μ = (μ.map PathSpace.path).map PathSpace.mk := by
    rw [Measure.map_map measurable_mk measurable_path]
    exact Measure.map_id.symm
  have hν : ν = (ν.map PathSpace.path).map PathSpace.mk := by
    rw [Measure.map_map measurable_mk measurable_path]
    exact Measure.map_id.symm
  rw [hμ, hν, h'']

end PathSpace

end Determination

end ParameterizedWalk
