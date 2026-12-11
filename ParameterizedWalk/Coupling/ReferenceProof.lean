import ParameterizedWalk.Coupling.ReferenceInput
import ParameterizedWalk.Coupling.StoppedLocal

/-!
# Paper Lemma 2.22 in the form of the assembly

`Lemma222Input` is proved here from PW-WP3C's `IsReferenceGraph.map_stoppedPath_eq` (continuous versions) and `IsReferenceGraph.map_stoppedLocal_eq` (no continuous version, for Theorem 1.10).

* `isReferenceGraph_refGraph_outer`: the reference graph of `U' ⊇ U` is a reference graph for `U` (blueprint W4, proof of Theorem 7.D(c));
* `sampleOf`, `RegularLocal.denseSample_eq`: `denseSample` is a measurable functional of the stopped trajectory;
* `IsReferenceGraph.ae_regularLocal`, `IsReferenceGraph.map_denseSample`;
* `lemma222Input`.

PW-WP3C's `Walk/Local*.lean` names that clashed with `Joint/SamplingTime.lean`, `Coupling/ChainConvergence.lean` and `Brownian/ContinuousMartingale.lean` were renamed by the orchestrator (`hitT_le_of_mem_image`, `expExitLaw`, `walkStoppedAt`), so this module can be imported next to them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk Theorem16

variable {d : ℕ}

/-- **The reference graph of `U' ⊇ U` is a reference graph for `U`.** -/
theorem isReferenceGraph_refGraph_outer {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U U' : Set (Euc d)} {μ : Measure (Euc d)} (hUU' : U ⊆ U')
    [Nontrivial (closedCellsMeeting T U')] (hconn : (refGraph T hfin U').toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U', 0 < cellMass T μ v)
    (hs : Summable fun v : closedCellsMeeting T U' => cellMass T μ v) :
    IsReferenceGraph T U μ (refGraph T hfin U') Subtype.val (refRate T hfin U' μ) where
  inj := Subtype.val_injective
  covers := fun v hv => ⟨⟨v, closedCellsMeeting_mono T hUU' hv⟩, rfl⟩
  conn := hconn
  c_touch := fun a b hab => by
    classical
    have hsub : cellsMeeting T U ⊆ cellsMeeting T U' := fun v hv => hv.mono (inter_subset_inter_right _ hUU')
    rw [refGraph_c_apply]
    refine ite_eq_left_iff.2 fun hc => absurd ?_ hc
    rcases hab with ha | hb
    · exact Or.inl (hsub ha)
    · exact Or.inr (hsub hb)
  c_sub := fun a b hab => ((refGraph_adj_iff T hfin U' a b).1 hab).2
  rate_pos := refRate_pos hconn hmass
  rate_eq := fun _ _ => rfl
  summable := summable_pi_div_refRate hconn hs

section Functional

variable {L : Type}

open Classical in
/-- `denseSample`, as a functional of the stopped trajectory. -/
noncomputable def sampleOf (pos : L → Euc d) (U : Set (Euc d)) (W : Set L) (ξ : Trajectory L) : ℝ≥0∞ × (ℕ → Euc d) × Euc d :=
  (exitTimeOf pos U W ξ,
    fun i => if ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < exitTimeOf pos U W ξ then
      interpolationLimit pos ξ (TopologicalSpace.denseSeq ℝ≥0 i) else 0,
    posAt pos (ξ 0))

lemma measurable_sampleOf [Countable L] (pos : L → Euc d) {U : Set (Euc d)} (hU : IsOpen U) (W : Set L) :
    Measurable (sampleOf pos U W) := by
  classical
  have hτ := measurable_exitTimeOf pos hU W
  refine hτ.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) ?_)
  · exact Measurable.ite (measurableSet_lt measurable_const hτ) (measurable_interpolationLimit_apply pos _) measurable_const
  · exact (measurable_posAt pos).comp (measurable_pi_apply (0 : ℝ≥0))

/-- `denseSample` is computed from the stopped trajectory. -/
theorem RegularLocal.denseSample_eq {V : Type} {pos : V → Euc d} {U : Set (Euc d)} {W : Set L} {e : L → V} {x : Trajectory V}
    (Hx : RegularLocal pos U W e x) (hU : IsOpen U) (hdense : ∀ i, ∃ y, x (TopologicalSpace.denseSeq ℝ≥0 i) = some y) {l₀ : L} (h0 : x 0 = some (e l₀)) :
    denseSample pos U x = sampleOf (pos ∘ e) U W (stoppedLocal (e '' W) e x) := by
  classical
  have hτ := Hx.exitTimeOf_eq hU
  refine Prod.ext hτ.symm (Prod.ext (funext fun i => ?_) ?_)
  · simp only [denseSample, sampleOf, hτ]
    by_cases hlt : ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < interpolatedExitTime pos U x
    · simp only [hlt, ↓reduceIte]
      obtain ⟨y, hy⟩ := hdense i
      exact (Hx.interpolationLimit_eq (Hx.lt_hitT_of_lt_exit hlt) hy).symm
    · simp only [hlt, ↓reduceIte]
  · change interpolatedPosition pos x 0 = posAt (pos ∘ e) (stoppedLocal (e '' W) e x 0)
    rw [Hx.stoppedLocal_zero h0, posAt_some]
    obtain ⟨w, s, t, hI, hmem⟩ := Hx.regular.hold 0 _ h0
    have hs : s = 0 := le_antisymm hmem.1 zero_le
    subst hs
    rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem, affinePiece_left]
    rfl

end Functional

section Reference

variable {T : OrthogonalTiling d} {U : Set (Euc d)} {μ : Measure (Euc d)} {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}

/-- Almost surely, the walk on a reference graph has the pathwise properties of `RegularLocal`. -/
theorem IsReferenceGraph.ae_regularLocal [Nontrivial V] (h : IsReferenceGraph T U μ H ι m) (hfin : GraphLocallyFinite T) {hmin : H.EnergyMinimizer}
    {𝓧 : ProcessFamily V} (hw : IsReflectedWalk H m hmin 𝓧) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P (h.vertex z), RegularLocal (fun a => T.pos (ι a)) U (localCells T U) h.vertex (𝓧.trajectory ω) ∧
      (∀ i, ∃ y, 𝓧.trajectory ω (TopologicalSpace.denseSeq ℝ≥0 i) = some y) ∧ 𝓧.trajectory ω 0 = some (h.vertex z) := by
  have hc : Countable V := h.inj.countable
  obtain ⟨hstart, hae, -⟩ := hw (h.vertex z)
  have hdense : ∀ᵐ ω ∂𝓧.P (h.vertex z), ∀ i, ∃ y, 𝓧.trajectory ω (TopologicalSpace.denseSeq ℝ≥0 i) = some y :=
    ae_all_iff.2 fun i => (hae _).mono fun ω hω => hω.1
  filter_upwards [ae_isWalkTrajectory hw h.conn (h.adj_finite hfin) (h.vertex z), hstart, ae_forall_dyadic_exists_some hw (h.vertex z), hdense]
    with ω hwalk hs hdy hd
  refine ⟨⟨h.vertex_injective, hwalk.regular, hwalk.chain, ?_, h.pos_off, fun n k => hdy n k, ⟨z, hs⟩⟩, hd, hs⟩
  rintro v u s t hI ⟨l, hl, rfl⟩
  exact (h.localIso h).jump_mem_range hl (hwalk.adj _ _ _ _ hI)

/-- `denseSample` under the walk on a reference graph is the image of the law of the stopped trajectory. -/
theorem IsReferenceGraph.map_denseSample [Nontrivial V] (h : IsReferenceGraph T U μ H ι m) (hfin : GraphLocallyFinite T) (hU : IsOpen U) {hmin : H.EnergyMinimizer}
    {𝓧 : ProcessFamily V} (hw : IsReflectedWalk H m hmin 𝓧) (z : closedCellsMeeting T U) :
    AEMeasurable (fun ω => denseSample (fun a => T.pos (ι a)) U (𝓧.trajectory ω)) (𝓧.P (h.vertex z)) ∧
      (𝓧.P (h.vertex z)).map (fun ω => denseSample (fun a => T.pos (ι a)) U (𝓧.trajectory ω)) =
        ((𝓧.law (h.vertex z)).map (stoppedLocal (h.vertex '' localCells T U) h.vertex)).map
          (sampleOf (fun l : closedCellsMeeting T U => T.pos l) U (localCells T U)) := by
  have hc : Countable V := h.inj.countable
  have hcL : Countable (closedCellsMeeting T U) := h.vertex_injective.countable
  have hposL : (fun a => T.pos (ι a)) ∘ h.vertex = fun l : closedCellsMeeting T U => T.pos l := by
    funext l
    simp only [Function.comp_apply, h.iota_vertex]
  have hF := measurable_sampleOf (fun l : closedCellsMeeting T U => T.pos l) hU (localCells T U)
  have hS : Measurable (stoppedLocal (h.vertex '' localCells T U) h.vertex) := measurable_stoppedLocal _ _
  have hcomp : Measurable fun ω => sampleOf (fun l : closedCellsMeeting T U => T.pos l) U (localCells T U)
      (stoppedLocal (h.vertex '' localCells T U) h.vertex (𝓧.trajectory ω)) := hF.comp (hS.comp 𝓧.measurable_trajectory)
  have hae : (fun ω => denseSample (fun a => T.pos (ι a)) U (𝓧.trajectory ω)) =ᵐ[𝓧.P (h.vertex z)] fun ω =>
      sampleOf (fun l : closedCellsMeeting T U => T.pos l) U (localCells T U)
        (stoppedLocal (h.vertex '' localCells T U) h.vertex (𝓧.trajectory ω)) := by
    filter_upwards [h.ae_regularLocal hfin hw z] with ω ⟨hx, hd, h0⟩
    rw [hx.denseSample_eq hU hd h0, hposL]
  refine ⟨⟨_, hcomp, hae⟩, ?_⟩
  rw [Measure.map_congr hae, ProcessFamily.law, Measure.map_map hS 𝓧.measurable_trajectory, Measure.map_map hF (hS.comp 𝓧.measurable_trajectory)]
  rfl

end Reference

/-- **Paper Lemma 2.22, in the form of the assembly**, from PW-WP3C. -/
theorem lemma222Input : Lemma222Input := by
  intro d T hfin U U' μ hUU' hU hconn hconn' hs hs' 𝓧 𝓧' hw hw' v₀
  have hnt := hw.nontrivial v₀
  have hnt' := hw'.nontrivial (includeCells T hUU' v₀)
  have hr := isReferenceGraph_refGraph (U := U) (hfin := hfin) (μ := μ) hconn hw.cellMass_pos hs
  have hr' := isReferenceGraph_refGraph_outer (U := U) (hfin := hfin) (μ := μ) hUU' hconn' hw'.cellMass_pos hs'
  have hv : hr.vertex v₀ = v₀ := hr.inj (hr.iota_vertex v₀)
  have hv' : hr'.vertex v₀ = includeCells T hUU' v₀ := hr'.inj (hr'.iota_vertex v₀)
  obtain ⟨hmin, hW⟩ := hw
  obtain ⟨hmin', hW'⟩ := hw'
  obtain ⟨h₁, h₂⟩ := hr.map_denseSample hfin hU hW v₀
  obtain ⟨h₁', h₂'⟩ := hr'.map_denseSample hfin hU hW' v₀
  have hlocal := hr.map_stoppedLocal_eq hr' hW hW' v₀
  rw [hv] at h₁ h₂ hlocal
  rw [hv'] at h₁' h₂' hlocal
  refine ⟨h₁, h₁', ?_, fun Y Y' hY hY' => ?_⟩
  · have e₁ : (𝓧.P v₀).map (fun ω => denseSample (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory ω)) = _ := h₂
    have e₂ : (𝓧'.P (includeCells T hUU' v₀)).map (fun ω => denseSample (fun v : closedCellsMeeting T U' => T.pos v) U (𝓧'.trajectory ω)) = _ := h₂'
    rw [e₁, e₂, hlocal]
  · exact hr.map_stoppedPath_eq hr' hfin hU hW hW' (x := v₀) (x' := includeCells T hUU' v₀) rfl v₀.2 hY.interpolates hY'.interpolates

end ParameterizedWalk
