import ParameterizedWalk.Walk.LiteralCouplingPath
import ParameterizedWalk.Coupling.Gluing
import ParameterizedWalk.Coupling.TimeChange
import ParameterizedWalk.Frozen.Theorem110Statement
import ParameterizedWalk.Frozen.Theorem18Statement
import ParameterizedWalk.Frozen.Theorem19Statement

/-!
# Theorems 1.8, 1.9, 1.10 for the paper's literal walk on `G_n` (PW-WP3D)

Blueprint W1 Setup 1.4(b), Lemma 2.22, Theorem 1.10, (1.18), W4 Theorem 7.D(c); rulings W10, W15, W19. A coupling with the walk on one
reference graph transfers to the walk on any other reference graph, by gluing along the equality of the laws of the stopped
trajectories (Paper Lemma 2.22), since the supremum in (1.18) is almost surely a measurable function of the stopped trajectory and the
path it is compared with.

* `stoppedSup`: the supremum of (1.18);
* `IsReferenceGraph.exists_coupling_of_coupling`: **the transfer between two reference graphs**. The measures of the events of (1.18) are
  equal, even though the events are only measured by outer measure (ruling W19);
* `exists_literalCoupling`: the transfer from the minimal reference graph to the literal `G_n`;
* `theorem110_literal_of_family`: **Paper Theorem 1.10 for every family of walks on the literal `G_n`**, and `theorem110_literal`, the form
  of the frozen statement;
* `theorem18_literal`, `theorem19_literal`: Paper Theorems 1.8, 1.9 for the literal `G_n` (`UniformWalkConvergence.literal`).

All of them are deductions from the frozen statements of the theorems, independent of how these are proved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk Theorem16

variable {d : ℕ}

/-- The supremum of (1.18): `sup_{t : x_{t ∧ τ} ≠ ∞} ‖X_{t ∧ τ} - c_t‖` for the interpolated position `X` of the trajectory `x`, `τ = τ_U`
its exit time. -/
noncomputable def stoppedSup {V : Type*} (pos : V → Euc d) (U : Set (Euc d)) (x : ℝ≥0 → Option V) (c : ℝ≥0 → Euc d) : ℝ≥0∞ :=
  ⨆ t ∈ {t : ℝ≥0 | x (stopTime t (interpolatedExitTime pos U x)) ≠ none},
    edist (interpolatedPosition pos x (stopTime t (interpolatedExitTime pos U x))) (c t)

/-! ## The event of (1.18) as an event of the stopped trajectory -/

section Event

universe u

variable {L V₁ : Type u} [Countable L] [Countable V₁] {Ω₁ F : Type*} [MeasurableSpace Ω₁] [MeasurableSpace F]
  {U : Set (Euc d)} {W : Set L}

/-- Under a coupling of a walk and `F`, the event of (1.18), with a path `c` of `F` which is a.e. measurable, has the measure of an event of
the stopped trajectory and of `F`. -/
theorem measure_stoppedSup_eq (hU : IsOpen U) {Q₁ : Measure (Ω₁ × F)} {pos₁ : V₁ → Euc d} {e₁ : L → V₁} {traj : Ω₁ → Trajectory V₁}
    (htraj : Measurable traj) (hreg : ∀ᵐ p ∂Q₁, RegularLocal pos₁ U W e₁ (traj p.1)) {c c' : F → PathSpace d}
    (hc : c =ᵐ[Q₁.map Prod.snd] c') (hc' : Measurable c') (a : ℝ≥0∞) :
    Q₁ {p | a ≤ stoppedSup pos₁ U (traj p.1) (c p.2).path} =
      (Q₁.map fun p => (stoppedLocal (e₁ '' W) e₁ (traj p.1), p.2))
        {q | a ≤ stoppedSupOf (pos₁ ∘ e₁) U W q.1 (c' q.2).path} := by
  have hΦ : Measurable fun p : Ω₁ × F => (stoppedLocal (e₁ '' W) e₁ (traj p.1), p.2) :=
    ((measurable_stoppedLocal _ _).comp (htraj.comp measurable_fst)).prodMk measurable_snd
  have hev : Measurable fun f : PathSpace d => (⇑f.path : ℝ≥0 → Euc d) := measurable_coeFn.comp PathSpace.measurable_path
  have hB : MeasurableSet {q : Trajectory L × F | a ≤ stoppedSupOf (pos₁ ∘ e₁) U W q.1 (c' q.2).path} := by
    have hm : Measurable fun q : Trajectory L × F => stoppedSupOf (pos₁ ∘ e₁) U W q.1 (c' q.2).path :=
      (measurable_stoppedSupOf (pos₁ ∘ e₁) hU W).comp (measurable_fst.prodMk (hev.comp (hc'.comp measurable_snd)))
    exact measurableSet_le measurable_const hm
  rw [Measure.map_apply hΦ hB]
  have hsnd : ∀ᵐ p ∂Q₁, c p.2 = c' p.2 := ae_of_ae_map measurable_snd.aemeasurable hc
  refine measure_congr ?_
  filter_upwards [hreg, hsnd] with p hp hp2
  have hval : stoppedSup pos₁ U (traj p.1) (c p.2).path =
      stoppedSupOf (pos₁ ∘ e₁) U W (stoppedLocal (e₁ '' W) e₁ (traj p.1)) (c' p.2).path := by
    rw [hp2]
    exact hp.iSup_stopped_eq_stoppedSupOf hU (c' p.2).path.continuous
  exact propext (by simp only [mem_ofPred_eq, mem_preimage, hval])

end Event

/-! ## Two reference graphs -/

section Transfer

variable {T : OrthogonalTiling d} {U : Set (Euc d)} {μ : Measure (Euc d)}

/-- The pathwise inputs hold almost surely for the walk on a reference graph. -/
theorem IsReferenceGraph.ae_regularLocal_of_walk {V : Type} [Nontrivial V] {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) (hfin : GraphLocallyFinite T) {hmin : H.EnergyMinimizer} {𝓧 : ProcessFamily V}
    (hw : IsReflectedWalk H m hmin 𝓧) (z : closedCellsMeeting T U) :
    ∀ᵐ ω ∂𝓧.P (h.vertex z), RegularLocal (fun a => T.pos (ι a)) U (localCells T U) h.vertex (𝓧.trajectory ω) := by
  have hc : Countable V := h.inj.countable
  obtain ⟨hstart, -⟩ := hw (h.vertex z)
  filter_upwards [ae_isWalkTrajectory hw h.conn (h.adj_finite hfin) (h.vertex z), hstart,
    ae_forall_dyadic_exists_some hw (h.vertex z)] with ω hω hs hdy
  refine ⟨h.vertex_injective, hω.regular, hω.chain, ?_, h.pos_off, fun n k => hdy n k, ⟨z, hs⟩⟩
  rintro v u s t hI ⟨l, hl, rfl⟩
  exact (h.localIso h).jump_mem_range hl (hω.adj _ _ _ _ hI)

/-- The local positions of a reference graph. -/
lemma IsReferenceGraph.pos_comp_vertex {V : Type} {H : ConductanceGraph V} {ι : V → T.V} {m : V → ℝ}
    (h : IsReferenceGraph T U μ H ι m) :
    (fun a => T.pos (ι a)) ∘ h.vertex = fun l : closedCellsMeeting T U => T.pos l :=
  funext fun l => by simp only [Function.comp_apply, h.iota_vertex]

/-- **The transfer of a coupling between two reference graphs** (blueprint W1 Setup 1.4, W4 Theorem 7.D(c): "a coupling transfers by
gluing"). Let `Q₀` be a coupling of the walk on a reference graph and of a law on a standard Borel space `F`. Then the walk on any other
reference graph has a coupling `Q` with the same law on `F`, and the events of (1.18) have the same measure under `Q` and `Q₀`, for every
path `c` of `F` which is a.e. measurable. -/
theorem IsReferenceGraph.exists_coupling_of_coupling {V V' : Type} [Nontrivial V] [Nontrivial V'] {H : ConductanceGraph V} {ι : V → T.V}
    {m : V → ℝ} {H' : ConductanceGraph V'} {ι' : V' → T.V} {m' : V' → ℝ} (h : IsReferenceGraph T U μ H ι m)
    (h' : IsReferenceGraph T U μ H' ι' m') (hfin : GraphLocallyFinite T) (hU : IsOpen U) {hmin : H.EnergyMinimizer}
    {hmin' : H'.EnergyMinimizer} {𝓧 : ProcessFamily V} {𝓧' : ProcessFamily V'} (hw : IsReflectedWalk H m hmin 𝓧)
    (hw' : IsReflectedWalk H' m' hmin' 𝓧') (z : closedCellsMeeting T U) {F : Type*} [MeasurableSpace F] [StandardBorelSpace F]
    [Nonempty F] {Q₀ : Measure (𝓧.Ω × F)} [IsProbabilityMeasure Q₀] (hQ₀ : Q₀.map Prod.fst = 𝓧.P (h.vertex z)) :
    ∃ Q : Measure (𝓧'.Ω × F), IsProbabilityMeasure Q ∧ Q.map Prod.fst = 𝓧'.P (h'.vertex z) ∧ Q.map Prod.snd = Q₀.map Prod.snd ∧
      ∀ c : F → PathSpace d, AEMeasurable c (Q₀.map Prod.snd) → ∀ a : ℝ≥0∞,
        Q {p | a ≤ stoppedSup (fun b => T.pos (ι' b)) U (𝓧'.trajectory p.1) (c p.2).path} =
          Q₀ {p | a ≤ stoppedSup (fun b => T.pos (ι b)) U (𝓧.trajectory p.1) (c p.2).path} := by
  have hcV : Countable V := h.inj.countable
  have hcV' : Countable V' := h'.inj.countable
  have hL : Countable (closedCellsMeeting T U) := h.vertex_injective.countable
  have htr : Measurable 𝓧.trajectory := measurable_trajectory _
  have htr' : Measurable 𝓧'.trajectory := measurable_trajectory _
  have hS : Measurable fun ω => stoppedLocal (h.vertex '' localCells T U) h.vertex (𝓧.trajectory ω) :=
    (measurable_stoppedLocal _ _).comp htr
  have hS' : Measurable fun ω => stoppedLocal (h'.vertex '' localCells T U) h'.vertex (𝓧'.trajectory ω) :=
    (measurable_stoppedLocal _ _).comp htr'
  have hlaw : (𝓧'.P (h'.vertex z)).map (fun ω => stoppedLocal (h'.vertex '' localCells T U) h'.vertex (𝓧'.trajectory ω)) =
      (𝓧.P (h.vertex z)).map fun ω => stoppedLocal (h.vertex '' localCells T U) h.vertex (𝓧.trajectory ω) := by
    have key := h'.map_stoppedLocal_eq h hw' hw z
    rw [ProcessFamily.law, ProcessFamily.law, Measure.map_map (measurable_stoppedLocal _ _) htr',
      Measure.map_map (measurable_stoppedLocal _ _) htr] at key
    exact key
  obtain ⟨Q, hQp, hQf, hQs, hQj⟩ := exists_coupling_transfer (P := 𝓧'.P (h'.vertex z)) (P' := 𝓧.P (h.vertex z)) (Q' := Q₀) hS' hS hQ₀ hlaw
  refine ⟨Q, hQp, hQf, hQs, fun c hc a => ?_⟩
  have hreg₀ : ∀ᵐ p ∂Q₀, RegularLocal (fun b => T.pos (ι b)) U (localCells T U) h.vertex (𝓧.trajectory p.1) := by
    have h1 := h.ae_regularLocal_of_walk hfin hw z
    rw [← hQ₀] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hreg : ∀ᵐ p ∂Q, RegularLocal (fun b => T.pos (ι' b)) U (localCells T U) h'.vertex (𝓧'.trajectory p.1) := by
    have h1 := h'.ae_regularLocal_of_walk hfin hw' z
    rw [← hQf] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hc₁ : c =ᵐ[Q.map Prod.snd] hc.mk c := by
    have hsnd : Q.map Prod.snd = Q₀.map Prod.snd := hQs
    rw [hsnd]
    exact hc.ae_eq_mk
  rw [measure_stoppedSup_eq hU htr' hreg hc₁ hc.measurable_mk a, measure_stoppedSup_eq hU htr hreg₀ hc.ae_eq_mk hc.measurable_mk a,
    h.pos_comp_vertex, h'.pos_comp_vertex]
  exact congrArg (fun ν : Measure (Trajectory (closedCellsMeeting T U) × F) => ν _) hQj

end Transfer

/-! ## The literal walk -/

section Literal

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U : Set (Euc d)} {μ : Measure (Euc d)}

/-- The walk on the paper's literal `G_n` with the rate `π/μ(P_v)` (blueprint Setup 1.4(b), (c) for `H_n = G_n`). This is the walk of
`IsLiteralWalkVersion`, with no continuous version: for Theorem 1.10 the singular set need not be totally disconnected. -/
def IsLiteralWalk (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (μ : Measure (Euc d)) (𝓧 : ProcessFamily T.V) : Prop :=
  ∃ hmin : (toConductanceGraph T hfin).EnergyMinimizer, IsReflectedWalk (toConductanceGraph T hfin) (paramRate T hfin μ) hmin 𝓧

/-- Under `LiteralHypotheses`, the walk on the literal `G_n` exists. -/
theorem LiteralHypotheses.exists_isLiteralWalk (hL : LiteralHypotheses T hfin μ) (U : Set (Euc d)) :
    ∃ 𝓧 : ProcessFamily T.V, IsLiteralWalk T hfin μ 𝓧 := by
  have := hL.nontrivial
  have href := hL.isReferenceGraph U
  obtain ⟨𝓧, hw⟩ := exists_isReflectedWalk_of_summable hL.conn (energyMinimizerOf (toConductanceGraph T hfin) hL.conn)
    href.rate_pos href.summable
  exact ⟨𝓧, _, hw⟩

/-- **The transfer of a coupling to the literal `G_n`.** A coupling of the walk on the minimal reference graph and a law on `F` gives a
coupling of the literal walk and the same law, with the same measures of the events of (1.18). -/
theorem exists_literalCoupling (hU : IsOpen U) (hL : LiteralHypotheses T hfin μ)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) {𝓧 : ProcessFamily (closedCellsMeeting T U)} (hw : IsParamWalk T hfin U μ 𝓧)
    {𝓧' : ProcessFamily T.V} (hw' : IsLiteralWalk T hfin μ 𝓧') (z : closedCellsMeeting T U) {F : Type*} [MeasurableSpace F]
    [StandardBorelSpace F] [Nonempty F] {Q₀ : Measure (𝓧.Ω × F)} [IsProbabilityMeasure Q₀] (hQ₀ : Q₀.map Prod.fst = 𝓧.P z) :
    ∃ Q : Measure (𝓧'.Ω × F), IsProbabilityMeasure Q ∧ Q.map Prod.fst = 𝓧'.P (z : T.V) ∧ Q.map Prod.snd = Q₀.map Prod.snd ∧
      ∀ c : F → PathSpace d, AEMeasurable c (Q₀.map Prod.snd) → ∀ a : ℝ≥0∞,
        Q {p | a ≤ stoppedSup T.pos U (𝓧'.trajectory p.1) (c p.2).path} =
          Q₀ {p | a ≤ stoppedSup (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory p.1) (c p.2).path} := by
  have := hL.nontrivial
  have hnt : Nontrivial (closedCellsMeeting T U) := hw.nontrivial z
  obtain ⟨hmin, hw⟩ := hw
  obtain ⟨hmin', hw'⟩ := hw'
  have href : IsReferenceGraph T U μ (refGraph T hfin U) Subtype.val (refRate T hfin U μ) :=
    isReferenceGraph_refGraph hconn (fun v => hL.mass_pos v) (hL.summable.subtype _)
  have hlit := hL.isReferenceGraph U
  have hez : href.vertex z = z := href.vertex_eq z.2
  have hez' : hlit.vertex z = (z : T.V) := hlit.vertex_eq z.2
  obtain ⟨Q, hQp, hQf, hQs, hQe⟩ := href.exists_coupling_of_coupling hlit hfin hU hw hw' z (Q₀ := Q₀) (by rw [hez]; exact hQ₀)
  rw [hez'] at hQf
  exact ⟨Q, hQp, hQf, hQs, hQe⟩

end Literal

/-! ## The statements -/

/-- **Paper Theorem 1.10 for the literal `G_n`**: the statement of `Theorem110Statement` for the walk on the paper's graph `G_n` with rate
`π/μ(P_v)`, for `μ = λ`, under `LiteralHypotheses` ("`G_n` connected and `μ(P_v) > 0` for all `v`", with `∑ μ(P_v) < ∞`, eventually). -/
def Theorem110LiteralStatement : Prop :=
  ∀ (d : ℕ) (U D : Set (Euc d)), StandingDomains d U D →
  ∀ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D), ShapeCondition G →
  ∀ s, IsStartSelection G U s →
  ∀ A, IsRevuzPCAF D (volume.restrict D) A → HasFullSupport D A →
  (∀ᶠ n in atTop, LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict D)) →
  ∃ (𝓧 : (n : ℕ) → ProcessFamily (G n).V) (Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d)),
    (∀ᶠ n in atTop, IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict D) (𝓧 n)) ∧
    (∀ᶠ n in atTop, ∀ z ∈ U, IsProbabilityMeasure (Q n z) ∧
      (Q n z).map Prod.fst = (𝓧 n).P (s n z : (G n).V) ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) ∧
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z ∈ U,
      Q n z {p | ENNReal.ofReal ε ≤
        ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime (G n).pos U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
          edist (interpolatedPosition (G n).pos ((𝓧 n).trajectory p.1)
              (stopTime t (interpolatedExitTime (G n).pos U ((𝓧 n).trajectory p.1))))
            ((targetPath U D A z p.2).path t)}
        ≤ ENNReal.ofReal η

section Main

variable {U D : Set (Euc d)} {G : ℕ → OrthogonalTiling d} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- **Paper Theorem 1.10 for every walk family on the literal `G_n`.** Stronger than `theorem110_literal`: the walk family on `G_n` is
arbitrary, and the measures of the events of (1.18) are those of `Theorem110Statement`. -/
theorem theorem110_literal_of_family (h : Theorem110Statement) (hS : StandingDomains d U D) (hG : IsTilingSequenceFor G D)
    (hshape : ShapeCondition G) {s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} (hs : IsStartSelection G U s)
    (hA : IsRevuzPCAF D (volume.restrict D) A) (hF : HasFullSupport D A)
    (hL : ∀ᶠ n in atTop, LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict D)) (𝓧' : (n : ℕ) → ProcessFamily (G n).V)
    (hw' : ∀ᶠ n in atTop, IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict D) (𝓧' n)) :
    ∃ Q : (n : ℕ) → Euc d → Measure ((𝓧' n).Ω × BrownianPath d),
      (∀ᶠ n in atTop, ∀ z ∈ U, IsProbabilityMeasure (Q n z) ∧
        (Q n z).map Prod.fst = (𝓧' n).P (s n z : (G n).V) ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) ∧
      ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z ∈ U,
        Q n z {p | ENNReal.ofReal ε ≤
          ⨆ t ∈ {t : ℝ≥0 | (𝓧' n).X (stopTime t (interpolatedExitTime (G n).pos U ((𝓧' n).trajectory p.1))) p.1 ≠ none},
            edist (interpolatedPosition (G n).pos ((𝓧' n).trajectory p.1)
                (stopTime t (interpolatedExitTime (G n).pos U ((𝓧' n).trajectory p.1))))
              ((targetPath U D A z p.2).path t)}
          ≤ ENNReal.ofReal η := by
  obtain ⟨𝓧, Q₀, hw, hm, hb⟩ := h d U D hS G hG hshape s hs A hA hF
  have hUo : IsOpen U := hS.lipschitz.1.1
  have hUc : IsConnected U := ⟨hS.lipschitz.1.2.1, hS.lipschitz.1.2.2⟩
  have hUD : U ⊆ D := subset_closure.trans hS.closure_subset
  have hBor : PolishSpace C(ℝ≥0, Euc d) := (PathSpace.homeomorphContinuousMap (d := d)).symm.isClosedEmbedding.polishSpace
  have key : ∀ n z, ∃ Q' : Measure ((𝓧' n).Ω × BrownianPath d),
      (z ∈ U ∧ IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n) ∧
        LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict D) ∧
        IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict D) (𝓧' n) ∧ IsProbabilityMeasure (Q₀ n z) ∧
        (Q₀ n z).map Prod.fst = (𝓧 n).P (s n z) ∧ (Q₀ n z).map Prod.snd = euclideanWienerLaw d) →
      IsProbabilityMeasure Q' ∧ Q'.map Prod.fst = (𝓧' n).P (s n z : (G n).V) ∧ Q'.map Prod.snd = euclideanWienerLaw d ∧
        ∀ a : ℝ≥0∞, Q' {p | a ≤ stoppedSup (G n).pos U ((𝓧' n).trajectory p.1) (targetPath U D A z p.2).path} =
          Q₀ n z {p | a ≤ stoppedSup (fun v : closedCellsMeeting (G n) U => (G n).pos v) U ((𝓧 n).trajectory p.1)
            (targetPath U D A z p.2).path} := by
    intro n z
    by_cases hgood : z ∈ U ∧ IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n) ∧
        LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict D) ∧
        IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict D) (𝓧' n) ∧ IsProbabilityMeasure (Q₀ n z) ∧
        (Q₀ n z).map Prod.fst = (𝓧 n).P (s n z) ∧ (Q₀ n z).map Prod.snd = euclideanWienerLaw d
    · obtain ⟨hz, hwn, hLn, hwn', hprob, hfst, hsnd⟩ := hgood
      obtain ⟨Q', hQp, hQf, hQs, hQe⟩ := exists_literalCoupling hUo hLn
        (hG.connected_refGraph hS.two_le hUo hUc hUD n) hwn hwn' (s n z) (Q₀ := Q₀ n z) hfst
      refine ⟨Q', fun _ => ⟨hQp, hQf, hQs.trans hsnd, fun a => hQe _ ?_ a⟩⟩
      rw [hsnd]
      exact aemeasurable_targetPath (by have := hS.two_le; omega) hUo hS.isOpen_D hS.bounded_D hA hF (hUD hz)
    · exact ⟨0, fun hc => absurd hc hgood⟩
  choose Q' hQ' using key
  refine ⟨Q', ?_, fun ε hε η hη => ?_⟩
  · filter_upwards [hw, hm, hL, hw'] with n h1 h2 h3 h4 z hz
    obtain ⟨hp, hf, hs', -⟩ := hQ' n z ⟨hz, h1, h3, h4, (h2 z hz).1, (h2 z hz).2.1, (h2 z hz).2.2⟩
    exact ⟨hp, hf, hs'⟩
  · filter_upwards [hw, hm, hL, hw', hb ε hε η hη] with n h1 h2 h3 h4 h5 z hz
    obtain ⟨-, -, -, hmeas⟩ := hQ' n z ⟨hz, h1, h3, h4, (h2 z hz).1, (h2 z hz).2.1, (h2 z hz).2.2⟩
    have heq := hmeas (ENNReal.ofReal ε)
    calc _ = Q' n z {p | ENNReal.ofReal ε ≤ stoppedSup (G n).pos U ((𝓧' n).trajectory p.1) (targetPath U D A z p.2).path} := rfl
      _ = _ := heq
      _ ≤ _ := h5 z hz

/-- A family of processes, used only at levels where no walk is claimed. -/
private noncomputable def literalTrivialFamily (V : Type) : ProcessFamily V where
  Ω := PUnit
  X := fun _ _ => none
  measurable_X := fun _ => measurable_const
  P := fun _ => Measure.dirac PUnit.unit

/-- **Paper Theorem 1.10 for the literal `G_n`** (stretch goal of ruling W15), from the frozen statement of Theorem 1.10. -/
theorem theorem110_literal (h : Theorem110Statement) : Theorem110LiteralStatement := by
  intro d U D hS G hG hshape s hs A hA hF hL
  have hex : ∀ n, ∃ 𝓧 : ProcessFamily (G n).V, LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict D) →
      IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict D) 𝓧 := by
    intro n
    by_cases hLn : LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict D)
    · obtain ⟨𝓧, h𝓧⟩ := hLn.exists_isLiteralWalk U
      exact ⟨𝓧, fun _ => h𝓧⟩
    · exact ⟨literalTrivialFamily _, fun hc => absurd hc hLn⟩
  choose 𝓧 h𝓧 using hex
  have hw' : ∀ᶠ n in atTop, IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict D) (𝓧 n) := hL.mono fun n hn => h𝓧 n hn
  obtain ⟨Q, hQ, hQb⟩ := theorem110_literal_of_family h hS hG hshape hs hA hF hL 𝓧 hw'
  exact ⟨𝓧, Q, hw', hQ, hQb⟩

/-- **Paper Theorem 1.8 for the literal `G_n`** (`UniformWalkConvergence.literal`), from the frozen statement of Theorem 1.8. -/
theorem theorem18_literal (h : Theorem18Statement) {μ : Measure (Euc d)} (hS : StandingDomains d U D) (hμ : IsAdmissible D μ)
    (hG : IsTilingSequenceFor G D) (hfinite : ∀ n, Finite (G n).V)
    (hcase : (d = 2 ∧ μ = volume.restrict D) ∨ (VolumeCondition G ∧ μ = volume.restrict D) ∨ ShapeCondition G)
    {s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} (hs : IsStartSelection G U s) (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    (hL : ∀ᶠ n in atTop, LiteralHypotheses (G n) (hG.locallyFinite n) μ) :
    LiteralWalkConvergence G hG.locallyFinite μ U D A s := by
  have hUo : IsOpen U := hS.lipschitz.1.1
  have hUc : IsConnected U := ⟨hS.lipschitz.1.2.1, hS.lipschitz.1.2.2⟩
  have hUD : U ⊆ D := subset_closure.trans hS.closure_subset
  refine (h d U D hS μ hμ G hG hfinite hcase s hs A hA hF).literal hUo hL
    (Eventually.of_forall (hG.connected_refGraph hS.two_le hUo hUc hUD)) hG.bounded (Eventually.of_forall fun n => ?_)
  have := hfinite n
  exact isTotallyDisconnected_singularSet_of_finite

/-- **Paper Theorem 1.9 for the literal `G_n`** (`UniformWalkConvergence.literal`), from the frozen statement of Theorem 1.9. -/
theorem theorem19_literal (h : Theorem19Statement) (hS : StandingDomains d U D) (hG : IsTilingSequenceFor G D)
    (hcase : d = 2 ∨ (ShapeCondition G ∧ ∀ n, IsTotallyDisconnected (singularSet (G n))))
    {s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} (hs : IsStartSelection G U s) (hA : IsRevuzPCAF D (volume.restrict D) A)
    (hF : HasFullSupport D A) (hL : ∀ᶠ n in atTop, LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict D)) :
    LiteralWalkConvergence G hG.locallyFinite (volume.restrict D) U D A s := by
  have hUo : IsOpen U := hS.lipschitz.1.1
  have hUc : IsConnected U := ⟨hS.lipschitz.1.2.1, hS.lipschitz.1.2.2⟩
  have hUD : U ⊆ D := subset_closure.trans hS.closure_subset
  refine (h d U D hS G hG hcase s hs A hA hF).literal hUo hL
    (Eventually.of_forall (hG.connected_refGraph hS.two_le hUo hUc hUD)) hG.bounded (Eventually.of_forall fun n => ?_)
  rcases hcase with hd | ⟨-, hX⟩
  · exact hG.isTotallyDisconnected_singularSet_of_dim_two hd n
  · exact hX n

end Main

end ParameterizedWalk
