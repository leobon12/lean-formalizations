import ParameterizedWalk.Coupling.OuterDomain
import ParameterizedWalk.Coupling.TimeChange
import ParameterizedWalk.Coupling.Gluing
import ParameterizedWalk.Frozen.Theorem18Statement
import ParameterizedWalk.Frozen.Theorem19Statement
import ParameterizedWalk.Frozen.Theorem110Statement
import ParameterizedWalk.NonVacuity.LebesguePCAF
import ParameterizedWalk.Joint.WindowSequence
import ParameterizedWalk.Glue.RefGraphGeometry

/-!
# Paper Theorem 7.D: Theorems 1.8, 1.9, 1.10 from Theorem 7.1 and Lemma 2.22

Blueprint W4, Theorem 7.D. The transfer from the outer graph to the reference graph of `U` is `Lemma222Input`, proved in `ReferenceProof.lean`.

* `uniformWalkConvergence_of_inputs`: the conclusion (1.16), (1.17) of Theorems 1.8, 1.9, under (S) with (A) or (B) and for totally disconnected singular sets;
* `exists_coupling_refGraph_of_outer`: Paper Theorem 7.D(c), the coupling on the reference graph of `U`;
* `theorem18_of_inputs`, `theorem19_of_inputs`, `theorem110_of_inputs`: the frozen statements.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk

variable {d : ℕ}

/-- A family of processes (only used where no walk is claimed). -/
noncomputable def trivialFamily (V : Type) : ProcessFamily V where
  Ω := PUnit
  X := fun _ _ => none
  measurable_X := fun _ => measurable_const
  P := fun _ => Measure.dirac PUnit.unit

namespace CouplingHypotheses

variable {U Uo D : Set (Euc d)} {μ : Measure (Euc d)} {G : ℕ → OrthogonalTiling d} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

lemma isOpen (hH : CouplingHypotheses U D μ G A) : IsOpen U := hH.domains.lipschitz.1.1

lemma isConnected (hH : CouplingHypotheses U D μ G A) : IsConnected U :=
  ⟨hH.domains.lipschitz.1.2.1, hH.domains.lipschitz.1.2.2⟩

lemma subset (hH : CouplingHypotheses U D μ G A) : U ⊆ D := subset_closure.trans hH.domains.closure_subset

/-- The walk exists eventually, on the reference graph of any domain of the setting. -/
theorem exists_walkFamily (hH : CouplingHypotheses U D μ G A) {W : Set (Euc d)} (hWo : IsOpen W) (hWc : IsConnected W)
    (hWb : Bornology.IsBounded W) (hWD : closure W ⊆ D) :
    ∃ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) W),
      ∀ᶠ n in atTop, IsParamWalk (G n) (hH.tilings.locallyFinite n) W μ (𝓧 n) := by
  classical
  have hev := hH.admissible.eventually_exists_isParamWalk hH.tilings hH.domains.two_le hH.domains.isOpen_D
    hH.domains.bounded_D hWo hWc hWb hWD
  refine ⟨fun n => if h : ∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) W),
      IsParamWalk (G n) (hH.tilings.locallyFinite n) W μ 𝓧 then h.choose else trivialFamily _, ?_⟩
  filter_upwards [hev] with n hn
  simp only [hn, ↓reduceDIte]
  exact hn.choose_spec

end CouplingHypotheses

section Assembly

variable {U Uo D : Set (Euc d)} {μ : Measure (Euc d)} {G : ℕ → OrthogonalTiling d} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- The start of a reflected walk is almost surely a vertex. -/
lemma IsParamWalk.ae_trajectory_zero_ne_none {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {W : Set (Euc d)}
    {𝓧 : ProcessFamily (closedCellsMeeting T W)} (h : IsParamWalk T hfin W μ 𝓧) (v : closedCellsMeeting T W) :
    ∀ᵐ ω ∂𝓧.P v, 𝓧.trajectory ω 0 ≠ none := by
  obtain ⟨hmin, hw⟩ := h
  filter_upwards [(hw v).1] with ω hω
  simp [ProcessFamily.trajectory, hω]

/-- **Coupling ⇒ Prokhorov bound**, the proof of Paper Theorem 7.D(b): a coupling of a walk on the outer graph with `B`, with `Δ` small, bounds `d^Pr` between the law of the stopped version on the outer graph and the law `μ^z`. -/
theorem prokhorovDist_stoppedVersion_le {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T}
    {𝓧 : ProcessFamily (closedCellsMeeting T Uo)} (hU : IsOpen U)
    {v : closedCellsMeeting T Uo} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)} (hv : IsInterpolatedWalkVersion T hfin Uo μ v 𝓧 Y)
    (hconn : (refGraph T hfin Uo).toSimpleGraph.Connected) (hD1 : 1 ≤ d) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) {z : Euc d} (hz : z ∈ D) {Q : Measure (𝓧.Ω × BrownianPath d)}
    (hQ₁ : Q.fst = 𝓧.P v) (hQ₂ : Q.snd = euclideanWienerLaw d) {ε η : ℝ} (hε : 0 < ε) (hεη : 2 * ε < η)
    (hQ : Q {p | ¬ DeltaBound (fun v : closedCellsMeeting T Uo => T.pos v) U (𝓧.trajectory p.1)
      (timeChangedPath D A (startAt z p.2)) ε} ≤ ENNReal.ofReal ε) :
    PathSpace.prokhorovDist ((𝓧.P v).map
      (fun ω => stoppedVersion (fun v : closedCellsMeeting T Uo => T.pos v) U (𝓧.trajectory ω) (Y ω))) (targetLaw U D A z) ≤
      ENNReal.ofReal η := by
  set pos : closedCellsMeeting T Uo → Euc d := fun v => T.pos v with hpos
  have hreg := hv.walk.ae_isRegularTrajectory hconn v
  have hstart := IsParamWalk.ae_trajectory_zero_ne_none hv.walk v
  have hY₁ : AEMeasurable (fun ω => stoppedVersion pos U (𝓧.trajectory ω) (Y ω)) (𝓧.P v) :=
    aemeasurable_stoppedVersion (X := 𝓧.X) hU 𝓧.measurable_X (hreg.and hv.interpolates)
  have hY₂ : AEMeasurable (targetPath U D A z) (euclideanWienerLaw d) :=
    aemeasurable_targetPath hD1 hU hDo hDb hA hF hz
  have hgood : ∀ᵐ p ∂Q, IsRegularTrajectory (𝓧.trajectory p.1) ∧ InterpolatesOn pos (𝓧.trajectory p.1) (Y p.1) ∧
      𝓧.trajectory p.1 0 ≠ none := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (μ := Q)
      (p := fun ω => IsRegularTrajectory (𝓧.trajectory ω) ∧ InterpolatesOn pos (𝓧.trajectory ω) (Y ω) ∧ 𝓧.trajectory ω 0 ≠ none) ?_
    change ∀ᵐ ω ∂Q.fst, _
    rw [hQ₁]
    filter_upwards [hreg, hv.interpolates, hstart] with ω h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have hη : 0 < η := by linarith
  have hbound : Q {p | ENNReal.ofReal η ≤ ⨆ t : ℝ≥0,
      edist ((stoppedVersion pos U (𝓧.trajectory p.1) (Y p.1)).path t) ((targetPath U D A z p.2).path t)} ≤ ENNReal.ofReal η := by
    have hsub : {p : 𝓧.Ω × BrownianPath d | ENNReal.ofReal η ≤ ⨆ t : ℝ≥0,
        edist ((stoppedVersion pos U (𝓧.trajectory p.1) (Y p.1)).path t) ((targetPath U D A z p.2).path t)} ⊆
        {p | ¬ DeltaBound pos U (𝓧.trajectory p.1) (timeChangedPath D A (startAt z p.2)) ε} ∪
        {p | ¬ (IsRegularTrajectory (𝓧.trajectory p.1) ∧ InterpolatesOn pos (𝓧.trajectory p.1) (Y p.1) ∧
          𝓧.trajectory p.1 0 ≠ none)} := by
      intro p hp
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
      obtain ⟨hΔ, h₁, h₂, h₃⟩ := hcon
      have hsup : (⨆ t : ℝ≥0, edist ((stoppedVersion pos U (𝓧.trajectory p.1) (Y p.1)).path t)
          ((targetPath U D A z p.2).path t)) ≤ ENNReal.ofReal (2 * ε) := by
        refine iSup_le fun t => ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (hΔ.dist_stopAt_le h₁ h₂ h₃ t)
      have hlt : ENNReal.ofReal (2 * ε) < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).2 hεη
      exact absurd (hp.trans hsup) (not_le.2 hlt)
    have hnull : Q {p | ¬ (IsRegularTrajectory (𝓧.trajectory p.1) ∧ InterpolatesOn pos (𝓧.trajectory p.1) (Y p.1) ∧
        𝓧.trajectory p.1 0 ≠ none)} = 0 := ae_iff.1 hgood
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε + 0 := by
        rw [hnull]
        gcongr
      _ ≤ ENNReal.ofReal η := by
        rw [add_zero]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmax := PathSpace.prokhorovDist_map_le_of_sup_coupling_prod (ε := ENNReal.ofReal η) (η := ENNReal.ofReal η)
    (Q := Q) hQ₁ hQ₂ hY₁ hY₂ hbound
  simpa [targetLaw] using hmax

/-- **The conclusion (1.16), (1.17)**, from Theorem 7.1 and Lemma 2.22 (Paper Theorem 7.D(b),(c)). -/
theorem uniformWalkConvergence_of_inputs (h71 : Theorem71Statement) (h222 : Lemma222Input)
    (hH : CouplingHypotheses U D μ G A) (hX : ∀ n, IsTotallyDisconnected (singularSet (G n)))
    {s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U} (hs : IsStartSelection G U s) :
    UniformWalkConvergence G hH.tilings.locallyFinite μ U D A s := by
  have hd := hH.domains.two_le
  have hd1 : 1 ≤ d := by omega
  have hDo := hH.domains.isOpen_D
  have hDb := hH.domains.bounded_D
  have hUo := hH.isOpen
  have hUc := hH.isConnected
  have hUb := hH.domains.bounded
  have hUD := hH.domains.closure_subset
  have hG := hH.tilings
  obtain ⟨Uo, hO⟩ := exists_isOuterDomain hDo hUb hUD
  have hOo := hO.isOpen
  have hOc := hO.isConnected hUc
  have hOb := hO.isBounded hUb
  have hOD := hO.closure_subset
  have hconnU : ∀ n, (refGraph (G n) (hG.locallyFinite n) U).toSimpleGraph.Connected := fun n =>
    hG.connected_refGraph hd hUo hUc hH.subset n
  have hconnO : ∀ n, (refGraph (G n) (hG.locallyFinite n) Uo).toSimpleGraph.Connected := fun n =>
    hG.connected_refGraph hd hOo hOc (subset_closure.trans hOD) n
  obtain ⟨𝓧U, h𝓧U⟩ := hH.exists_walkFamily hUo hUc hUb hUD
  obtain ⟨𝓧O, h𝓧O⟩ := hH.exists_walkFamily hOo hOc hOb hOD
  refine ⟨fun z hz => aemeasurable_targetPath hd1 hUo hDo hDb hH.pcaf hH.fullSupport (hH.subset hz), ?_, ?_⟩
  · filter_upwards [h𝓧U] with n hn z _
    exact exists_isInterpolatedWalkVersion ⟨_, hn⟩ (hconnU n) (hG.bounded n) (hX n) (s n z)
  · intro η hη
    have hcoupling := h71 d U Uo D μ G A hH hO s hs 𝓧O h𝓧O (η / 4) (by positivity)
    filter_upwards [hcoupling, h𝓧O] with n hn hnO z hz 𝓧 Y hv
    have hconnU' := hconnU n
    refine ⟨hG.aemeasurable_walkPath hd hUo hUc hH.subset n hv, ?_⟩
    obtain ⟨Q, -, hQ₁, hQ₂, hQ⟩ := hn z hz
    obtain ⟨Y', hY'⟩ := hnO.exists_isInterpolatedWalkVersion (hconnO n) (hG.bounded n) (hX n) (includeCells (G n) hO.subset (s n z))
    obtain ⟨hμD, ⟨δd, Cd, hdec⟩, -⟩ := id hH.admissible
    obtain ⟨-, -, -, hlaw⟩ := h222 d (G n) (hG.locallyFinite n) U Uo μ hO.subset hUo hconnU' (hconnO n)
      (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) U) (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) Uo) 𝓧 (𝓧O n) hv.walk hnO (s n z)
    rw [walkLaw, hlaw Y Y' hv hY']
    exact prokhorovDist_stoppedVersion_le hUo hY' (hconnO n) hd1 hDo hDb hH.pcaf hH.fullSupport (hH.subset hz) hQ₁ hQ₂
      (ε := η / 4) (by positivity) (by linarith) hQ

/-- **Paper Theorem 1.8**, from Theorem 7.1 and Lemma 2.22. -/
theorem theorem18_of_inputs (h71 : Theorem71Statement) (h222 : Lemma222Input) : Theorem18Statement := by
  intro d U D hS μ hμ G hG hfinite hcase s hs A hA hF
  refine uniformWalkConvergence_of_inputs (A := A) h71 h222 ⟨hS, hμ, hG, hA, hF, ?_⟩ ?_ hs
  · rcases hcase with ⟨h2, hL⟩ | ⟨hV, hL⟩ | hshape
    · exact Or.inl ⟨hL, Or.inl h2⟩
    · exact Or.inl ⟨hL, Or.inr (Or.inl ⟨hfinite, hV⟩)⟩
    · exact Or.inr ⟨hfinite, hshape⟩
  · intro n
    have := hfinite n
    exact isTotallyDisconnected_singularSet_of_finite

/-- **Paper Theorem 1.9**, from Theorem 7.1 and Lemma 2.22. -/
theorem theorem19_of_inputs (h71 : Theorem71Statement) (h222 : Lemma222Input) : Theorem19Statement := by
  intro d U D hS G hG hcase s hs A hA hF
  have hμ : IsAdmissible D (volume.restrict D) := isAdmissible_volume_restrict hS.isOpen_D
  refine uniformWalkConvergence_of_inputs (A := A) h71 h222 ⟨hS, hμ, hG, hA, hF, ?_⟩ ?_ hs
  · rcases hcase with h2 | ⟨hshape, -⟩
    · exact Or.inl ⟨rfl, Or.inl h2⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr hshape)⟩
  · rcases hcase with h2 | ⟨-, hX⟩
    · exact fun n => hG.isTotallyDisconnected_singularSet_of_dim_two h2 n
    · exact hX

end Assembly

section TheoremOneTen

variable {U Uo D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- **The supremum in (7.1), from the times before the exit** (blueprint W4 §7, *Path spaces*). Suppose that the interpolated position is within `θ₂` of `c` at the times of a dense sequence before the exit and at time `0`, and that `c` moves by at most
`θ₁` after the exit, along the dense sequence. Then at every time `t` with `X^n_{t ∧ τ^n}` finite, `|X^n_{t ∧ τ^n} - c_t| ≤ θ₂ + θ₁`. At `τ^n` itself one takes the limit from the left, along the holding interval through `τ^n`, or the previous one (Lemma 3.13 of [GS25]). -/
theorem dist_stopped_le_of_dense {V : Type*} {pos : V → Euc d} {x : ℝ≥0 → Option V} (hhold : HasCompleteHoldingIntervals x)
    (hchain : HoldingIntervalsChain x) {c : C(ℝ≥0, Euc d)} {θ₁ θ₂ : ℝ}
    (ha : ∀ i, ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < interpolatedExitTime pos U x →
      dist (interpolatedPosition pos x (TopologicalSpace.denseSeq ℝ≥0 i)) (c (TopologicalSpace.denseSeq ℝ≥0 i)) ≤ θ₂)
    (h0 : dist (interpolatedPosition pos x 0) (c 0) ≤ θ₂)
    (hb : ∀ i, interpolatedExitTime pos U x ≤ ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) →
      dist (c (TopologicalSpace.denseSeq ℝ≥0 i)) (c (interpolatedExitTime pos U x).toNNReal) ≤ θ₁)
    (hθ₁ : 0 ≤ θ₁) {t : ℝ≥0} (ht : x (stopTime t (interpolatedExitTime pos U x)) ≠ none) :
    dist (interpolatedPosition pos x (stopTime t (interpolatedExitTime pos U x))) (c t) ≤ θ₂ + θ₁ := by
  set τ := interpolatedExitTime pos U x with hτ
  have hu := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hstopLt : ∀ q : ℝ≥0, (q : ℝ≥0∞) < τ → stopTime q τ = q := by
    intro q hq
    rw [stopTime]
    by_cases hτtop : τ = ⊤
    · simp [hτtop]
    · simp only [hτtop, ↓reduceIte]
      refine min_eq_left ?_
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτtop]
      exact hq.le
  -- the affine piece of a holding interval, from a dense set of times before the exit
  have hpiece : ∀ {v w : V} {a b : ℝ≥0}, IsHoldingInterval x v w a b → ∀ {l r : ℝ≥0}, a ≤ l → r ≤ b → l < r → (r : ℝ≥0∞) ≤ τ → ∀ q ∈ Icc l r,
      dist (affinePiece (pos v) (pos w) a b q) (c q) ≤ θ₂ := by
    intro v w a b hI l r hal hrb hlr hrτ
    have hclosed : IsClosed {q : ℝ≥0 | dist (affinePiece (pos v) (pos w) a b q) (c q) ≤ θ₂} :=
      isClosed_le ((continuous_affinePiece _ _ _ _).dist c.continuous) continuous_const
    have hdense : Ioo l r ⊆ closure (Ioo l r ∩ range (TopologicalSpace.denseSeq ℝ≥0)) :=
      hu.open_subset_closure_inter isOpen_Ioo
    have hsub : Ioo l r ∩ range (TopologicalSpace.denseSeq ℝ≥0) ⊆ {q : ℝ≥0 | dist (affinePiece (pos v) (pos w) a b q) (c q) ≤ θ₂} := by
      rintro q ⟨⟨hq₁, hq₂⟩, i, rfl⟩
      have hqτ : ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < τ := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hq₂) hrτ
      have hqI : TopologicalSpace.denseSeq ℝ≥0 i ∈ Ico a b := ⟨hal.trans hq₁.le, hq₂.trans_le hrb⟩
      have hi := ha i hqτ
      rwa [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hqI] at hi
    have hIoo : Ioo l r ⊆ {q : ℝ≥0 | dist (affinePiece (pos v) (pos w) a b q) (c q) ≤ θ₂} :=
      hdense.trans (closure_minimal hsub hclosed)
    intro q hq
    refine closure_minimal hIoo hclosed ?_
    rw [closure_Ioo hlr.ne]
    exact hq
  by_cases hτt : (t : ℝ≥0∞) < τ
  · rw [hstopLt t hτt] at ht ⊢
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ht
    obtain ⟨w, a, b, hI, hmem⟩ := hhold t v hv
    obtain ⟨r, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hτt
    have hr₁' : t < r := ENNReal.coe_lt_coe.1 hr₁
    have hbound := hpiece hI hmem.1 (min_le_left b r) (lt_min hmem.2 hr₁')
      ((ENNReal.coe_le_coe.2 (min_le_right b r)).trans hr₂.le) t ⟨le_rfl, (lt_min hmem.2 hr₁').le⟩
    rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem]
    linarith
  · have hτtop : τ ≠ ⊤ := fun hc => hτt (by rw [hc]; exact ENNReal.coe_lt_top)
    set τ' := τ.toNNReal with hτ'
    have hτ'coe : (τ' : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτtop
    have hτ't : τ' ≤ t := by
      rw [← ENNReal.coe_le_coe, hτ'coe]
      exact not_lt.1 hτt
    have hstopGe : ∀ q : ℝ≥0, τ' ≤ q → stopTime q τ = τ' := by
      intro q hq
      rw [stopTime]
      simp only [hτtop, ↓reduceIte]
      exact min_eq_right hq
    rw [hstopGe t hτ't] at ht ⊢
    -- `c` after the exit
    have hafter : dist (c t) (c τ') ≤ θ₁ := by
      have hclosed : IsClosed {q : ℝ≥0 | dist (c q) (c τ') ≤ θ₁} := isClosed_le (c.continuous.dist continuous_const) continuous_const
      have hdense : Ioi τ' ⊆ closure (Ioi τ' ∩ range (TopologicalSpace.denseSeq ℝ≥0)) := hu.open_subset_closure_inter isOpen_Ioi
      have hsub : Ioi τ' ∩ range (TopologicalSpace.denseSeq ℝ≥0) ⊆ {q : ℝ≥0 | dist (c q) (c τ') ≤ θ₁} := by
        rintro q ⟨hq, i, rfl⟩
        refine hb i ?_
        rw [← hτ'coe]
        exact ENNReal.coe_le_coe.2 (le_of_lt hq)
      have hIoi : Ioi τ' ⊆ {q : ℝ≥0 | dist (c q) (c τ') ≤ θ₁} := hdense.trans (closure_minimal hsub hclosed)
      refine closure_minimal hIoi hclosed ?_
      rw [closure_Ioi]
      exact hτ't
    -- the value at the exit
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ht
    obtain ⟨w, a, b, hI, hmem⟩ := hhold τ' v hv
    have hval : dist (interpolatedPosition pos x τ') (c τ') ≤ θ₂ := by
      rcases hmem.1.eq_or_lt with hat | hat
      · -- the exit is at the left end of a holding interval
        subst hat
        rcases eq_or_ne τ' 0 with h00 | h00
        · rw [h00]
          exact h0
        · have hpos : 0 < τ' := pos_iff_ne_zero.2 h00
          obtain ⟨u, s', hI'⟩ := hchain v w τ' b hI hpos
          have hbound := hpiece hI' le_rfl le_rfl hI'.lt hτ'coe.le τ' ⟨hI'.lt.le, le_rfl⟩
          rw [affinePiece_right _ _ hI'.lt] at hbound
          rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem, affinePiece_left]
          exact hbound
      · have hbound := hpiece hI le_rfl hmem.2.le hat hτ'coe.le τ' ⟨hat.le, le_rfl⟩
        rw [interpolatedPosition_eq_interpolation, interpolation_eq_of_mem hI hmem]
        exact hbound
    calc _ ≤ dist (interpolatedPosition pos x τ') (c τ') + dist (c τ') (c t) := dist_triangle _ _ _
      _ ≤ θ₂ + θ₁ := add_le_add hval (by rw [dist_comm]; exact hafter)

/-- **Paper Theorem 7.D(c)**: a coupling on the outer graph is carried over to the reference graph of `U`, by gluing along the stopped walk (Lemma 2.22). -/
theorem exists_coupling_refGraph_of_outer {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T}
    {𝓧 : ProcessFamily (closedCellsMeeting T U)} {𝓧' : ProcessFamily (closedCellsMeeting T Uo)} {v : closedCellsMeeting T U}
    {v' : closedCellsMeeting T Uo}
    (hSam : AEMeasurable (fun ω => denseSample (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory ω)) (𝓧.P v))
    (hSam' : AEMeasurable (fun ω => denseSample (fun v : closedCellsMeeting T Uo => T.pos v) U (𝓧'.trajectory ω)) (𝓧'.P v'))
    (hlaw : (𝓧.P v).map (fun ω => denseSample (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory ω)) =
      (𝓧'.P v').map (fun ω => denseSample (fun v : closedCellsMeeting T Uo => T.pos v) U (𝓧'.trajectory ω)))
    (h𝓧 : IsParamWalk T hfin U μ 𝓧) (h𝓧' : IsParamWalk T hfin Uo μ 𝓧')
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hd1 : 1 ≤ d) (hU : IsOpen U) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) {z : Euc d} (hz : z ∈ D) {Q' : Measure (𝓧'.Ω × BrownianPath d)} [IsProbabilityMeasure Q']
    (hQ'₁ : Q'.fst = 𝓧'.P v') (hQ'₂ : Q'.snd = euclideanWienerLaw d) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hQ' : Q' {p | ¬ DeltaBound (fun v : closedCellsMeeting T Uo => T.pos v) U (𝓧'.trajectory p.1)
      (timeChangedPath D A (startAt z p.2)) ε₀} ≤ ENNReal.ofReal ε₀) :
    ∃ Q : Measure (𝓧.Ω × BrownianPath d), IsProbabilityMeasure Q ∧ Q.map Prod.fst = 𝓧.P v ∧
      Q.map Prod.snd = euclideanWienerLaw d ∧ ∀ ε : ℝ, 3 * ε₀ < ε →
      Q {p | ENNReal.ofReal ε ≤
        ⨆ t ∈ {t : ℝ≥0 | 𝓧.X (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting T U => T.pos v) U
              (𝓧.trajectory p.1))) p.1 ≠ none},
          edist (interpolatedPosition (fun v : closedCellsMeeting T U => T.pos v) (𝓧.trajectory p.1)
              (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting T U => T.pos v) U (𝓧.trajectory p.1))))
            ((targetPath U D A z p.2).path t)} ≤ ENNReal.ofReal ε₀ := by
  classical
  set pos : closedCellsMeeting T U → Euc d := fun v => T.pos v with hpos
  set pos' : closedCellsMeeting T Uo → Euc d := fun v => T.pos v with hpos'
  let u : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  let S : 𝓧.Ω → ℝ≥0∞ × (ℕ → Euc d) × Euc d := hSam.mk _
  let S' : 𝓧'.Ω → ℝ≥0∞ × (ℕ → Euc d) × Euc d := hSam'.mk _
  have hS : Measurable S := hSam.measurable_mk
  have hS' : Measurable S' := hSam'.measurable_mk
  have hSlaw : (𝓧.P v).map S = (𝓧'.P v').map S' := by
    rw [← Measure.map_congr hSam.ae_eq_mk, ← Measure.map_congr hSam'.ae_eq_mk]
    exact hlaw
  obtain ⟨Q, hQprob, hQ₁, hQ₂, hQj⟩ := exists_coupling_transfer (F := BrownianPath d) hS hS' hQ'₁ hSlaw
  rw [hQ'₂] at hQ₂
  have hT := aemeasurable_targetPath hd1 hU hDo hDb hA hF hz
  let T' : BrownianPath d → PathSpace d := hT.mk _
  have hT'm : Measurable T' := hT.measurable_mk
  have hevalJoint : Measurable fun p : BrownianPath d × ℝ≥0 => (T' p.1).path p.2 := by
    have hc : Continuous fun q : C(ℝ≥0, Euc d) × ℝ≥0 => q.1 q.2 := continuous_eval
    exact hc.measurable.comp ((PathSpace.measurable_path.comp (hT'm.comp measurable_fst)).prodMk measurable_snd)
  -- the measurable bad event in the sample space
  let B : Set ((ℝ≥0∞ × (ℕ → Euc d) × Euc d) × BrownianPath d) :=
    (⋃ i, {q | ((u i : ℝ≥0) : ℝ≥0∞) < q.1.1 ∧ 2 * ε₀ < dist (q.1.2.1 i) ((T' q.2).path (u i))}) ∪
    {q | 2 * ε₀ < dist q.1.2.2 ((T' q.2).path 0)} ∪
    ⋃ i, {q | q.1.1 ≤ ((u i : ℝ≥0) : ℝ≥0∞) ∧ ε₀ < dist ((T' q.2).path (u i)) ((T' q.2).path q.1.1.toNNReal)}
  have hB : MeasurableSet B := by
    have hfst₁ : Measurable fun q : (ℝ≥0∞ × (ℕ → Euc d) × Euc d) × BrownianPath d => q.1.1 := measurable_fst.comp measurable_fst
    have hval : ∀ i, Measurable fun q : (ℝ≥0∞ × (ℕ → Euc d) × Euc d) × BrownianPath d => q.1.2.1 i := fun i =>
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hzero : Measurable fun q : (ℝ≥0∞ × (ℕ → Euc d) × Euc d) × BrownianPath d => q.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hev : ∀ t : ℝ≥0, Measurable fun q : (ℝ≥0∞ × (ℕ → Euc d) × Euc d) × BrownianPath d => (T' q.2).path t := fun t =>
      (PathSpace.measurable_eval t).comp (hT'm.comp measurable_snd)
    have hevτ : Measurable fun q : (ℝ≥0∞ × (ℕ → Euc d) × Euc d) × BrownianPath d => (T' q.2).path q.1.1.toNNReal :=
      hevalJoint.comp (measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp hfst₁))
    refine ((MeasurableSet.iUnion fun i => ?_).union ?_).union (MeasurableSet.iUnion fun i => ?_)
    · exact (measurableSet_lt measurable_const hfst₁).inter (measurableSet_lt measurable_const ((hval i).dist (hev _)))
    · exact measurableSet_lt measurable_const (hzero.dist (hev _))
    · exact (measurableSet_le hfst₁ measurable_const).inter (measurableSet_lt measurable_const ((hev _).dist hevτ))
  have hΦ : Measurable fun p : 𝓧.Ω × BrownianPath d => (S p.1, p.2) := (hS.comp measurable_fst).prodMk measurable_snd
  have hΦ' : Measurable fun p : 𝓧'.Ω × BrownianPath d => (S' p.1, p.2) := (hS'.comp measurable_fst).prodMk measurable_snd
  have hT'ae : ∀ᵐ f ∂euclideanWienerLaw d, targetPath U D A z f = T' f := hT.ae_eq_mk
  -- the times of the dense sequence are vertex times
  have hdenseAe : ∀ {W : Set (Euc d)} {𝓨 : ProcessFamily (closedCellsMeeting T W)}, IsParamWalk T hfin W μ 𝓨 → ∀ w₀,
      ∀ᵐ ω ∂𝓨.P w₀, ∀ i, ∃ y, 𝓨.trajectory ω (u i) = some y := by
    intro W 𝓨 h𝓨 w₀
    obtain ⟨hmin, hw⟩ := h𝓨
    obtain ⟨-, hae, -⟩ := hw w₀
    exact ae_all_iff.2 fun i => (hae (u i)).mono fun ω hω => hω.1
  have hstartAe : ∀ {W : Set (Euc d)} {𝓨 : ProcessFamily (closedCellsMeeting T W)}, IsParamWalk T hfin W μ 𝓨 → ∀ w₀,
      ∀ᵐ ω ∂𝓨.P w₀, 𝓨.trajectory ω 0 = some w₀ := by
    intro W 𝓨 h𝓨 w₀
    obtain ⟨hmin, hw⟩ := h𝓨
    exact (hw w₀).1
  -- on the outer graph
  have hQ'B : Q' ((fun p => (S' p.1, p.2)) ⁻¹' B) ≤ ENNReal.ofReal ε₀ := by
    have hae : ∀ᵐ p ∂Q', hSam'.mk _ p.1 = denseSample pos' U (𝓧'.trajectory p.1) ∧ targetPath U D A z p.2 = T' p.2 ∧
        (∀ i, ∃ y, 𝓧'.trajectory p.1 (u i) = some y) ∧ 𝓧'.trajectory p.1 0 = some v' := by
      have h₁ : ∀ᵐ p ∂Q', hSam'.mk _ p.1 = denseSample pos' U (𝓧'.trajectory p.1) ∧ (∀ i, ∃ y, 𝓧'.trajectory p.1 (u i) = some y) ∧
          𝓧'.trajectory p.1 0 = some v' := by
        refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (μ := Q')
          (p := fun ω => hSam'.mk _ ω = denseSample pos' U (𝓧'.trajectory ω) ∧ (∀ i, ∃ y, 𝓧'.trajectory ω (u i) = some y) ∧ 𝓧'.trajectory ω 0 = some v') ?_
        change ∀ᵐ ω ∂Q'.fst, _
        rw [hQ'₁]
        filter_upwards [hSam'.ae_eq_mk, hdenseAe h𝓧' v', hstartAe h𝓧' v'] with ω h₁ h₂ h₃ using ⟨h₁.symm, h₂, h₃⟩
      have h₂ : ∀ᵐ p ∂Q', targetPath U D A z p.2 = T' p.2 := by
        refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (μ := Q')
          (p := fun f => targetPath U D A z f = T' f) ?_
        change ∀ᵐ f ∂Q'.snd, _
        rw [hQ'₂]
        exact hT'ae
      filter_upwards [h₁, h₂] with p hp hp' using ⟨hp.1, hp', hp.2⟩
    refine le_trans (measure_mono_ae ?_) hQ'
    filter_upwards [hae] with p hp hpB
    obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
    intro hΔ
    have hSval : S' p.1 = denseSample pos' U (𝓧'.trajectory p.1) := hp₁
    set τ := interpolatedExitTime pos' U (𝓧'.trajectory p.1) with hτ
    have hτcoe : ((τ.toNNReal : ℝ≥0) : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hΔ.exit_ne_top
    have hT'p : ∀ t, (T' p.2).path t = (stoppedPath U (timeChangedPath D A (startAt z p.2))).path t := fun t => by
      rw [← hp₂]
      rfl
    have hstopLt : ∀ q : ℝ≥0, (q : ℝ≥0∞) < τ → stopTime q τ = q := by
      intro q hq
      rw [stopTime]
      simp only [hΔ.exit_ne_top, hτ, ↓reduceIte]
      refine min_eq_left ?_
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hΔ.exit_ne_top]
      exact hq.le
    have hmemB : (S' p.1, p.2) ∈ B := hpB
    rcases hmemB with (hB₁ | hB₂) | hB₃
    · obtain ⟨i, hi₁, hi₂⟩ := mem_iUnion.1 hB₁
      have hτ₁ : ((u i : ℝ≥0) : ℝ≥0∞) < τ := by rw [hSval] at hi₁; exact hi₁
      have hbound := hΔ.dist_stopped_le (u i) (by
        rw [← hτ, hstopLt _ hτ₁]
        obtain ⟨y, hy⟩ := hp₃ i
        simp [hy])
      rw [← hτ, hstopLt _ hτ₁] at hbound
      have hi₂' : 2 * ε₀ < dist ((S' p.1).2.1 i) ((T' p.2).path (u i)) := hi₂
      rw [hSval, hT'p] at hi₂'
      have hval : (denseSample pos' U (𝓧'.trajectory p.1)).2.1 i = interpolatedPosition pos' (𝓧'.trajectory p.1) (u i) := by
        have hτ₁' : ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < τ := hτ₁
        simp only [denseSample, ← hτ, hτ₁', ↓reduceIte]
        rfl
      rw [hval] at hi₂'
      exact absurd hbound (not_le.2 hi₂')
    · have hstop0 : stopTime 0 τ = 0 := by
        rw [stopTime]
        simp only [hΔ.exit_ne_top, hτ, ↓reduceIte]
        exact min_eq_left zero_le
      have hbound := hΔ.dist_stopped_le 0 (by
        rw [← hτ, hstop0]
        simp [hp₄])
      rw [← hτ, hstop0] at hbound
      have hB₂' : 2 * ε₀ < dist (S' p.1).2.2 ((T' p.2).path 0) := hB₂
      rw [hSval, hT'p] at hB₂'
      exact absurd hbound (not_le.2 hB₂')
    · obtain ⟨i, hi₁, hi₂⟩ := mem_iUnion.1 hB₃
      have hτ₁ : τ ≤ ((u i : ℝ≥0) : ℝ≥0∞) := by rw [hSval] at hi₁; exact hi₁
      have hi₂' : ε₀ < dist ((T' p.2).path (u i)) ((T' p.2).path (S' p.1).1.toNNReal) := hi₂
      have hτval : (S' p.1).1 = τ := by rw [hSval]; rfl
      rw [hτval, hT'p, hT'p, hΔ.stoppedPath_apply, hΔ.stoppedPath_apply] at hi₂'
      set q := τ.toNNReal with hq
      set p₀ := (pathExitTime U (timeChangedPath D A (startAt z p.2))).toNNReal with hp₀
      have hqu : q ≤ u i := by
        rw [← ENNReal.coe_le_coe, hτcoe]
        exact hτ₁
      have hmem₁ : min (u i) p₀ ∈ Icc (min q p₀) (max q p₀) :=
        ⟨le_min ((min_le_left _ _).trans hqu) (min_le_right _ _), (min_le_right _ _).trans (le_max_right _ _)⟩
      have hmem₂ : min q p₀ ∈ Icc (min q p₀) (max q p₀) := ⟨le_rfl, (min_le_left _ _).trans (le_max_left _ _)⟩
      exact absurd (hΔ.osc _ _ hmem₁ hmem₂) (not_le.2 hi₂')
  have hQB : Q ((fun p => (S p.1, p.2)) ⁻¹' B) ≤ ENNReal.ofReal ε₀ := by
    rw [← Measure.map_apply hΦ hB, hQj, Measure.map_apply hΦ' hB]
    exact hQ'B
  refine ⟨Q, hQprob, hQ₁, hQ₂, fun ε hε => ?_⟩
  have hae : ∀ᵐ p ∂Q, hSam.mk _ p.1 = denseSample pos U (𝓧.trajectory p.1) ∧ targetPath U D A z p.2 = T' p.2 ∧
      IsWalkTrajectory (refGraph T hfin U) (𝓧.trajectory p.1) ∧ (∀ i, ∃ y, 𝓧.trajectory p.1 (u i) = some y) := by
    have h₁ : ∀ᵐ p ∂Q, hSam.mk _ p.1 = denseSample pos U (𝓧.trajectory p.1) ∧ IsWalkTrajectory (refGraph T hfin U) (𝓧.trajectory p.1) ∧
        (∀ i, ∃ y, 𝓧.trajectory p.1 (u i) = some y) := by
      refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (μ := Q)
        (p := fun ω => hSam.mk _ ω = denseSample pos U (𝓧.trajectory ω) ∧ IsWalkTrajectory (refGraph T hfin U) (𝓧.trajectory ω) ∧
          (∀ i, ∃ y, 𝓧.trajectory ω (u i) = some y)) ?_
      change ∀ᵐ ω ∂Q.fst, _
      rw [hQ₁]
      filter_upwards [hSam.ae_eq_mk, h𝓧.ae_isWalkTrajectory hconn v, hdenseAe h𝓧 v] with ω h₁ h₂ h₃ using ⟨h₁.symm, h₂, h₃⟩
    have h₂ : ∀ᵐ p ∂Q, targetPath U D A z p.2 = T' p.2 := by
      refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (μ := Q)
        (p := fun f => targetPath U D A z f = T' f) ?_
      change ∀ᵐ f ∂Q.snd, _
      rw [hQ₂]
      exact hT'ae
    filter_upwards [h₁, h₂] with p hp hp' using ⟨hp.1, hp', hp.2⟩
  refine le_trans (measure_mono_ae ?_) hQB
  filter_upwards [hae] with p hp hpE
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := hp
  by_contra hpB
  have hSval : S p.1 = denseSample pos U (𝓧.trajectory p.1) := hp₁
  set τ := interpolatedExitTime pos U (𝓧.trajectory p.1) with hτ
  have hτval : (S p.1).1 = τ := by rw [hSval]; rfl
  have hc : ∀ t, (T' p.2).path t = (targetPath U D A z p.2).path t := fun t => by rw [hp₂]
  have hnotB : (S p.1, p.2) ∉ B := hpB
  have hprop₁ : ∀ i, ((u i : ℝ≥0) : ℝ≥0∞) < τ →
      dist (interpolatedPosition pos (𝓧.trajectory p.1) (u i)) ((targetPath U D A z p.2).path (u i)) ≤ 2 * ε₀ := by
    intro i hi
    by_contra hcon
    refine hnotB (Or.inl (Or.inl (mem_iUnion.2 ⟨i, ?_, ?_⟩)))
    · change ((u i : ℝ≥0) : ℝ≥0∞) < (S p.1).1
      rw [hτval]
      exact hi
    · change 2 * ε₀ < dist ((S p.1).2.1 i) ((T' p.2).path (u i))
      have hval : (S p.1).2.1 i = interpolatedPosition pos (𝓧.trajectory p.1) (u i) := by
        rw [hSval]
        have hi' : ((TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0) : ℝ≥0∞) < τ := hi
        simp only [denseSample, ← hτ, hi', ↓reduceIte]
        rfl
      rw [hval, hc]
      exact not_le.1 hcon
  have hprop₀ : dist (interpolatedPosition pos (𝓧.trajectory p.1) 0) ((targetPath U D A z p.2).path 0) ≤ 2 * ε₀ := by
    by_contra hcon
    refine hnotB (Or.inl (Or.inr ?_))
    change 2 * ε₀ < dist (S p.1).2.2 ((T' p.2).path 0)
    rw [hSval, hc]
    exact not_le.1 hcon
  have hprop₂ : ∀ i, τ ≤ ((u i : ℝ≥0) : ℝ≥0∞) →
      dist ((targetPath U D A z p.2).path (u i)) ((targetPath U D A z p.2).path τ.toNNReal) ≤ ε₀ := by
    intro i hi
    by_contra hcon
    refine hnotB (Or.inr (mem_iUnion.2 ⟨i, ?_, ?_⟩))
    · change (S p.1).1 ≤ ((u i : ℝ≥0) : ℝ≥0∞)
      rw [hτval]
      exact hi
    · change ε₀ < dist ((T' p.2).path (u i)) ((T' p.2).path (S p.1).1.toNNReal)
      rw [hτval, hc, hc]
      exact not_le.1 hcon
  have hbound : ∀ t : ℝ≥0, 𝓧.X (stopTime t τ) p.1 ≠ none →
      dist (interpolatedPosition pos (𝓧.trajectory p.1) (stopTime t τ)) ((targetPath U D A z p.2).path t) ≤ 2 * ε₀ + ε₀ := fun t ht =>
    dist_stopped_le_of_dense hp₃.regular.hold hp₃.chain hprop₁ hprop₀ hprop₂ hε₀ ht
  have hε₃ : ENNReal.ofReal (2 * ε₀ + ε₀) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  refine absurd hpE (not_le.2 (lt_of_le_of_lt ?_ hε₃))
  refine iSup₂_le fun t ht => ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hbound t ht)

/-- **Paper Theorem 1.10**, from Theorem 7.1 and Lemma 2.22 (Paper Theorem 7.D(a),(c)). -/
theorem theorem110_of_inputs (h71 : Theorem71Statement) (h222 : Lemma222Input) : Theorem110Statement := by
  classical
  intro d U D hS G hG hshape s hs A hA hF
  have hμ : IsAdmissible D (volume.restrict D) := isAdmissible_volume_restrict hS.isOpen_D
  have hH : CouplingHypotheses U D (volume.restrict D) G A := ⟨hS, hμ, hG, hA, hF, Or.inl ⟨rfl, Or.inr (Or.inr hshape)⟩⟩
  have hd := hS.two_le
  have hd1 : 1 ≤ d := by omega
  have hDo := hS.isOpen_D
  have hDb := hS.bounded_D
  have hUo := hH.isOpen
  have hUc := hH.isConnected
  have hUb := hS.bounded
  have hUD := hS.closure_subset
  obtain ⟨hμD, ⟨δd, Cd, hdec⟩, -⟩ := id hμ
  obtain ⟨Uo, hO⟩ := exists_isOuterDomain hDo hUb hUD
  have hOo := hO.isOpen
  have hOc := hO.isConnected hUc
  have hOb := hO.isBounded hUb
  have hOD := hO.closure_subset
  have hconnU : ∀ n, (refGraph (G n) (hG.locallyFinite n) U).toSimpleGraph.Connected := fun n =>
    hG.connected_refGraph hd hUo hUc hH.subset n
  have hconnO : ∀ n, (refGraph (G n) (hG.locallyFinite n) Uo).toSimpleGraph.Connected := fun n =>
    hG.connected_refGraph hd hOo hOc (subset_closure.trans hOD) n
  obtain ⟨𝓧U, h𝓧U⟩ := hH.exists_walkFamily hUo hUc hUb hUD
  obtain ⟨𝓧O, h𝓧O⟩ := hH.exists_walkFamily hOo hOc hOb hOD
  -- the property of a coupling at level `n`, for the accuracy `1 / (j + 1)`
  let Good : (j n : ℕ) → (z : Euc d) → Measure ((𝓧U n).Ω × BrownianPath d) → Prop := fun j n z Q =>
    IsProbabilityMeasure Q ∧ Q.map Prod.fst = (𝓧U n).P (s n z) ∧ Q.map Prod.snd = euclideanWienerLaw d ∧
      ∀ ε : ℝ, 3 * (1 / ((j : ℝ) + 1)) < ε →
      Q {p | ENNReal.ofReal ε ≤
        ⨆ t ∈ {t : ℝ≥0 | (𝓧U n).X (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) U => (G n).pos v) U
              ((𝓧U n).trajectory p.1))) p.1 ≠ none},
          edist (interpolatedPosition (fun v : closedCellsMeeting (G n) U => (G n).pos v) ((𝓧U n).trajectory p.1)
              (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) U => (G n).pos v) U ((𝓧U n).trajectory p.1))))
            ((targetPath U D A z p.2).path t)} ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1))
  have hstep : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ z ∈ U, ∃ Q, Good j n z Q := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [h71 d U Uo D (volume.restrict D) G A hH hO s hs 𝓧O h𝓧O (1 / ((j : ℝ) + 1)) hpos, h𝓧O, h𝓧U] with n hn hnO hnU z hz
    obtain ⟨Q', hQ'p, hQ'₁, hQ'₂, hQ'⟩ := hn z hz
    obtain ⟨h₁, h₂, h₃, -⟩ := h222 d (G n) (hG.locallyFinite n) U Uo (volume.restrict D) hO.subset hUo (hconnU n) (hconnO n)
      (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) U) (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) Uo) (𝓧U n) (𝓧O n) hnU hnO (s n z)
    obtain ⟨Q, hQ⟩ := exists_coupling_refGraph_of_outer h₁ h₂ h₃ hnU hnO (hconnU n) hd1 hUo hDo hDb hA hF
      (hH.subset hz) hQ'₁ hQ'₂ hpos.le hQ'
    exact ⟨Q, hQ⟩
  obtain ⟨J, hJ, hJev⟩ := exists_tendsto_atTop_eventually hstep
  refine ⟨𝓧U, fun n z => if h : ∃ Q, Good (J n) n z Q then h.choose else 0, h𝓧U, ?_, ?_⟩
  · filter_upwards [hJev] with n hn z hz
    have hex := hn z hz
    simp only [hex, ↓reduceDIte]
    exact ⟨hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.1⟩
  · intro ε hε η hη
    have hsmall : ∀ᶠ n in atTop, 3 * (1 / ((J n : ℝ) + 1)) < ε ∧ 1 / ((J n : ℝ) + 1) ≤ η := by
      have hlim : Tendsto (fun n => 1 / ((J n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hJ
      filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity)),
        hlim.eventually (gt_mem_nhds hη)] with n h₁ h₂
      exact ⟨by linarith, h₂.le⟩
    filter_upwards [hJev, hsmall] with n hn hsm z hz
    have hex := hn z hz
    simp only [hex, ↓reduceDIte]
    exact (hex.choose_spec.2.2.2 ε hsm.1).trans (ENNReal.ofReal_le_ofReal hsm.2)

end TheoremOneTen

end ParameterizedWalk
