import ParameterizedWalk.Coupling.GoodEvent
import ParameterizedWalk.Coupling.ProkhorovCoupling
import ParameterizedWalk.Coupling.Gluing

/-!
# One coupling of the proof of Paper Theorem 7.1

Blueprint W4, proof of Theorem 7.1, *Coupling*: at one level `n` and one start `z`, Strassen's theorem and the gluing give a coupling of the walk and `B`, under which `(𝒴^{n,z}, 𝒴^z)` has the coupling of the laws;
and the union bound over the events `G₀`, `G₁`, `G₂`, `G₃` gives `P[Δ > ε] ≤ 5ε₀`.

* `exists_coupling_of_bounds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open Classical

open BouRabeeGwynne

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

instance instPolishSpaceBrownianPath : PolishSpace C(ℝ≥0, Euc d) :=
  (PathSpace.homeomorphContinuousMap (d := d)).symm.isClosedEmbedding.polishSpace

lemma measurable_walkChainTuple {V : Type} [Countable V] (pos : V → Euc d) (A₀ : Set V) (active : V → Prop) (S : V → Set V) (δ : ℝ≥0) (m : ℕ) :
    Measurable (walkChainTuple pos A₀ active S δ m) := by
  refine measurable_chainCons.comp ((measurable_walkVal pos A₀ δ).prodMk ?_)
  exact (measurable_stepTuple (measurable_walkGridVal pos active S δ) (measurable_walkGridShift active S δ) m).comp
    (measurable_walkShift A₀ δ)

lemma measurable_bmChainTuple {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : ∀ t, Measurable fun f => A f t) {W : Set (Euc d)} (hW : IsOpen W) (h ρ : ℝ)
    (𝔊 : Set (Euc d)) (m : ℕ) : Measurable (bmChainTuple A W h ρ 𝔊 m) := by
  refine measurable_chainCons.comp ((measurable_ballVal hA hW).prodMk ?_)
  exact (measurable_stepTuple (measurable_gridVal hA h ρ 𝔊) (measurable_gridShift h ρ 𝔊) m).comp (measurable_ballShift hW)

lemma measurable_chainVariable_const (h : ℝ) (γ : Euc d) {S : Set (Euc d)} (hS : MeasurableSet S) (x : Euc d) (m : ℕ) :
    Measurable (chainVariable (m := m) h γ S x) :=
  Measurable.comp (g := fun p : Euc d × (Fin (m + 2) → ChainState d) => chainVariable h γ S p.1 p.2)
    (f := fun y => (x, y)) (measurable_chainVariable h γ hS) (measurable_const.prodMk measurable_id)

section Step

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {Uo U D : Set (Euc d)} {μ : Measure (Euc d)}
  {A : BrownianPath d → ℝ≥0 → ℝ≥0} {𝓧 : ProcessFamily (closedCellsMeeting T Uo)}

/-- **One coupling of Paper Theorem 7.1.** At one level and one start, from the bounds on `d^Pr(𝒴^{n,z}, 𝒴^z)` and on the probabilities of the four bad events. -/
theorem exists_coupling_of_bounds (h𝓧 : IsParamWalk T hfin Uo μ 𝓧) (hconn : (refGraph T hfin Uo).toSimpleGraph.Connected)
    {v₀ : closedCellsMeeting T Uo} {h ρ r ε a η ε₀ : ℝ} {δ : ℝ≥0} {𝔊 : Set (Euc d)} {z : Euc d} {m : ℕ} (hd : 0 < d) (hd1 : 1 ≤ d) (hh : 0 < h)
    (hρ : ρ = gridRadius d h) (hUo : IsOpen U) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hzU : z ∈ U) (hUD : U ⊆ D)
    (hgrid : ∀ ω ∈ range (gridPoint (d := d) h), (∃ u ∈ U, ‖ω - u‖ < 12 * ρ) → ω ∈ 𝔊)
    (hball : ∀ c ∈ 𝔊, closedBall c ρ ⊆ D) (hthick : thickening (11 * ρ) U ⊆ D) (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    (hadj : ∀ v w : closedCellsMeeting T Uo, (refGraph T hfin Uo).toSimpleGraph.Adj v w → dist (T.pos w) (T.pos v) ≤ a)
    (ha0 : 0 ≤ a) (ha : a < ρ / 2) (hη : 0 < η) (hη1 : 3 * η ≤ 1) (hηρ : 3 * η ≤ ρ) (hηr : 3 * η ≤ r / 2) (hr : 0 < r) (hηε : 4 * η ≤ ε₀)
    (hLP : levyProkhorovEDist
      ((𝓧.P v₀).map fun ω => chainVariable h (gridRound h z) (thickening ρ U) (T.pos v₀)
        (walkChainTuple (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball (gridRound h z) ρ))
          (fun u => gridRound h (T.pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ)) δ m (𝓧.trajectory ω)))
      ((euclideanWienerLaw d).map fun ω => chainVariable h (gridRound h z) (thickening ρ U) z
        (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω))) < ENNReal.ofReal η)
    (hwalk : 𝓧.P v₀ {ω | 𝓧.trajectory ω ∈ stepBad (fun v : closedCellsMeeting T Uo => T.pos v) (ballBoundary T Uo (ball (gridRound h z) ρ)) δ (gridRound h z) (3 / 2 * ρ) ∨
      ∃ i ≤ m, (walkGridShift (fun u : closedCellsMeeting T Uo => gridRound h (T.pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ)) δ)^[i]
          (walkShift (ballBoundary T Uo (ball (gridRound h z) ρ)) δ (𝓧.trajectory ω)) ∈
        phaseBad (fun v : closedCellsMeeting T Uo => T.pos v) (fun u => gridRound h (T.pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (T.pos u)) ρ)) δ
          (fun u => gridRound h (T.pos u)) (3 / 2 * ρ)} ≤ ENNReal.ofReal ε₀)
    (hKb : euclideanWienerLaw d {ω | ¬ chainStepCount h (gridRound h z) (thickening ρ U) (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω)) < m + 1} ≤ ENNReal.ofReal ε₀)
    (hsm : euclideanWienerLaw d {ω | ∃ k : Fin (m + 2), AllowedStep h (gridRound h z) (thickening ρ U) (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω)) k ∧
      (bmChainTuple A (ball (gridRound h z) ρ) h ρ 𝔊 m (startAt z ω) k).2 ≤ r} ≤ ENNReal.ofReal ε₀)
    (hosc : euclideanWienerLaw d (speedTwoOscillationEvent (innerDomain U (11 * ρ)) (thickening (11 * ρ) U) z (ε / 2)) ≤ ENNReal.ofReal ε₀)
    (hnum₁ : 10 * ρ ≤ ε) (hnum₂ : 4 * ρ ≤ ε) :
    ∃ Q : Measure (𝓧.Ω × BrownianPath d), IsProbabilityMeasure Q ∧ Q.fst = 𝓧.P v₀ ∧ Q.snd = euclideanWienerLaw d ∧
      Q {p | ¬ DeltaBound (fun v : closedCellsMeeting T Uo => T.pos v) U (𝓧.trajectory p.1) (timeChangedPath D A (startAt z p.2)) ε} ≤
        ENNReal.ofReal (5 * ε₀) := by
  have := countable_closedCellsMeeting (T := T) (U := Uo)
  set pos : closedCellsMeeting T Uo → Euc d := fun v => T.pos v with hpos
  set γ₀ := gridRound h z with hγ₀
  set S := thickening ρ U with hS
  have hSm : MeasurableSet S := isOpen_thickening.measurableSet
  have hzD : z ∈ D := hUD hzU
  have hε₀ : 0 ≤ ε₀ := by linarith
  -- the random variables
  set Y₁ : 𝓧.Ω → ℕ × (Fin (m + 3) → ChainState d) := fun ω => chainVariable h γ₀ S (pos v₀)
    (walkChainTuple pos (ballBoundary T Uo (ball γ₀ ρ)) (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (pos u)) ρ)) δ m (𝓧.trajectory ω)) with hY₁
  set Y₂ : BrownianPath d → ℕ × (Fin (m + 3) → ChainState d) := fun ω => chainVariable h γ₀ S z
    (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m (startAt z ω)) with hY₂
  have hY₁m : Measurable Y₁ := (measurable_chainVariable_const h γ₀ hSm (pos v₀) m).comp
    ((measurable_walkChainTuple pos _ _ _ δ m).comp 𝓧.measurable_trajectory)
  have hY₂m : Measurable Y₂ := (measurable_chainVariable_const h γ₀ hSm z m).comp
    ((measurable_bmChainTuple hA.measurable isOpen_ball h ρ 𝔊 m).comp (measurable_startAt z))
  have : IsProbabilityMeasure ((𝓧.P v₀).map Y₁) := (Measure.isProbabilityMeasure_map_iff hY₁m.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((euclideanWienerLaw d).map Y₂) := (Measure.isProbabilityMeasure_map_iff hY₂m.aemeasurable).mpr inferInstance
  obtain ⟨c, hcp, hc₁, hc₂, hcb⟩ := exists_coupling_of_levyProkhorovEDist_lt _ _ hη hLP
  obtain ⟨Q, hQp, hQ₁, hQ₂, hQj⟩ := exists_glued_coupling hY₁m hY₂m hc₁ hc₂
  refine ⟨Q, hQp, hQ₁, hQ₂, ?_⟩
  -- the bad events
  have hΦ : Measurable fun p : 𝓧.Ω × BrownianPath d => (Y₁ p.1, Y₂ p.2) := (hY₁m.comp measurable_fst).prodMk (hY₂m.comp measurable_snd)
  have hB₀ : Q {p | 3 * η ≤ dist (Y₁ p.1) (Y₂ p.2)} ≤ ENNReal.ofReal ε₀ := by
    have hclosed : MeasurableSet {q : (ℕ × (Fin (m + 3) → ChainState d)) × (ℕ × (Fin (m + 3) → ChainState d)) | 3 * η ≤ dist q.1 q.2} :=
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).measurableSet
    have hval : Q {p | 3 * η ≤ dist (Y₁ p.1) (Y₂ p.2)} = c {q | 3 * η ≤ dist q.1 q.2} := by
      rw [← hQj, Measure.map_apply hΦ hclosed]
      rfl
    rw [hval]
    exact hcb.trans (ENNReal.ofReal_le_ofReal hηε)
  have hfst : ∀ E : Set 𝓧.Ω, Q {p | p.1 ∈ E} ≤ 𝓧.P v₀ E := fun E => by
    rw [← hQ₁]
    exact Measure.le_map_apply measurable_fst.aemeasurable E
  have hsnd : ∀ E : Set (BrownianPath d), Q {p | p.2 ∈ E} ≤ euclideanWienerLaw d E := fun E => by
    rw [← hQ₂]
    exact Measure.le_map_apply measurable_snd.aemeasurable E
  -- the regular trajectories
  have hregW : ∀ᵐ ω ∂𝓧.P v₀, IsWalkTrajectory (refGraph T hfin Uo) (𝓧.trajectory ω) := h𝓧.ae_isWalkTrajectory hconn v₀
  have hstart : ∀ᵐ ω ∂𝓧.P v₀, 𝓧.trajectory ω 0 = some v₀ := by
    obtain ⟨hmin, hw⟩ := h𝓧
    exact (hw v₀).1
  have hgoodW : ∀ᵐ ω ∂𝓧.P v₀, IsWalkTrajectory (refGraph T hfin Uo) (𝓧.trajectory ω) ∧ 𝓧.trajectory ω 0 = some v₀ := hregW.and hstart
  have hgoodB : ∀ᵐ ω ∂euclideanWienerLaw d, ClockPath D A (startAt z ω) ∧ startAt z ω 0 = z :=
    (ae_clockPath hd1 hDo hDb hA hF hzD).and (ae_startAt_zero z)
  have hsub : {p : 𝓧.Ω × BrownianPath d | ¬ DeltaBound pos U (𝓧.trajectory p.1) (timeChangedPath D A (startAt z p.2)) ε} ⊆
      {p | 3 * η ≤ dist (Y₁ p.1) (Y₂ p.2)} ∪
      {p | p.2 ∈ {ω | ¬ chainStepCount h γ₀ S (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m (startAt z ω)) < m + 1}} ∪
      {p | p.2 ∈ {ω | ∃ k : Fin (m + 2), AllowedStep h γ₀ S (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m (startAt z ω)) k ∧
        (bmChainTuple A (ball γ₀ ρ) h ρ 𝔊 m (startAt z ω) k).2 ≤ r}} ∪
      {p | p.1 ∈ {ω | 𝓧.trajectory ω ∈ stepBad pos (ballBoundary T Uo (ball γ₀ ρ)) δ γ₀ (3 / 2 * ρ) ∨
        ∃ i ≤ m, (walkGridShift (fun u : closedCellsMeeting T Uo => gridRound h (pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (pos u)) ρ)) δ)^[i]
            (walkShift (ballBoundary T Uo (ball γ₀ ρ)) δ (𝓧.trajectory ω)) ∈
          phaseBad pos (fun u => gridRound h (pos u) ∈ 𝔊) (fun u => ballBoundary T Uo (ball (gridRound h (pos u)) ρ)) δ (fun u => gridRound h (pos u)) (3 / 2 * ρ)}} ∪
      {p | p.2 ∈ speedTwoOscillationEvent (innerDomain U (11 * ρ)) (thickening (11 * ρ) U) z (ε / 2)} ∪
      {p | p.1 ∈ {ω | ¬ (IsWalkTrajectory (refGraph T hfin Uo) (𝓧.trajectory ω) ∧ 𝓧.trajectory ω 0 = some v₀)}} ∪
      {p | p.2 ∈ {ω | ¬ (ClockPath D A (startAt z ω) ∧ startAt z ω 0 = z)}} := by
    intro p hp
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or] at hcon
    obtain ⟨⟨⟨⟨⟨⟨h₀, hKlt⟩, hsmall⟩, hbadW⟩, hoscB⟩, hreg⟩, hclock⟩ := hcon
    obtain ⟨hreg₁, hreg₂⟩ := not_not.1 hreg
    obtain ⟨hclock₁, hclock₂⟩ := not_not.1 hclock
    obtain ⟨hbadW₁, hbadW₂⟩ := hbadW
    refine hp (deltaBound_of_good (bd := fun c => ballBoundary T Uo (ball c ρ)) (η₁ := 3 * η) (r := r) (a := a) hd hh hρ hUo hDo hzU hUD hgrid hball hthick hclock₁ hclock₂
      hreg₁.regular.rightRegular.1 hreg₂ hbadW₁ (fun i hi hmem => hbadW₂ ⟨i, hi, hmem⟩) hreg₁.regular.hold
      (fun v w s t hI => ?_) ha0 ha (by positivity) hη1 hηρ hηr hr (not_le.1 h₀) (not_not.1 hKlt)
      (fun k hk => not_le.1 fun hle => hsmall ⟨k, hk, hle⟩) ?_ hnum₁ hnum₂)
    · rw [← dist_eq_norm]
      exact hadj v w (hreg₁.adj v w s t hI)
    · intro q hq q' hq'
      by_contra hgt
      exact hoscB ⟨q, hq, q', hq', not_le.1 hgt⟩
  have hnull₁ : Q {p | p.1 ∈ {ω | ¬ (IsWalkTrajectory (refGraph T hfin Uo) (𝓧.trajectory ω) ∧ 𝓧.trajectory ω 0 = some v₀)}} = 0 :=
    le_antisymm ((hfst _).trans (ae_iff.1 hgoodW).le) zero_le
  have hnull₂ : Q {p | p.2 ∈ {ω | ¬ (ClockPath D A (startAt z ω) ∧ startAt z ω 0 = z)}} = 0 :=
    le_antisymm ((hsnd _).trans (ae_iff.1 hgoodB).le) zero_le
  have hof : ENNReal.ofReal (5 * ε₀) = 5 * ENNReal.ofReal ε₀ := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hof]
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add_left (measure_union_le _ _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _) _) _
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (measure_union_le _ _) _) _) _) _) _
    _ ≤ ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ + 0 + 0 := by
        rw [hnull₁, hnull₂]
        gcongr
        · exact (hsnd _).trans hKb
        · exact (hsnd _).trans hsm
        · exact (hfst _).trans hwalk
        · exact (hsnd _).trans hosc
    _ = 5 * ENNReal.ofReal ε₀ := by ring

end Step

end ParameterizedWalk
