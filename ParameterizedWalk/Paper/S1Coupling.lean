import ParameterizedWalk.Paper.S1
import ParameterizedWalk.Revised.GraphTransfer
import ParameterizedWalk.Revised.BoundaryStarts
import ParameterizedWalk.Frozen.WalkCouplingShapeCondition
import ParameterizedWalk.NonVacuity.LebesguePCAF
import ParameterizedWalk.NonVacuity.Hypotheses
import ParameterizedWalk.Revised.FullSupport

/-!
# Theorem 1.11 of the revised paper (packet PW2-M1)

Revised paper of 7 Dec 2026, §1.4, PDF pp. 4–6: the walk lives on `(V̄_n[V], Ē_n[V])` for a domain `U ⋐ V ⋐ D`, and starts
at the vertex `z^n` given by the printed start rule (`Revised.startRule`). The printed Theorem 1.11 is derived from the
sealed `walkCoupling_shapeCondition : Theorem110Statement` (walk on `(V̄_n[U], Ē_n[U])`, starts in `V̄_n[U]`):

* starts `z^n ∈ V̄_n[U]`: the frozen coupling transfers to the walk on `V̄_n[V]` (Paper Lemma 2.22;
  `Revised.exists_coupling_outer_of_coupling`, survey A gap M1);
* starts `z^n ∉ V̄_n[U]` (then `z` is within `2ε_n` of `∂U`): the walk is stopped at time `0`, and the product coupling is
  controlled by the uniform boundary regularity of `X` (`Revised.exists_coupling_of_start_notMem`,
  `Revised.exists_targetPath_boundary_le`, survey A gap M2(b)).

The PCAF is every `A` with `IsRevuzPCAF D µ A`; its full support, which the sealed statement takes as a hypothesis, is
derived (ruling W39, packet PW2-FX1: `Revised.Domains.hasFullSupport_volume`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-- A family of processes, used only at levels where no walk is claimed. -/
private noncomputable def trivialFamily (W : Type) : ProcessFamily W where
  Ω := PUnit
  X := fun _ _ => none
  measurable_X := fun _ => measurable_const
  P := fun _ => Measure.dirac PUnit.unit

/-- **Theorem 1.11** (Uniform Convergence When Singular Set is Not Totally Disconnected). Revised paper, PDF p. 6.
Printed: in the setting of §1.4, if the sequence of tilings satisfies the shape condition and `µ = λ_d`, then for all
sufficiently large `n` and all `z ∈ U` there is a coupling of `(X^n_t)_{t≥0}` started from `z^n` and `(X_t)_{t≥0}` started from
`z` so that for all `ε > 0`, `lim_{n→∞} sup_{z∈U} P[sup_{t≥0, X^n_{t∧τ^n_U} ≠ ∞} |X^n_{t∧τ^n_U} - X_{t∧τ_U}| ≥ ε] = 0` (1.19).
Lean: encoding (the printed statement in the revised setting, with the following encodings): the domains `U ⋐ V ⋐ D` are
`Revised.Domains`, the tilings `IsTilingSequenceFor` (covering `D` with zero perimeter at `∞`, bounded, mesh `→ 0`), the
shape condition `definition_1_6`,
`µ = λ_d` is `volume.restrict D`; `X̃^n` is the walk reflected off `∞` on `(V̄_n[V], Ē_n[V])` with rate `π(v)/µ(P_v)`, `π` summed
in this graph: `IsParamWalk (G n) _ V µ` (see `Revised/Setting.lean`); "the" walk is read as every walk family (its law is
unique, Proposition 2.17), and walk families exist for large `n` (first conjunct); `z^n` is `Revised.startRule` for an
arbitrary enumeration `e n : V_n → ℕ` (injectivity is not needed); `X^n` is the unmodified interpolation
(`interpolatedPosition`), `τ^n_U` the printed `inf{t ≥ 0 : X^n_t ∉ U ∪ {∞}}` (`interpolatedExitTime`), and the index set
`X^n_{t∧τ^n_U} ≠ ∞` is `(𝓧 n).X (t ∧ τ^n_U) ≠ none`; `X` is speed-2 Brownian motion time-changed by "the PCAF
corresponding to `µ`", read as every `A` with `IsRevuzPCAF D µ A` (unique up to indistinguishability,
`IsRevuzPCAF.ae_eq_measurePCAF`; `lebesguePCAF` is one); its full support is derived, not assumed (ruling W39:
`Revised.Domains.hasFullSupport_volume`), and `X_{t∧τ_U}` is `targetPath`; a coupling is a probability measure on
`Ω_n × BrownianPath` with marginals the law of the walk from `z^n` and the Wiener law; the probability of the (possibly
non-measurable) event is its outer measure (ruling W19); the limit of the supremum is taken in `ℝ≥0∞`.
Proof: the sealed `walkCoupling_shapeCondition` for the start selection that follows the rule on `V̄_n[U]`, with the full
support of `A` from `Revised.Domains.hasFullSupport_volume`; `Revised.exists_coupling_outer_of_coupling` (graph transfer),
`Revised.exists_coupling_of_start_notMem` and `Revised.exists_targetPath_boundary_le` (starts off `V̄_n[U]`). -/
theorem theorem_1_11 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) (hshape : definition_1_6 G) (e : (n : ℕ) → (G n).V → ℕ)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D (volume.restrict D) A) :
    (∃ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V),
        ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) (𝓧 n)) ∧
    ∀ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V),
      (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) (𝓧 n)) →
      ∃ Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d),
        (∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, Revised.startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
          (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε ≤
          ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime
                (fun v : closedCellsMeeting (G n) V => (G n).pos v) U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
            edist (interpolatedPosition (fun v : closedCellsMeeting (G n) V => (G n).pos v) ((𝓧 n).trajectory p.1)
                (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) V => (G n).pos v) U
                  ((𝓧 n).trajectory p.1))))
              ((targetPath U D A z p.2).path t)}) atTop (𝓝 0) := by
  have hd := hS.two_le
  have hd1 : 1 ≤ d := by omega
  have hUo := hS.isOpen_U
  have hUD := hS.U_subset_D
  have hUV := hS.subset_V
  have hUne : U.Nonempty := hS.lipschitz.1.2.1
  have hμ : IsAdmissible D (volume.restrict D) := isAdmissible_volume_restrict hS.isOpen_D
  obtain ⟨hμD, ⟨δ₀, C₀, hdec⟩, -⟩ := id hμ
  -- the PCAF has full support (ruling W39)
  have hF : HasFullSupport D A := hS.hasFullSupport_volume hA
  have hshape' : ShapeCondition G := (definition_1_6_iff hG.bounded).1 hshape
  refine ⟨?_, fun 𝓧 hw => ?_⟩
  · -- the walk exists for large `n`
    have hex := Revised.eventually_exists_walk hS hG hμ
    have hch : ∀ n, ∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V),
        (∃ 𝓧' : ProcessFamily (closedCellsMeeting (G n) V),
          IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) 𝓧') →
        IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) 𝓧 := by
      intro n
      by_cases h : ∃ 𝓧' : ProcessFamily (closedCellsMeeting (G n) V),
          IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) 𝓧'
      · obtain ⟨𝓧', h'⟩ := h
        exact ⟨𝓧', fun _ => h'⟩
      · exact ⟨trivialFamily _, fun h' => absurd h' h⟩
    choose 𝓧 h𝓧 using hch
    exact ⟨𝓧, hex.mono fun n hn => h𝓧 n hn⟩
  -- the start selection into `V̄_n[U]` that follows the printed rule whenever `z^n ∈ V̄_n[U]`
  obtain ⟨s₀, hs₀⟩ := exists_isStartSelection hG hd hUo hUne hUD
  set s := Revised.ruleSelection G hUV e s₀ with hsdef
  have hs : IsStartSelection G U s := Revised.isStartSelection_ruleSelection hS hG e hs₀
  -- the sealed Theorem 1.10 of the draft
  obtain ⟨𝓨, Q₀, hwY, hmY, hbY⟩ := walkCoupling_shapeCondition d U D hS.standing G hG hshape' s hs A hA hF
  -- the couplings, one per `(n, z)`
  have key : ∀ n z, ∃ Q : Measure ((𝓧 n).Ω × BrownianPath d),
      (z ∈ U ∧ IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) (𝓧 n) ∧
        IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓨 n) ∧ IsProbabilityMeasure (Q₀ n z) ∧
        (Q₀ n z).map Prod.fst = (𝓨 n).P (s n z) ∧ (Q₀ n z).map Prod.snd = euclideanWienerLaw d ∧
        (∃ v, Revised.startRule (G n) V (e n) z = some v)) →
      ∃ v, Revised.startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure Q ∧ Q.map Prod.fst = (𝓧 n).P v ∧
        Q.map Prod.snd = euclideanWienerLaw d ∧
        ((∀ a : ℝ≥0∞, Q {p | a ≤ stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U
              ((𝓧 n).trajectory p.1) (targetPath U D A z p.2).path} =
            Q₀ n z {p | a ≤ stoppedSup (fun w : closedCellsMeeting (G n) U => (G n).pos w) U
              ((𝓨 n).trajectory p.1) (targetPath U D A z p.2).path}) ∨
          ((v : (G n).V) ∉ cellsMeeting (G n) U ∧ ∀ a : ℝ≥0∞,
            Q {p | a ≤ stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U
              ((𝓧 n).trajectory p.1) (targetPath U D A z p.2).path} ≤
            euclideanWienerLaw d {ω | a ≤ edist ((G n).pos v) z + ⨆ t, edist z ((targetPath U D A z ω).path t)})) := by
    intro n z
    by_cases hgood : z ∈ U ∧ IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) (𝓧 n) ∧
        IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓨 n) ∧ IsProbabilityMeasure (Q₀ n z) ∧
        (Q₀ n z).map Prod.fst = (𝓨 n).P (s n z) ∧ (Q₀ n z).map Prod.snd = euclideanWienerLaw d ∧
        (∃ v, Revised.startRule (G n) V (e n) z = some v)
    · obtain ⟨hz, hwV, hwU, hprob, hfst, hsnd, v, hv⟩ := hgood
      by_cases hin : ∃ l : closedCellsMeeting (G n) U,
          Revised.startRule (G n) V (e n) z = some (includeCells (G n) hUV l)
      · -- `z^n ∈ V̄_n[U]`: transfer the frozen coupling
        obtain ⟨Q, hQp, hQf, hQs, hQe⟩ := Revised.exists_coupling_outer_of_coupling hUV hUo
          (Revised.connected_refGraph_U hS hG n) (Revised.connected_refGraph_V hS hG n)
          (summable_cellMass_refGraph hdec hμD hd1 hS.bounded_D (G n) U)
          (summable_cellMass_refGraph hdec hμD hd1 hS.bounded_D (G n) V) hwU hwV (s n z) (F := BrownianPath d)
          (Q₀ := Q₀ n z) hfst
        refine ⟨Q, fun _ => ⟨includeCells (G n) hUV (s n z), ?_, hQp, hQf, hQs.trans hsnd,
          Or.inl fun a => hQe _ ?_ a⟩⟩
        · exact Revised.startRule_eq_ruleSelection hin
        · rw [hsnd]
          exact aemeasurable_targetPath hd1 hUo hS.isOpen_D hS.bounded_D hA hF (hUD hz)
      · -- `z^n ∉ V̄_n[U]`: the walk is stopped at time `0`
        have hvU : (v : (G n).V) ∉ cellsMeeting (G n) U := by
          intro hvc
          exact hin ⟨⟨v, subset_closedCellsMeeting _ _ hvc⟩, by rw [hv]; rfl⟩
        obtain ⟨Q, hQp, hQf, hQs, hQb⟩ := Revised.exists_coupling_of_start_notMem hwV
          (Revised.connected_refGraph_V hS hG n) hvU (targetPath U D A z) z
        exact ⟨Q, fun _ => ⟨v, hv, hQp, hQf, hQs, Or.inr ⟨hvU, hQb⟩⟩⟩
    · exact ⟨0, fun h => absurd h hgood⟩
  choose Q hQ using key
  refine ⟨Q, ?_, fun ε hε => ?_⟩
  · filter_upwards [hw, hwY, hmY, Revised.eventually_startRule hS hG e] with n h1 h2 h3 h4 z hz
    obtain ⟨v, hv, hp, hf, hsn, -⟩ :=
      hQ n z ⟨hz, h1, h2, (h3 z hz).1, (h3 z hz).2.1, (h3 z hz).2.2, (h4 z (hUV hz)).1⟩
    exact ⟨v, hv, hp, hf, hsn⟩
  · refine Revised.tendsto_zero_of_forall_eventually_le fun η hη => ?_
    obtain ⟨θ, hθ, hbdry⟩ := Revised.exists_targetPath_boundary_le hS.standing hA hF
      (ε := ε / 2) (η := η) (by positivity) hη
    have hlim : Tendsto (fun n => 2 * (G n).mesh) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hG.mesh (Or.inr ENNReal.ofNat_ne_top)
    have hmin : (0 : ℝ≥0∞) < ENNReal.ofReal (min (ε / 2) θ) := ENNReal.ofReal_pos.2 (lt_min (by positivity) hθ)
    filter_upwards [hw, hwY, hmY, Revised.eventually_startRule hS hG e, hbY ε hε η hη,
      hlim.eventually_lt_const hmin] with n h1 h2 h3 h4 h5 h6
    refine iSup₂_le fun z hz => ?_
    obtain ⟨v, hv, -, -, -, hcase⟩ :=
      hQ n z ⟨hz, h1, h2, (h3 z hz).1, (h3 z hz).2.1, (h3 z hz).2.2, (h4 z (hUV hz)).1⟩
    have hvz : edist ((G n).pos v) z ≤ ENNReal.ofReal (min (ε / 2) θ) := ((h4 z (hUV hz)).2 v hv).trans h6.le
    rcases hcase with heq | ⟨hvU, hle⟩
    · exact (heq _).trans_le (h5 z hz)
    · refine (hle _).trans (le_trans (measure_mono fun ω hω => ?_) (hbdry z hz ?_))
      · change ENNReal.ofReal (ε / 2) ≤ ⨆ t, edist z ((targetPath U D A z ω).path t)
        have hω' : ENNReal.ofReal ε ≤ edist ((G n).pos v) z + ⨆ t, edist z ((targetPath U D A z ω).path t) := hω
        by_contra hlt
        rw [not_le] at hlt
        have ha : edist ((G n).pos v) z ≤ ENNReal.ofReal (ε / 2) :=
          hvz.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
        have hsum := ENNReal.add_lt_add_of_le_of_lt (edist_ne_top _ _) ha hlt
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
        exact absurd hω' (not_le.2 hsum)
      · have hvnot : (G n).pos v ∉ U := pos_notMem_of_notMem_cellsMeeting hvU
        have hd' : dist ((G n).pos v) z ≤ θ := by
          have := hvz.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
          rw [edist_dist] at this
          exact (ENNReal.ofReal_le_ofReal_iff hθ.le).1 this
        calc infDist z Uᶜ ≤ dist z ((G n).pos v) := infDist_le_dist_of_mem hvnot
          _ = dist ((G n).pos v) z := dist_comm _ _
          _ ≤ θ := hd'

/-! ## Non-vacuity -/

/-- The domains of the revised §1.4 exist: concentric balls of radii `1 < 3/2 < 2`. -/
theorem domains_ball (hd : 2 ≤ d) :
    Revised.Domains d (ball (0 : Euc d) 1) (ball (0 : Euc d) (3 / 2)) (ball (0 : Euc d) 2) where
  two_le := hd
  lipschitz := isLipschitzDomain_ball (by omega) 0 one_pos
  bounded := isBounded_ball
  domain_V := ⟨isOpen_ball, ⟨0, mem_ball_self (by norm_num)⟩, (convex_ball _ _).isPreconnected⟩
  closure_subset_V := by
    rw [closure_ball _ one_ne_zero]
    exact closedBall_subset_ball (by norm_num)
  isOpen_D := isOpen_ball
  bounded_D := isBounded_ball
  closure_V_subset := by
    rw [closure_ball _ (by norm_num)]
    exact closedBall_subset_ball (by norm_num)

/-- **The hypotheses of Theorem 1.11 are satisfiable** in every dimension `d ≥ 2` (balls, the cube grids of
`NonVacuity/CubeGrid.lean`, Lebesgue measure and its PCAF `lebesguePCAF`), so `theorem_1_11` is not vacuous; the conclusion
contains the existence of the walk families. -/
theorem theorem_1_11_applies (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      Revised.Domains d (ball (0 : Euc d) 1) (ball (0 : Euc d) (3 / 2)) (ball (0 : Euc d) 2) ∧ definition_1_6 G ∧
      IsRevuzPCAF (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) (lebesguePCAF (ball (0 : Euc d) 2)) ∧
      ∃ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) (ball (0 : Euc d) (3 / 2))),
        ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) (ball (0 : Euc d) (3 / 2))
          (volume.restrict (ball (0 : Euc d) 2)) (𝓧 n) := by
  obtain ⟨G, -, hG, -, hshape, -, -, -⟩ := exists_walk_witness (d := d) hd
  have hsh : definition_1_6 G := (definition_1_6_iff hG.bounded).2 hshape
  have hA := isRevuzPCAF_lebesguePCAF (d := d) (D := ball (0 : Euc d) 2) isOpen_ball
  exact ⟨G, hG, domains_ball hd, hsh, hA, (theorem_1_11 (domains_ball hd) hG hsh (fun _ _ => 0) hA).1⟩

end ParameterizedWalk.Paper
