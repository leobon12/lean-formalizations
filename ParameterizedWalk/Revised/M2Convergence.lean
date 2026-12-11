import ParameterizedWalk.Revised.M2Pathwise
import ParameterizedWalk.Revised.GraphTransfer
import ParameterizedWalk.Coupling.FinalTheorems
import ParameterizedWalk.Coupling.InputBridges

/-!
# Uniform convergence on `C_∞` in the setting of the revised §1.4 (packet PW2-M2)

Revised paper of 7 Dec 2026, §1.4, PDF pp. 4–5: the walk of Theorems 1.8, 1.9 lives on `(V̄_n[V], Ē_n[V])` for a domain
`U ⋐ V ⋐ D` and starts at the vertex `z^n` of the printed start rule (`startRule`); `X^n` is redefined at its `∞`-times to be
continuous (a continuous version `Y`, `IsInterpolatedWalkVersion`), `τ^n_U` is the exit time of `Y` from `U`, and the laws
`µ^{n,z}`, `µ^z` of the stopped paths are compared on `C_∞` with the Prokhorov distance of the uniform metric. The frozen
statements (ρ-metric, walk on `V̄_n[U]`, unmodified exit time) do not give this; it is derived from the internal coupling:

* `eventually_exists_coupling`: **couplings with the bound (1.19)** for every walk family on `(V̄_n[V], Ē_n[V])`, from every
  printed start, under each set of hypotheses of Theorem 7.1 (`CouplingHypotheses.case`): Theorem 7.1
  (`theorem71_of_prop62 prop62Input_holds`, coupling on the outer graph with `Δ ≤ 2ε`), Theorem 7.D(c)
  (`exists_coupling_refGraph_of_outer`, transfer to `V̄_n[U]`), Paper Lemma 2.22 (`exists_coupling_outer_of_coupling`, transfer to
  `V̄_n[V]`), and, for a start `z^n ∉ V̄_n[U]`, the product coupling and the boundary regularity of `X` (PW2-M1);
* `UniformConvergenceInf`: the conclusion (1.17)/(1.18) in the "every version" form (ruling W16);
* `uniformConvergenceInf_of_versions`: it holds when continuous versions exist (in particular for totally disconnected
  singular sets, `uniformConvergenceInf_of_totallyDisconnected`): the coupling bound `prokhorovDist_stoppedLaw_le`;
* `tendsto_prokhorovDist_of_coupling`: **Remark 1.12** in abstract form: couplings with (1.19) (the conclusion of Theorem
  1.11) and continuous versions give the uniform convergence on `C_∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-- `µ^z`: the law on `C_∞` of the time change `X` of speed-2 Brownian motion from `z` by `A`, stopped at its first exit
from `U` (revised paper, PDF p. 5). -/
noncomputable def targetLawInf (U D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (z : Euc d) : Measure (PathInf d) :=
  stoppedLaw (euclideanWienerLaw d) U fun ω => timeChangedPath D A (startAt z ω)

/-- `µ^z` is the image of the Wiener law under the stopped target path `targetPath` (as an element of `C_∞`). -/
theorem targetLawInf_eq (U D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (z : Euc d) :
    targetLawInf U D A z = (euclideanWienerLaw d).map fun ω => PathInf.ofPath (targetPath U D A z ω).path := rfl

section Setting

variable {U V D : Set (Euc d)} {G : ℕ → OrthogonalTiling d}

/-- For all large `n`, some vertex of `V̄_n[V]` has its position off `U` (a vertex of `∂V_n[U]`). -/
theorem eventually_exists_pos_notMem (h : Domains d U V D) (hG : IsTilingSequenceFor G D) :
    ∀ᶠ n in atTop, ∃ w : closedCellsMeeting (G n) V, (G n).pos w ∉ U := by
  filter_upwards [hG.eventually_boundaryCellsMeeting_nonempty h.two_le h.isOpen_D h.isOpen_U h.lipschitz.1.2.1 h.bounded
    h.closure_U_subset_D] with n hn
  obtain ⟨w, hw⟩ := hn
  exact ⟨⟨w, closedCellsMeeting_mono (G n) h.subset_V (Or.inr hw)⟩, pos_notMem_of_notMem_cellsMeeting hw.1⟩

/-- **Couplings with the bound (1.19) on `(V̄_n[V], Ē_n[V])`**, under each set of hypotheses of Theorem 7.1: for `ε > 0`, for
all large `n`, all `z ∈ U` with printed start `z^n = v` and every walk family on the reference graph of `V`, there is a
coupling of the walk from `v` with the Wiener law such that the event of (1.19) at accuracy `ε` has probability `≤ ε`. -/
theorem eventually_exists_coupling (hS : Domains d U V D) {μ : Measure (Euc d)} (hμ : IsAdmissible D μ)
    (hG : IsTilingSequenceFor G D)
    (hcase : (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
      ((∀ n, Finite (G n).V) ∧ ShapeCondition G))
    (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, startRule (G n) V (e n) z = some v →
      ∀ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V), IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧 →
      ∃ Q : Measure (𝓧.Ω × BrownianPath d), IsProbabilityMeasure Q ∧ Q.map Prod.fst = 𝓧.P v ∧
        Q.map Prod.snd = euclideanWienerLaw d ∧
        Q {p | ENNReal.ofReal ε ≤ stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U (𝓧.trajectory p.1)
          (targetPath U D A z p.2).path} ≤ ENNReal.ofReal ε := by
  classical
  have hd := hS.two_le
  have hd1 : 1 ≤ d := by omega
  have hUo := hS.isOpen_U
  have hUc := hS.isConnected_U
  have hUb := hS.bounded
  have hUD := hS.closure_U_subset_D
  have hUV := hS.subset_V
  have hDo := hS.isOpen_D
  have hDb := hS.bounded_D
  have hUne : U.Nonempty := hS.lipschitz.1.2.1
  have hH : CouplingHypotheses U D μ G A := ⟨hS.standing, hμ, hG, hA, hF, hcase⟩
  obtain ⟨hμD, ⟨δ₀, C₀, hdec⟩, -⟩ := id hμ
  obtain ⟨Uo, hO⟩ := exists_isOuterDomain hDo hUb hUD
  have hOo := hO.isOpen
  have hOc := hO.isConnected hUc
  have hOb := hO.isBounded hUb
  have hOD := hO.closure_subset
  have hconnU : ∀ n, (refGraph (G n) (hG.locallyFinite n) U).toSimpleGraph.Connected := connected_refGraph_U hS hG
  have hconnO : ∀ n, (refGraph (G n) (hG.locallyFinite n) Uo).toSimpleGraph.Connected := fun n =>
    hG.connected_refGraph hd hOo hOc (subset_closure.trans hOD) n
  obtain ⟨𝓧U, h𝓧U⟩ := hH.exists_walkFamily hUo hUc hUb hUD
  obtain ⟨𝓧O, h𝓧O⟩ := hH.exists_walkFamily hOo hOc hOb hOD
  obtain ⟨s₀, hs₀⟩ := exists_isStartSelection hG hd hUo hUne (subset_closure.trans hUD)
  set s := ruleSelection G hUV e s₀ with hsdef
  have hs : IsStartSelection G U s := isStartSelection_ruleSelection hS hG e hs₀
  have h71 := theorem71_of_prop62 prop62Input_holds d U Uo D μ G A hH hO s hs 𝓧O h𝓧O (ε / 4) (by positivity)
  obtain ⟨θ, hθ, hbdry⟩ := exists_targetPath_boundary_le hS.standing hA hF (ε := ε / 2) (η := ε) (by positivity) hε
  have hlim : Tendsto (fun n => 2 * (G n).mesh) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hG.mesh (Or.inr ENNReal.ofNat_ne_top)
  have hmin : (0 : ℝ≥0∞) < ENNReal.ofReal (min (ε / 2) θ) := ENNReal.ofReal_pos.2 (lt_min (by positivity) hθ)
  filter_upwards [h71, h𝓧O, h𝓧U, eventually_startRule hS hG e, hlim.eventually_lt_const hmin]
    with n hn hnO hnU hrule hmesh
  intro z hz v hv 𝓧 hw
  by_cases hin : ∃ l : closedCellsMeeting (G n) U, startRule (G n) V (e n) z = some (includeCells (G n) hUV l)
  · -- `z^n ∈ V̄_n[U]`: Theorem 7.1 on the outer graph, Theorem 7.D(c) to `V̄_n[U]`, Lemma 2.22 to `V̄_n[V]`
    have hvs : v = includeCells (G n) hUV (s n z) := by
      have h1 := startRule_eq_ruleSelection (s₀ := s₀) hin
      rw [hv] at h1
      exact Option.some.inj h1
    obtain ⟨Q', hQ'p, hQ'₁, hQ'₂, hQ'⟩ := hn z hz
    have := hQ'p
    obtain ⟨h₁, h₂, h₃, -⟩ := lemma222Input d (G n) (hG.locallyFinite n) U Uo μ hO.subset hUo (hconnU n) (hconnO n)
      (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) U) (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) Uo)
      (𝓧U n) (𝓧O n) hnU hnO (s n z)
    obtain ⟨Q₀, hQ₀p, hQ₀₁, hQ₀₂, hQ₀⟩ := exists_coupling_refGraph_of_outer h₁ h₂ h₃ hnU hnO (hconnU n) hd1 hUo hDo hDb
      hA hF (hH.subset hz) hQ'₁ hQ'₂ (by positivity : (0 : ℝ) ≤ ε / 4) hQ'
    have := hQ₀p
    obtain ⟨Q, hQp, hQ₁, hQ₂, hQe⟩ := exists_coupling_outer_of_coupling hUV hUo (hconnU n)
      (connected_refGraph_V hS hG n) (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) U)
      (summable_cellMass_refGraph hdec hμD hd1 hDb (G n) V) hnU hw (s n z) (F := BrownianPath d) (Q₀ := Q₀) hQ₀₁
    refine ⟨Q, hQp, hvs ▸ hQ₁, hQ₂.trans hQ₀₂, ?_⟩
    have hc : AEMeasurable (targetPath U D A z) (Q₀.map Prod.snd) := by
      rw [hQ₀₂]
      exact aemeasurable_targetPath hd1 hUo hDo hDb hA hF (hH.subset hz)
    rw [hQe _ hc]
    exact (hQ₀ ε (by linarith)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · -- `z^n ∉ V̄_n[U]`: the walk is stopped at time `0`; product coupling and boundary regularity of the target
    have hvU : (v : (G n).V) ∉ cellsMeeting (G n) U := by
      intro hvc
      exact hin ⟨⟨v, subset_closedCellsMeeting _ _ hvc⟩, by rw [hv]; rfl⟩
    obtain ⟨Q, hQp, hQ₁, hQ₂, hQb⟩ :=
      exists_coupling_of_start_notMem hw (connected_refGraph_V hS hG n) hvU (targetPath U D A z) z
    refine ⟨Q, hQp, hQ₁, hQ₂, (hQb _).trans ?_⟩
    have hvz : edist ((G n).pos v) z ≤ ENNReal.ofReal (min (ε / 2) θ) := ((hrule z (hUV hz)).2 v hv).trans hmesh.le
    refine le_trans (measure_mono fun ω hω => ?_) (hbdry z hz ?_)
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

/-! ## The conclusion of Theorems 1.8 and 1.9 -/

/-- **The conclusion (1.17)/(1.18) of the revised Theorems 1.8, 1.9**, in the "every version" form (ruling W16), for the walk
on `(V̄_n[V], Ē_n[V])` with rate `π(v)/µ(P_v)` (`IsParamWalk (G n) _ V µ`) from the printed start `z^n` (`startRule`, with the
enumerations `e`), redefined at its `∞`-times to be continuous (a continuous version `Y`), `τ^n_U` the exit time of `Y` from
`U`, and `d^Pr` the Prokhorov distance of the uniform metric on `C_∞`:
1. `µ^z` is a law on `C_∞`: almost surely the stopped target path has a finite limit at `∞`, and it is a.e. measurable into
   `C_∞`;
2. for all large `n` and all `z ∈ U`, `z^n` is defined, and a walk from `z^n` with a continuous version exists;
3. for all large `n`, every `µ^{n,z}` is a law on `C_∞` (the same two properties for every walk family and version);
4. `lim_{n → ∞} sup_{z ∈ U} d^Pr(µ^{n,z}, µ^z) = 0`, the supremum also over all walk families and continuous versions. -/
def UniformConvergenceInf (G : ℕ → OrthogonalTiling d) (hfin : ∀ n, GraphLocallyFinite (G n)) (V : Set (Euc d))
    (μ : Measure (Euc d)) (U D : Set (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) (e : (n : ℕ) → (G n).V → ℕ) : Prop :=
  (∀ z ∈ U, (∀ᵐ ω ∂euclideanWienerLaw d, ∃ L, Tendsto (targetPath U D A z ω).path atTop (𝓝 L)) ∧
      AEMeasurable (fun ω => PathInf.ofPath (targetPath U D A z ω).path) (euclideanWienerLaw d)) ∧
  (∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, startRule (G n) V (e n) z = some v ∧
      ∃ (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)),
        IsInterpolatedWalkVersion (G n) (hfin n) V μ v 𝓧 Y) ∧
  (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, startRule (G n) V (e n) z = some v →
      ∀ (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d)),
        IsInterpolatedWalkVersion (G n) (hfin n) V μ v 𝓧 Y →
        (∀ᵐ ω ∂𝓧.P v, ∃ L, Tendsto (stoppedPath U (Y ω)).path atTop (𝓝 L)) ∧
          AEMeasurable (fun ω => PathInf.ofPath (stoppedPath U (Y ω)).path) (𝓧.P v)) ∧
  Tendsto (fun n => ⨆ z ∈ U, ⨆ v ∈ {v | startRule (G n) V (e n) z = some v},
      ⨆ (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (Y : 𝓧.Ω → C(ℝ≥0, Euc d))
        (_ : IsInterpolatedWalkVersion (G n) (hfin n) V μ v 𝓧 Y),
        PathInf.prokhorovDist (stoppedLaw (𝓧.P v) U Y) (targetLawInf U D A z)) atTop (𝓝 0)

/-- `µ^z` is a law on `C_∞` (clause 1 of `UniformConvergenceInf`): the exit time of `X` is a.s. finite, and `X` is a.e.
measurable. -/
theorem targetPath_inf (hS : StandingDomains d U D) {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) {z : Euc d} (hz : z ∈ U) :
    (∀ᵐ ω ∂euclideanWienerLaw d, ∃ L, Tendsto (targetPath U D A z ω).path atTop (𝓝 L)) ∧
      AEMeasurable (fun ω => PathInf.ofPath (targetPath U D A z ω).path) (euclideanWienerLaw d) := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hUo : IsOpen U := hS.lipschitz.1.1
  have hUD : U ⊆ D := subset_closure.trans hS.closure_subset
  refine ⟨?_, aemeasurable_ofPath_stoppedPath hUo (aemeasurable_timeChangedPath hd1 hS.isOpen_D hS.bounded_D hA hF (hUD hz))⟩
  filter_upwards [ae_pathExitTime_timeChangedPath_ne_top hd1 hUo hUD hS.isOpen_D hS.bounded_D hA hF (hUD hz)] with ω hω
  exact exists_tendsto_stoppedPath _ hω

/-- `µ^{n,z}` is a law on `C_∞` (clause 3 of `UniformConvergenceInf`), for every continuous version of the walk on the
reference graph of `V`, once a vertex of the graph has its position off `U`. -/
theorem walkPath_inf {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {μ : Measure (Euc d)} (hU : IsOpen U)
    {𝓧 : ProcessFamily (closedCellsMeeting T V)} {v : closedCellsMeeting T V} {Y : 𝓧.Ω → C(ℝ≥0, Euc d)}
    (hv : IsInterpolatedWalkVersion T hfin V μ v 𝓧 Y) (hconn : (refGraph T hfin V).toSimpleGraph.Connected)
    (hext : ∃ w : closedCellsMeeting T V, T.pos w ∉ U) :
    (∀ᵐ ω ∂𝓧.P v, ∃ L, Tendsto (stoppedPath U (Y ω)).path atTop (𝓝 L)) ∧
      AEMeasurable (fun ω => PathInf.ofPath (stoppedPath U (Y ω)).path) (𝓧.P v) := by
  refine ⟨?_, aemeasurable_ofPath_stoppedPath hU (aemeasurable_of_interpolatesOn (𝓧.P v)
    (fun w : closedCellsMeeting T V => T.pos w) 𝓧.X 𝓧.measurable_X Y
    ((hv.walk.ae_isRegularTrajectory hconn v).and hv.interpolates))⟩
  filter_upwards [hv.walk.ae_isRegularTrajectory hconn v, hv.interpolates,
    ae_interpolatedExitTime_ne_top hv.walk hconn hext v] with ω h₁ h₂ h₃
  exact exists_tendsto_stoppedPath _ (ne_top_of_le_ne_top h₃ (pathExitTime_le_interpolatedExitTime h₁.hold h₂))

/-- **The uniform convergence on `C_∞` in the setting of §1.4**, under each set of hypotheses of Theorem 7.1, as soon as
the walk has continuous versions from the printed starts for all large `n` (`hext`). -/
theorem uniformConvergenceInf_of_versions (hS : Domains d U V D) {μ : Measure (Euc d)} (hμ : IsAdmissible D μ)
    (hG : IsTilingSequenceFor G D)
    (hcase : (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
      ((∀ n, Finite (G n).V) ∧ ShapeCondition G))
    (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A)
    (hext : ∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, startRule (G n) V (e n) z = some v →
      ∀ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V), IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧 →
        ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y) :
    UniformConvergenceInf G hG.locallyFinite V μ U D A e := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hUo := hS.isOpen_U
  have hUD := hS.U_subset_D
  refine ⟨fun z hz => targetPath_inf hS.standing hA hF hz, ?_, ?_, ?_⟩
  · filter_upwards [eventually_startRule hS hG e, eventually_exists_walk hS hG hμ, hext] with n hrule hwalk hn z hz
    obtain ⟨v, hv⟩ := (hrule z (hS.subset_V hz)).1
    obtain ⟨𝓧, h𝓧⟩ := hwalk
    obtain ⟨Y, hY⟩ := hn z hz v hv 𝓧 h𝓧
    exact ⟨v, hv, 𝓧, Y, hY⟩
  · filter_upwards [eventually_exists_pos_notMem hS hG] with n hn z _ v _ 𝓧 Y hY
    exact walkPath_inf hUo hY (connected_refGraph_V hS hG n) hn
  · refine tendsto_zero_of_forall_eventually_le fun η hη => ?_
    obtain ⟨θ, hθ, hgood⟩ := exists_targetGood hS.standing hA hF (η := η / 4) (ε := η / 4) (by positivity)
      (by positivity)
    have hε : 0 < min θ (η / 4) := lt_min hθ (by positivity)
    filter_upwards [eventually_exists_coupling hS hμ hG hcase e hA hF hε, eventually_exists_pos_notMem hS hG]
      with n hQ hn
    refine iSup₂_le fun z hz => iSup₂_le fun v hv => iSup_le fun 𝓧 => iSup_le fun Y => iSup_le fun hY => ?_
    obtain ⟨Q, -, hQ₁, hQ₂, hQE⟩ := hQ z hz v hv 𝓧 hY.walk
    have hsum : ENNReal.ofReal (min θ (η / 4)) + ENNReal.ofReal (η / 4) ≤ ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hε.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right θ (η / 4)])
    exact prokhorovDist_stoppedLaw_le hd1 hUo hUD hS.isOpen_D hS.bounded_D hA hF hY (connected_refGraph_V hS hG n) hn hz
      hQ₁ hQ₂ hε (min_le_left _ _) (by positivity) (by linarith [min_le_right θ (η / 4)]) hQE (hgood z hz) hsum

/-- **The uniform convergence on `C_∞` for totally disconnected singular sets** (Theorems 1.8, 1.9): continuous versions exist
from every start (W2 Proposition 3.15, `IsParamWalk.exists_isInterpolatedWalkVersion`). -/
theorem uniformConvergenceInf_of_totallyDisconnected (hS : Domains d U V D) {μ : Measure (Euc d)}
    (hμ : IsAdmissible D μ) (hG : IsTilingSequenceFor G D)
    (hcase : (μ = volume.restrict D ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
      ((∀ n, Finite (G n).V) ∧ ShapeCondition G))
    (hX : ∀ n, IsTotallyDisconnected (singularSet (G n))) (e : (n : ℕ) → (G n).V → ℕ)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) :
    UniformConvergenceInf G hG.locallyFinite V μ U D A e :=
  uniformConvergenceInf_of_versions hS hμ hG hcase e hA hF (Eventually.of_forall fun n _ _ v _ _ hw =>
    hw.exists_isInterpolatedWalkVersion (connected_refGraph_V hS hG n) (hG.bounded n) (hX n) v)

/-! ## Remark 1.12: from the couplings of Theorem 1.11 -/

/-- **Remark 1.12, abstract form**: couplings of the walk on `(V̄_n[V], Ē_n[V])` from `z^n` with the Wiener law satisfying
(1.19) (the conclusion of Theorem 1.11), together with continuous versions of the walk (the extension at the infinite times),
give the uniform convergence of Theorems 1.8, 1.9 on `C_∞` for these versions. (1.19) controls the versions up to the exit time
of the unmodified walk; after it, the boundary regularity of `X` (`exists_targetGood`) is used. -/
theorem tendsto_prokhorovDist_of_coupling (hS : Domains d U V D) (hG : IsTilingSequenceFor G D)
    (e : (n : ℕ) → (G n).V → ℕ) {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V))
    (Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d))
    (hQ : ∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
      (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d)
    (h119 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε ≤
      stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U ((𝓧 n).trajectory p.1)
        (targetPath U D A z p.2).path}) atTop (𝓝 0))
    (Y : (n : ℕ) → closedCellsMeeting (G n) V → (𝓧 n).Ω → C(ℝ≥0, Euc d))
    (hY : ∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, startRule (G n) V (e n) z = some v →
      IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v (𝓧 n) (Y n v)) :
    (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, startRule (G n) V (e n) z = some v →
      (∀ᵐ ω ∂(𝓧 n).P v, ∃ L, Tendsto (stoppedPath U (Y n v ω)).path atTop (𝓝 L)) ∧
        AEMeasurable (fun ω => PathInf.ofPath (stoppedPath U (Y n v ω)).path) ((𝓧 n).P v)) ∧
    Tendsto (fun n => ⨆ z ∈ U, ⨆ v ∈ {v | startRule (G n) V (e n) z = some v},
      PathInf.prokhorovDist (stoppedLaw ((𝓧 n).P v) U (Y n v)) (targetLawInf U D A z)) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hUo := hS.isOpen_U
  have hUD := hS.U_subset_D
  refine ⟨?_, ?_⟩
  · filter_upwards [hY, eventually_exists_pos_notMem hS hG] with n hYn hn z hz v hv
    exact walkPath_inf hUo (hYn z hz v hv) (connected_refGraph_V hS hG n) hn
  · refine tendsto_zero_of_forall_eventually_le fun η hη => ?_
    obtain ⟨θ, hθ, hgood⟩ := exists_targetGood hS.standing hA hF (η := η / 4) (ε := η / 4) (by positivity)
      (by positivity)
    have hε : 0 < min θ (η / 4) := lt_min hθ (by positivity)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 4) := ENNReal.ofReal_pos.2 (by positivity)
    filter_upwards [hQ, hY, (h119 _ hε).eventually (gt_mem_nhds hpos), eventually_exists_pos_notMem hS hG]
      with n hQn hYn hsup hn
    refine iSup₂_le fun z hz => iSup₂_le fun v hv => ?_
    obtain ⟨v', hv', -, hQ₁, hQ₂⟩ := hQn z hz
    have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
    subst hvv
    have hE : Q n z {p | ENNReal.ofReal (min θ (η / 4)) ≤
        stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U ((𝓧 n).trajectory p.1)
          (targetPath U D A z p.2).path} ≤ ENNReal.ofReal (η / 4) :=
      (le_iSup₂ (f := fun z (_ : z ∈ U) => Q n z {p | ENNReal.ofReal (min θ (η / 4)) ≤
        stoppedSup (fun w : closedCellsMeeting (G n) V => (G n).pos w) U ((𝓧 n).trajectory p.1)
          (targetPath U D A z p.2).path}) z hz).trans hsup.le
    have hsum : ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) ≤ ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact prokhorovDist_stoppedLaw_le hd1 hUo hUD hS.isOpen_D hS.bounded_D hA hF (hYn z hz v' hv')
      (connected_refGraph_V hS hG n) hn hz hQ₁ hQ₂ hε (min_le_left _ _) (by positivity)
      (by linarith [min_le_right θ (η / 4)]) hE (hgood z hz) hsum

end Setting

end ParameterizedWalk.Revised
