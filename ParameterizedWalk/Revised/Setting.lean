import ParameterizedWalk.Frozen.StandingDomains
import ParameterizedWalk.Frozen.IsTilingSequenceFor
import ParameterizedWalk.Frozen.IsParamWalk
import ParameterizedWalk.Tiling.Boundary

/-!
# The setting of the revised §1.3–§1.4 (paper of 7 Dec 2026, PDF pp. 4–5, text lines 163–300)

Packet PW2-M1 (ruling W34, track T2). The revised paper changes the setting of the walk theorems (Theorems 1.8, 1.9,
1.11, Remark 1.12) against the draft of 9 Nov 2026 that the frozen statements follow:

* `Revised.Domains d U V D`: "`d ≥ 2`, `U ⊆ ℝ^d` a bounded connected Lipschitz domain, `D` a bounded open set" (§1.3) and
  "fix domains `U ⋐ V ⋐ D` with `U` Lipschitz" (§1.4). `V` is a domain (open, connected, nonempty) with `Ū ⊆ V` and
  `V̄ ⊆ D`; `D` is the bounded open set of §1.3 (its connectedness is never used, so it is not assumed);
* the walk `X̃^n`: "the continuous-time random walk reflected off of `∞` on `(V̄_n[V], Ē_n[V])` with conductances `a` as in
  (1.11) and with rate function `π(v)/µ(P_v)`, where `π(v)` is the sum of the incident conductances in this graph". In Lean
  this is `IsParamWalk (G n) hfin V µ`, the frozen walk with `V` in place of `U`: `refGraph T hfin V` has the vertex set
  `closedCellsMeeting T V = V̄[V]` and the conductance `a(v, w)` exactly on the edges with an endpoint in `V[V]`, i.e. on
  `Ē[V]` (`refGraph`, (1.3), (1.6), (1.7)), and `refRate T hfin V µ v = π_H(v)/µ(P_v)` with `π_H` the sum of the conductances
  of `refGraph T hfin V` at `v` (`ConductanceGraph.pi`). `X^n`, the interpolation, is `interpolatedPosition` of the walk's
  trajectory (`InterpolatedPosition.lean`), and `τ^n_U = inf{t ≥ 0 : X^n_t ∉ U ∪ {∞}}` is
  `interpolatedExitTime (fun v : closedCellsMeeting T V => T.pos v) U` of the trajectory (the unmodified walk; for the walk
  redefined at the `∞`-times see the next packet, PW2-M2);
* `Revised.startRule T V e z`: the printed start rule "let `z^n` be the closest point in `V̄_n[V]` to `z`, breaking ties
  by a fixed enumeration of `V_n`. If the minimum is not attained, take the first vertex in `V̄_n[V]` within twice the
  mesh size of `z` in that enumeration", for an enumeration given as a map `e : V_n → ℕ` ("first" = least value of `e`;
  for an injective `e` the vertex is unique, `startRule_eq_some_iff`). It is well defined and within `2ε_n` of `z` for
  `z ∈ V` (`exists_startRule_eq_some`, `edist_startRule_le`), for every `n` with finite mesh, hence for all large `n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-- A sequence in `ℝ≥0∞` tends to `0` if for every `η > 0` it is eventually at most `η`. -/
theorem tendsto_zero_of_forall_eventually_le {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in l, f n ≤ ENNReal.ofReal η) : Tendsto f l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · exact Eventually.of_forall fun n => htop ▸ le_top
  · have := h ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    rwa [ENNReal.ofReal_toReal htop] at this

/-! ## The domains -/

/-- **The domains of the revised §1.3–§1.4** (PDF pp. 4–5): `d ≥ 2`; `U` a bounded connected Lipschitz domain
(`IsLipschitzDomain` contains "open, nonempty, connected"); `V` a domain with `Ū ⊆ V` (`U ⋐ V`: `Ū` is compact since `U` is
bounded); `D` a bounded open set with `V̄ ⊆ D` (`V ⋐ D`). -/
structure Domains (d : ℕ) (U V D : Set (Euc d)) : Prop where
  two_le : 2 ≤ d
  lipschitz : IsLipschitzDomain U
  bounded : Bornology.IsBounded U
  domain_V : IsDomain V
  closure_subset_V : closure U ⊆ V
  isOpen_D : IsOpen D
  bounded_D : Bornology.IsBounded D
  closure_V_subset : closure V ⊆ D

namespace Domains

variable {U V D : Set (Euc d)} (h : Domains d U V D)
include h

theorem isOpen_U : IsOpen U := h.lipschitz.1.1

theorem isConnected_U : IsConnected U := ⟨h.lipschitz.1.2.1, h.lipschitz.1.2.2⟩

theorem subset_V : U ⊆ V := subset_closure.trans h.closure_subset_V

theorem isOpen_V : IsOpen V := h.domain_V.1

theorem isConnected_V : IsConnected V := ⟨h.domain_V.2.1, h.domain_V.2.2⟩

theorem V_subset_D : V ⊆ D := subset_closure.trans h.closure_V_subset

theorem U_subset_D : U ⊆ D := h.subset_V.trans h.V_subset_D

theorem closure_U_subset_D : closure U ⊆ D := h.closure_subset_V.trans h.V_subset_D

theorem bounded_V : Bornology.IsBounded V := h.bounded_D.subset h.V_subset_D

/-- The standing setting of §1.3 used by the frozen statements. -/
theorem standing : StandingDomains d U D where
  two_le := h.two_le
  lipschitz := h.lipschitz
  bounded := h.bounded
  isOpen_D := h.isOpen_D
  bounded_D := h.bounded_D
  closure_subset := h.closure_U_subset_D

end Domains

/-! ## The walk of §1.4 -/

section Walk

variable (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T) (V : Set (Euc d))

open Classical in
/-- **The graph of the walk of §1.4 is `(V̄[V], Ē[V])` with the conductances (1.11)**: the reference graph `refGraph T hfin V`
has the vertices `V̄[V] = closedCellsMeeting T V` and the conductance `a(v, w)` (`conductanceReal`, `0` off the edges) exactly
when `v` or `w` lies in `V[V]`, i.e. on the edges of `Ē[V]`. -/
theorem walkGraph_c_apply (v w : closedCellsMeeting T V) :
    (refGraph T hfin V).c v w =
      if (v : T.V) ∈ cellsMeeting T V ∨ (w : T.V) ∈ cellsMeeting T V then T.conductanceReal v w else 0 := rfl

/-- **The rate of the walk of §1.4 is `π(v)/µ(P_v)`**, with `π(v)` the sum of the incident conductances in `(V̄[V], Ē[V])`. -/
theorem walkRate_eq (μ : Measure (Euc d)) (v : closedCellsMeeting T V) :
    refRate T hfin V μ v =
      (∑' w : closedCellsMeeting T V, (refGraph T hfin V).c v w) / (μ (T.cell v).carrier).toReal := rfl

end Walk

/-! ## The start rule -/

section StartRule

variable (T : OrthogonalTiling d) (V : Set (Euc d))

/-- The closest points of `V̄[V]` to `z` (the vertices of `V̄[V]` at which `‖v - z‖` attains its minimum). -/
def closestVertices (z : Euc d) : Set (closedCellsMeeting T V) :=
  {v | ∀ w : closedCellsMeeting T V, dist (T.pos v) z ≤ dist (T.pos w) z}

/-- The vertices of `V̄[V]` within twice the mesh size `ε = sup_v diam(P_v)` of `z`. -/
def nearVertices (z : Euc d) : Set (closedCellsMeeting T V) :=
  {v | edist (T.pos v) z ≤ 2 * T.mesh}

open Classical in
/-- **The start rule of §1.4** (PDF p. 4): `z^n` is the closest point of `V̄_n[V]` to `z`, ties broken by the enumeration
`e` of `V_n` (the vertex with the least value of `e`); if the minimum is not attained, the first vertex (least value of `e`)
of `V̄_n[V]` within twice the mesh size of `z`. `none` if neither exists (which does not happen for `z ∈ V`:
`exists_startRule_eq_some`). -/
noncomputable def startRule (e : T.V → ℕ) (z : Euc d) : Option (closedCellsMeeting T V) :=
  if h : (closestVertices T V z).Nonempty then
    some (Function.argminOn (fun v : closedCellsMeeting T V => e v) _ h)
  else if h' : (nearVertices T V z).Nonempty then
    some (Function.argminOn (fun v : closedCellsMeeting T V => e v) _ h')
  else none

variable {T V}

/-- The start rule when the minimum is attained: the first closest vertex. -/
theorem startRule_of_nonempty {e : T.V → ℕ} {z : Euc d} (h : (closestVertices T V z).Nonempty) :
    ∃ v, startRule T V e z = some v ∧ v ∈ closestVertices T V z ∧ ∀ w ∈ closestVertices T V z, e v ≤ e w := by
  classical
  refine ⟨Function.argminOn (fun v : closedCellsMeeting T V => e v) _ h, ?_, Function.argminOn_mem _ _ h,
    fun w hw => Function.argminOn_le (fun v : closedCellsMeeting T V => e v) _ hw⟩
  simp [startRule, h]

/-- The start rule when the minimum is not attained: the first vertex within twice the mesh size. -/
theorem startRule_of_empty {e : T.V → ℕ} {z : Euc d} (h : ¬ (closestVertices T V z).Nonempty)
    (h' : (nearVertices T V z).Nonempty) :
    ∃ v, startRule T V e z = some v ∧ v ∈ nearVertices T V z ∧ ∀ w ∈ nearVertices T V z, e v ≤ e w := by
  classical
  refine ⟨Function.argminOn (fun v : closedCellsMeeting T V => e v) _ h', ?_, Function.argminOn_mem _ _ h',
    fun w hw => Function.argminOn_le (fun v : closedCellsMeeting T V => e v) _ hw⟩
  simp [startRule, h, h']

/-- **The start rule is the printed one**: for an enumeration (an injective `e`), `startRule T V e z = some v` iff `v` is
the closest vertex of `V̄[V]` to `z` that comes first in the enumeration, or, if no closest vertex exists, the first vertex
of `V̄[V]` within twice the mesh size of `z`. -/
theorem startRule_eq_some_iff {e : T.V → ℕ} (he : Function.Injective e) {z : Euc d} {v : closedCellsMeeting T V} :
    startRule T V e z = some v ↔
      ((closestVertices T V z).Nonempty ∧ v ∈ closestVertices T V z ∧ ∀ w ∈ closestVertices T V z, e v ≤ e w) ∨
      (¬ (closestVertices T V z).Nonempty ∧ v ∈ nearVertices T V z ∧ ∀ w ∈ nearVertices T V z, e v ≤ e w) := by
  have huniq : ∀ {S : Set (closedCellsMeeting T V)} {a b : closedCellsMeeting T V}, a ∈ S → b ∈ S →
      (∀ w ∈ S, e a ≤ e w) → (∀ w ∈ S, e b ≤ e w) → a = b := fun ha hb hle₁ hle₂ =>
    Subtype.ext (he (le_antisymm (hle₁ _ hb) (hle₂ _ ha)))
  by_cases h : (closestVertices T V z).Nonempty
  · obtain ⟨v₀, hv₀, hm, hle⟩ := startRule_of_nonempty (e := e) h
    rw [hv₀]
    constructor
    · rintro ⟨⟩
      exact Or.inl ⟨h, hm, hle⟩
    · rintro (⟨-, hv, hvle⟩ | ⟨hne, -⟩)
      · rw [huniq hm hv hle hvle]
      · exact absurd h hne
  · by_cases h' : (nearVertices T V z).Nonempty
    · obtain ⟨v₀, hv₀, hm, hle⟩ := startRule_of_empty (e := e) h h'
      rw [hv₀]
      constructor
      · rintro ⟨⟩
        exact Or.inr ⟨h, hm, hle⟩
      · rintro (⟨hne, -⟩ | ⟨-, hv, hvle⟩)
        · exact absurd hne h
        · rw [huniq hm hv hle hvle]
    · have hnone : startRule T V e z = none := by
        classical
        simp [startRule, h, h']
      rw [hnone]
      constructor
      · intro hc
        cases hc
      · rintro (⟨hne, -⟩ | ⟨-, hv, -⟩)
        · exact absurd hne h
        · exact absurd ⟨v, hv⟩ h'

/-- For `z ∈ V` there is a vertex of `V̄[V]` within twice the mesh of `z` (when the mesh is finite). -/
theorem nearVertices_nonempty (hd : 2 ≤ d) (hZ : CoversWithZeroPerimeter T V) (hVo : IsOpen V) {z : Euc d}
    (hz : z ∈ V) (hmesh : T.mesh ≠ ⊤) : (nearVertices T V z).Nonempty := by
  obtain ⟨v, hv, hle⟩ := exists_mem_cellsMeeting_edist_le_two_mesh T hd hZ hVo hz hmesh
  exact ⟨⟨v, subset_closedCellsMeeting T V hv⟩, hle⟩

/-- A closest vertex is within twice the mesh of `z ∈ V`. -/
theorem closestVertices_subset_nearVertices (hd : 2 ≤ d) (hZ : CoversWithZeroPerimeter T V) (hVo : IsOpen V)
    {z : Euc d} (hz : z ∈ V) (hmesh : T.mesh ≠ ⊤) : closestVertices T V z ⊆ nearVertices T V z := by
  intro v hv
  obtain ⟨w, hw⟩ := nearVertices_nonempty hd hZ hVo hz hmesh
  have h1 : dist (T.pos v) z ≤ dist (T.pos w) z := hv w
  calc edist (T.pos v) z ≤ edist (T.pos w) z := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal h1
    _ ≤ 2 * T.mesh := hw

/-- **The start rule is well defined** for `z ∈ V` when the mesh is finite (in particular for all large `n`). -/
theorem exists_startRule_eq_some (hd : 2 ≤ d) (hZ : CoversWithZeroPerimeter T V) (hVo : IsOpen V) (e : T.V → ℕ)
    {z : Euc d} (hz : z ∈ V) (hmesh : T.mesh ≠ ⊤) : ∃ v, startRule T V e z = some v := by
  by_cases h : (closestVertices T V z).Nonempty
  · obtain ⟨v, hv, -⟩ := startRule_of_nonempty (e := e) h
    exact ⟨v, hv⟩
  · obtain ⟨v, hv, -⟩ := startRule_of_empty (e := e) h (nearVertices_nonempty hd hZ hVo hz hmesh)
    exact ⟨v, hv⟩

/-- **The start `z^n` is within `2ε_n` of `z`** (survey A, gap M2(a)). -/
theorem edist_startRule_le (hd : 2 ≤ d) (hZ : CoversWithZeroPerimeter T V) (hVo : IsOpen V) {e : T.V → ℕ}
    {z : Euc d} (hz : z ∈ V) (hmesh : T.mesh ≠ ⊤) {v : closedCellsMeeting T V} (hv : startRule T V e z = some v) :
    edist (T.pos v) z ≤ 2 * T.mesh := by
  by_cases h : (closestVertices T V z).Nonempty
  · obtain ⟨v', hv', hm, -⟩ := startRule_of_nonempty (e := e) h
    rw [hv] at hv'
    cases hv'
    exact closestVertices_subset_nearVertices hd hZ hVo hz hmesh hm
  · by_cases h' : (nearVertices T V z).Nonempty
    · obtain ⟨v', hv', hm, -⟩ := startRule_of_empty (e := e) h h'
      rw [hv] at hv'
      cases hv'
      exact hm
    · exact absurd (nearVertices_nonempty hd hZ hVo hz hmesh) h'

end StartRule

/-! ## Tiling sequences -/

section Sequence

variable {G : ℕ → OrthogonalTiling d} {U V D : Set (Euc d)}

/-- Eventually the mesh is finite (it tends to `0`). -/
theorem eventually_mesh_ne_top (hG : IsTilingSequenceFor G D) :
    ∀ᶠ n in atTop, (G n).mesh ≠ ⊤ :=
  (hG.mesh.eventually_lt_const (zero_lt_one (α := ℝ≥0∞))).mono fun _ hn => (hn.trans ENNReal.one_lt_top).ne

/-- **The start rule in the setting of §1.4**: for all large `n` and all `z ∈ V`, the rule gives a vertex `z^n` of
`V̄_n[V]`, and every such vertex is within `2ε_n` of `z`. -/
theorem eventually_startRule (h : Domains d U V D) (hG : IsTilingSequenceFor G D) (e : (n : ℕ) → (G n).V → ℕ) :
    ∀ᶠ n in atTop, ∀ z ∈ V, (∃ v, startRule (G n) V (e n) z = some v) ∧
      ∀ v, startRule (G n) V (e n) z = some v → edist ((G n).pos v) z ≤ 2 * (G n).mesh := by
  filter_upwards [eventually_mesh_ne_top hG] with n hn z hz
  have hZ : CoversWithZeroPerimeter (G n) V := (hG.covers n).mono h.V_subset_D
  exact ⟨exists_startRule_eq_some h.two_le hZ h.isOpen_V (e n) hz hn,
    fun v hv => edist_startRule_le h.two_le hZ h.isOpen_V hz hn hv⟩

/-- `sup_{z ∈ V} ‖z^n - z‖ → 0` for the start rule: for every `ε > 0`, eventually every `z^n` given by the rule is within `ε`
of `z`. -/
theorem eventually_dist_startRule_le (h : Domains d U V D) (hG : IsTilingSequenceFor G D)
    (e : (n : ℕ) → (G n).V → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ V, ∀ v, startRule (G n) V (e n) z = some v → dist ((G n).pos v) z ≤ ε := by
  have hlim : Tendsto (fun n => 2 * (G n).mesh) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hG.mesh (Or.inr ENNReal.ofNat_ne_top)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  filter_upwards [eventually_startRule h hG e, hlim.eventually_lt_const hpos] with n hn hlt z hz v hv
  have h1 := ((hn z hz).2 v hv).trans_lt hlt
  rw [edist_dist] at h1
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).1 h1).le

end Sequence

end ParameterizedWalk.Revised
