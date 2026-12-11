import PositiveQMetric.S18.O1CfgPersChart
import PositiveQMetric.S18.O1Asm3XDefs
import PositiveQMetric.S18.O1Pers
import PositiveQMetric.S18.O1RealData

/-!
# O1-Geo, round 8, steps 3–4: the persistable certificate from the exposed construction

Steps 3 and 4 of O1-Geo's route to `O1PersCoreInputB` (`planning/reports/O1-Geo.md` §10.4, §11; ruling Q74, AUD-N
F4). The exposed construction (`o1asm3T_dataX`, step 2, `S18/O1Asm3X.lean`) runs with an explicit chart family; when
that family consists of the exposed point charts of step 1 (`O1CPCharts.toCharts`, `S18/O1CfgPersChart.lean`), the
holes are fixed BEFORE the profile and are unions of recorded point charts. Here the certificate is re-assembled
around the same profile with:

* **finite rational anchors** — every exposed chart is re-anchored at a rational point inside its hole
  (`O1CPChart.anchor`): leaf anchors anywhere in the hole, cut anchors inside the open upper tube `G ∩ U`; the
  anchor is joined to the chart's centre by a path of length `< t` inside the hole;
* **routes in open sets, strictly below their budgets** — stub routes inside `o1asm3XStubO` (the gate above `r₀`
  with the interior of `V`; the route along the stub lies in the stub, which lies in `int V`: the fix of §10.4 for
  routes along a stub), network routes inside `o1asm3XNetO`, middle routes inside `G ∩ U`; each budget grows by
  `2t` (two anchor legs);
* **room** — the wall and cut thresholds drop by `t` (`aWall = a_W − t`, `cutLow = a' − t`), so the lower tests hold
  with room `κ ≤ t`;
* the **strict reserves** absorb the `t`-changes (`t` small, `o1cpc_exists_pos`); the strict cutoff gives the slack,
  and the carrier below `ρ` gives the margin.

## Main results

* `o1cpc_route` — three paths (the outer two `< ε`) give one path `< L + 2ε` in the common open set;
* **`o1cfgPers_cert`** — from the exposed construction data on the exposed point charts: a certificate with the
  template clauses (`O1RealCertWith`), slack `2κ`, margin `κ`, O1-Pers's persistable form (`O1PersCert`) at room `κ`,
  and the data's comparison constants.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric HigherDimLFPP.DGZ S17

/-! ## §1. Two small lemmas -/

/-- **Three-piece route with strict end legs**: two legs of length `< ε` and a middle route of length `≤ L`, all
inside `S`, give a route of length `< L + 2ε` inside `S` (the last leg reversed). -/
theorem o1cpc_route {X : Type*} (E : ExtMetric X) {x p q y : X} {S : Set X}
    (γ1 : Path (E.pt x) (E.pt p)) (γ2 : Path (E.pt p) (E.pt q)) (γ3 : Path (E.pt y) (E.pt q))
    (h1 : ∀ t, E.val (γ1 t) ∈ S) (h2 : ∀ t, E.val (γ2 t) ∈ S) (h3 : ∀ t, E.val (γ3 t) ∈ S)
    {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hγ1 : pathLength γ1 < ENNReal.ofReal ε) (hγ2 : pathLength γ2 ≤ ENNReal.ofReal L)
    (hγ3 : pathLength γ3 < ENNReal.ofReal ε) :
    ∃ Q : Path (E.pt x) (E.pt y), (∀ t, E.val (Q t) ∈ S) ∧
      pathLength Q < ENNReal.ofReal (L + 2 * ε) := by
  refine ⟨(γ1.trans γ2).trans γ3.symm, ?_, ?_⟩
  · intro t
    have hz : ((γ1.trans γ2).trans γ3.symm) t ∈ range ((γ1.trans γ2).trans γ3.symm) :=
      mem_range_self _
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hz
    rcases hz with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
    · rw [← hu]; exact h1 u
    · rw [← hu]; exact h2 u
    · rw [← hu]; exact h3 u
  · rw [pathLength_trans, pathLength_trans, pathLength_symm]
    have hA : pathLength γ1 + pathLength γ2 ≤ ENNReal.ofReal ε + ENNReal.ofReal L :=
      add_le_add hγ1.le hγ2
    have hAne : pathLength γ1 + pathLength γ2 ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hA
    calc pathLength γ1 + pathLength γ2 + pathLength γ3
        < ENNReal.ofReal ε + ENNReal.ofReal L + ENNReal.ofReal ε :=
          ENNReal.add_lt_add_of_le_of_lt hAne hA hγ3
      _ = ENNReal.ofReal (L + 2 * ε) := by
          rw [← ENNReal.ofReal_add hε hL, ← ENNReal.ofReal_add (add_nonneg hε hL) hε]
          congr 1; ring

/-- A property holding near `0` holds at some positive number. -/
theorem o1cpc_exists_pos {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) : ∃ t, 0 < t ∧ P t := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε / 2, by positivity, hb ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

/-! ## §2. The persistable certificate -/

/-- **Steps 3–4: the persistable certificate from the exposed construction.** Let `Xc` be a family of exposed point
charts (step 1) on S16's frame `Fr`, and `X` the construction data (`O1Asm3XGeo`, step 2) on `Fr` with the charts
`Xc.toCharts`, with the extras of `o1asm3T_dataX`'s output: an open tube `G`, a strict cutoff, the carrier below
`ρ`, and a closed set `V` with the stubs and the network in its interior whose enlarged leaf constraints lie in the
buffers. If `E` has S16's local rational density and `U` is open, there are a certificate, a contact set and
`κ > 0` with: the template clauses (`O1RealCertWith`), the slack `2κ` at any exponent `ξ'`, the carrier margin `κ`,
O1-Pers's persistable form (`O1PersCert`: finite rational anchors, routes in open sets strictly below their budgets,
room `κ`, the exposed charts re-anchored), and the comparison constants of the data. -/
theorem o1cfgPers_cert {p : Parameters} {D E : Rule p} {r : ℝ} {w : Space p.d}
    {θ : T18PDc3bArmData p.d} {h : Distribution p.d} {n : ℕ} {U W : Set (Space p.d)} {aWall : ℝ}
    {a' : Fin n → ℝ}
    {Fr : O1GeoFrame (D (t18wlRec r w h)).toExtMetric (E (t18wlRec r w h)).toExtMetric U W aWall a'}
    {A : Type*} {inner outer : A → RationalCube p.d} {work : A → Set (Space p.d)}
    {success : A → Prop} {C0 : ℝ≥0} {δ₀ Tch : ℝ}
    (Xc : O1CPCharts Fr inner outer work success C0 δ₀ Tch)
    (hval : Continuous (E (t18wlRec r w h)).toExtMetric.val)
    (hconn : S11.B_ActualConnectorInput (E (t18wlRec r w h)).toExtMetric inner outer work success C0)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) (hT : 0 ≤ Tch)
    (X : O1Asm3XGeo D E r w θ h Fr (Xc.toCharts hval hconn hband hIO hT))
    (hrd : S16LocalRationalDensityInput (E (t18wlRec r w h)).toExtMetric)
    (hUo : IsOpen U) (hUθ : θ.base.U = U) (hWθ : θ.base.W = W)
    (hGo : IsOpen X.G) (hstrict : X.C * θ.base.A / X.lamM < Tch)
    (hZρ : X.Z ⊆ {y | Fr.q y < o1geoρ Fr})
    (V : Set (Space p.d)) (hVc : IsClosed V) (hVint : (⋃ i, Fr.stub i) ∪ X.Net ⊆ interior V)
    (hbufLX : ∀ i, o1asm3XLeafK Fr V i ⊆ θ.base.buffers (X.leafIndex i))
    (hbufGX : (⋃ i, o1asm3XLeafK Fr V i) ∪ V ⊆ θ.base.buffers X.genIndex) (ξ' : ℝ) :
    ∃ (cert : WallCertificate (Space p.d)) (eX : Set (Space p.d × Space p.d)) (κ : ℝ), 0 < κ ∧
      O1RealCertWith D E r w θ h cert eX ∧ O1RobustSlack cert ξ' (2 * κ) ∧
      {x | ∃ y ∈ cert.Z, cubicalRadius (x - y) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i ∧
      Nonempty (O1PersCert (D (t18wlRec r w h)) (E (t18wlRec r w h)) cert inner outer work success C0 κ) ∧
      cert.cstar = X.cstar ∧ cert.C = X.C := by
  classical
  have hqc : Continuous Fr.q := Fr.continuous_q
  let Lq : Set (Space p.d) := {y | Fr.q y ≤ Fr.r₃}
  let ρ : ℝ := o1geoρ Fr
  have hρ1 : ρ < Fr.r₁ := by simp only [ρ, o1geoρ]; linarith [Fr.h₀₁]
  have h₀₃ : Fr.r₀ < Fr.r₃ := Fr.h₀₁.trans (Fr.h₁₂.trans Fr.h₂₃)
  have hLqW : Lq ⊆ W := fun y hy => (X.hLUW hy).2
  have hLqU : Lq ⊆ U := fun y hy => (X.hLUW hy).1
  have hr₀Lq : {y | Fr.q y ≤ Fr.r₀} ⊆ Lq := fun y hy => le_trans hy h₀₃.le
  have hgateW : ∀ i, closure (Fr.cut.gate i) ⊆ U ∩ W := Fr.cut.gate_buffer
  -- the charts' regions
  have hOLo : ∀ i, IsOpen (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}) := fun i =>
    (Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc)
  have hOCo : ∀ R s, IsOpen (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}) := fun R s =>
    (isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const)
  have hOLK : ∀ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ o1asm3XLeafK Fr V i := fun i x hx =>
    ⟨subset_closure hx.1, Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hx.2)⟩
  have hOCK : ∀ R s, cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ⊆ {y | Fr.q y ≤ Fr.r₀} :=
    fun R s x hx => (show Fr.q x < Fr.r₀ from hx.2).le
  have hVstub : ∀ i, Fr.stub i ⊆ interior V := fun i x hx =>
    hVint (Or.inl (mem_iUnion.mpr ⟨i, hx⟩))
  have hOstubO : ∀ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ o1asm3XStubO Fr V i := fun i x hx =>
    ⟨hx.1, Or.inl hx.2⟩
  have hOnetO : ∀ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ o1asm3XNetO Fr V := fun i x hx =>
    Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have hleafKc : ∀ i, IsCompact (o1asm3XLeafK Fr V i) := o1asm3X_leafK_compact Fr V hVc
  -- the cut routes between the tree's anchors in the slabs
  have k0 : S16CutMenu := ⟨0, by norm_num, by norm_num⟩
  have hcutC : ∀ R (c c' : Space p.d), c ∈ Fr.T ∩ o1geoSlab Fr R false →
      c' ∈ Fr.T ∩ o1geoSlab Fr R true →
      ∃ Q : Path ((E (t18wlRec r w h)).toExtMetric.pt c) ((E (t18wlRec r w h)).toExtMetric.pt c'),
        (∀ u, (E (t18wlRec r w h)).toExtMetric.val (Q u) ∈ X.G ∩ U) ∧
        pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R) := by
    intro R c c' hc hc'
    obtain ⟨j, rfl⟩ := Fr.cutCover_u R c hc.1 hc.2
    obtain ⟨k, rfl⟩ := Fr.cutCover_v R c' hc'.1 hc'.2
    exact X.hcut R j k
  have hTGU : ∀ R s, ∀ c ∈ Fr.T ∩ o1geoSlab Fr R s, c ∈ X.G ∩ U := by
    intro R s c hc
    cases s
    · obtain ⟨j, rfl⟩ := Fr.cutCover_u R c hc.1 hc.2
      obtain ⟨Q, hQ, -⟩ := X.hcut R j k0
      have h0 := hQ 0
      rw [Path.source] at h0
      exact h0
    · obtain ⟨k, rfl⟩ := Fr.cutCover_v R c hc.1 hc.2
      obtain ⟨Q, hQ, -⟩ := X.hcut R k0 k
      have h1 := hQ 1
      rw [Path.target] at h1
      exact h1
  -- the small number `t`: the strict reserves absorb it
  have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), t < X.aW := gt_mem_nhds X.haW
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R, t < a' R :=
    Filter.eventually_all.mpr fun R => gt_mem_nhds (Fr.cut.positive_cutLower R)
  have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * θ.base.A < X.BM * (X.aW - t) :=
    continuousAt_const.eventually_lt (by fun_prop : Continuous fun t : ℝ => X.BM * (X.aW - t)).continuousAt
      (by simpa using X.hwall)
  have e4 : ∀ᶠ t in 𝓝 (0 : ℝ), (2 * X.η₀ + X.lamP * (X.LT + 2 * t)) / X.cstar < θ.base.a / 2 :=
    (by fun_prop : Continuous fun t : ℝ => (2 * X.η₀ + X.lamP * (X.LT + 2 * t)) / X.cstar).continuousAt.eventually_lt
      continuousAt_const (by simpa using X.hinsres)
  have e5 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R, 2 * X.BP * X.δ + X.lamP * ((Fr.cutLen R + 2 * t) + 2 * X.ηcut) <
      X.cprime * X.lamM * (a' R - t) :=
    Filter.eventually_all.mpr fun R =>
      (by fun_prop : Continuous fun t : ℝ =>
        2 * X.BP * X.δ + X.lamP * ((Fr.cutLen R + 2 * t) + 2 * X.ηcut)).continuousAt.eventually_lt
        (by fun_prop : Continuous fun t : ℝ => X.cprime * X.lamM * (a' R - t)).continuousAt
        (by simpa using X.hshort R)
  have e6 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R, θ.base.b < X.lamM * (a' R - t) :=
    Filter.eventually_all.mpr fun R =>
      continuousAt_const.eventually_lt
        (by fun_prop : Continuous fun t : ℝ => X.lamM * (a' R - t)).continuousAt
        (by simpa using X.hthr R)
  have e7 : ∀ᶠ t in 𝓝 (0 : ℝ), (∑ i, (2 * X.δ + (Fr.stubLen i + 2 * t))) < X.ε₀ :=
    (by fun_prop : Continuous fun t : ℝ => ∑ i, (2 * X.δ + (Fr.stubLen i + 2 * t))).continuousAt.eventually_lt
      continuousAt_const (by simpa using X.hinact)
  have e8 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * X.δ + (X.LT + 2 * t) < X.rRest :=
    (by fun_prop : Continuous fun t : ℝ => 2 * X.δ + (X.LT + 2 * t)).continuousAt.eventually_lt
      continuousAt_const (by simpa using X.hgen)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t < X.aW ∧ (∀ R, t < a' R) ∧ 2 * θ.base.A < X.BM * (X.aW - t) ∧
      (2 * X.η₀ + X.lamP * (X.LT + 2 * t)) / X.cstar < θ.base.a / 2 ∧
      (∀ R, 2 * X.BP * X.δ + X.lamP * ((Fr.cutLen R + 2 * t) + 2 * X.ηcut) <
        X.cprime * X.lamM * (a' R - t)) ∧
      (∀ R, θ.base.b < X.lamM * (a' R - t)) ∧
      (∑ i, (2 * X.δ + (Fr.stubLen i + 2 * t))) < X.ε₀ ∧ 2 * X.δ + (X.LT + 2 * t) < X.rRest := by
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with t h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨t, ht, ht1, ht2, hres_wall, hres_ins, hres_short, hres_thr, hres_inact, hres_gen⟩ :=
    o1cpc_exists_pos hev
  -- the rational anchors of the leaf charts
  have hLa : ∀ i (j : Xc.ιL i), ∃ pc : O1PersPointChart (E (t18wlRec r w h)).toExtMetric inner outer work
      success C0 Tch δ₀ (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}),
      pc.c = (Xc.chL i j).c ∧ pc.ρ = (Xc.chL i j).ρ ∧ pc.hole = (Xc.chL i j).hole ∧
      pc.loc = (Xc.chL i j).loc ∧
      ∃ γ : Path ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt pc.q))
          ((E (t18wlRec r w h)).toExtMetric.pt (Xc.chL i j).c),
        (∀ u, (E (t18wlRec r w h)).toExtMetric.val (γ u) ∈
          (Xc.chL i j).hole ∩ (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}) ∩ univ) ∧
        pathLength γ < ENNReal.ofReal t :=
    fun i j => (Xc.chL i j).anchor hrd (hOLo i) hIO isOpen_univ (mem_univ _) ht
  choose pcL hpcLc hpcLρ hpcLh hpcLl hpcLγ using hLa
  choose γL hγL hγLlen using hpcLγ
  -- the rational anchors of the cut charts, inside the open tube `G ∩ U`
  have hCa : ∀ R s (j : Xc.ιC R s), ∃ pc : O1PersPointChart (E (t18wlRec r w h)).toExtMetric inner outer
      work success C0 Tch δ₀ (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}),
      pc.c = (Xc.chC R s j).c ∧ pc.ρ = (Xc.chC R s j).ρ ∧ pc.hole = (Xc.chC R s j).hole ∧
      pc.loc = (Xc.chC R s j).loc ∧
      ∃ γ : Path ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt pc.q))
          ((E (t18wlRec r w h)).toExtMetric.pt (Xc.chC R s j).c),
        (∀ u, (E (t18wlRec r w h)).toExtMetric.val (γ u) ∈
          (Xc.chC R s j).hole ∩ (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}) ∩ (X.G ∩ U)) ∧
        pathLength γ < ENNReal.ofReal t :=
    fun R s j => (Xc.chC R s j).anchor hrd (hOCo R s) hIO (hGo.inter hUo)
      (hTGU R s _ (Xc.cC R s j)) ht
  choose pcC hpcCc hpcCρ hpcCh hpcCl hpcCγ using hCa
  choose γC hγC hγClen using hpcCγ
  -- the finite anchor sets
  have hfinL : ∀ i, (range fun j => (pcL i j).q).Finite := fun i => by
    have := Xc.finL i
    exact Set.finite_range _
  have hfinC : ∀ R s, (range fun j => (pcC R s j).q).Finite := fun R s => by
    have := Xc.finC R s
    exact Set.finite_range _
  let leafAnc : Fin n → Finset (Fin p.d → ℚ) := fun i => (hfinL i).toFinset
  let cutAnc : Fin n → Bool → Finset (Fin p.d → ℚ) := fun R s => (hfinC R s).toFinset
  have hleafAnc : ∀ i a, a ∈ leafAnc i ↔ ∃ j, (pcL i j).q = a := fun i a => by
    simp only [leafAnc, Set.Finite.mem_toFinset, mem_range]
  have hcutAnc : ∀ R s a, a ∈ cutAnc R s ↔ ∃ j, (pcC R s j).q = a := fun R s a => by
    simp only [cutAnc, Set.Finite.mem_toFinset, mem_range]
  have hleafH : ∀ i, HigherDimLFPP.ratPt '' (leafAnc i : Set (Fin p.d → ℚ)) ⊆
      Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} := by
    rintro i x ⟨a, ha, rfl⟩
    obtain ⟨j, rfl⟩ := (hleafAnc i a).mp ha
    have hx := (pcL i j).anchor_mem_hole
    rw [hpcLh i j] at hx
    exact (Xc.chL i j).hole_sub hIO hx
  have hcutH : ∀ R s, HigherDimLFPP.ratPt '' (cutAnc R s : Set (Fin p.d → ℚ)) ⊆
      cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} := by
    rintro R s x ⟨a, ha, rfl⟩
    obtain ⟨j, rfl⟩ := (hcutAnc R s a).mp ha
    have hx := (pcC R s j).anchor_mem_hole
    rw [hpcCh R s j] at hx
    exact (Xc.chC R s j).hole_sub hIO hx
  -- the limit routes between anchors, in open sets, strictly below their budgets
  have hstubR : ∀ i, ∀ a ∈ leafAnc i, ∀ b ∈ leafAnc i,
      ∃ γ : Path ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt a))
        ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt b)),
        (∀ u, (E (t18wlRec r w h)).toExtMetric.val (γ u) ∈ o1asm3XStubO Fr V i) ∧
        pathLength γ < ENNReal.ofReal (Fr.stubLen i + 2 * t) := by
    intro i a ha b hb
    obtain ⟨j, rfl⟩ := (hleafAnc i a).mp ha
    obtain ⟨j', rfl⟩ := (hleafAnc i b).mp hb
    obtain ⟨Q, hQ, hQlen⟩ := Fr.stubRoutes i _ (Xc.cL i j).1 _ (Xc.cL i j').1
    exact o1cpc_route _ (γL i j) Q (γL i j') (fun u => hOstubO i (hγL i j u).1.2)
      (fun u => o1asm3X_stub_stubO Fr V hVstub i (hQ u)) (fun u => hOstubO i (hγL i j' u).1.2)
      ht.le (Fr.stubLen_nonneg i) (hγLlen i j) hQlen (hγLlen i j')
  have hnetR : ∀ i i', ∀ a ∈ leafAnc i, ∀ b ∈ leafAnc i',
      ∃ γ : Path ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt a))
        ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt b)),
        (∀ u, (E (t18wlRec r w h)).toExtMetric.val (γ u) ∈ o1asm3XNetO Fr V) ∧
        pathLength γ < ENNReal.ofReal (X.LT + 2 * t) := by
    intro i i' a ha b hb
    obtain ⟨j, rfl⟩ := (hleafAnc i a).mp ha
    obtain ⟨j', rfl⟩ := (hleafAnc i' b).mp hb
    obtain ⟨Q, hQ, hQlen⟩ := X.hNetRoutes i i' _ (Xc.cL i j).1 _ (Xc.cL i' j').1
    exact o1cpc_route _ (γL i j) Q (γL i' j') (fun u => hOnetO i (hγL i j u).1.2)
      (fun u => Or.inl (hVint (Or.inr (hQ u)))) (fun u => hOnetO i' (hγL i' j' u).1.2)
      ht.le X.hLT (hγLlen i j) hQlen (hγLlen i' j')
  have hmidR : ∀ R, ∀ a ∈ cutAnc R false, ∀ b ∈ cutAnc R true,
      ∃ γ : Path ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt a))
        ((E (t18wlRec r w h)).toExtMetric.pt (HigherDimLFPP.ratPt b)),
        (∀ u, (E (t18wlRec r w h)).toExtMetric.val (γ u) ∈ X.G ∩ U) ∧
        pathLength γ < ENNReal.ofReal (Fr.cutLen R + 2 * t) := by
    intro R a ha b hb
    obtain ⟨j, rfl⟩ := (hcutAnc R false a).mp ha
    obtain ⟨j', rfl⟩ := (hcutAnc R true b).mp hb
    obtain ⟨Q, hQ, hQlen⟩ := hcutC R _ _ (Xc.cC R false j) (Xc.cC R true j')
    exact o1cpc_route _ (γC R false j) Q (γC R true j') (fun u => (hγC R false j u).2) hQ
      (fun u => (hγC R true j' u).2) ht.le (Fr.cutLen_nonneg R) (hγClen R false j) hQlen
      (hγClen R true j')
  -- the certificate
  let Ch := Xc.toCharts hval hconn hband hIO hT
  have hholeL_gate : ∀ i, Ch.holeL i ⊆ Fr.cut.gate i := fun i =>
    (Ch.holeL_sub i).trans inter_subset_left
  let body : Set (Space p.d) := Lq ∪ ⋃ i, Ch.holeL i
  let outerWall : CoordinateWall (Space p.d) :=
    { coordinate := ⟨Fr.q, hqc⟩, low := Fr.r₁, high := Fr.r₂, low_lt_high := Fr.h₁₂,
      region := Lq, constraint := Lq, holes := ⋃ i, Ch.holeL i, compact_constraint := X.hLc,
      slab_confinement := fun x hx => hx.1 }
  have hcutconf : ∀ R s, body ∩ (⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩ :
      C(Space p.d, ℝ)) ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Lq := by
    rintro R s x ⟨hx | hx, hxs⟩
    · exact hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact absurd hxs (cutCoordOf_gate_not_slab Fr.cut R s (hholeL_gate i hi))
  let cutWall : Fin n → Bool → CoordinateWall (Space p.d) := fun R s =>
    { coordinate := ⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩,
      low := -(1 / 2), high := 1 / 2, low_lt_high := by norm_num,
      region := body, constraint := Lq, holes := Ch.holeC R s, compact_constraint := X.hLc,
      slab_confinement := hcutconf R s }
  have haW' : 0 < X.aW - t := by linarith
  let cert : WallCertificate (Space p.d) :=
    { cstar := X.cstar, C := X.C, ξ := X.ξ, A := θ.base.A, a := θ.base.a, ε₀ := X.ε₀,
      c1 := θ.base.c1, cprime := X.cprime, b := θ.base.b, rRest := X.rRest, lamMinus := X.lamM,
      lamPlus := X.lamP, Bminus := X.BM, Bplus := X.BP, T := Tch, δ₀ := δ₀, δ := X.δ,
      ηcut := X.ηcut, η₀ := X.η₀, LT := X.LT + 2 * t, aWall := X.aW - t,
      collector := X.Col, W := W, U := U, Ui := θ.base.Ui, L := {y | Fr.q y ≤ Fr.r₂},
      Lin := {y | Fr.q y ≤ ρ}, body := body, profile := θ.base.f, Z := X.Z,
      buffers := θ.base.buffers, m := n, nr := n,
      leafOuter := fun i => Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}, leafHole := Ch.holeL,
      leafK := o1asm3XLeafK Fr V, leafJ := Ch.JL,
      leafH := fun i => HigherDimLFPP.ratPt '' (leafAnc i : Set (Fin p.d → ℚ)),
      stub := fun i => Fr.stubLen i + 2 * t,
      leafIndex := X.leafIndex, genIndex := X.genIndex, leafMark := id,
      outerWall := outerWall, cutWall := cutWall, cutWallLow := fun _ _ => X.aW - t,
      cutOuter := fun R s => cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}, cutHole := Ch.holeC,
      cutKc := fun _ _ => {y | Fr.q y ≤ Fr.r₀}, cutJ := Ch.JC,
      cutH := fun R s => HigherDimLFPP.ratPt '' (cutAnc R s : Set (Fin p.d → ℚ)),
      cutK := fun _ => Lq ∪ ⋃ i, closure (Fr.cut.gate i), cutLow := fun R => a' R - t,
      markUpper := fun R => Fr.cutLen R + 2 * t, upperTube := X.G,
      cstar_pos := X.hcstar, A_nonneg := X.hA, a_pos := X.ha, lamMinus_pos := X.hlamM,
      lamPlus_pos := X.hlamP, Bminus_pos := X.hBM, Bplus_nonneg := X.hBP,
      δ₀_nonneg := X.hδ₀.le, δ₀_lt_δ := X.hδ₀δ, ηcut_nonneg := X.hηcut, η₀_nonneg := X.hη₀,
      LT_nonneg := by linarith [X.hLT], cprime_pos := X.hcprime, cprime_lt := X.hcprime1,
      stub_nonneg := fun i => by linarith [Fr.stubLen_nonneg i],
      markUpper_nonneg := fun R => by linarith [Fr.cutLen_nonneg R],
      cutLow_pos := fun R => by linarith [ht2 R], aWall_pos := haW',
      cutWallLow_pos := fun _ _ => haW',
      reserve_wall := hres_wall, reserve_cutWall := fun _ _ => hres_wall,
      reserve_insertion := hres_ins,
      reserve_shortcut := hres_short, reserve_threshold := hres_thr, reserve_inactive := hres_inact,
      reserve_general := hres_gen, reserve_cutoff := X.hcutoff,
      weight_lower := X.hwlow, weight_upper := X.hwup,
      weight_tube := X.hwG,
      profile_continuous := X.hfc,
      profile_support := X.hcol,
      carrier_compact := X.hZc, carrier_pos := X.hZpos,
      carrier_sub := X.hZsub,
      wall_weight := fun x hx hxh h1 h2 => X.hwOut x hx hxh h1 h2,
      cutWall_weight := fun R s x hx hxh h1 h2 => X.hwCut R s x hx hxh ⟨h1, h2⟩,
      Lin_sub_L := fun x hx => le_trans hx (hρ1.trans Fr.h₁₂).le,
      L_sub_body := fun x hx => Or.inl (le_trans hx Fr.h₂₃.le),
      L_sub_W := fun x hx => hLqW (le_trans hx Fr.h₂₃.le),
      outer_region := fun x hx => by
        rcases hx with hx | hx
        · exact le_trans hx Fr.h₂₃.le
        · show Fr.q x ≤ Fr.r₃
          rw [show Fr.q x = Fr.r₂ from hx]; exact Fr.h₂₃.le,
      outer_constraint_W := hLqW,
      outer_inner := fun x hx => le_trans hx hρ1.le,
      outer_exterior := fun x hx => le_of_lt (not_le.mp hx),
      outer_holes := subset_rfl,
      leafOuter_open := hOLo,
      leafHole_sub := Ch.holeL_sub,
      leafHole_body := fun i x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩),
      leafOuter_W := fun i => (closure_mono inter_subset_left).trans
        ((hgateW i).trans inter_subset_right),
      leafOuter_disjoint := fun i j hij =>
        (Fr.cut.gateDisjoint hij).mono inter_subset_left inter_subset_left,
      leafOuter_buffer := fun i => (hOLK i).trans (hbufLX i),
      leafOuter_gen := fun i => (hOLK i).trans
        ((subset_iUnion (fun i => o1asm3XLeafK Fr V i) i).trans (subset_union_left.trans hbufGX)),
      leafK_buffer := hbufLX,
      leafK_gen := fun i =>
        (subset_iUnion (fun i => o1asm3XLeafK Fr V i) i).trans (subset_union_left.trans hbufGX),
      leafJ_K := fun i => (Ch.JL_sub i).trans (hOLK i),
      leafH_K := fun i => (hleafH i).trans (hOLK i),
      leafJ_outer := Ch.JL_sub, leafJ_compact := Ch.JL_compact,
      leafK_compact := hleafKc,
      leafH_compact := fun i => ((leafAnc i).finite_toSet.image _).isCompact,
      leafMark_injective := Function.injective_id,
      cut_low := fun _ _ => rfl, cut_high := fun _ _ => rfl,
      cut_compatible := fun R x _ => Fr.cut.compatible R x,
      leaf_own_side := fun i x hx => Fr.cut.leafSigns i x hx.1,
      leaf_other_side := fun i R x hR hx => Fr.cut.centralSigns R i hR x hx.1,
      cut_region := fun _ _ => subset_rfl,
      body_W := by
        rintro x (hx | hx)
        · exact hLqW hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact ((hgateW i) (subset_closure (hholeL_gate i hi))).2,
      body_U := by
        rintro x (hx | hx)
        · exact hLqU hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact ((hgateW i) (subset_closure (hholeL_gate i hi))).1,
      cutOuter_open := hOCo,
      cutHole_sub := Ch.holeC_sub,
      cutOuter_W := fun R s => (closure_minimal (inter_subset_right.trans
        fun y (hy : Fr.q y < Fr.r₀) => (show Fr.q y ≤ Fr.r₀ from hy.le))
        (isClosed_le hqc continuous_const)).trans (hr₀Lq.trans hLqW),
      cut_holes := fun _ _ => subset_rfl,
      leaf_cut_disjoint := fun i R s =>
        (cutNbhdOf_disjoint_gate Fr.cut R s i).symm.mono inter_subset_left inter_subset_left,
      body_cutK := by
        rintro R x (hx | hx)
        · exact Or.inl hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨i, subset_closure (hholeL_gate i hi)⟩),
      cutJ_K := fun R s y hy => (show Fr.q y < Fr.r₀ from (Ch.JC_sub R s hy).2).le,
      cutH_K := fun R s => (hcutH R s).trans (hOCK R s),
      cutKc_U := fun R s => hr₀Lq.trans hLqU }
  -- the holes are the re-anchored point charts' holes
  have hLhole : ∀ i, cert.leafHole i = ⋃ j, (pcL i j).hole := fun i =>
    iUnion_congr fun j => (hpcLh i j).symm
  have hChole : ∀ R s, cert.cutHole R s = ⋃ j, (pcC R s j).hole := fun R s =>
    iUnion_congr fun j => (hpcCh R s j).symm
  have hLloc : ∀ i j, (pcL i j).loc ⊆ cert.leafJ i := fun i j => by
    rw [hpcLl i j]; exact subset_iUnion (fun j => (Xc.chL i j).loc) j
  have hCloc : ∀ R s j, (pcC R s j).loc ⊆ cert.cutJ R s := fun R s j => by
    rw [hpcCl R s j]; exact subset_iUnion (fun j => (Xc.chC R s j).loc) j
  have hLgate : ∀ i j, obox (pcL i j).c (pcL i j).ρ ⊆ cert.leafOuter i := fun i j =>
    (obox_subset_cbox _ _).trans (pcL i j).cbox_sub
  have hCgate : ∀ R s j, obox (pcC R s j).c (pcC R s j).ρ ⊆ cert.cutOuter R s := fun R s j =>
    (obox_subset_cbox _ _).trans (pcC R s j).cbox_sub
  have hLq : ∀ i j, HigherDimLFPP.ratPt (pcL i j).q ∈ cert.leafH i := fun i j =>
    ⟨_, (hleafAnc i _).mpr ⟨j, rfl⟩, rfl⟩
  have hCq : ∀ R s j, HigherDimLFPP.ratPt (pcC R s j).q ∈ cert.cutH R s := fun R s j =>
    ⟨_, (hcutAnc R s _).mpr ⟨j, rfl⟩, rfl⟩
  have hvalid : cert.Valid (D (t18wlRec r w h)) (E (t18wlRec r w h)) X.eligible := by
    refine
      { comparable := X.hcomp,
        outerLower := fun x y hx hy => internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal (by linarith [X.haWle] : X.aW - t ≤ aWall)).trans
            (Fr.outerLower x.1 x.2 hx y.1 y.2 hy)),
        cutWallLower := ?_,
        cutLower := fun R x y _ _ hxJ hyJ => internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal (by linarith : a' R - t ≤ a' R)).trans
            (cutLowerTest_of_nbhd Fr.cut R (Ch.JC_sub R false hxJ).1 (Ch.JC_sub R true hyJ).1)),
        leafChart := fun i => by
          have hs := o1pers_strict_limit (pcL i) hval hconn hband hIO hT (hLgate i) (hOLK i)
            (hLq i) (cert.leafH_K i) (hLloc i)
          rw [← hLhole i] at hs
          exact hs,
        cutChart := fun R s => by
          have hs := o1pers_strict_limit (pcC R s) hval hconn hband hIO hT (hCgate R s) (hOCK R s)
            (hCq R s) (cert.cutH_K R s) (hCloc R s)
          rw [← hChole R s] at hs
          exact hs.gate,
        stubRoute := fun i p q hp hq => by
          obtain ⟨a, ha, rfl⟩ := hp
          obtain ⟨b, hb, rfl⟩ := hq
          obtain ⟨γ, hγ, hl⟩ := hstubR i a ha b hb
          exact ⟨γ, fun u => ⟨_, o1asm3X_stubO_sub Fr V i (hγ u), rfl⟩, hl.le⟩,
        networkRoute := fun i j p q hp hq => by
          obtain ⟨a, ha, rfl⟩ := hp
          obtain ⟨b, hb, rfl⟩ := hq
          obtain ⟨γ, hγ, hl⟩ := hnetR i j a ha b hb
          exact ⟨γ, fun u => ⟨_, hbufGX (o1asm3X_netO_sub Fr V (hγ u)), rfl⟩, hl.le⟩,
        cutMiddleRoute := fun R p q hp hq => by
          obtain ⟨a, ha, rfl⟩ := hp
          obtain ⟨b, hb, rfl⟩ := hq
          obtain ⟨γ, hγ, hl⟩ := hmidR R a ha b hb
          exact ⟨γ, hγ, hl.le.trans (ENNReal.ofReal_le_ofReal (by linarith [X.hηcut]))⟩,
        insertionRoute := ?_ }
    · intro R s x y hx hy
      cases s
      · exact internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal (by linarith [X.haWle] : X.aW - t ≤ aWall)).trans
            (Fr.cut.lower_u R x.1 x.2 hx y.1 y.2 hy))
      · exact internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal (by linarith [X.haWle] : X.aW - t ≤ aWall)).trans
            (Fr.cut.lower_v R x.1 x.2 hx y.1 y.2 hy))
    · intro x y hxy
      obtain ⟨p', q', left, right, tree, hl, hr, htr, hwl, hwr, htT, hlU, hrU, htU⟩ := X.hins x y hxy
      exact ⟨p', q', left, right, tree, hl, hr,
        htr.trans (ENNReal.ofReal_le_ofReal (by linarith : X.LT ≤ X.LT + 2 * t)), hwl, hwr, htT, hlU,
        hrU, htU⟩
  -- the template clauses
  have hgB : (⋃ i, closure (Fr.cut.gate i)) ⊆ θ.base.B := iUnion_subset fun i => X.hgateB i
  have hweight : cert.weight = ⇑θ.base.w.toContinuousMap := by
    rw [X.hw]
    rfl
  have hcert : O1RealCertWith D E r w θ h cert X.eligible := by
    refine ⟨hweight, rfl, hWθ.symm, hUθ.symm, rfl, rfl, rfl, rfl, rfl, rfl, X.hε₀, X.hrRest, X.hLB,
      fun i => (closure_mono inter_subset_left).trans (X.hgateB i), fun R s => ?_, ?_,
      fun x hx => X.hLB (le_trans hx Fr.h₂₃.le),
      fun m i => by have h' := X.hotherW m i; rw [hWθ] at h'; exact h',
      fun m i => by have h' := X.hotherU m i; rw [hUθ] at h'; exact h', X.hb0, hvalid, ?_, X.helig⟩
    · exact (closure_minimal (inter_subset_right.trans
        fun y (hy : Fr.q y < Fr.r₀) => (show Fr.q y ≤ Fr.r₀ from hy.le))
        (isClosed_le hqc continuous_const)).trans (hr₀Lq.trans X.hLB)
    · rintro x (hx | hx)
      · exact X.hLB hx
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact X.hgateB i (subset_closure (hholeL_gate i hi))
    · rw [hweight]
      exact θ.base.w.toContinuousMap.continuous.comp X.hDval
  -- the slack window and the carrier's margin
  have hcut' : cert.C * cert.A / cert.lamMinus < cert.T := hstrict
  obtain ⟨εs, hεs, hεball⟩ := Metric.eventually_nhds_iff.mp (o1real_slack_eventually cert ξ' hcut')
  obtain ⟨δm, hδm, hδsub⟩ := X.hZc.exists_cthickening_subset_open
    (isOpen_lt hqc continuous_const) hZρ
  have hs : (0 : ℝ) < Real.sqrt (p.d : ℝ) + 1 := by positivity
  set κ : ℝ := min (min (εs / 4) (δm / (Real.sqrt (p.d : ℝ) + 1))) t with hκdef
  have hκ : 0 < κ := lt_min (lt_min (by positivity) (by positivity)) ht
  have hκ1 : κ ≤ εs / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ δm / (Real.sqrt (p.d : ℝ) + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hκt : κ ≤ t := min_le_right _ _
  refine ⟨cert, X.eligible, κ, hκ, hcert, ?_, ?_, ⟨?_⟩, rfl, rfl⟩
  · apply hεball
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * κ)]
    linarith
  · rintro x ⟨y, hy, hxy⟩
    have hdist : dist x y ≤ δm := by
      rw [dist_eq_norm]
      calc ‖x - y‖ ≤ Real.sqrt (p.d : ℝ) * cubicalRadius (x - y) := norm_le_sqrt_mul_cubicalRadius _
        _ ≤ (Real.sqrt (p.d : ℝ) + 1) * (δm / (Real.sqrt (p.d : ℝ) + 1)) := by
          apply mul_le_mul (by linarith) (hxy.trans hκ2) (norm_nonneg _) hs.le
        _ = δm := by field_simp
    have hxO := hδsub (Metric.mem_cthickening_of_dist_le x y δm _ hy hdist)
    exact Or.inl (show Fr.q x ≤ ρ from le_of_lt hxO)
  · exact
      { κ_pos := hκ
        T_nonneg := hT
        outerRoom := fun x y hx hy => internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal (by linarith [X.haWle] : X.aW - t + κ ≤ aWall)).trans
            (Fr.outerLower x.1 x.2 hx y.1 y.2 hy))
        cutWallRoom := fun R s x y hx hy => by
          cases s
          · exact internal_lower_of_dist_lower _
              ((ENNReal.ofReal_le_ofReal (by linarith [X.haWle] : X.aW - t + κ ≤ aWall)).trans
                (Fr.cut.lower_u R x.1 x.2 hx y.1 y.2 hy))
          · exact internal_lower_of_dist_lower _
              ((ENNReal.ofReal_le_ofReal (by linarith [X.haWle] : X.aW - t + κ ≤ aWall)).trans
                (Fr.cut.lower_v R x.1 x.2 hx y.1 y.2 hy))
        cutRoom := fun R x y _ _ hxJ hyJ => internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal (by linarith : a' R - t + κ ≤ a' R)).trans
            (cutLowerTest_of_nbhd Fr.cut R (Ch.JC_sub R false hxJ).1 (Ch.JC_sub R true hyJ).1))
        cutK_compact := fun R => X.hLc.union (isCompact_iUnion fun i => Fr.cut.compact_gate i)
        cutJ_compact := Ch.JC_compact
        cutJ_cutK := fun R s y hy =>
          Or.inl (le_trans (show Fr.q y < Fr.r₀ from (Ch.JC_sub R s hy).2).le h₀₃.le)
        leafAnc := leafAnc
        leafH_eq := fun _ => rfl
        cutAnc := cutAnc
        cutH_eq := fun _ _ => rfl
        stubO := o1asm3XStubO Fr V
        stubO_open := o1asm3X_stubO_open Fr V
        stubO_sub := o1asm3X_stubO_sub Fr V
        stubRoute := hstubR
        netO := o1asm3XNetO Fr V
        netO_open := o1asm3X_netO_open Fr V
        netO_sub := (o1asm3X_netO_sub Fr V).trans hbufGX
        netRoute := hnetR
        midO := fun _ => X.G ∩ U
        midO_open := fun _ => hGo.inter hUo
        midO_sub := fun _ => subset_rfl
        midRoute := fun R a ha b hb => by
          obtain ⟨γ, hγ, hl⟩ := hmidR R a ha b hb
          exact ⟨γ, hγ, hl.trans_le (ENNReal.ofReal_le_ofReal (by linarith [X.hηcut]))⟩
        leafι := Xc.ιL
        leafFin := Xc.finL
        leafChartO := fun i => Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}
        leafChartO_open := hOLo
        leafChartO_sub := hOLK
        leafPC := pcL
        leafHole_eq := hLhole
        leaf_gate := hLgate
        leaf_anchor := fun i j => (hleafAnc i _).mpr ⟨j, rfl⟩
        leaf_loc := hLloc
        cutι := Xc.ιC
        cutFin := Xc.finC
        cutChartO := fun R s => cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}
        cutChartO_open := hOCo
        cutChartO_sub := hOCK
        cutPC := pcC
        cutHole_eq := hChole
        cut_gate := hCgate
        cut_anchor := fun R s j => (hcutAnc R s _).mpr ⟨j, rfl⟩
        cut_loc := hCloc }

end PositiveQMetric

#print axioms PositiveQMetric.o1cpc_route
#print axioms PositiveQMetric.o1cpc_exists_pos
#print axioms PositiveQMetric.o1cfgPers_cert
