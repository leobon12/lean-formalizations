import PositiveQMetric.S18.O1PersChart

/-!
# O1-Pers, part 3: persistence of the limit configuration's certificate (QAUDIT-9 §N, N4.6)

**Target (§N, N4.6).** A certificate of the limit configuration `yinf` of a convergent sequence `y k → yinf`
(`O1CfgConv`), whose charts use RETAINED successful annuli, is a valid certificate for all late `y k`
(Lemma 13.25, second part, paper 3983–3989; Lemma 13.28, 4158–4161; S17's `WallCertificate.eventually_valid`).

**What persists, and from what** (§N's table, N2):
* lower tests (outer wall, cut walls, cut neighbourhoods): from epigraph convergence of `A` and room `κ`
  (`S17.eventually_wallLower`, `S17.eventually_setLower`, inside `eventually_valid`);
* upper routes (stub, network, cut middle): from epigraph convergence of `B` and convergence at rational pairs,
  through `S11.quantitativeRationalLinkRecoveryInput_of_lsc` (`o1pers_quantInput`) and per-route recovery with
  fixed rational endpoints (`o1pers_routes_finite`);
* leaf and cut charts: NOT from a convergence — from the approximants' all-arm successes at the charts' own
  annuli (the retained bits, `O1CfgConv`'s last clause) and the recovered reference germs from rational anchors
  (`o1pers_strict_persist`);
* comparability: a property of each approximant (`hcomp`);
* insertion routes: S17's port-menu persistence (`S17.eventually_insertionRoutes(_of_menus)`); kept as the named
  input `hins` (Lemma 13.23's covering of the approximants' eligible contacts, which needs N4.5c).

**Why the anchors must be finite sets of rational points (finding, §2 of the report).** `Valid` asks, for the
approximant, a route between EVERY two anchors (`stubRoute`, `networkRoute`, `cutMiddleRoute`) and a chart whose
contacts are close to an anchor. Recovery fixes the endpoints of a recovered path only at rational points
(`QuantitativeRationalLinkRecoveryInput`'s last two clauses), and gives one tail per pair. The landed construction
(`o1geo_exists_cert_conv`, `S17/Construction.lean`) takes the anchors to be compact pieces of the limit's stub and
tree arcs (`leafH := Fr.stub i ∩ {ρ ≤ q}`, `cutH := Fr.T ∩ slab R s`): an uncountable set of points of the limit's
arcs, at which the approximants need not even be at finite distance from each other. The persistable form
`O1PersCert` therefore records finite rational anchor sets; the exposing chart lemma `o1pers_exists_charts`
produces such anchors (each joined to the arc inside its hole by a path of length `< ε`).

* `O1PersCert` — a persistable certificate of the limit pair: room `κ` in the lower tests, finite rational anchors,
  limit routes with room inside open subsets of the constraints, and exposed charts with retained annuli.
* `O1PersIns` — the insertion clause of `Valid` for one metric.
* **`o1pers_valid`** — `∀ᶠ k, cert.Valid (y k).A (y k).B (eligible k)`.
* `o1pers_signedContract` — the same profile's signed contract in every late approximant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-- **A persistable certificate** of the limit pair `(Dinf, Einf)` for the literal certificate `cert`: room `κ` in
the three lower tests; finite sets of rational anchors; limit routes between anchors inside open subsets of their
constraints, strictly below their budgets; leaf and cut holes that are finite unions of exposed point charts with
annuli in the success set `success`, rational anchors among the gate's anchors and contact locations inside the
gate's location set. -/
structure O1PersCert {A : Type*} (Dinf Einf : LSCMetric (Space d)) (cert : WallCertificate (Space d))
    (inner outer : A → RationalCube d) (work : A → Set (Space d)) (success : A → Prop) (C0 : ℝ≥0)
    (κ : ℝ) where
  κ_pos : 0 < κ
  T_nonneg : 0 ≤ cert.T
  outerRoom : ∀ x y : cert.outerWall.constraint, cert.outerWall.coordinate x = cert.outerWall.low →
    cert.outerWall.coordinate y = cert.outerWall.high →
    ENNReal.ofReal (cert.aWall + κ) ≤ Dinf.toExtMetric.internal cert.outerWall.constraint (x, y)
  cutWallRoom : ∀ R s, ∀ x y : (cert.cutWall R s).constraint,
    (cert.cutWall R s).coordinate x = (cert.cutWall R s).low →
    (cert.cutWall R s).coordinate y = (cert.cutWall R s).high →
    ENNReal.ofReal (cert.cutWallLow R s + κ) ≤
      Dinf.toExtMetric.internal (cert.cutWall R s).constraint (x, y)
  cutRoom : ∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
    x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
    ENNReal.ofReal (cert.cutLow R + κ) ≤ Dinf.toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩)
  cutK_compact : ∀ R, IsCompact (cert.cutK R)
  cutJ_compact : ∀ R s, IsCompact (cert.cutJ R s)
  cutJ_cutK : ∀ R s, cert.cutJ R s ⊆ cert.cutK R
  leafAnc : Fin cert.m → Finset (Fin d → ℚ)
  leafH_eq : ∀ i, cert.leafH i = HigherDimLFPP.ratPt '' (leafAnc i : Set (Fin d → ℚ))
  cutAnc : Fin cert.nr → Bool → Finset (Fin d → ℚ)
  cutH_eq : ∀ R s, cert.cutH R s = HigherDimLFPP.ratPt '' (cutAnc R s : Set (Fin d → ℚ))
  stubO : Fin cert.m → Set (Space d)
  stubO_open : ∀ i, IsOpen (stubO i)
  stubO_sub : ∀ i, stubO i ⊆ cert.leafK i
  stubRoute : ∀ i, ∀ a ∈ leafAnc i, ∀ b ∈ leafAnc i,
    ∃ γ : Path (Einf.toExtMetric.pt (HigherDimLFPP.ratPt a)) (Einf.toExtMetric.pt (HigherDimLFPP.ratPt b)),
      (∀ t, Einf.toExtMetric.val (γ t) ∈ stubO i) ∧ pathLength γ < ENNReal.ofReal (cert.stub i)
  netO : Set (Space d)
  netO_open : IsOpen netO
  netO_sub : netO ⊆ cert.buffers cert.genIndex
  netRoute : ∀ i j, ∀ a ∈ leafAnc i, ∀ b ∈ leafAnc j,
    ∃ γ : Path (Einf.toExtMetric.pt (HigherDimLFPP.ratPt a)) (Einf.toExtMetric.pt (HigherDimLFPP.ratPt b)),
      (∀ t, Einf.toExtMetric.val (γ t) ∈ netO) ∧ pathLength γ < ENNReal.ofReal cert.LT
  midO : Fin cert.nr → Set (Space d)
  midO_open : ∀ R, IsOpen (midO R)
  midO_sub : ∀ R, midO R ⊆ cert.upperTube ∩ cert.U
  midRoute : ∀ R, ∀ a ∈ cutAnc R false, ∀ b ∈ cutAnc R true,
    ∃ γ : Path (Einf.toExtMetric.pt (HigherDimLFPP.ratPt a)) (Einf.toExtMetric.pt (HigherDimLFPP.ratPt b)),
      (∀ t, Einf.toExtMetric.val (γ t) ∈ midO R) ∧
        pathLength γ < ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)
  leafι : Fin cert.m → Type
  leafFin : ∀ i, Finite (leafι i)
  leafChartO : Fin cert.m → Set (Space d)
  leafChartO_open : ∀ i, IsOpen (leafChartO i)
  leafChartO_sub : ∀ i, leafChartO i ⊆ cert.leafK i
  leafPC : ∀ i, leafι i →
    O1PersPointChart Einf.toExtMetric inner outer work success C0 cert.T cert.δ₀ (leafChartO i)
  leafHole_eq : ∀ i, cert.leafHole i = ⋃ j, (leafPC i j).hole
  leaf_gate : ∀ i j, obox (leafPC i j).c (leafPC i j).ρ ⊆ cert.leafOuter i
  leaf_anchor : ∀ i j, (leafPC i j).q ∈ leafAnc i
  leaf_loc : ∀ i j, (leafPC i j).loc ⊆ cert.leafJ i
  cutι : Fin cert.nr → Bool → Type
  cutFin : ∀ R s, Finite (cutι R s)
  cutChartO : Fin cert.nr → Bool → Set (Space d)
  cutChartO_open : ∀ R s, IsOpen (cutChartO R s)
  cutChartO_sub : ∀ R s, cutChartO R s ⊆ cert.cutKc R s
  cutPC : ∀ R s, cutι R s →
    O1PersPointChart Einf.toExtMetric inner outer work success C0 cert.T cert.δ₀ (cutChartO R s)
  cutHole_eq : ∀ R s, cert.cutHole R s = ⋃ j, (cutPC R s j).hole
  cut_gate : ∀ R s j, obox (cutPC R s j).c (cutPC R s j).ρ ⊆ cert.cutOuter R s
  cut_anchor : ∀ R s j, (cutPC R s j).q ∈ cutAnc R s
  cut_loc : ∀ R s j, (cutPC R s j).loc ⊆ cert.cutJ R s

/-- The insertion clause of `WallCertificate.Valid` for the metric `E` and the eligible set `eligible`. -/
def O1PersIns (cert : WallCertificate (Space d)) (E : LSCMetric (Space d))
    (eligible : Set (Space d × Space d)) : Prop :=
  ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
    (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
    (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
    (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
    pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
    HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) left ≤
      ENNReal.ofReal cert.η₀ ∧
    HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.toExtMetric.val) right ≤
      ENNReal.ofReal cert.η₀ ∧
    (∀ t, E.toExtMetric.val (tree t) ∈ cert.upperTube) ∧
    (∀ t, E.toExtMetric.val (left t) ∈ cert.Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ cert.Ui) ∧
    (∀ t, E.toExtMetric.val (tree t) ∈ cert.Ui)

/-- Retained bits: finitely many bits that are `true` in the limit are `true` in every late configuration. -/
theorem o1pers_bits_eventually {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {ι : Type*} [Finite ι] (idx : ι → ℕ) (h : ∀ j, yinf.bit (idx j) = true) :
    ∀ᶠ k in atTop, ∀ j, (y k).bit (idx j) = true :=
  Filter.eventually_all.mpr fun j => (hconv.2.2.2.2 (idx j)).mono fun _ hk => hk.trans (h j)

/-- The retained annuli of a finite family of exposed point charts succeed in every late configuration. -/
theorem o1pers_chart_bits {A : Type*} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    {inner outer : A → RationalCube d} {work : A → Set (Space d)} (code : A → ℕ) {C0 : ℝ≥0} {T δ₀ : ℝ}
    {O : Set (Space d)} {ι : Type*} [Finite ι]
    (pc : ι → O1PersPointChart yinf.B.toExtMetric inner outer work (fun a => yinf.bit (code a) = true) C0 T δ₀ O) :
    ∀ᶠ k in atTop, ∀ j i, (fun a => (y k).bit (code a) = true) ((pc j).ann i) := by
  refine Filter.eventually_all.mpr fun j => ?_
  exact o1pers_bits_eventually hconv (fun i => code ((pc j).ann i)) (pc j).succ

/-- **N4.6: persistence of the limit configuration's certificate.** A persistable certificate of the limit
configuration (`O1PersCert`, with the charts' annuli in the limit's success set `bit = true`) is a valid
certificate for every late configuration, given:
* the per-configuration regularity: comparability with the certificate's constants, the connector input at the
  annuli with bit `true`, length metric and bounded balls for `B`;
* the limit's regularity: bounded balls and rational density at nonsingular points for `B`;
* the insertion clause for the eligible sets (`hins`; S17's port-menu persistence). -/
theorem o1pers_valid {A : Type*} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (cert : WallCertificate (Space d)) (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (code : A → ℕ) (C0 : ℝ≥0) {κ : ℝ}
    (pc : O1PersCert yinf.A yinf.B cert inner outer work (fun a => yinf.bit (code a) = true) C0 κ)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hcomp : ∀ k, MetricComparable (y k).A.toExtMetric (y k).B.toExtMetric cert.cstar cert.C)
    (hconnK : ∀ k, S11.B_ActualConnectorInput (y k).B.toExtMetric inner outer work
      (fun a => (y k).bit (code a) = true) C0)
    (hLen : ∀ k, (y k).B.toExtMetric.IsLength)
    (hballs : ∀ k (x : Space d), Bornology.IsBounded {z : Space d | (y k).B (z, x) ≤ 1})
    (hbounded : ∀ x : Space d, Bornology.IsBounded {z : Space d | yinf.B (z, x) ≤ 1})
    (hdens : ∀ x : Space d, yinf.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ yinf.B (x, HigherDimLFPP.ratPt q) < θ)
    (eligible : ℕ → Set (Space d × Space d))
    (hins : ∀ᶠ k in atTop, O1PersIns cert (y k).B (eligible k)) :
    ∀ᶠ k in atTop, cert.Valid (y k).A (y k).B (eligible k) := by
  classical
  have hDn := o1pers_metricEpi hconv.1
  have hval : Continuous yinf.B.toExtMetric.val := yinf.B.continuous_val_of_bounded_balls hbounded
  have hquant := o1pers_quantInput hconv.2.1 hconv.2.2.2.1 hLen hballs hbounded hdens
  have hκ := pc.κ_pos
  -- the charts
  have hleaf : ∀ᶠ k in atTop, ∀ i, StrictGateAccess (y k).B.toExtMetric (cert.leafOuter i)
      (cert.leafHole i) (cert.leafΓ (y k).B.toExtMetric i) cert.T := by
    refine Filter.eventually_all.mpr fun i => ?_
    have := pc.leafFin i
    have h := o1pers_strict_persist (En := fun k => (y k).B.toExtMetric) (pc.leafPC i) hval hquant
      (pc.leafChartO_open i) (fun k a => (y k).bit (code a) = true) hconnK
      (o1pers_chart_bits hconv code (pc.leafPC i)) hband hIO pc.T_nonneg (pc.leaf_gate i)
      (pc.leafChartO_sub i)
      (fun j => by rw [pc.leafH_eq i]; exact ⟨_, pc.leaf_anchor i j, rfl⟩) (cert.leafH_K i)
      (pc.leaf_loc i)
    filter_upwards [h] with k hk
    rw [pc.leafHole_eq i]
    exact hk
  have hcut : ∀ᶠ k in atTop, ∀ R s, GateAccessProperty (y k).B.toExtMetric (cert.cutOuter R s)
      (cert.cutHole R s) (cert.cutΓ (y k).B.toExtMetric R s) cert.T := by
    refine Filter.eventually_all.mpr fun R => Filter.eventually_all.mpr fun s => ?_
    have := pc.cutFin R s
    have h := o1pers_strict_persist (En := fun k => (y k).B.toExtMetric) (pc.cutPC R s) hval hquant
      (pc.cutChartO_open R s) (fun k a => (y k).bit (code a) = true) hconnK
      (o1pers_chart_bits hconv code (pc.cutPC R s)) hband hIO pc.T_nonneg (pc.cut_gate R s)
      (pc.cutChartO_sub R s)
      (fun j => by rw [pc.cutH_eq R s]; exact ⟨_, pc.cut_anchor R s j, rfl⟩) (cert.cutH_K R s)
      (pc.cut_loc R s)
    filter_upwards [h] with k hk
    rw [pc.cutHole_eq R s]
    exact hk.gate
  -- the routes
  have hstubR := o1pers_routes_finite hval hquant
    (ι := Σ i : Fin cert.m, (pc.leafAnc i) × (pc.leafAnc i))
    (fun x => x.2.1.1) (fun x => x.2.2.1) (fun x => pc.stubO x.1) (fun x => pc.stubO_open x.1)
    (fun x => ENNReal.ofReal (cert.stub x.1))
    (fun x => pc.stubRoute x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  have hnetR := o1pers_routes_finite hval hquant
    (ι := Σ ij : Fin cert.m × Fin cert.m, (pc.leafAnc ij.1) × (pc.leafAnc ij.2))
    (fun x => x.2.1.1) (fun x => x.2.2.1) (fun _ => pc.netO) (fun _ => pc.netO_open)
    (fun _ => ENNReal.ofReal cert.LT)
    (fun x => pc.netRoute x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  have hmidR := o1pers_routes_finite hval hquant
    (ι := Σ R : Fin cert.nr, (pc.cutAnc R false) × (pc.cutAnc R true))
    (fun x => x.2.1.1) (fun x => x.2.2.1) (fun x => pc.midO x.1) (fun x => pc.midO_open x.1)
    (fun x => ENNReal.ofReal (cert.markUpper x.1 + 2 * cert.ηcut))
    (fun x => pc.midRoute x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
  have hstub : ∀ᶠ k in atTop, ∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
      ∃ γ : Path ((y k).B.toExtMetric.pt p) ((y k).B.toExtMetric.pt q),
        (∀ t, γ t ∈ (y k).B.toExtMetric.pt '' cert.leafK i) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.stub i) := by
    filter_upwards [hstubR] with k hk
    intro i p q hp hq
    rw [pc.leafH_eq i] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    obtain ⟨γ, hγO, hγL⟩ := hk ⟨i, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨γ, fun t => ⟨_, pc.stubO_sub i (hγO t), rfl⟩, hγL⟩
  have hnet : ∀ᶠ k in atTop, ∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
      ∃ γ : Path ((y k).B.toExtMetric.pt p) ((y k).B.toExtMetric.pt q),
        (∀ t, γ t ∈ (y k).B.toExtMetric.pt '' cert.buffers cert.genIndex) ∧
        pathLength γ ≤ ENNReal.ofReal cert.LT := by
    filter_upwards [hnetR] with k hk
    intro i j p q hp hq
    rw [pc.leafH_eq i] at hp
    rw [pc.leafH_eq j] at hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    obtain ⟨γ, hγO, hγL⟩ := hk ⟨(i, j), ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨γ, fun t => ⟨_, pc.netO_sub (hγO t), rfl⟩, hγL⟩
  have hmid : ∀ᶠ k in atTop, ∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
      ∃ γ : Path ((y k).B.toExtMetric.pt p) ((y k).B.toExtMetric.pt q),
        (∀ t, (y k).B.toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut) := by
    filter_upwards [hmidR] with k hk
    intro R p q hp hq
    rw [pc.cutH_eq R false] at hp
    rw [pc.cutH_eq R true] at hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    obtain ⟨γ, hγO, hγL⟩ := hk ⟨R, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨γ, fun t => pc.midO_sub R (hγO t), hγL⟩
  exact cert.eventually_valid (Dn := fun k => (y k).A) (En := fun k => (y k).B) eligible hDn hcomp
    (by linarith : cert.aWall < cert.aWall + κ) pc.outerRoom
    (fun R s => by linarith : ∀ R s, cert.cutWallLow R s < cert.cutWallLow R s + κ) pc.cutWallRoom
    (fun R => by linarith : ∀ R, cert.cutLow R < cert.cutLow R + κ) pc.cutK_compact pc.cutJ_compact
    pc.cutJ_cutK pc.cutRoom hleaf hcut hstub hnet hmid hins

/-- **N4.6, contract form**: the same profile's signed local contract in every late configuration
(`WallCertificate.eventually_signedContract`). -/
theorem o1pers_signedContract {A : Type*} {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf)
    (cert : WallCertificate (Space d)) (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (code : A → ℕ) (C0 : ℝ≥0) {κ : ℝ}
    (pc : O1PersCert yinf.A yinf.B cert inner outer work (fun a => yinf.bit (code a) = true) C0 κ)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hcomp : ∀ k, MetricComparable (y k).A.toExtMetric (y k).B.toExtMetric cert.cstar cert.C)
    (hconnK : ∀ k, S11.B_ActualConnectorInput (y k).B.toExtMetric inner outer work
      (fun a => (y k).bit (code a) = true) C0)
    (hLen : ∀ k, (y k).B.toExtMetric.IsLength)
    (hballs : ∀ k (x : Space d), Bornology.IsBounded {z : Space d | (y k).B (z, x) ≤ 1})
    (hbounded : ∀ x : Space d, Bornology.IsBounded {z : Space d | yinf.B (z, x) ≤ 1})
    (hdens : ∀ x : Space d, yinf.B.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ yinf.B (x, HigherDimLFPP.ratPt q) < θ)
    (eligible : ℕ → Set (Space d × Space d))
    (hins : ∀ᶠ k in atTop, O1PersIns cert (y k).B (eligible k)) :
    ∀ᶠ k in atTop, SignedLocalContract (y k).A.toExtMetric (y k).B.toExtMetric cert.ξ cert.profile
      cert.collector cert.W cert.U cert.Ui cert.A cert.b cert.c1 cert.a cert.ε₀ cert.rRest
      cert.buffers (eligible k) :=
  cert.eventually_signedContract (fun k => eligible k)
    (o1pers_valid hconv cert inner outer work code C0 pc hband hIO hcomp hconnK hLen hballs hbounded hdens
      eligible hins)

end PositiveQMetric

#print axioms PositiveQMetric.o1pers_bits_eventually
#print axioms PositiveQMetric.o1pers_chart_bits
#print axioms PositiveQMetric.o1pers_valid
#print axioms PositiveQMetric.o1pers_signedContract
