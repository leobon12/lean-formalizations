import PositiveQMetric.S17.CubeGateCharts
import PositiveQMetric.S17.Contract
import PositiveQMetric.S16.TreeRoutes

/-!
# SV-17.12 construction obligation: the metric validity fields from the construction

Definition 13.24 records data "from the construction in Proposition 13.19"
(text lines 3870–3900). This file shows that every metric field of
`WallCertificate.Valid` except insertion follows from construction-level facts
of 13.16–13.19 and SV-11, so no universal bracketing is postulated:

* the wall, cut-wall and cut lower tests follow from the frame's
  *unconstrained* `D`-distance lower bounds (SV-16.8 `S16CutFrameGeometry.lower_u`,
  `.cutLowerTest`, `S16SignedFrame.outerLower`), since the actual constrained
  internal distance dominates `D`;
* the leaf and cut gate charts follow from SV-11.3/SV-11.20 annuli and short
  reference germs at compact anchor sets (`exists_compactGateChart`, Lemma 13.12
  with recorded annuli), placed inside the prescribed gate locations;
* the stub, network and cut-middle routes follow from carrier routes along the
  stubs and the protected tree (SV-16.6 `S16CarrierRoutes`).

The insertion routes stay as a hypothesis; they are produced by SV-17.11's
menu (`exists_recordedPortMenu`) and the exterior pendant accesses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S17

/-- The gate-chart property only improves when the contact set grows. -/
theorem GateAccessProperty.mono {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    {outer hole Γ Γ' : Set X} {T : ℝ} (h : GateAccessProperty E outer hole Γ T)
    (hΓ : Γ ⊆ Γ') : GateAccessProperty E outer hole Γ' T := fun P a b hab hPc hP hPlen hc => by
  obtain ⟨s, hs, hsΓ⟩ := h P a b hab hPc hP hPlen hc
  exact ⟨s, hs, hΓ hsΓ⟩

/-- An unconstrained `D`-distance lower bound gives the constrained one. -/
theorem internal_lower_of_dist_lower {X : Type*} (D : ExtMetric X) {K : Set X} {a : ℝ}
    {x y : K} (h : ENNReal.ofReal a ≤ D (x.1, y.1)) :
    ENNReal.ofReal a ≤ D.internal K (x, y) :=
  h.trans (D.le_internal K (x, y))

/-- Carrier routes along a set inside a constraint give the route field form. -/
theorem route_of_carrierRoutes {X : Type*} (E : ExtMetric X) {S K : Set X} {L : ℝ}
    (hroutes : S16CarrierRoutes E S (ENNReal.ofReal L)) (hSK : S ⊆ K)
    {p q : X} (hp : p ∈ S) (hq : q ∈ S) :
    ∃ γ : Path (E.pt p) (E.pt q), (∀ t, γ t ∈ E.pt '' K) ∧ pathLength γ ≤ ENNReal.ofReal L := by
  obtain ⟨γ, hγ, hlen⟩ := hroutes p hp q hq
  exact ⟨γ, fun t => ⟨E.val (γ t), hSK (hγ t), rfl⟩, hlen⟩

namespace WallCertificate

variable {d : ℕ} (cert : WallCertificate (Space d))

/-- SV-17.12, construction obligation (metric part): a certificate's metric
validity follows from the construction-level facts listed in the module
docstring. The gate-chart hypotheses are the conclusions of
`exists_compactGateChart` for the gate's anchor set, with chart cubes inside the
recorded contact location. -/
theorem valid_of_construction (D E : LSCMetric (Space d)) (eligible : Set (Space d × Space d))
    (hcomp : MetricComparable D.toExtMetric E.toExtMetric cert.cstar cert.C)
    -- unconstrained lower tests of the frame
    (hout : ∀ x y, x ∈ cert.outerWall.constraint → y ∈ cert.outerWall.constraint →
      cert.outerWall.coordinate x = cert.outerWall.low →
      cert.outerWall.coordinate y = cert.outerWall.high →
      ENNReal.ofReal cert.aWall ≤ D.toExtMetric (x, y))
    (hcutw : ∀ R s x y, x ∈ (cert.cutWall R s).constraint → y ∈ (cert.cutWall R s).constraint →
      (cert.cutWall R s).coordinate x = (cert.cutWall R s).low →
      (cert.cutWall R s).coordinate y = (cert.cutWall R s).high →
      ENNReal.ofReal (cert.cutWallLow R s) ≤ D.toExtMetric (x, y))
    (hcut : ∀ R x y, x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
      ENNReal.ofReal (cert.cutLow R) ≤ D.toExtMetric (x, y))
    -- gate charts (outputs of `exists_compactGateChart`)
    (leafJ' : ∀ i, Set (Space d)) (hleafJ' : ∀ i, leafJ' i ⊆ cert.leafJ i)
    (hleafChart : ∀ i, StrictGateAccess E.toExtMetric (cert.leafOuter i) (cert.leafHole i)
      (closedGateAccessSet E.toExtMetric (cert.leafK i) (leafJ' i) (cert.leafH i) cert.δ₀) cert.T)
    (cutJ' : ∀ R s, Set (Space d)) (hcutJ' : ∀ R s, cutJ' R s ⊆ cert.cutJ R s)
    (hcutChart : ∀ R s, GateAccessProperty E.toExtMetric (cert.cutOuter R s) (cert.cutHole R s)
      (closedGateAccessSet E.toExtMetric (cert.cutKc R s) (cutJ' R s) (cert.cutH R s) cert.δ₀)
      cert.T)
    -- carrier routes along the stubs, the tree and the marked middles
    (stubSet : Fin cert.m → Set (Space d)) (hstubH : ∀ i, cert.leafH i ⊆ stubSet i)
    (hstubK : ∀ i, stubSet i ⊆ cert.leafK i)
    (hstubRoutes : ∀ i, S16CarrierRoutes E.toExtMetric (stubSet i) (ENNReal.ofReal (cert.stub i)))
    (tree : Set (Space d)) (htreeH : ∀ i, cert.leafH i ⊆ tree)
    (htreeBuf : tree ⊆ cert.buffers cert.genIndex)
    (htreeRoutes : S16CarrierRoutes E.toExtMetric tree (ENNReal.ofReal cert.LT))
    (middle : Fin cert.nr → Set (Space d))
    (hmidH : ∀ R s, cert.cutH R s ⊆ middle R)
    (hmidTube : ∀ R, middle R ⊆ cert.upperTube ∩ cert.U)
    (hmidRoutes : ∀ R, S16CarrierRoutes E.toExtMetric (middle R)
      (ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut)))
    -- insertion routes (SV-17.11)
    (hins : ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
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
      (∀ t, E.toExtMetric.val (tree t) ∈ cert.Ui)) :
    cert.Valid D E eligible := by
  refine ⟨hcomp, fun x y hx hy => internal_lower_of_dist_lower _ (hout x y x.2 y.2 hx hy),
    fun R s x y hx hy => internal_lower_of_dist_lower _ (hcutw R s x y x.2 y.2 hx hy),
    fun R x y _ _ hx hy => internal_lower_of_dist_lower _ (hcut R x y hx hy),
    fun i => (hleafChart i).mono (closedGateAccessSet_mono _ (hleafJ' i) le_rfl),
    fun R s => (hcutChart R s).mono (closedGateAccessSet_mono _ (hcutJ' R s) le_rfl),
    fun i p q hp hq => route_of_carrierRoutes _ (hstubRoutes i) (hstubK i) (hstubH i hp)
      (hstubH i hq),
    fun i j p q hp hq => route_of_carrierRoutes _ htreeRoutes htreeBuf (htreeH i hp) (htreeH j hq),
    fun R p q hp hq => ?_, hins⟩
  obtain ⟨γ, hγ, hlen⟩ := hmidRoutes R p (hmidH R false hp) q (hmidH R true hq)
  exact ⟨γ, fun t => hmidTube R (hγ t), hlen⟩

/-- SV-17.11 ⇒ the insertion field (Proposition 13.19(1) data) in one metric: every
eligible pair of contacts reaches menu ports by closed-exterior access below `η`
(where the profile vanishes, so the weight is `1`), each port's pendant arc of
length `≤ η'` (weight `≤ B₊`) reaches its interior port, and the interior ports are
joined by tree routes in the upper tube. The weighted side costs are
`≤ η + B₊ η' ≤ η₀`. -/
theorem insertionRoute_of_menu {ι : Type*} (E : ExtMetric (Space d)) (V : RationalCube d)
    (Uacc : Set (Space d)) (eligible : Set (Space d × Space d))
    (qport pport : ι → Space d) {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η')
    (hcollector : cert.collector ⊆ V.openSet) (hUacc : Uacc ⊆ cert.Ui)
    (hbudget : η + cert.Bplus * η' ≤ cert.η₀)
    (hcover : ∀ x y, (x, y) ∈ eligible → (∃ i, internalEDist (E.pt '' (V.openSetᶜ ∩ Uacc))
      (E.pt x) (E.pt (qport i)) < ENNReal.ofReal η) ∧ (∃ i, internalEDist
      (E.pt '' (V.openSetᶜ ∩ Uacc)) (E.pt y) (E.pt (qport i)) < ENNReal.ofReal η))
    (pendant : ∀ i, Path (E.pt (qport i)) (E.pt (pport i)))
    (hpendant : ∀ i, pathLength (pendant i) ≤ ENNReal.ofReal η')
    (hpendantUi : ∀ i t, E.val (pendant i t) ∈ cert.Ui)
    (treeR : ∀ i j, Path (E.pt (pport i)) (E.pt (pport j)))
    (htree : ∀ i j, pathLength (treeR i j) ≤ ENNReal.ofReal cert.LT)
    (htreeTube : ∀ i j t, E.val (treeR i j t) ∈ cert.upperTube ∩ cert.Ui) :
    ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.pt x) (E.pt p)) (right : Path (E.pt y) (E.pt q))
      (tree : Path (E.pt p) (E.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) left ≤ ENNReal.ofReal cert.η₀ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) right ≤ ENNReal.ofReal cert.η₀ ∧
      (∀ t, E.val (tree t) ∈ cert.upperTube) ∧
      (∀ t, E.val (left t) ∈ cert.Ui) ∧ (∀ t, E.val (right t) ∈ cert.Ui) ∧
      (∀ t, E.val (tree t) ∈ cert.Ui) := by
  -- one side: access then pendant
  have hside : ∀ z i, internalEDist (E.pt '' (V.openSetᶜ ∩ Uacc)) (E.pt z) (E.pt (qport i)) <
      ENNReal.ofReal η → ∃ σ : Path (E.pt z) (E.pt (pport i)), pathLength σ ≠ ∞ ∧
        HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) σ ≤
          ENNReal.ofReal cert.η₀ ∧ ∀ t, E.val (σ t) ∈ cert.Ui := by
    intro z i hz
    change (⨅ γ : {γ : Path (E.pt z) (E.pt (qport i)) // ∀ t, γ t ∈
      E.pt '' (V.openSetᶜ ∩ Uacc)}, pathLength γ.1) < _ at hz
    obtain ⟨⟨α, hα⟩, hαlen⟩ := iInf_lt_iff.mp hz
    have hαw : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) α ≤
        ENNReal.ofReal η := by
      have h1 : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) α ≤
          ENNReal.ofReal 1 * pathLength α := by
        apply HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        intro s hs
        obtain ⟨w, hw, hwe⟩ := hα ⟨s, hs⟩
        have hwV : w ∉ cert.collector := fun h => hw.1 (hcollector h)
        simp only [Function.comp_apply, Path.extend_apply α hs, ← hwe, WallCertificate.weight]
        change Real.exp (-cert.ξ * cert.profile w) ≤ 1
        rw [cert.profile_support w hwV, mul_zero, Real.exp_zero]
      rw [ENNReal.ofReal_one, one_mul] at h1
      exact h1.trans hαlen.le
    have hβw : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ E.val) (pendant i) ≤
        ENNReal.ofReal (cert.Bplus * η') := by
      calc _ ≤ ENNReal.ofReal cert.Bplus * pathLength (pendant i) := by
            apply HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
            intro s _
            exact cert.weight_upper _
        _ ≤ ENNReal.ofReal cert.Bplus * ENNReal.ofReal η' := mul_le_mul' le_rfl (hpendant i)
        _ = _ := (ENNReal.ofReal_mul cert.Bplus_nonneg).symm
    refine ⟨α.trans (pendant i), ?_, ?_, ?_⟩
    · rw [pathLength_trans]
      exact ENNReal.add_ne_top.mpr ⟨(hαlen.trans ENNReal.ofReal_lt_top).ne,
        ((hpendant i).trans_lt ENNReal.ofReal_lt_top).ne⟩
    · rw [HigherDimLQGMetric.pathWeightedLength_trans]
      refine (add_le_add hαw hβw).trans ?_
      rw [← ENNReal.ofReal_add hη (mul_nonneg cert.Bplus_nonneg hη')]
      exact ENNReal.ofReal_le_ofReal hbudget
    · intro t
      rw [Path.trans_apply]
      split_ifs
      · obtain ⟨w, hw, hwe⟩ := hα _
        rw [← hwe]; exact hUacc hw.2
      · exact hpendantUi i _
  intro x y hxy
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hcover x y hxy
  obtain ⟨σx, hσxf, hσxw, hσxU⟩ := hside x i hi
  obtain ⟨σy, hσyf, hσyw, hσyU⟩ := hside y j hj
  exact ⟨pport i, pport j, σx, σy, treeR i j, hσxf, hσyf, htree i j, hσxw, hσyw,
    fun t => (htreeTube i j t).1, hσxU, hσyU, fun t => (htreeTube i j t).2⟩

/-- SV-17.17 glue: the insertion field of `Valid` in all late approximations, from
the persistent menu coverage (`RecordedPortMenu.eventually_covers`, SV-17.11), the
recovered pendant arcs (`eventually_port_recovery`) and the recovered tree routes
between the interior ports (SV-17.8, `eventually_route_of_tendsto`). -/
theorem eventually_insertionRoute {ι : Type*} (En : ℕ → ExtMetric (Space d))
    (V : RationalCube d) (Uacc : Set (Space d)) (eligible : ℕ → Set (Space d × Space d))
    (qport pport : ι → Space d) {η η' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η')
    (hcollector : cert.collector ⊆ V.openSet) (hUacc : Uacc ⊆ cert.Ui)
    (hbudget : η + cert.Bplus * η' ≤ cert.η₀)
    (hcover : ∀ᶠ n in atTop, ∀ x y, (x, y) ∈ eligible n →
      (∃ i, internalEDist ((En n).pt '' (V.openSetᶜ ∩ Uacc)) ((En n).pt x)
        ((En n).pt (qport i)) < ENNReal.ofReal η) ∧
      (∃ i, internalEDist ((En n).pt '' (V.openSetᶜ ∩ Uacc)) ((En n).pt y)
        ((En n).pt (qport i)) < ENNReal.ofReal η))
    (pendant : ∀ n i, Path ((En n).pt (qport i)) ((En n).pt (pport i)))
    (hpendant : ∀ᶠ n in atTop, ∀ i, pathLength (pendant n i) ≤ ENNReal.ofReal η')
    (hpendantUi : ∀ n i t, (En n).val (pendant n i t) ∈ cert.Ui)
    (treeR : ∀ n i j, Path ((En n).pt (pport i)) ((En n).pt (pport j)))
    (htree : ∀ᶠ n in atTop, ∀ i j, pathLength (treeR n i j) ≤ ENNReal.ofReal cert.LT)
    (htreeTube : ∀ n i j t, (En n).val (treeR n i j t) ∈ cert.upperTube ∩ cert.Ui) :
    ∀ᶠ n in atTop, ∀ x y, (x, y) ∈ eligible n → ∃ (p q : Space d)
      (left : Path ((En n).pt x) ((En n).pt p)) (right : Path ((En n).pt y) ((En n).pt q))
      (tree : Path ((En n).pt p) ((En n).pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).val) left ≤
        ENNReal.ofReal cert.η₀ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).val) right ≤
        ENNReal.ofReal cert.η₀ ∧
      (∀ t, (En n).val (tree t) ∈ cert.upperTube) ∧
      (∀ t, (En n).val (left t) ∈ cert.Ui) ∧ (∀ t, (En n).val (right t) ∈ cert.Ui) ∧
      (∀ t, (En n).val (tree t) ∈ cert.Ui) := by
  filter_upwards [hcover, hpendant, htree] with n hc hp ht
  exact cert.insertionRoute_of_menu (En n) V Uacc (eligible n) qport pport hη hη' hcollector
    hUacc hbudget hc (pendant n) hp (hpendantUi n) (treeR n) ht (htreeTube n)

end WallCertificate

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.GateAccessProperty.mono
#print axioms PositiveQMetric.S17.internal_lower_of_dist_lower
#print axioms PositiveQMetric.S17.route_of_carrierRoutes
#print axioms PositiveQMetric.S17.WallCertificate.valid_of_construction
#print axioms PositiveQMetric.S17.WallCertificate.insertionRoute_of_menu
#print axioms PositiveQMetric.S17.WallCertificate.eventually_insertionRoute
