import PositiveQMetric.S17.LocalContract
import PositiveQMetric.S17.LowerPersistence
import PositiveQMetric.S17.RetainedData

/-!
# SV-17.17: persistence of one fixed certificate and profile

Lemma 13.25 (second part), paper p. 75, text lines 3983–3989: "apply Lemma
13.22 to the finitely many lower tests and upper routes, and Lemma 13.23 to
insertion contacts. All wall coordinates, bodies, profiles and gate buffers
stay fixed … the finite annular successes apply to all actual approximating
arms with the prescribed relaxed length bounds. Strict reserves … absorb every
length and access error."

The certificate `cert` below carries the *relaxed* constants; the limiting
pair satisfies its lower tests with strict room (`a > cert.aWall`, …) and the
approximating pairs receive:

* the lower tests, by SV-17.7 (`eventually_compactLower`), proved here;
* the gate-chart conclusions, from the retained all-arm successes (SV-17.9)
  and recovered reference germs, by `gateAccess_of_annuli` (proved here as
  `eventually_gateAccess`);
* the actual upper routes, from incidence-preserving recovery (SV-17.8) with
  lengths converging to limits strictly below the relaxed budgets
  (`eventually_route_of_tendsto`);
* the insertion routes, from the persistent port menu (SV-17.11).

`eventually_signedContract` then gives the same-profile relaxed contract in
every late approximation, with active intervals confined to `U` (part of the
definition of `ActiveInterval`). No constant depends on `n`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.S17

section LowerTests

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]

/-- SV-17.7 for one compact two-set lower test, at a fixed smaller positive
threshold, stated with membership quantifiers. -/
theorem eventually_setLower {Dn : ℕ → LSCMetric X} {D : LSCMetric X}
    (hDn : Tendsto (fun n => metricEpigraph (Dn n)) atTop (𝓝 (metricEpigraph D)))
    {K A B : Set X} (hK : IsCompact K) (hA : IsCompact A) (hB : IsCompact B)
    (hAK : A ⊆ K) (hBK : B ⊆ K) {a a' : ℝ} (ha' : 0 < a') (haa : a' < a)
    (h : ∀ x y (hx : x ∈ A) (hy : y ∈ B),
      ENNReal.ofReal a ≤ D.toExtMetric.internal K (⟨x, hAK hx⟩, ⟨y, hBK hy⟩)) :
    ∀ᶠ n in atTop, ∀ x y (hx : x ∈ A) (hy : y ∈ B),
      ENNReal.ofReal a' ≤ (Dn n).toExtMetric.internal K (⟨x, hAK hx⟩, ⟨y, hBK hy⟩) := by
  have hlt : ENNReal.ofReal a' < ⨅ (x : A) (y : B),
      D.toExtMetric.internal K (⟨x, hAK x.2⟩, ⟨y, hBK y.2⟩) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (ha'.trans haa)).mpr haa)
      (le_iInf fun x => le_iInf fun y => h x y x.2 y.2)
  filter_upwards [eventually_compactLower hDn hK hA hB hAK hBK hlt le_rfl] with n hn
  intro x y hx hy
  exact hn.le.trans ((iInf_le _ (⟨x, hx⟩ : A)).trans (iInf_le _ (⟨y, hy⟩ : B)))

/-- SV-17.7 for one coordinate wall: the two level sets inside the compact
constraint are compact, so the wall lower test persists. -/
theorem eventually_wallLower {Dn : ℕ → LSCMetric X} {D : LSCMetric X}
    (hDn : Tendsto (fun n => metricEpigraph (Dn n)) atTop (𝓝 (metricEpigraph D)))
    (wall : CoordinateWall X) {a a' : ℝ} (ha' : 0 < a') (haa : a' < a)
    (h : ∀ x y : wall.constraint, wall.coordinate x = wall.low →
      wall.coordinate y = wall.high →
      ENNReal.ofReal a ≤ D.toExtMetric.internal wall.constraint (x, y)) :
    ∀ᶠ n in atTop, ∀ x y : wall.constraint, wall.coordinate x = wall.low →
      wall.coordinate y = wall.high →
      ENNReal.ofReal a' ≤ (Dn n).toExtMetric.internal wall.constraint (x, y) := by
  have hlev (c : ℝ) : IsCompact (wall.constraint ∩ wall.coordinate ⁻¹' {c}) :=
    wall.compact_constraint.inter_right (isClosed_singleton.preimage wall.coordinate.continuous)
  filter_upwards [eventually_setLower hDn wall.compact_constraint (hlev wall.low) (hlev wall.high)
    inter_subset_left inter_subset_left ha' haa
    (fun x y hx hy => h ⟨x, hx.1⟩ ⟨y, hy.1⟩ hx.2 hy.2)] with n hn
  intro x y hx hy
  exact hn x y ⟨x.2, hx⟩ ⟨y.2, hy⟩

end LowerTests

/-! ## Gate charts and routes in the approximants -/

/-- SV-17.17, gate charts: the retained all-arm successes of the recorded
annuli (SV-17.9) and the recovered reference germs give the gate-chart
conclusion in every late approximation, with the same fixed geometry,
cutoff `T` and closed threshold `δ₀`. -/
theorem eventually_gateAccess {d N : ℕ} {En : ℕ → ExtMetric (Space d)} (hN : 0 < N)
    (geometry : Fin N → S16ClippedAnnulusGeometry d)
    (hdisj : Pairwise (fun i j => Disjoint (geometry i).working (geometry j).working))
    {outer hole K J H : Set (Space d)} {C0 ref T δ₀ : ℝ} (hC0 : 0 ≤ C0)
    (hholeIn : ∀ i, hole ⊆ {z | (geometry i).radial z ≤ (geometry i).innerRadius})
    (houterIn : ∀ i, (geometry i).outerFill ⊆ outer)
    (hworkJ : ∀ i, (geometry i).working ⊆ J) (hJK : J ⊆ K) (hHK : H ⊆ K)
    (hsucc : ∀ᶠ n in atTop, ∀ i, S15.AllArmAnnulus (En n)
      {z | (geometry i).radial z ≤ (geometry i).innerRadius}
      {z | (geometry i).radial z < (geometry i).outerRadius} (geometry i).working univ C0)
    (Rn : ℕ → ℝ → Space d) {tR : ℝ} (hRn : ∀ n, (En n).IsCurve (Rn n) 0 tR)
    (hRc : ∀ n, ContinuousOn (Rn n) (Icc 0 tR))
    (hR0 : ∀ n i, (geometry i).radial (Rn n 0) < (geometry i).innerRadius)
    (hRexit : ∀ᶠ n in atTop, ∀ i, Rn n tR ∉ {z | (geometry i).radial z < (geometry i).outerRadius})
    (hRK : ∀ᶠ n in atTop, MapsTo (Rn n) (Icc 0 tR) K) (hRH : ∀ n, Rn n 0 ∈ H)
    (hRlen : ∀ᶠ n in atTop, (En n).len (Rn n) 0 tR ≤ ENNReal.ofReal ref)
    (href : 0 ≤ ref) (hT : 0 ≤ T) (hnum : ref + C0 * (ref + T) / N ≤ δ₀) :
    ∀ᶠ n in atTop, GateAccessProperty (En n) outer hole
      (closedGateAccessSet (En n) K J H δ₀) T := by
  filter_upwards [hsucc, hRexit, hRK, hRlen] with n hs hex hK hlen
  exact gateAccess_of_annuli (En n) hN geometry hdisj hC0 hholeIn houterIn hworkJ hJK hs
    (Rn n) (hRn n) (hRc n) (hR0 n) hex hK (hRH n) hHK hlen href hT hnum

/-- A reference germ that crosses strictly beyond the outer radius in the
limit does so in every uniformly close approximation. -/
theorem eventually_exit_of_tendsto {d : ℕ} {ι : Type*} [Finite ι]
    (geometry : ι → S16ClippedAnnulusGeometry d) {zn : ℕ → Space d} {z : Space d}
    (hz : Tendsto zn atTop (𝓝 z)) (hstrict : ∀ i, (geometry i).outerRadius < (geometry i).radial z) :
    ∀ᶠ n in atTop, ∀ i, zn n ∉ {w | (geometry i).radial w < (geometry i).outerRadius} := by
  refine Filter.eventually_all.mpr fun i => ?_
  have hc : Continuous (geometry i).radial := HigherDimLQGMetric.DGZ.continuous_linfDist _
  filter_upwards [(hc.tendsto z).comp hz |>.eventually (lt_mem_nhds (hstrict i))] with n hn
  exact fun h => (lt_asymm h hn)

/-- Upper routes recovered with converging costs below a fixed relaxed budget
satisfy that budget in every late approximation. -/
theorem eventually_route_of_tendsto {X : Type*} {En : ℕ → ExtMetric X} {p q : X} {S : Set X}
    (γ : ∀ n, Path ((En n).pt p) ((En n).pt q)) (hS : ∀ n t, γ n t ∈ (En n).pt '' S)
    {L : ℝ≥0∞} (hlim : Tendsto (fun n => pathLength (γ n)) atTop (𝓝 L)) {b : ℝ}
    (hb : L < ENNReal.ofReal b) :
    ∀ᶠ n in atTop, ∃ η : Path ((En n).pt p) ((En n).pt q), (∀ t, η t ∈ (En n).pt '' S) ∧
      pathLength η ≤ ENNReal.ofReal b := by
  filter_upwards [hlim.eventually (gt_mem_nhds hb)] with n hn
  exact ⟨γ n, hS n, hn.le⟩

/-! ## The relaxed contract in all late approximations -/

namespace WallCertificate

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  (cert : WallCertificate X)

/-- SV-17.17: eventual validity of the same certificate (fixed geometry,
profile and relaxed constants) in the approximating pairs. The lower tests are
proved to persist from strict limiting lower bounds; the chart, route and
insertion facts are the eventual conclusions of SV-17.9/17.8/17.11 (see
`eventually_gateAccess`, `eventually_route_of_tendsto`). -/
theorem eventually_valid {Dn En : ℕ → LSCMetric X} {D : LSCMetric X}
    (eligible : ℕ → Set (X × X))
    (hDn : Tendsto (fun n => metricEpigraph (Dn n)) atTop (𝓝 (metricEpigraph D)))
    (hcomp : ∀ n, MetricComparable (Dn n).toExtMetric (En n).toExtMetric cert.cstar cert.C)
    {aOut : ℝ} (haOut : cert.aWall < aOut)
    (hOut : ∀ x y : cert.outerWall.constraint, cert.outerWall.coordinate x = cert.outerWall.low →
      cert.outerWall.coordinate y = cert.outerWall.high →
      ENNReal.ofReal aOut ≤ D.toExtMetric.internal cert.outerWall.constraint (x, y))
    {aCut : Fin cert.nr → Bool → ℝ} (haCut : ∀ R s, cert.cutWallLow R s < aCut R s)
    (hCut : ∀ R s, ∀ x y : (cert.cutWall R s).constraint,
      (cert.cutWall R s).coordinate x = (cert.cutWall R s).low →
      (cert.cutWall R s).coordinate y = (cert.cutWall R s).high →
      ENNReal.ofReal (aCut R s) ≤ D.toExtMetric.internal (cert.cutWall R s).constraint (x, y))
    {aMark : Fin cert.nr → ℝ} (haMark : ∀ R, cert.cutLow R < aMark R)
    (hcutK : ∀ R, IsCompact (cert.cutK R))
    (hcutJ : ∀ R s, IsCompact (cert.cutJ R s)) (hcutJK : ∀ R s, cert.cutJ R s ⊆ cert.cutK R)
    (hMark : ∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
      x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
      ENNReal.ofReal (aMark R) ≤ D.toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩))
    (hleafChart : ∀ᶠ n in atTop, ∀ i, StrictGateAccess (En n).toExtMetric (cert.leafOuter i)
      (cert.leafHole i) (cert.leafΓ (En n).toExtMetric i) cert.T)
    (hcutChart : ∀ᶠ n in atTop, ∀ R s, GateAccessProperty (En n).toExtMetric (cert.cutOuter R s)
      (cert.cutHole R s) (cert.cutΓ (En n).toExtMetric R s) cert.T)
    (hstub : ∀ᶠ n in atTop, ∀ i p q, p ∈ cert.leafH i → q ∈ cert.leafH i →
      ∃ γ : Path ((En n).toExtMetric.pt p) ((En n).toExtMetric.pt q),
        (∀ t, γ t ∈ (En n).toExtMetric.pt '' cert.leafK i) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.stub i))
    (hnet : ∀ᶠ n in atTop, ∀ i j p q, p ∈ cert.leafH i → q ∈ cert.leafH j →
      ∃ γ : Path ((En n).toExtMetric.pt p) ((En n).toExtMetric.pt q),
        (∀ t, γ t ∈ (En n).toExtMetric.pt '' cert.buffers cert.genIndex) ∧
        pathLength γ ≤ ENNReal.ofReal cert.LT)
    (hmid : ∀ᶠ n in atTop, ∀ R p q, p ∈ cert.cutH R false → q ∈ cert.cutH R true →
      ∃ γ : Path ((En n).toExtMetric.pt p) ((En n).toExtMetric.pt q),
        (∀ t, (En n).toExtMetric.val (γ t) ∈ cert.upperTube ∩ cert.U) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.markUpper R + 2 * cert.ηcut))
    (hins : ∀ᶠ n in atTop, ∀ x y, (x, y) ∈ eligible n → ∃ (p q : X)
      (left : Path ((En n).toExtMetric.pt x) ((En n).toExtMetric.pt p))
      (right : Path ((En n).toExtMetric.pt y) ((En n).toExtMetric.pt q))
      (tree : Path ((En n).toExtMetric.pt p) ((En n).toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal cert.LT ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).toExtMetric.val) left ≤
        ENNReal.ofReal cert.η₀ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ (En n).toExtMetric.val) right ≤
        ENNReal.ofReal cert.η₀ ∧
      (∀ t, (En n).toExtMetric.val (tree t) ∈ cert.upperTube) ∧
      (∀ t, (En n).toExtMetric.val (left t) ∈ cert.Ui) ∧
      (∀ t, (En n).toExtMetric.val (right t) ∈ cert.Ui) ∧
      (∀ t, (En n).toExtMetric.val (tree t) ∈ cert.Ui)) :
    ∀ᶠ n in atTop, cert.Valid (Dn n) (En n) (eligible n) := by
  have hOutN := eventually_wallLower hDn cert.outerWall cert.aWall_pos haOut hOut
  have hCutN : ∀ᶠ n in atTop, ∀ R s, ∀ x y : (cert.cutWall R s).constraint,
      (cert.cutWall R s).coordinate x = (cert.cutWall R s).low →
      (cert.cutWall R s).coordinate y = (cert.cutWall R s).high →
      ENNReal.ofReal (cert.cutWallLow R s) ≤
        (Dn n).toExtMetric.internal (cert.cutWall R s).constraint (x, y) :=
    Filter.eventually_all.mpr fun R => Filter.eventually_all.mpr fun s =>
      eventually_wallLower hDn (cert.cutWall R s) (cert.cutWallLow_pos R s) (haCut R s) (hCut R s)
  have hMarkN : ∀ᶠ n in atTop, ∀ R x y (hx : x ∈ cert.cutK R) (hy : y ∈ cert.cutK R),
      x ∈ cert.cutJ R false → y ∈ cert.cutJ R true →
      ENNReal.ofReal (cert.cutLow R) ≤
        (Dn n).toExtMetric.internal (cert.cutK R) (⟨x, hx⟩, ⟨y, hy⟩) := by
    refine Filter.eventually_all.mpr fun R => ?_
    filter_upwards [eventually_setLower hDn (hcutK R) (hcutJ R false) (hcutJ R true)
      (hcutJK R false) (hcutJK R true) (cert.cutLow_pos R) (haMark R)
      (fun x y hx hy => hMark R x y _ _ hx hy)] with n hn
    exact fun x y hx hy hxJ hyJ => hn x y hxJ hyJ
  filter_upwards [hOutN, hCutN, hMarkN, hleafChart, hcutChart, hstub, hnet, hmid, hins] with
    n h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨hcomp n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- SV-17.17 (Lemma 13.25, second part): eventual validity gives the same
profile's relaxed signed contract in every late approximation. -/
theorem eventually_signedContract {Dn En : ℕ → LSCMetric X} (eligible : ℕ → Set (X × X))
    (hvalid : ∀ᶠ n in atTop, cert.Valid (Dn n) (En n) (eligible n)) :
    ∀ᶠ n in atTop, SignedLocalContract (Dn n).toExtMetric (En n).toExtMetric cert.ξ cert.profile
      cert.collector cert.W cert.U cert.Ui cert.A cert.b cert.c1 cert.a cert.ε₀ cert.rRest
      cert.buffers (eligible n) := by
  filter_upwards [hvalid] with n hn
  exact cert.signedContract (Dn n) (En n) (eligible n) hn

end WallCertificate

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.eventually_setLower
#print axioms PositiveQMetric.S17.eventually_wallLower
#print axioms PositiveQMetric.S17.eventually_gateAccess
#print axioms PositiveQMetric.S17.eventually_exit_of_tendsto
#print axioms PositiveQMetric.S17.eventually_route_of_tendsto
#print axioms PositiveQMetric.S17.WallCertificate.eventually_valid
#print axioms PositiveQMetric.S17.WallCertificate.eventually_signedContract
