import PositiveQMetric.S18.O1Asm3T

/-!
# O1-Asm3X, definitions: the construction data with exposed frame, charts and profile sets

Step 2 of O1-Geo's route to the persistable certificate (`planning/reports/O1-Geo.md` §10.4; ruling Q74,
AUD-N F4). `o1asm3T_data` (`S18/O1Asm3T.lean`) hides its charts (taken from the bundle's `Nonempty` field) and
its profile behind `o1asm3DataAt`. Here:

* `O1Asm3XGeo D E r z θ h Fr Ch` — O1-Geo's construction data `O1GeoData` with the frame `Fr` and the charts `Ch`
  as **parameters** (the frame on any regions `U, W`; `O1GeoData` has `U = θ.U`, `W = θ.W`). The other fields are
  `O1GeoData`'s verbatim, with `θ.U ∩ θ.W` replaced by `U ∩ W` in `hLUW` and `θ.U` by `U` in `hcut`.
  `O1Asm3XGeo.toGeoData` gives `O1GeoData` back when `θ.U = U`, `θ.W = W`.
* the enlarged leaf constraint `o1asm3XLeafK Fr V i = closure(gate i) ∩ ({q ≥ r₀} ∪ V)`, and the open sets
  `o1asm3XStubO Fr V i = gate i ∩ ({q > r₀} ∪ int V)` (inside `o1asm3XLeafK`, containing the stub when
  `stub ⊆ int V`) and `o1asm3XNetO Fr V = int V ∪ ⋃ (gate ∩ {q > r₀})` (inside `⋃ o1asm3XLeafK ∪ V`);
* `O1Asm3XOut … B chs` — the output of `o1asm3T_dataX`: the template, the data on the bundle's own frame `B.Fr`
  with the charts `chs δ₀ T …` of the given family, and the profile's sets (tube `G`, carrier `Z`, discount region
  `N`, the closed neighbourhood `V` of the stubs and the network).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Construction data on a given frame and given charts -/

/-- **O1-Geo's construction data with the frame and the charts as parameters** (`O1GeoData`'s fields otherwise). -/
structure O1Asm3XGeo {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d) (θ : T18PDc3bArmData p.d)
    (h : Distribution p.d) {n : ℕ} {U W : Set (Space p.d)} {aWall : ℝ} {a' : Fin n → ℝ}
    (Fr : O1GeoFrame (D (t18wlRec r z h)).toExtMetric (E (t18wlRec r z h)).toExtMetric U W aWall a')
    {δ₀ Tch : ℝ} (Ch : O1GeoCharts Fr δ₀ Tch) where
  cstar : ℝ
  C : ℝ
  ξ : ℝ
  G : Set (Space p.d)
  Net : Set (Space p.d)
  Col : Set (Space p.d)
  Z : Set (Space p.d)
  LT : ℝ
  leafIndex : Fin n → ℕ
  genIndex : ℕ
  lamM : ℝ
  lamP : ℝ
  BM : ℝ
  BP : ℝ
  aW : ℝ
  ε₀ : ℝ
  cprime : ℝ
  rRest : ℝ
  δ : ℝ
  ηcut : ℝ
  η₀ : ℝ
  eligible : Set (Space p.d × Space p.d)
  -- the metrics
  hcomp : MetricComparable (D (t18wlRec r z h)).toExtMetric (E (t18wlRec r z h)).toExtMetric cstar C
  hcstar : 0 < cstar
  hDval : Continuous (D (t18wlRec r z h)).toExtMetric.val
  -- the body and the regions of the datum
  hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}
  hLUW : {y | Fr.q y ≤ Fr.r₃} ⊆ U ∩ W
  hLB : {y | Fr.q y ≤ Fr.r₃} ⊆ θ.base.B
  hgateB : ∀ i, closure (Fr.cut.gate i) ⊆ θ.base.B
  hotherW : ∀ m i, Disjoint (θ.base.other m i) θ.base.W
  hotherU : ∀ m i, Disjoint (θ.base.other m i) θ.base.U
  hb0 : 0 ≤ θ.base.b
  -- routes and buffers
  hcut : ∀ R j k, ∃ Q : Path ((E (t18wlRec r z h)).toExtMetric.pt (Fr.cut.xu R j))
      ((E (t18wlRec r z h)).toExtMetric.pt (Fr.cut.xv R k)),
    (∀ t, (E (t18wlRec r z h)).toExtMetric.val (Q t) ∈ G ∩ U) ∧
      pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R)
  hLT : 0 ≤ LT
  hNetRoutes : ∀ i j, ∀ x ∈ Fr.stub i, ∀ y ∈ Fr.stub j,
    ∃ γ : Path ((E (t18wlRec r z h)).toExtMetric.pt x) ((E (t18wlRec r z h)).toExtMetric.pt y),
      (∀ t, (E (t18wlRec r z h)).toExtMetric.val (γ t) ∈ Net) ∧ pathLength γ ≤ ENNReal.ofReal LT
  hbufL : ∀ i, o1geoLeafK Fr i ⊆ θ.base.buffers (leafIndex i)
  hbufG : ∀ i, o1geoLeafK Fr i ⊆ θ.base.buffers genIndex
  hNetG : Net ⊆ θ.base.buffers genIndex
  -- the profile and its weight
  hw : ⇑θ.base.w.toContinuousMap = fun x => Real.exp (-ξ * θ.base.f x)
  hfc : Continuous θ.base.f
  hcol : ∀ x, x ∉ Col → θ.base.f x = 0
  hZc : IsCompact Z
  hZpos : ∀ x, 0 < θ.base.f x → x ∈ Z
  hZsub : Z ⊆ {y | Fr.q y ≤ o1geoρ Fr} ∪ ⋃ i, Ch.holeL i
  hwlow : ∀ x, lamM ≤ Real.exp (-ξ * θ.base.f x)
  hwup : ∀ x, Real.exp (-ξ * θ.base.f x) ≤ BP
  hwG : ∀ x ∈ G, Real.exp (-ξ * θ.base.f x) ≤ lamP
  hwOut : ∀ x, Fr.q x ≤ Fr.r₃ → x ∉ ⋃ i, Ch.holeL i → Fr.r₁ ≤ Fr.q x → Fr.q x ≤ Fr.r₂ →
    BM ≤ Real.exp (-ξ * θ.base.f x)
  hwCut : ∀ R s x, Fr.q x ≤ Fr.r₃ → x ∉ Ch.holeC R s → x ∈ o1geoSlab Fr R s →
    BM ≤ Real.exp (-ξ * θ.base.f x)
  -- numbers and the strict reserves (13.18)–(13.21)
  hlamM : 0 < lamM
  hlamP : 0 < lamP
  hBM : 0 < BM
  hBP : 0 ≤ BP
  haW : 0 < aW
  haWle : aW ≤ aWall
  hA : 0 ≤ θ.base.A
  ha : 0 < θ.base.a
  hδ₀ : 0 < δ₀
  hδ₀δ : δ₀ < δ
  hηcut : 0 ≤ ηcut
  hη₀ : 0 ≤ η₀
  hcprime : 0 < cprime
  hcprime1 : cprime < θ.base.c1
  hwall : 2 * θ.base.A < BM * aW
  hinsres : (2 * η₀ + lamP * LT) / cstar < θ.base.a / 2
  hshort : ∀ R, 2 * BP * δ + lamP * (Fr.cutLen R + 2 * ηcut) < cprime * lamM * a' R
  hthr : ∀ R, θ.base.b < lamM * a' R
  hinact : (∑ i, (2 * δ + Fr.stubLen i)) < ε₀
  hgen : 2 * δ + LT < rRest
  hcutoff : C * θ.base.A / lamM ≤ Tch
  hε₀ : ENNReal.ofReal ε₀ = θ.base.rInactive
  hrRest : ENNReal.ofReal rRest = θ.base.rGeneral
  -- insertion
  hins : ∀ x y, (x, y) ∈ eligible → ∃ (x' y' : Space p.d)
    (left : Path ((E (t18wlRec r z h)).toExtMetric.pt x) ((E (t18wlRec r z h)).toExtMetric.pt x'))
    (right : Path ((E (t18wlRec r z h)).toExtMetric.pt y) ((E (t18wlRec r z h)).toExtMetric.pt y'))
    (tree : Path ((E (t18wlRec r z h)).toExtMetric.pt x') ((E (t18wlRec r z h)).toExtMetric.pt y')),
    pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal LT ∧
    HigherDimLQGMetric.pathWeightedLength
      ((fun x => Real.exp (-ξ * θ.base.f x)) ∘ (E (t18wlRec r z h)).toExtMetric.val) left ≤
        ENNReal.ofReal η₀ ∧
    HigherDimLQGMetric.pathWeightedLength
      ((fun x => Real.exp (-ξ * θ.base.f x)) ∘ (E (t18wlRec r z h)).toExtMetric.val) right ≤
        ENNReal.ofReal η₀ ∧
    (∀ t, (E (t18wlRec r z h)).toExtMetric.val (tree t) ∈ G) ∧
    (∀ t, (E (t18wlRec r z h)).toExtMetric.val (left t) ∈ θ.base.Ui) ∧
    (∀ t, (E (t18wlRec r z h)).toExtMetric.val (right t) ∈ θ.base.Ui) ∧
    (∀ t, (E (t18wlRec r z h)).toExtMetric.val (tree t) ∈ θ.base.Ui)
  helig : ∀ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ → (PQ.1.1 0, PQ.2.1 1) ∈ eligible

/-- **Back to `O1GeoData`** when the frame's regions are the datum's. -/
theorem O1Asm3XGeo.toGeoData {p : Parameters} {D E : Rule p} {r : ℝ} {z : Space p.d}
    {θ : T18PDc3bArmData p.d} {h : Distribution p.d} {n : ℕ} {U W : Set (Space p.d)} {aWall : ℝ}
    {a' : Fin n → ℝ}
    {Fr : O1GeoFrame (D (t18wlRec r z h)).toExtMetric (E (t18wlRec r z h)).toExtMetric U W aWall a'}
    {δ₀ Tch : ℝ} {Ch : O1GeoCharts Fr δ₀ Tch} (X : O1Asm3XGeo D E r z θ h Fr Ch)
    (hU : θ.base.U = U) (hW : θ.base.W = W) :
    ∃ Dat : O1GeoData D E r z θ h, Dat.C = X.C ∧ Dat.lamM = X.lamM ∧ Dat.Tch = Tch ∧ Dat.Z = X.Z ∧
      o1geoρ Dat.Fr = o1geoρ Fr ∧
      (∀ y, Dat.Fr.q y = Fr.q y) ∧ (⋃ i, Dat.Ch.holeL i) = ⋃ i, Ch.holeL i := by
  subst hU hW
  exact ⟨{
      n := n
      aWall := aWall
      a' := a'
      Fr := Fr
      δ₀ := δ₀
      Tch := Tch
      Ch := Ch
      cstar := X.cstar
      C := X.C
      ξ := X.ξ
      G := X.G
      Net := X.Net
      Col := X.Col
      Z := X.Z
      LT := X.LT
      leafIndex := X.leafIndex
      genIndex := X.genIndex
      lamM := X.lamM
      lamP := X.lamP
      BM := X.BM
      BP := X.BP
      aW := X.aW
      ε₀ := X.ε₀
      cprime := X.cprime
      rRest := X.rRest
      δ := X.δ
      ηcut := X.ηcut
      η₀ := X.η₀
      eligible := X.eligible
      hcomp := X.hcomp
      hcstar := X.hcstar
      hDval := X.hDval
      hLc := X.hLc
      hLUW := X.hLUW
      hLB := X.hLB
      hgateB := X.hgateB
      hotherW := X.hotherW
      hotherU := X.hotherU
      hb0 := X.hb0
      hcut := X.hcut
      hLT := X.hLT
      hNetRoutes := X.hNetRoutes
      hbufL := X.hbufL
      hbufG := X.hbufG
      hNetG := X.hNetG
      hw := X.hw
      hfc := X.hfc
      hcol := X.hcol
      hZc := X.hZc
      hZpos := X.hZpos
      hZsub := X.hZsub
      hwlow := X.hwlow
      hwup := X.hwup
      hwG := X.hwG
      hwOut := X.hwOut
      hwCut := X.hwCut
      hlamM := X.hlamM
      hlamP := X.hlamP
      hBM := X.hBM
      hBP := X.hBP
      haW := X.haW
      haWle := X.haWle
      hA := X.hA
      ha := X.ha
      hδ₀ := X.hδ₀
      hδ₀δ := X.hδ₀δ
      hηcut := X.hηcut
      hη₀ := X.hη₀
      hcprime := X.hcprime
      hcprime1 := X.hcprime1
      hwall := X.hwall
      hinsres := X.hinsres
      hshort := X.hshort
      hthr := X.hthr
      hinact := X.hinact
      hgen := X.hgen
      hcutoff := X.hcutoff
      hε₀ := X.hε₀
      hrRest := X.hrRest
      hins := X.hins
      helig := X.helig }, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-! ## §2. The enlarged leaf constraint and the open route regions -/

section Sets

variable {d : ℕ} {n : ℕ} {D E : ExtMetric (Space d)} {U W : Set (Space d)} {aWall : ℝ} {a' : Fin n → ℝ}

/-- The enlarged leaf constraint: the gate closure above `r₀`, with the closed neighbourhood `V`. -/
def o1asm3XLeafK (Fr : O1GeoFrame D E U W aWall a') (V : Set (Space d)) (i : Fin n) : Set (Space d) :=
  closure (Fr.cut.gate i) ∩ ({y | Fr.r₀ ≤ Fr.q y} ∪ V)

/-- The open stub region: the gate above `r₀`, with the interior of `V`. -/
def o1asm3XStubO (Fr : O1GeoFrame D E U W aWall a') (V : Set (Space d)) (i : Fin n) : Set (Space d) :=
  Fr.cut.gate i ∩ ({y | Fr.r₀ < Fr.q y} ∪ interior V)

/-- The open network region: the interior of `V`, with every gate above `r₀`. -/
def o1asm3XNetO (Fr : O1GeoFrame D E U W aWall a') (V : Set (Space d)) : Set (Space d) :=
  interior V ∪ ⋃ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}

variable (Fr : O1GeoFrame D E U W aWall a') (V : Set (Space d))

theorem o1asm3X_geoLeafK_sub (hV : ∀ i, Fr.stub i ⊆ V) (i : Fin n) :
    o1geoLeafK Fr i ⊆ o1asm3XLeafK Fr V i := fun _ hx =>
  ⟨hx.1, hx.2.imp id fun h => hV i h⟩

theorem o1asm3X_leafK_compact (hV : IsClosed V) (i : Fin n) : IsCompact (o1asm3XLeafK Fr V i) :=
  (Fr.cut.compact_gate i).inter_right ((isClosed_le continuous_const Fr.continuous_q).union hV)

theorem o1asm3X_stubO_open (i : Fin n) : IsOpen (o1asm3XStubO Fr V i) :=
  (Fr.cut.open_gate i).inter ((isOpen_lt continuous_const Fr.continuous_q).union isOpen_interior)

theorem o1asm3X_stubO_sub (i : Fin n) : o1asm3XStubO Fr V i ⊆ o1asm3XLeafK Fr V i := by
  rintro x ⟨hg, hx | hx⟩
  · exact ⟨subset_closure hg, Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hx)⟩
  · exact ⟨subset_closure hg, Or.inr (interior_subset hx)⟩

theorem o1asm3X_stub_stubO (hV : ∀ i, Fr.stub i ⊆ interior V) (i : Fin n) :
    Fr.stub i ⊆ o1asm3XStubO Fr V i := fun _ hx => ⟨Fr.stub_gate i hx, Or.inr (hV i hx)⟩

theorem o1asm3X_netO_open : IsOpen (o1asm3XNetO Fr V) :=
  isOpen_interior.union (isOpen_iUnion fun i =>
    (Fr.cut.open_gate i).inter (isOpen_lt continuous_const Fr.continuous_q))

theorem o1asm3X_netO_sub : o1asm3XNetO Fr V ⊆ (⋃ i, o1asm3XLeafK Fr V i) ∪ V := by
  rintro x (hx | hx)
  · exact Or.inr (interior_subset hx)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inl (mem_iUnion.mpr ⟨i, subset_closure hi.1,
      Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hi.2)⟩)

theorem o1asm3X_stubO_netO (i : Fin n) : o1asm3XStubO Fr V i ⊆ o1asm3XNetO Fr V := by
  rintro x ⟨hg, hx | hx⟩
  · exact Or.inr (mem_iUnion.mpr ⟨i, hg, hx⟩)
  · exact Or.inl hx

end Sets

/-! ## §3. The output of `o1asm3T_dataX` -/

/-- The placement of a template at `(w, r)` with `p`'s `ξ`. -/
abbrev o1asm3Xθ (p : Parameters) (c : ℝ → ℝ) (c₁ : ℝ)
    (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))) (w : Space p.d) (r : ℝ) :
    T18PDc3bArmData p.d :=
  o1certPlaceC7S p.ξ.1 c c₁ τ w r

/-- **The output of the exposed construction** for a bundle `B` and a chart family `chs`: a `Λ`-bounded template
`τ`; thresholds `δ₀, T` and the construction data on the bundle's frame with the charts `chs δ₀ T`; the placed
regions `θ.U = θ.W = B.Wr`; the strict cutoff and the carrier below `ρ`; the profile's tube `G` (open, around the
core, weight `λ`); weight `≤ 1` on the tree and the menu's arcs, profile `0` off `B.Wr`; the closed
`εV`-neighbourhood `V` of the stubs and the network (compact, inside `B.Wr`, off the core, with the stubs and the
network in its interior); the discount region `N` (off `V`, below `r₀`, in the cut holes), which contains the
carrier and every point of positive profile; the profile `≤ 0` on every buffer; and the enlarged leaf constraints
inside the leaf buffers, the enlarged general constraint inside the general buffer. -/
structure O1Asm3XOut {p : Parameters} (K₀ : T18C7Consts) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ)
    (w : Space p.d) (r : ℝ) (h : Distribution p.d) {tol : ℝ}
    {M : O1PortMenu (E (t18wlRec r w h)).toExtMetric w r tol (o1pContacts p D c c₁ K₀ w r h)} {κ : ℝ}
    (B : O1FrameBundleT (D' := (D (t18wlRec r w h)).toExtMetric) M c₁ κ)
    (chs : ∀ δ₀ Tch : ℝ, 0 < δ₀ → 0 ≤ Tch → O1GeoCharts B.Fr δ₀ Tch) where
  τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))
  Λ : ℝ
  hbnd : O1TplBnd K₀ Λ τ
  δ₀ : ℝ
  Tch : ℝ
  hδ₀ : 0 < δ₀
  hTch : 0 ≤ Tch
  Dat : O1Asm3XGeo D E r w (o1asm3Xθ p c c₁ τ w r) h B.Fr (chs δ₀ Tch hδ₀ hTch)
  hU : (o1asm3Xθ p c c₁ τ w r).base.U = B.Wr
  hW : (o1asm3Xθ p c c₁ τ w r).base.W = B.Wr
  hξ : Dat.ξ = p.ξ.1
  hstrict : Dat.C * (o1asm3Xθ p c c₁ τ w r).base.A / Dat.lamM < Tch
  hZρ : Dat.Z ⊆ {y | B.Fr.q y < o1geoρ B.Fr}
  hNet : Dat.Net = B.Net
  hLT : B.LTc ≤ Dat.LT ∧ B.LTn ≤ Dat.LT
  hleafIndex : ∀ i, Dat.leafIndex i = i.val
  hgenIndex : Dat.genIndex = M.n
  hGo : IsOpen Dat.G
  hTcoreG : B.Tcore ⊆ Dat.G
  hGlam : ∀ x ∈ Dat.G, Real.exp (-p.ξ.1 * (o1asm3Xθ p c c₁ τ w r).base.f x) = Dat.lamP
  hwT : ∀ x ∈ B.Fr.T, Real.exp (-p.ξ.1 * (o1asm3Xθ p c c₁ τ w r).base.f x) ≤ 1
  hwArc : ∀ i, ∀ x ∈ (M.Fa i).carrier, Real.exp (-p.ξ.1 * (o1asm3Xθ p c c₁ τ w r).base.f x) ≤ 1
  hfOff : ∀ x, x ∉ B.Wr → (o1asm3Xθ p c c₁ τ w r).base.f x = 0
  V : Set (Space p.d)
  εV : ℝ
  hεV : 0 < εV
  hVdef : V = cthickening εV ((⋃ i, B.Fr.stub i) ∪ B.Net)
  hVc : IsCompact V
  hVW : V ⊆ B.Wr
  hVcore : Disjoint V B.Tcore
  hVint : (⋃ i, B.Fr.stub i) ∪ B.Net ⊆ interior V
  N : Set (Space p.d)
  hNdef : N = B.Wr ∩ {y | B.Fr.q y < B.Fr.r₀} ∩ Vᶜ ∩
    ⋂ R, ⋂ s, ((chs δ₀ Tch hδ₀ hTch).holeC R s ∪ (o1geoSlab B.Fr R s)ᶜ)
  hZN : Dat.Z ⊆ N
  hfpos : ∀ x, 0 < (o1asm3Xθ p c c₁ τ w r).base.f x → x ∈ N
  hfbuf : ∀ k, ∀ x ∈ (o1asm3Xθ p c c₁ τ w r).base.buffers k, (o1asm3Xθ p c c₁ τ w r).base.f x ≤ 0
  hbufLX : ∀ i, o1asm3XLeafK B.Fr V i ⊆ (o1asm3Xθ p c c₁ τ w r).base.buffers i.val
  hbufGX : (⋃ i, o1asm3XLeafK B.Fr V i) ∪ V ⊆ (o1asm3Xθ p c c₁ τ w r).base.buffers M.n

end PositiveQMetric

#print axioms PositiveQMetric.O1Asm3XGeo.toGeoData
