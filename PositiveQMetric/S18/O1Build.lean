import PositiveQMetric.S18.O1GeoCert
import PositiveQMetric.S18.O1CertSSplit

/-!
# O1-Geo, part 2: (A1) of the O1-CertS split from O1-Geo's assembly and one named hypothesis

(A1) (`O1BuildRobustInput`, `S18/O1CertSSplit.lean`) asks, almost surely on marks ∩ scale ∩ inverse modulus ∩
annular event ∩ fixed-pair event, for a `Λ`-bounded C7 template every κ-close admissible modification `τ'` of
which has a Definition 13.24 certificate at the placement (`O1RealCertAt`): a certificate whose weight, profile,
regions, buffers and constants are EXACTLY those of the placed `τ'`.

O1-Geo's assembly `o1geo_cert_of_profile` produces such a certificate from **construction data** at the
realization (`O1GeoData`): S16's frame for the recentred metrics with O1-Geo's charts, cut routes in an upper tube,
a separate network inside the buffers, the insertion routes for a set of contacts containing the placed eligible
contacts, the placed profile's weight bounds relative to the charts' holes, and numbers with the strict reserves.
`o1geo_certAt_of_data : O1GeoData … → O1RealCertAt …` is proved here.

The named hypothesis `O1GeoRobustInput` is (A1) with `Nonempty (O1GeoData …)` in place of `O1RealCertAt …`:
the construction data on the good event, robust in the template. `o1build_holds : O1GeoRobustInput … →
O1BuildRobustInput …` (and `o1build_holds_all`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-- **O1-Geo's construction data for the placed datum `θ` at the field `h`** (recentred at `(z, r)`): the input
of `o1geo_cert_of_profile` for the recentred metrics `D(h − h_r(z))`, `E(h − h_r(z))`, with `θ`'s profile, weight,
regions, buffers and constants, the regions of the certificate inside `θ`'s data buffer `B`, `θ`'s other working
regions off `W` and `U`, and a contact set containing the contacts of every eligible arm pair. -/
structure O1GeoData {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d) (θ : T18PDc3bArmData p.d)
    (h : Distribution p.d) where
  n : ℕ
  cstar : ℝ
  C : ℝ
  ξ : ℝ
  aWall : ℝ
  a' : Fin n → ℝ
  Fr : O1GeoFrame (D (t18wlRec r z h)).toExtMetric (E (t18wlRec r z h)).toExtMetric θ.base.U
    θ.base.W aWall a'
  δ₀ : ℝ
  Tch : ℝ
  Ch : O1GeoCharts Fr δ₀ Tch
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
  hLUW : {y | Fr.q y ≤ Fr.r₃} ⊆ θ.base.U ∩ θ.base.W
  hLB : {y | Fr.q y ≤ Fr.r₃} ⊆ θ.base.B
  hgateB : ∀ i, closure (Fr.cut.gate i) ⊆ θ.base.B
  hotherW : ∀ m i, Disjoint (θ.base.other m i) θ.base.W
  hotherU : ∀ m i, Disjoint (θ.base.other m i) θ.base.U
  hb0 : 0 ≤ θ.base.b
  -- routes and buffers
  hcut : ∀ R j k, ∃ Q : Path ((E (t18wlRec r z h)).toExtMetric.pt (Fr.cut.xu R j))
      ((E (t18wlRec r z h)).toExtMetric.pt (Fr.cut.xv R k)),
    (∀ t, (E (t18wlRec r z h)).toExtMetric.val (Q t) ∈ G ∩ θ.base.U) ∧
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

/-- **Construction data give the certificate at the label** (`O1RealCertAt`): O1-Geo's assembly
`o1geo_cert_of_profile` at the recentred metrics, with the datum's profile, regions, buffers and constants. -/
theorem o1geo_certAt_of_data {p : Parameters} {D E : Rule p} {r : ℝ} {z : Space p.d}
    {θ : T18PDc3bArmData p.d} {h : Distribution p.d} (Dat : O1GeoData D E r z θ h) :
    O1RealCertAt D E r z θ h := by
  obtain ⟨cert, hv, hprof, hξ, hbuf, hW, hU, hUi, hA, ha, hb, hc1, hε₀, hrR, -, -, -, -, -, -, -,
      -, -, -, hcon, hleaf, hcutO, hbody, hL⟩ :=
    o1geo_cert_of_profile (D (t18wlRec r z h)) (E (t18wlRec r z h)) Dat.hcomp Dat.hcstar Dat.Fr
      Dat.hLc Dat.hLUW Dat.Ch Dat.hcut Dat.hLT Dat.hNetRoutes θ.base.buffers
      Dat.leafIndex Dat.genIndex Dat.hbufL Dat.hbufG Dat.hNetG θ.base.f Dat.hfc Dat.Col Dat.hcol
      Dat.hZc Dat.hZpos Dat.hZsub Dat.hwlow Dat.hwup Dat.hwG Dat.hwOut Dat.hwCut Dat.hlamM
      Dat.hlamP Dat.hBM Dat.hBP Dat.haW Dat.haWle Dat.hA Dat.ha Dat.hδ₀ Dat.hδ₀δ Dat.hηcut
      Dat.hη₀ Dat.hcprime Dat.hcprime1 Dat.hwall Dat.hinsres Dat.hshort Dat.hthr Dat.hinact
      Dat.hgen Dat.hcutoff θ.base.Ui Dat.eligible Dat.hins
  have hgB : (⋃ i, closure (Dat.Fr.cut.gate i)) ⊆ θ.base.B :=
    iUnion_subset fun i => Dat.hgateB i
  have hweight : cert.weight = ⇑θ.base.w.toContinuousMap := by
    rw [Dat.hw]
    funext x
    simp only [WallCertificate.weight, hξ, hprof]
  refine ⟨cert, Dat.eligible, hweight, hprof, hW, hU, hUi, hA, hb, hc1, ha, hbuf,
    by rw [hε₀]; exact Dat.hε₀, by rw [hrR]; exact Dat.hrRest,
    hcon.trans Dat.hLB, fun i => (hleaf i).trans hgB,
    fun R s => (hcutO R s).trans Dat.hLB,
    hbody.trans (union_subset Dat.hLB hgB), hL.trans Dat.hLB,
    fun m i => by rw [hW]; exact Dat.hotherW m i, fun m i => by rw [hU]; exact Dat.hotherU m i,
    by rw [hb]; exact Dat.hb0, hv, ?_, Dat.helig⟩
  rw [hweight]
  exact θ.base.w.toContinuousMap.continuous.comp Dat.hDval

/-- **The named hypothesis of O1-Geo for (A1)**: (A1) (`O1BuildRobustInput`) with O1-Geo's construction data
(`O1GeoData`, the input of the assembly `o1geo_cert_of_profile`) in place of the certificate `O1RealCertAt`. Its
content is the per-realization construction on the good event (S16's frame for the recentred metrics with the
protected marks as middles, Lemma 13.12's holes, the core and the separate network, the insertion routes for the
eligible contacts, a profile with the weight bounds of Definition 13.24(5)), robust under κ-close modification of
the template (the strict reserves absorb it, 4157–4158). -/
def O1GeoRobustInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev b₂ : ℝ)
    (K₀ : T18C7Consts) : Prop :=
  ∃ (θa r₀ : ℝ) (v : ℤ → Space p.d) (ρ' : ℝ) (m : ℕ) (u : Fin m → Space p.d) (θb : ℝ) (σR : ℤ)
    (Rw : ℝ),
    0 < θa ∧ K₀.a_f + θa < r₀ ∧ r₀ + θa < K₀.b_f ∧ (∀ J, cubicalRadius (v J) = r₀ * (64 : ℝ) ^ J) ∧
    0 < ρ' ∧ ρ' < 1 ∧ 0 < θb ∧ 0 < Rw ∧
    ∀ σ : ℤ, σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ ωlo : ℝ → ℝ, O1InvModulus ωlo →
    ∃ E0 : Finset (Space p.d), (∀ e ∈ E0, 1 / 2 < cubicalRadius e ∧ cubicalRadius e < 3) ∧
    ∀ a C₀ H : ℝ, 0 < a → 0 < C₀ → 0 < H →
    ∃ (N : ℕ) (r₁ : ℝ), 0 < r₁ ∧
    ∀ (n : ℕ) (menu : Fin n → Space p.d × ℝ), (∀ i, 0 < (menu i).2 ∧ (menu i).2 ≤ r₁) →
    ∃ (L : ℕ) (pr : Fin L → Set (Space p.d) × Space p.d × Space p.d),
      (∀ l, IsOpen (pr l).1 ∧ IsConnected (pr l).1 ∧ Bornology.IsBounded (pr l).1 ∧
        (pr l).2.1 ∈ (pr l).1 ∧ (pr l).2.2 ∈ (pr l).1) ∧
    ∀ Ml : Fin L → ℝ, ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        i11Law p (o1pMarks p D E c ARev ρ' b₂ (o1placedCen v u) θb σ z j ∩
          o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j ∩
          o1InvModEvent p D E c ωlo Rw (j + σ) (z + v (j + σ)) ∩
          o1DensEvent p E c a C₀ H n menu E0 N Rw (j + σ) (z + v (j + σ)) ∩
          (⋂ l, o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) (j + σ) (z + v (j + σ))) ∩
          {h | ¬ ∃ τ, O1TplBnd K₀ Λ τ ∧ ∀ τ', O1CertOKC7rS K₀ τ' → O1TplClose K₀ κ τ τ' →
            Nonempty (O1GeoData D E ((64 : ℝ) ^ (j + σ)) (z + v (j + σ))
              (o1certPlaceC7S p.ξ.1 c c₁ τ' (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) h)}) = 0

/-- **(A1) from O1-Geo** (`o1build_holds`): the named hypothesis `O1GeoRobustInput` gives the split's (A1),
`O1BuildRobustInput`, through `o1geo_certAt_of_data` (O1-Geo's assembly at every κ-close modification). -/
theorem o1build_holds {p : Parameters} {D E : Rule p} {c : ℝ → ℝ} {c₁ ARev pRev b₂ : ℝ}
    {K₀ : T18C7Consts} (H : O1GeoRobustInput p D E c c₁ ARev pRev b₂ K₀) :
    O1BuildRobustInput p D E c c₁ ARev pRev b₂ K₀ := by
  obtain ⟨θa, r₀, v, ρ', m, u, θb, σR, Rw, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, hRw, HC⟩ := H
  refine ⟨θa, r₀, v, ρ', m, u, θb, σR, Rw, hθa, hlo, hhi, hv, hρ0, hρ1, hθb, hRw,
    fun σ hσ β hβ ωlo hω => ?_⟩
  obtain ⟨E0, hE0, HC2⟩ := HC σ hσ β hβ ωlo hω
  refine ⟨E0, hE0, fun a C₀ H ha hC₀ hH => ?_⟩
  obtain ⟨N, r₁, hr₁, HC3⟩ := HC2 a C₀ H ha hC₀ hH
  refine ⟨N, r₁, hr₁, fun n menu hmenu => ?_⟩
  obtain ⟨L, pr, hpr, HC4⟩ := HC3 n menu hmenu
  refine ⟨L, pr, hpr, fun Ml => ?_⟩
  obtain ⟨Λ, κ, hΛ, hκ, HC5⟩ := HC4 Ml
  refine ⟨Λ, κ, hΛ, hκ, fun j hj z => measure_mono_null ?_ (HC5 j hj z)⟩
  rintro h ⟨hg, hn⟩
  refine ⟨hg, fun ⟨τ, hτ, hrob⟩ => hn ⟨τ, hτ, fun τ' hτ' hcl => ?_⟩⟩
  obtain ⟨Dat⟩ := hrob τ' hτ' hcl
  exact o1geo_certAt_of_data Dat

/-- The named hypothesis for every input of field 4's O1 gate. -/
def O1GeoRobustInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    O1GeoRobustInput p D E c c₁ ARev pRev b₂ K₀

/-- **(A1) for every input of field 4's O1 gate** from O1-Geo's named hypothesis. -/
theorem o1build_holds_all (p : Parameters) (H : O1GeoRobustInputAll p) : O1BuildRobustInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀
  exact o1build_holds (H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀)

end PositiveQMetric

#print axioms PositiveQMetric.o1geo_certAt_of_data
#print axioms PositiveQMetric.o1build_holds
#print axioms PositiveQMetric.o1build_holds_all
