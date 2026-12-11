import PositiveQMetric.S18.O1CodingPers
import PositiveQMetric.S18.O1N47bCode

/-!
# O1-Coding, part 3: regularizing a limit certificate into a good code

A code must be good (`O1N47bCodeOK`). Its certificate must have, among other properties, an open `upperTube ∩ U`,
an open `upperTube ∩ Ui` and compact cut neighbourhoods `cutKc` (`O1MeasReg`, `tube`). The certificate output by the
construction (`o1persGoodP`, the output of `O1PersCoreInputI`) does not expose these, and need not have them.

They can always be arranged without changing anything else. `WallCertificate` constrains `upperTube` only through
`weight_tube` (a subset bound), and `cutKc` only through `cutJ ⊆ cutKc ⊆ U` and `cutH ⊆ cutKc`. The persistable
certificate and Lemma 13.23's datum use them only through open sets they record (`midO`, `Otree`, `cutChartO`). So:

* `upperTube` is shrunk to `(⋃ R, midO R) ∪ Otree`, which is open and lies inside the old tube;
* `cutKc R s` is replaced by `cthickening (δ/2) K ∪ cutJ ∪ cutH`, which is compact. Here `K` is the compact union
  of the cut charts' boxes and germs, and `δ` is a margin of `K` inside the old chart region. The charts are
  re-typed on the open region `thickening (δ/2) K`.

`U`, `Ui` and the network buffer are open because the template is admissible and the certificate is pinned.

* `o1codingRegCert` — the regularized certificate (all other fields unchanged).
* **`o1coding_regularize`** — a construction certificate with Lemma 13.23's datum at a limit `y` gives a GOOD code
  with the same comparison constants, still persistable at `y` with the datum.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-- **The regularized certificate**: a smaller upper tube and new cut neighbourhoods, everything else unchanged. -/
def o1codingRegCert (cert : WallCertificate (Space d)) (tube : Set (Space d)) (htube : tube ⊆ cert.upperTube)
    (Kc : Fin cert.nr → Bool → Set (Space d)) (hJ : ∀ R s, cert.cutJ R s ⊆ Kc R s)
    (hH : ∀ R s, cert.cutH R s ⊆ Kc R s) (hU : ∀ R s, Kc R s ⊆ cert.U) : WallCertificate (Space d) :=
  { cert with
    upperTube := tube
    cutKc := Kc
    weight_tube := fun x hx => cert.weight_tube x (htube hx)
    cutJ_K := hJ
    cutH_K := hH
    cutKc_U := hU }

/-- A point chart re-typed on another region containing its box and its germ. -/
def o1codingReO {A : Type*} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}
    (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) {O' : Set (Space d)}
    (h1 : cbox pc.c pc.ρ ⊆ O') (h2 : MapsTo pc.R (Icc 0 1) O') :
    O1PersPointChart E inner outer work success C0 T δ₀ O' where
  c := pc.c
  ρ := pc.ρ
  ρ_pos := pc.ρ_pos
  cbox_sub := h1
  q := pc.q
  N := pc.N
  N_pos := pc.N_pos
  ann := pc.ann
  succ := pc.succ
  mem_inner := pc.mem_inner
  outer_sub := pc.outer_sub
  work_sub := pc.work_sub
  disj := pc.disj
  R := pc.R
  R_curve := pc.R_curve
  R_zero := pc.R_zero
  R_exit := pc.R_exit
  R_maps := h2
  ref := pc.ref
  ref_nonneg := pc.ref_nonneg
  R_len := pc.R_len
  num := pc.num

/-- **The persistable certificate transports to the regularized certificate**, with the cut charts re-typed on new
open regions inside the new cut neighbourhoods. -/
theorem o1coding_persCert_reg {A : Type*} {Dinf Einf : LSCMetric (Space d)} {cert : WallCertificate (Space d)}
    {inner outer : A → RationalCube d} {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {κ : ℝ}
    (pc : O1PersCert Dinf Einf cert inner outer work success C0 κ)
    (tube : Set (Space d)) (htube : tube ⊆ cert.upperTube)
    (Kc : Fin cert.nr → Bool → Set (Space d)) (hJ : ∀ R s, cert.cutJ R s ⊆ Kc R s)
    (hH : ∀ R s, cert.cutH R s ⊆ Kc R s) (hU : ∀ R s, Kc R s ⊆ cert.U)
    (hmid : ∀ R, pc.midO R ⊆ tube)
    (O' : Fin cert.nr → Bool → Set (Space d)) (hO' : ∀ R s, IsOpen (O' R s)) (hOK : ∀ R s, O' R s ⊆ Kc R s)
    (hbox : ∀ R s j, cbox (pc.cutPC R s j).c (pc.cutPC R s j).ρ ⊆ O' R s)
    (hmaps : ∀ R s j, MapsTo (pc.cutPC R s j).R (Icc 0 1) (O' R s)) :
    Nonempty (O1PersCert Dinf Einf (o1codingRegCert cert tube htube Kc hJ hH hU) inner outer work success C0 κ) :=
  ⟨{
    κ_pos := pc.κ_pos
    T_nonneg := pc.T_nonneg
    outerRoom := pc.outerRoom
    cutWallRoom := pc.cutWallRoom
    cutRoom := pc.cutRoom
    cutK_compact := pc.cutK_compact
    cutJ_compact := pc.cutJ_compact
    cutJ_cutK := pc.cutJ_cutK
    leafAnc := pc.leafAnc
    leafH_eq := pc.leafH_eq
    cutAnc := pc.cutAnc
    cutH_eq := pc.cutH_eq
    stubO := pc.stubO
    stubO_open := pc.stubO_open
    stubO_sub := pc.stubO_sub
    stubRoute := pc.stubRoute
    netO := pc.netO
    netO_open := pc.netO_open
    netO_sub := pc.netO_sub
    netRoute := pc.netRoute
    midO := pc.midO
    midO_open := pc.midO_open
    midO_sub := fun R _ hx => ⟨hmid R hx, (pc.midO_sub R hx).2⟩
    midRoute := pc.midRoute
    leafι := pc.leafι
    leafFin := pc.leafFin
    leafChartO := pc.leafChartO
    leafChartO_open := pc.leafChartO_open
    leafChartO_sub := pc.leafChartO_sub
    leafPC := pc.leafPC
    leafHole_eq := pc.leafHole_eq
    leaf_gate := pc.leaf_gate
    leaf_anchor := pc.leaf_anchor
    leaf_loc := pc.leaf_loc
    cutι := pc.cutι
    cutFin := pc.cutFin
    cutChartO := O'
    cutChartO_open := hO'
    cutChartO_sub := hOK
    cutPC := fun R s j => o1codingReO (pc.cutPC R s j) (hbox R s j) (hmaps R s j)
    cutHole_eq := pc.cutHole_eq
    cut_gate := pc.cut_gate
    cut_anchor := pc.cut_anchor
    cut_loc := pc.cut_loc }⟩

/-- **Lemma 13.23's datum transports to the regularized certificate** when the new tube contains the tree region. -/
theorem o1coding_ins_reg {A : Type} {inner outer : A → RationalCube d} {work : A → Set (Space d)}
    {code : A → ℕ} {C0 : ℝ≥0} {Cs : ℝ} {y : O1Cfg d} {cert : WallCertificate (Space d)} {θ : T18PDc3bArmData d}
    (X : O1InsPData inner outer work code C0 Cs y cert θ)
    (tube : Set (Space d)) (htube : tube ⊆ cert.upperTube)
    (Kc : Fin cert.nr → Bool → Set (Space d)) (hJ : ∀ R s, cert.cutJ R s ⊆ Kc R s)
    (hH : ∀ R s, cert.cutH R s ⊆ Kc R s) (hU : ∀ R s, Kc R s ⊆ cert.U) (hOt : X.Otree ⊆ tube) :
    Nonempty (O1InsPData inner outer work code C0 Cs y (o1codingRegCert cert tube htube Kc hJ hH hU) θ) :=
  ⟨{
    K_compact := X.K_compact
    A0_closed := X.A0_closed
    A1_closed := X.A1_closed
    El_compact := X.El_compact
    n := X.n
    T := X.T
    T_nonneg := X.T_nonneg
    δ₀ := X.δ₀
    O := X.O
    O_open := X.O_open
    pc := X.pc
    cover := X.cover
    Locc := X.Locc
    Locc_nonneg := X.Locc_nonneg
    exit := X.exit
    occ := X.occ
    cutoff := X.cutoff
    port := X.port
    R := X.R
    R_open := X.R_open
    Lr := X.Lr
    route := X.route
    Otree := X.Otree
    Otree_open := X.Otree_open
    Otree_sub := fun _ hx => ⟨hOt hx, (X.Otree_sub hx).2⟩
    tree := X.tree
    O_Ui := X.O_Ui
    R_Ui := X.R_Ui
    lamO := X.lamO
    lamR := X.lamR
    lamO_nonneg := X.lamO_nonneg
    lamR_nonneg := X.lamR_nonneg
    wO := X.wO
    wR := X.wR
    budget := X.budget }⟩

/-- **Regularization of a limit certificate into a good code.** A certificate of the limit `y` in the form output by
the construction (`o1persGoodP`: template bound, pinning, slack, margin, persistable certificate, Lemma 13.23's
datum) gives a certificate `cert'` with the same comparison constants such that the code `(τ, cert', Λ, κ)` is good
(`O1N47bCodeOK`) and `cert'` is still a persistable certificate of `y` with Lemma 13.23's datum. -/
theorem o1coding_regularize (p : Parameters) (K₀ : T18C7Consts) (c₁ : ℝ) {A : Type}
    (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d)) (code : A → ℕ) (C0 : ℝ≥0) (Cs : ℝ)
    (y : O1Cfg p.d) (hval : Continuous y.B.toExtMetric.val) {Λ κ : ℝ} (hκ : 0 < κ)
    {τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))} {cert : WallCertificate (Space p.d)}
    {eX : Set (Space p.d × Space p.d)}
    (hbnd : O1TplBnd K₀ Λ τ)
    (hcw : O1CfgCertWith y.A y.B (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ τ 0 1) cert eX)
    (hslack : O1RobustSlack cert p.ξ.1 (2 * κ))
    (hmargin : {x | ∃ z ∈ cert.Z, cubicalRadius (x - z) ≤ κ} ⊆ cert.Lin ∪ ⋃ i, cert.leafHole i)
    (pc : O1PersCert y.A y.B cert inner outer work (fun a => y.bit (code a) = true) C0 κ)
    (X : O1InsPData inner outer work code C0 Cs y cert (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ τ 0 1)) :
    ∃ cert' : WallCertificate (Space p.d), cert'.cstar = cert.cstar ∧ cert'.C = cert.C ∧
      O1N47bCodeOK p K₀ c₁ ⟨τ, cert', Λ, κ⟩ ∧
      Nonempty (O1PersCert y.A y.B cert' inner outer work (fun a => y.bit (code a) = true) C0 κ) ∧
      Nonempty (O1InsPData inner outer work code C0 Cs y cert'
        (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ τ 0 1)) := by
  classical
  -- the pinning and the open regions of the placed template
  have hpin : O1MeasPin (o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ τ 0 1) cert := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, -⟩ := hcw
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  have hok : O1BoxOKC7r τ.1 τ.2 := hbnd.1.2
  have hctr := o1box_placeC7r_ctr p.ξ.1 (fun _ => 1) c₁ τ.1 τ.2.1 hok.1.1 hok.2.1.nonpos 0 one_pos
  have hUo : IsOpen cert.U := by rw [hpin.2.2.2.1]; exact hctr.adm.hU
  have hUio : IsOpen cert.Ui := by rw [hpin.2.2.2.2.1]; exact hctr.adm.hUi
  have hbo : IsOpen (cert.buffers cert.genIndex) := by
    rw [hpin.2.2.2.2.2.2.2.2.2.1]; exact hctr.adm.hbuf _
  -- the new upper tube
  set tube : Set (Space p.d) := (⋃ R, pc.midO R) ∪ X.Otree with htube_def
  have htube : tube ⊆ cert.upperTube :=
    union_subset (iUnion_subset fun R _ hx => (pc.midO_sub R hx).1) fun _ hx => (X.Otree_sub hx).1
  have htube_open : IsOpen tube := (isOpen_iUnion pc.midO_open).union X.Otree_open
  -- the compact cores of the cut charts, and their margins
  set K : Fin cert.nr → Bool → Set (Space p.d) := fun R s =>
    ⋃ j, (cbox (pc.cutPC R s j).c (pc.cutPC R s j).ρ ∪ (pc.cutPC R s j).R '' Icc 0 1) with hK_def
  have hKc : ∀ R s, IsCompact (K R s) := fun R s => by
    have := pc.cutFin R s
    exact isCompact_iUnion fun j => (HigherDimLQGMetric.DGZ.isCompact_cbox _ _).union
      (isCompact_Icc.image_of_continuousOn (hval.comp_continuousOn (pc.cutPC R s j).R_curve.2))
  have hKO : ∀ R s, K R s ⊆ pc.cutChartO R s := fun R s =>
    iUnion_subset fun j => union_subset (pc.cutPC R s j).cbox_sub
      (image_subset_iff.mpr (pc.cutPC R s j).R_maps)
  have hδ : ∀ R s, ∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ (K R s) ⊆ pc.cutChartO R s := fun R s =>
    (hKc R s).exists_thickening_subset_open (pc.cutChartO_open R s) (hKO R s)
  choose δ hδpos hδsub using hδ
  set Kc : Fin cert.nr → Bool → Set (Space p.d) := fun R s =>
    Metric.cthickening (δ R s / 2) (K R s) ∪ cert.cutJ R s ∪ cert.cutH R s with hKc_def
  have hJ : ∀ R s, cert.cutJ R s ⊆ Kc R s := fun R s _ hx => Or.inl (Or.inr hx)
  have hH : ∀ R s, cert.cutH R s ⊆ Kc R s := fun R s _ hx => Or.inr hx
  have hU : ∀ R s, Kc R s ⊆ cert.U := by
    intro R s x hx
    rcases hx with (hx | hx) | hx
    · have h1 := Metric.cthickening_subset_thickening' (hδpos R s) (half_lt_self (hδpos R s)) (K R s) hx
      exact cert.cutKc_U R s (pc.cutChartO_sub R s (hδsub R s h1))
    · exact cert.cutKc_U R s (cert.cutJ_K R s hx)
    · exact cert.cutKc_U R s (cert.cutH_K R s hx)
  have hcutH_cpt : ∀ R s, IsCompact (cert.cutH R s) := fun R s => by
    rw [pc.cutH_eq R s]
    exact ((pc.cutAnc R s).finite_toSet.image _).isCompact
  have hKc_cpt : ∀ R s, IsCompact (Kc R s) := fun R s =>
    (((hKc R s).cthickening).union (pc.cutJ_compact R s)).union (hcutH_cpt R s)
  -- the new chart regions
  set O' : Fin cert.nr → Bool → Set (Space p.d) := fun R s => Metric.thickening (δ R s / 2) (K R s) with hO'_def
  have hO' : ∀ R s, IsOpen (O' R s) := fun R s => Metric.isOpen_thickening
  have hOK : ∀ R s, O' R s ⊆ Kc R s := fun R s _ hx =>
    Or.inl (Or.inl (Metric.thickening_subset_cthickening _ _ hx))
  have hbox : ∀ R s j, cbox (pc.cutPC R s j).c (pc.cutPC R s j).ρ ⊆ O' R s := fun R s j _ hx =>
    Metric.self_subset_thickening (half_pos (hδpos R s)) _ (mem_iUnion.mpr ⟨j, Or.inl hx⟩)
  have hmaps : ∀ R s j, MapsTo (pc.cutPC R s j).R (Icc 0 1) (O' R s) := fun R s j t ht =>
    Metric.self_subset_thickening (half_pos (hδpos R s)) _ (mem_iUnion.mpr ⟨j, Or.inr ⟨t, ht, rfl⟩⟩)
  -- the regularity of the old certificate's unchanged parts
  have hleafHole : ∀ i, MeasurableSet (cert.leafHole i) := fun i => by
    rw [pc.leafHole_eq i]
    exact (isOpen_iUnion fun j => (pc.leafPC i j).isOpen_hole).measurableSet
  have hcutHole : ∀ R s, MeasurableSet (cert.cutHole R s) := fun R s => by
    rw [pc.cutHole_eq R s]
    exact (isOpen_iUnion fun j => (pc.cutPC R s j).isOpen_hole).measurableSet
  have hadm : O1MeasAdm p K₀ 1 Λ κ τ (o1codingRegCert cert tube htube Kc hJ hH hU) := by
    refine ⟨hbnd, ⟨hslack.wall, hslack.cutWall, hslack.insertion, hslack.shortcut, hslack.threshold,
      hslack.cutoff⟩, ?_⟩
    rw [one_mul]
    exact hmargin
  refine ⟨o1codingRegCert cert tube htube Kc hJ hH hU, rfl, rfl, ?_,
    o1coding_persCert_reg pc tube htube Kc hJ hH hU (fun R _ hx => Or.inl (mem_iUnion.mpr ⟨R, hx⟩)) O' hO' hOK
      hbox hmaps,
    o1coding_ins_reg X tube htube Kc hJ hH hU fun _ hx => Or.inr hx⟩
  exact {
    κ_pos := hκ
    adm := hadm
    pin := hpin
    reg := {
      lower := ⟨pc.cutK_compact, fun R s => (pc.cutJ_compact R s).isClosed.measurableSet⟩
      route := ⟨hbo, htube_open.inter hUo, fun R s => (hcutH_cpt R s).isClosed.measurableSet⟩
      chart := ⟨hleafHole, hcutHole, hKc_cpt, fun R s => (pc.cutJ_compact R s).isClosed, hcutH_cpt⟩ }
    tube := htube_open.inter hUio }

end PositiveQMetric

#print axioms PositiveQMetric.o1coding_persCert_reg
#print axioms PositiveQMetric.o1coding_ins_reg
#print axioms PositiveQMetric.o1coding_regularize
