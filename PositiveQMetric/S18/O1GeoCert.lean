import PositiveQMetric.S17.Construction
import PositiveQMetric.S18.O1CertF2

/-!
# O1-Geo: Lemma 13.28's construction, deterministic core — a wall certificate under `O1BoxConv`

Proposition 13.19 (paper 3624–3683, with strict reserves), Definition 13.24 (3893–3925),
Lemmas 13.21–13.23 (through S16's frame and S17's charts), as used by Lemma 13.28 (4144–4160).

S17's `exists_valid_wallCertificate_of_frame` builds a valid certificate from S16's signed frame, but
its general restoration buffer is `L ∪ T ∪ gates`, which holds the discounted tube; its leaf
constraints `closure (gate i)` also meet the tube. The repaired convention `O1BoxConv` (O1-Box F1:
`f ≤ 0` on every buffer) forbids both. This file gives the second construction (O1-CertS §4 item 1):

* the **discount tube** is a thin neighbourhood of a compact **core** `Tcore ⊆ T` (the part of the
  tree carrying the protected middles and the insertion's tree routes), disjoint from the leaf stubs;
  it stays below the level `r₀` (so inside the inner body, before the leaf gates), off the stubs and off
  the network, and meets a cut slab only inside that cut's hole;
* the **leaf constraints** are `closure (gate i) ∩ ({q ≥ r₀} ∪ stub i)`: the gate closure above the
  tube's level, together with the whole stub (stub routes stay in the stub);
* the **general restoration network** is a separate compact set `Net`, disjoint from the core, joining any
  two stub points by routes of length `≤ L_T` (possible in `d ≥ 3`: `o1geo_exists_network` builds one from
  the stubs and rectifiable connectors in the complement of the core, nonseparation theorem B.8);
* the **walls** have weight exactly `B` off their holes (`w₀ = B` on the slabs minus their own holes);
  the profile is `≤ 0` (weight `≥ 1`) everywhere except inside the tube, and the weight is `≤ 1` on the
  whole tree (so the insertion's access along a stub costs at most its original length).

Restoration is costed in the original `E` (QAUDIT-9 §L1, ruling Q65), so no route clause about
`{f = 0}` is needed.

`o1geo_exists_cert_conv`: the certificate exists, is valid, satisfies `O1BoxConv` with discount set its
compact carrier `Z`, and `Z` lies in the inner body below `r₀`, away from every leaf constraint and leaf
outer buffer.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open S17

variable {d : ℕ}

/-- **O1-Geo, the deterministic core of Lemma 13.28's per-realization construction under the repaired
convention.** From S16's signed frame `Fr`, S17's chart inputs, a compact discounted **core**
`Tcore ⊆ T` (disjoint from the leaf stubs, carrying the cut routes between the cut anchors and the
insertion's tree routes), a separate compact **network** `Net` disjoint from the core, joining any two
stub points by routes of length `≤ L_T`, a wall lower bound `aW ≤ aWall` and numbers satisfying the reserves
(13.18)–(13.21) in the source's order, there is a Definition 13.24 certificate which is valid for
`(D, E)` and satisfies `O1BoxConv` (`f ≤ 0` on every buffer; discount only on its carrier `Z`, which lies
in the inner body below `r₀` and avoids every leaf constraint and leaf outer buffer).

The insertion's accesses are asked for every weight `w ≤ B` equal to `1` off the collector and `≤ 1`
on the tree: the certificate's weight has these properties (the access runs along a stub at weight
`≤ 1`). -/
theorem o1geo_exists_cert_conv {n : ℕ} (hd : 0 < d)
    (D E : LSCMetric (Space d)) {cstar C ξ : ℝ}
    (hcomp : MetricComparable D.toExtMetric E.toExtMetric cstar C) (hcstar : 0 < cstar)
    (hξ : 0 < ξ) (hval : Continuous E.toExtMetric.val) (hG : S11.B_GeodesicInput E.toExtMetric)
    {Ann : Type*} (inner outer : Ann → RationalCube d) (work : Ann → Set (Space d))
    (success : Ann → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E.toExtMetric inner outer work success C0)
    {V U W : Set (Space d)} (hVU : IsOpen (V ∩ U)) (hVW : V ⊆ W)
    {aWall : ℝ} {a' : Fin n → ℝ}
    (Fr : S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D.toExtMetric E.toExtMetric U W
      aWall a')
    (hTVU : Fr.T ⊆ V ∩ U) (hTc : IsCompact Fr.T)
    (hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}) (hLVU : {y | Fr.q y ≤ Fr.r₃} ⊆ V ∩ U)
    -- the discounted core and the separate network
    {Tcore Net : Set (Space d)} (hTcore : IsCompact Tcore) (hTcoreT : Tcore ⊆ Fr.T)
    (hTcoreStub : ∀ i, Disjoint Tcore (Fr.stub i))
    (hcutCore : ∀ R j k, ∃ Q : Path (E.toExtMetric.pt (Fr.cut.xu R j))
      (E.toExtMetric.pt (Fr.cut.xv R k)),
      (∀ t, E.toExtMetric.val (Q t) ∈ Tcore) ∧ pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R))
    (hNet : IsCompact Net) (hNetCore : Disjoint Net Tcore)
    {LT : ℝ} (hLT : 0 ≤ LT)
    (hNetRoutes : ∀ i j, ∀ x ∈ Fr.stub i, ∀ y ∈ Fr.stub j, ∃ γ : Path (E.toExtMetric.pt x)
      (E.toExtMetric.pt y), (∀ t, E.toExtMetric.val (γ t) ∈ Net) ∧
        pathLength γ ≤ ENNReal.ofReal LT)
    {aW : ℝ} (haW : 0 < aW) (haWle : aW ≤ aWall)
    {A a ε₀ c1 cprime b rRest lam B Tch δ₀ δ ηcut η₀ : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hlam : 0 < lam) (hlam1 : lam < 1) (hB : 1 ≤ B) (hTch : 0 ≤ Tch)
    (hδ₀ : 0 < δ₀) (hδ₀δ : δ₀ < δ) (hηcut : 0 ≤ ηcut) (hη₀ : 0 ≤ η₀)
    (hcprime : 0 < cprime) (hcprime1 : cprime < c1)
    (hwall : 2 * A < B * aW)
    (hinsres : (2 * η₀ + lam * LT) / cstar < a / 2)
    (hshort : ∀ R, 2 * B * δ + lam * (Fr.cutLen R + 2 * ηcut) < cprime * lam * a' R)
    (hthr : ∀ R, b < lam * a' R)
    (hinact : (∑ i, (2 * δ + Fr.stubLen i)) < ε₀)
    (hgen : 2 * δ + LT < rRest)
    (hcutoff : C * A / lam ≤ Tch)
    (Ui : Set (Space d)) (eligible : Set (Space d × Space d))
    (hins : ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal LT ∧
      (∀ w : Space d → ℝ, (∀ z, w z ≤ B) → (∀ z, z ∉ V ∩ U → w z = 1) →
        (∀ z ∈ Fr.T, w z ≤ 1) →
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) left ≤
          ENNReal.ofReal η₀ ∧
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) right ≤
          ENNReal.ofReal η₀) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Tcore) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Ui)) :
    ∃ cert : WallCertificate (Space d), cert.Valid D E eligible ∧
      O1BoxConv cert.Z cert.profile cert.buffers ∧
      (∀ k, ∀ x ∈ cert.buffers k, cert.profile x ≤ 0) ∧
      (∀ x, cert.profile x ≤ 0 → 1 ≤ cert.weight x) ∧
      cert.Z ⊆ cert.Lin ∧ cert.Z ⊆ {y | Fr.q y < Fr.r₀} ∧
      (∀ i, Disjoint (cert.leafK i) cert.Z) ∧ (∀ i, Disjoint (closure (cert.leafOuter i)) cert.Z) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cert.profile ∧ tsupport cert.profile ⊆ V ∩ U ∧
      Tcore ⊆ cert.upperTube ∧ (∀ x ∈ Fr.T, cert.weight x ≤ 1) ∧
      cert.lamMinus = lam ∧ cert.lamPlus = lam ∧ cert.Bminus = B ∧ cert.Bplus = B ∧
      cert.aWall = aW ∧ cert.LT = LT ∧ cert.η₀ = η₀ ∧ cert.δ₀ = δ₀ ∧ cert.δ = δ ∧
      cert.ηcut = ηcut ∧ cert.cprime = cprime ∧
      cert.cstar = cstar ∧ cert.C = C ∧ cert.ξ = ξ ∧ cert.A = A ∧ cert.a = a ∧ cert.ε₀ = ε₀ ∧
      cert.c1 = c1 ∧ cert.b = b ∧ cert.rRest = rRest ∧ cert.collector = V ∩ U ∧ cert.W = W ∧
      cert.U = U ∧ cert.Ui = Ui ∧ cert.T = Tch ∧
      cert.outerWall.constraint ⊆ U ∩ W ∧ (∀ i, closure (cert.leafOuter i) ⊆ U ∩ W) ∧
      (∀ R s, closure (cert.cutOuter R s) ⊆ U ∩ W) ∧ cert.body ⊆ U ∩ W ∧ cert.L ⊆ U ∩ W ∧
      (∀ k, cert.buffers k ⊆ (⋃ i, closure (Fr.cut.gate i)) ∪ Net) ∧
      cert.L = {y | Fr.q y ≤ Fr.r₂} := by
  classical
  have hqc : Continuous Fr.q := Fr.continuous_q
  let Lq : Set (Space d) := {y | Fr.q y ≤ Fr.r₃}
  let ρ : ℝ := (Fr.r₀ + Fr.r₁) / 2
  have hρ0 : Fr.r₀ < ρ := by simp only [ρ]; linarith [Fr.h₀₁]
  have hρ1 : ρ < Fr.r₁ := by simp only [ρ]; linarith [Fr.h₀₁]
  have h₀₃ : Fr.r₀ < Fr.r₃ := Fr.h₀₁.trans (Fr.h₁₂.trans Fr.h₂₃)
  have hLqW : Lq ⊆ W := fun y hy => hVW (hLVU hy).1
  have hLqU : Lq ⊆ U := fun y hy => (hLVU hy).2
  have hr₀Lq : {y | Fr.q y ≤ Fr.r₀} ⊆ Lq := fun y hy => le_trans hy h₀₃.le
  have hgateW : ∀ i, closure (Fr.cut.gate i) ⊆ U ∩ W := Fr.cut.gate_buffer
  -- the leaf constraints: the gate closure above the tube's level, with the whole stub
  let leafK : Fin n → Set (Space d) := fun i =>
    closure (Fr.cut.gate i) ∩ ({y | Fr.r₀ ≤ Fr.q y} ∪ Fr.stub i)
  have hleafKc : ∀ i, IsCompact (leafK i) := fun i =>
    (Fr.cut.compact_gate i).inter_right
      ((isClosed_le continuous_const hqc).union (Fr.stub_compact i).isClosed)
  have hOK : ∀ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ leafK i := fun i x hx =>
    ⟨subset_closure hx.1, Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hx.2)⟩
  have hstubK : ∀ i, Fr.stub i ⊆ leafK i := fun i x hx =>
    ⟨subset_closure (Fr.stub_gate i hx), Or.inr hx⟩
  -- leaf charts (Lemma 13.12 at the stub pieces beyond `ρ`, connector constraint `leafK`)
  have hleaf : ∀ i : Fin n, ∃ (hole J : Set (Space d)), IsOpen hole ∧
      Fr.stub i ∩ {y | ρ ≤ Fr.q y} ⊆ hole ∧ hole ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ∧
      IsCompact J ∧ J ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ∧
      StrictGateAccess E.toExtMetric (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}) hole
        (closedGateAccessSet E.toExtMetric (leafK i) J (Fr.stub i ∩ {y | ρ ≤ Fr.q y}) δ₀) Tch :=
    fun i => exists_strictChart_of_nonsingular hd E.toExtMetric hval hG inner outer work success
      C0 hIO hband hdens hconn ((Fr.stub_compact i).inter_right (isClosed_le continuous_const hqc))
      ((Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc))
      (fun x hx => ⟨Fr.stub_gate i hx.1, lt_of_lt_of_le hρ0 hx.2⟩) (hOK i)
      (fun x hx => Fr.stub_nonsingular i x hx.1) hTch hδ₀
  choose holeL JL hholeL_open hSholeL hholeL_sub hJL_c hJL_sub hchartL using hleaf
  -- cut charts (Lemma 13.12 at the tree's anchors in each cut slab), as in S17
  let slab : Fin n → Bool → Set (Space d) := fun R s =>
    {y | cutCoordOf Fr.cut R s y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  have hslabc : ∀ R s, IsClosed (slab R s) := fun R s =>
    isClosed_Icc.preimage (continuous_cutCoordOf Fr.cut R s)
  have hcutc : ∀ (R : Fin n) (s : Bool), ∃ (hole J : Set (Space d)), IsOpen hole ∧
      Fr.T ∩ slab R s ⊆ hole ∧ hole ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ∧
      IsCompact J ∧ J ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ∧
      StrictGateAccess E.toExtMetric (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}) hole
        (closedGateAccessSet E.toExtMetric {y | Fr.q y ≤ Fr.r₀} J (Fr.T ∩ slab R s) δ₀) Tch :=
    fun R s => exists_strictChart_of_nonsingular hd E.toExtMetric hval hG inner outer work success
      C0 hIO hband hdens hconn (hTc.inter_right (hslabc R s))
      ((isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const))
      (fun y hy => ⟨(frame_cut_anchor Fr R s hy.1 hy.2).1,
        (frame_cut_anchor Fr R s hy.1 hy.2).2.2⟩)
      (fun y hy => (show Fr.q y < Fr.r₀ from hy.2).le)
      (fun y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.1) hTch hδ₀
  choose holeC JC hholeC_open hSholeC hholeC_sub hJC_c hJC_sub hchartC using hcutc
  -- the core lies below `r₀`
  have hcore_q : ∀ y ∈ Tcore, Fr.q y < Fr.r₀ := by
    intro y hy
    rcases Fr.T_cover (hTcoreT hy) with h | h
    · exact h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact absurd hi (disjoint_left.mp (hTcoreStub i) hy)
  -- the tube: around the core, below `r₀`, off the stubs and the network, in the cut holes
  let Avoid : Set (Space d) := (⋃ i, Fr.stub i) ∪ Net
  have hAvoid : IsClosed Avoid :=
    ((isCompact_iUnion fun i => Fr.stub_compact i).union hNet).isClosed
  let N : Set (Space d) := (V ∩ U) ∩ {y | Fr.q y < Fr.r₀} ∩ Avoidᶜ ∩
    ⋂ R, ⋂ s, (holeC R s ∪ (slab R s)ᶜ)
  have hN : IsOpen N := ((hVU.inter (isOpen_lt hqc continuous_const)).inter
    hAvoid.isOpen_compl).inter (isOpen_iInter_of_finite fun R =>
      isOpen_iInter_of_finite fun s => (hholeC_open R s).union (hslabc R s).isOpen_compl)
  have hTN : Tcore ⊆ N := by
    intro y hy
    refine ⟨⟨⟨hTVU (hTcoreT hy), hcore_q y hy⟩, ?_⟩,
      mem_iInter.mpr fun R => mem_iInter.mpr fun s => ?_⟩
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact disjoint_left.mp (hTcoreStub i) hy hi
      · exact disjoint_left.mp hNetCore h hy
    · by_cases hs : y ∈ slab R s
      · exact Or.inl (hSholeC R s ⟨hTcoreT hy, hs⟩)
      · exact Or.inr hs
  -- the heavy wall set: the slabs minus their own holes
  let Sset : Set (Space d) := ((Lq ∩ {y | Fr.q y ∈ Icc Fr.r₁ Fr.r₂}) \ (⋃ i, holeL i)) ∪
    ⋃ R, ⋃ s, ((Lq ∩ slab R s) \ holeC R s)
  have hSset : IsCompact Sset :=
    ((hLc.inter_right (isClosed_Icc.preimage hqc)).diff (isOpen_iUnion hholeL_open)).union
      (isCompact_iUnion fun R => isCompact_iUnion fun s =>
        (hLc.inter_right (hslabc R s)).diff (hholeC_open R s))
  have hSO : Sset ⊆ V ∩ U := by
    rintro x (hx | hx)
    · exact hLVU hx.1.1
    · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      exact hLVU hs.1.1
  have hSF : Disjoint Sset Fr.T := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hxT
    · rcases Fr.T_cover hxT with h | h
      · have h1 : Fr.r₁ ≤ Fr.q x := hx.1.2.1
        have h0 : Fr.q x < Fr.r₀ := h
        linarith [Fr.h₀₁]
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        have h1 : Fr.r₁ ≤ Fr.q x := hx.1.2.1
        exact hx.2 (mem_iUnion.mpr ⟨i, hSholeL i ⟨hi, show ρ ≤ Fr.q x by linarith⟩⟩)
    · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      exact hs.2 (hSholeC R s ⟨hxT, hs.1.2⟩)
  have hNS : N ∩ Sset ⊆ (∅ : Set (Space d)) := by
    rintro x ⟨hxN, hx | hx⟩
    · have h1 : Fr.r₁ ≤ Fr.q x := hx.1.2.1
      have h2 : Fr.q x < Fr.r₀ := hxN.1.1.2
      linarith [Fr.h₀₁]
    · obtain ⟨R, hR⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hR
      rcases mem_iInter.mp (mem_iInter.mp hxN.2 R) s with h | h
      · exact hs.2 h
      · exact h hs.1.2
  obtain ⟨w₀, χ, f, G, J', K, -, -, hfsmooth, -, -, -, -, hfsupp, -, hTG, -, -, hKeq, hKc, hKN,
      hKC, -, -, hw₀S, -, -, -, -, hexp, hwb, hwG, hwF, hwout, -, hfK⟩ :=
    s16_exists_signed_profile (O := V ∩ U) (F := Fr.T) (S := Sset) (T := Tcore) (N := N)
      (H := ∅) (C := {y | Fr.q y < Fr.r₀}) hVU hTc.isClosed hSset hSO hSF hTcore hN hTN
      (fun y hy => hy.1.1.1) (fun y hy => hy.1.1.2) hNS hξ hlam hlam1 hB
  have hχ0 : ∀ x, x ∉ N → χ x = 0 := by
    intro x hx
    by_contra h
    exact hx (hKN (hKeq ▸ subset_tsupport χ h))
  have hwallB : ∀ x ∈ Sset, B ≤ Real.exp (-ξ * f x) := by
    intro x hxS
    have hxN : x ∉ N := fun hxN => hNS ⟨hxN, hxS⟩
    rw [hexp x, hχ0 x hxN, hw₀S x hxS]
    simp
  have hKq : K ⊆ {y | Fr.q y < Fr.r₀} := hKC
  -- the buffer catalog: leaf constraints, and the separate network
  let buffers : ℕ → Set (Space d) := fun k =>
    if h : k < n then leafK ⟨k, h⟩ else (⋃ i, leafK i) ∪ Net
  have hbufi : ∀ i : Fin n, buffers i.val = leafK i := fun i => by
    simp only [buffers, i.isLt, ↓reduceDIte, Fin.eta]
  have hbufn : buffers n = (⋃ i, leafK i) ∪ Net := by
    simp only [buffers, lt_irrefl, ↓reduceDIte]
  have hleafKN : ∀ i, Disjoint (leafK i) N := by
    intro i
    rw [Set.disjoint_left]
    rintro x ⟨-, hx | hx⟩ hxN
    · have h2 : Fr.q x < Fr.r₀ := hxN.1.1.2
      have h1 : Fr.r₀ ≤ Fr.q x := hx
      linarith
    · exact hxN.1.2 (Or.inl (mem_iUnion.mpr ⟨i, hx⟩))
  have hbufN : ∀ k, Disjoint (buffers k) N := by
    intro k
    by_cases hk : k < n
    · have : buffers k = leafK ⟨k, hk⟩ := by simp only [buffers, hk, ↓reduceDIte]
      rw [this]; exact hleafKN _
    · have : buffers k = (⋃ i, leafK i) ∪ Net := by simp only [buffers, hk, ↓reduceDIte]
      rw [this, Set.disjoint_left]
      rintro x (hx | hx) hxN
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact disjoint_left.mp (hleafKN i) hi hxN
      · exact hxN.1.2 (Or.inr hx)
  have hbufSub : ∀ k, buffers k ⊆ (⋃ i, closure (Fr.cut.gate i)) ∪ Net := by
    intro k
    by_cases hk : k < n
    · have : buffers k = leafK ⟨k, hk⟩ := by simp only [buffers, hk, ↓reduceDIte]
      rw [this]
      exact fun x hx => Or.inl (mem_iUnion.mpr ⟨_, hx.1⟩)
    · have : buffers k = (⋃ i, leafK i) ∪ Net := by simp only [buffers, hk, ↓reduceDIte]
      rw [this]
      rintro x (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact Or.inl (mem_iUnion.mpr ⟨i, hi.1⟩)
      · exact Or.inr hx
  -- the body, the outer wall and the cut walls (as in S17)
  let body : Set (Space d) := Lq ∪ ⋃ i, holeL i
  have hholeL_gate : ∀ i, holeL i ⊆ Fr.cut.gate i := fun i =>
    (hholeL_sub i).trans inter_subset_left
  let outerWall : CoordinateWall (Space d) :=
    { coordinate := ⟨Fr.q, hqc⟩, low := Fr.r₁, high := Fr.r₂, low_lt_high := Fr.h₁₂,
      region := Lq, constraint := Lq, holes := ⋃ i, holeL i, compact_constraint := hLc,
      slab_confinement := fun x hx => hx.1 }
  have hcutconf : ∀ R s, body ∩ (⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩ :
      C(Space d, ℝ)) ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Lq := by
    rintro R s x ⟨hx | hx, hxs⟩
    · exact hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact absurd hxs (cutCoordOf_gate_not_slab Fr.cut R s (hholeL_gate i hi))
  let cutWall : Fin n → Bool → CoordinateWall (Space d) := fun R s =>
    { coordinate := ⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩,
      low := -(1 / 2), high := 1 / 2, low_lt_high := by norm_num,
      region := body, constraint := Lq, holes := holeC R s, compact_constraint := hLc,
      slab_confinement := hcutconf R s }
  let cert : WallCertificate (Space d) :=
    { cstar := cstar, C := C, ξ := ξ, A := A, a := a, ε₀ := ε₀, c1 := c1, cprime := cprime,
      b := b, rRest := rRest, lamMinus := lam, lamPlus := lam, Bminus := B, Bplus := B, T := Tch,
      δ₀ := δ₀, δ := δ, ηcut := ηcut, η₀ := η₀, LT := LT, aWall := aW,
      collector := V ∩ U, W := W, U := U, Ui := Ui, L := {y | Fr.q y ≤ Fr.r₂},
      Lin := {y | Fr.q y ≤ ρ}, body := body, profile := f, Z := K, buffers := buffers,
      m := n, nr := n,
      leafOuter := fun i => Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}, leafHole := holeL,
      leafK := leafK, leafJ := JL,
      leafH := fun i => Fr.stub i ∩ {y | ρ ≤ Fr.q y}, stub := Fr.stubLen,
      leafIndex := fun i => i.val, genIndex := n, leafMark := id,
      outerWall := outerWall, cutWall := cutWall, cutWallLow := fun _ _ => aW,
      cutOuter := fun R s => cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}, cutHole := holeC,
      cutKc := fun _ _ => {y | Fr.q y ≤ Fr.r₀}, cutJ := JC, cutH := fun R s => Fr.T ∩ slab R s,
      cutK := fun _ => Lq ∪ ⋃ i, closure (Fr.cut.gate i), cutLow := a',
      markUpper := Fr.cutLen, upperTube := G,
      cstar_pos := hcstar, A_nonneg := hA, a_pos := ha, lamMinus_pos := hlam,
      lamPlus_pos := hlam, Bminus_pos := by linarith, Bplus_nonneg := by linarith,
      δ₀_nonneg := hδ₀.le, δ₀_lt_δ := hδ₀δ, ηcut_nonneg := hηcut, η₀_nonneg := hη₀,
      LT_nonneg := hLT, cprime_pos := hcprime, cprime_lt := hcprime1,
      stub_nonneg := Fr.stubLen_nonneg, markUpper_nonneg := Fr.cutLen_nonneg,
      cutLow_pos := Fr.cut.positive_cutLower, aWall_pos := haW,
      cutWallLow_pos := fun _ _ => haW,
      reserve_wall := hwall, reserve_cutWall := fun _ _ => hwall, reserve_insertion := hinsres,
      reserve_shortcut := hshort, reserve_threshold := hthr, reserve_inactive := hinact,
      reserve_general := hgen, reserve_cutoff := hcutoff,
      weight_lower := fun x => (hwb x).1, weight_upper := fun x => (hwb x).2,
      weight_tube := fun x hx => (hwG x hx).le,
      profile_continuous := hfsmooth.continuous,
      profile_support := fun x hx => by
        have h := hwout x hx
        rw [Real.exp_eq_one_iff, mul_eq_zero] at h
        rcases h with h | h
        · exact absurd h (by linarith)
        · exact h,
      carrier_compact := hKc, carrier_pos := fun x hx => hfK hx,
      carrier_sub := fun x hx => Or.inl (show Fr.q x ≤ ρ from
        ((show Fr.q x < Fr.r₀ from hKq hx).trans hρ0).le),
      wall_weight := fun x hx hxh h1 h2 => hwallB x (Or.inl ⟨⟨hx, h1, h2⟩, hxh⟩),
      cutWall_weight := fun R s x hx hxh h1 h2 =>
        hwallB x (Or.inr (mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨s, ⟨⟨hx, h1, h2⟩, hxh⟩⟩⟩)),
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
      leafOuter_open := fun i => (Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc),
      leafHole_sub := hholeL_sub,
      leafHole_body := fun i x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩),
      leafOuter_W := fun i => (closure_mono inter_subset_left).trans
        ((hgateW i).trans inter_subset_right),
      leafOuter_disjoint := fun i j hij =>
        (Fr.cut.gateDisjoint hij).mono inter_subset_left inter_subset_left,
      leafOuter_buffer := fun i => by
        rw [hbufi i]; exact hOK i,
      leafOuter_gen := fun i => by
        rw [hbufn]
        exact fun x hx => Or.inl (mem_iUnion.mpr ⟨i, hOK i hx⟩),
      leafK_buffer := fun i => by rw [hbufi i],
      leafK_gen := fun i => by
        rw [hbufn]
        exact fun x hx => Or.inl (mem_iUnion.mpr ⟨i, hx⟩),
      leafJ_K := fun i => (hJL_sub i).trans (hOK i),
      leafH_K := fun i x hx => hstubK i hx.1,
      leafJ_outer := hJL_sub, leafJ_compact := hJL_c,
      leafK_compact := hleafKc,
      leafH_compact := fun i =>
        (Fr.stub_compact i).inter_right (isClosed_le continuous_const hqc),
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
      cutOuter_open := fun R s =>
        (isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const),
      cutHole_sub := hholeC_sub,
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
      cutJ_K := fun R s y hy => (show Fr.q y < Fr.r₀ from (hJC_sub R s hy).2).le,
      cutH_K := fun R s y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.2.le,
      cutKc_U := fun R s => hr₀Lq.trans hLqU }
  have hvalid : cert.Valid D E eligible := by
    refine
      { comparable := hcomp,
        outerLower := fun x y hx hy => internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal haWle).trans (Fr.outerLower x.1 x.2 hx y.1 y.2 hy)),
        cutWallLower := ?_,
        cutLower := fun R x y _ _ hxJ hyJ => internal_lower_of_dist_lower _
          (cutLowerTest_of_nbhd Fr.cut R (hJC_sub R false hxJ).1 (hJC_sub R true hyJ).1),
        leafChart := hchartL,
        cutChart := fun R s => (hchartC R s).gate,
        stubRoute := fun i p q hp hq => route_of_carrierRoutes _ (Fr.stubRoutes i)
          (hstubK i) hp.1 hq.1,
        networkRoute := fun i j p q hp hq => by
          obtain ⟨γ, hγ, hl⟩ := hNetRoutes i j p hp.1 q hq.1
          refine ⟨γ, fun t => ⟨_, ?_, rfl⟩, hl⟩
          show E.toExtMetric.val (γ t) ∈ buffers n
          rw [hbufn]; exact Or.inr (hγ t),
        cutMiddleRoute := ?_,
        insertionRoute := ?_ }
    · intro R s x y hx hy
      cases s
      · exact internal_lower_of_dist_lower _ ((ENNReal.ofReal_le_ofReal haWle).trans
          (Fr.cut.lower_u R x.1 x.2 hx y.1 y.2 hy))
      · exact internal_lower_of_dist_lower _ ((ENNReal.ofReal_le_ofReal haWle).trans
          (Fr.cut.lower_v R x.1 x.2 hx y.1 y.2 hy))
    · intro R p q hp hq
      obtain ⟨j, rfl⟩ := Fr.cutCover_u R p hp.1 hp.2
      obtain ⟨k, rfl⟩ := Fr.cutCover_v R q hq.1 hq.2
      obtain ⟨Q, hQT, hQlen⟩ := hcutCore R j k
      refine ⟨Q, fun t => ⟨hTG (hQT t), (Fr.T_sub (hTcoreT (hQT t))).1⟩,
        hQlen.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      show Fr.cutLen R ≤ Fr.cutLen R + 2 * ηcut
      linarith
    · intro x y hxy
      obtain ⟨p, q, left, right, tree, hl, hr, ht, hw, htT, hlU, hrU, htU⟩ := hins x y hxy
      obtain ⟨hwl, hwr⟩ := hw (fun z => Real.exp (-ξ * f z)) (fun z => (hwb z).2) hwout hwF
      exact ⟨p, q, left, right, tree, hl, hr, ht, hwl, hwr, fun t => hTG (htT t), hlU, hrU, htU⟩
  have hKN' : ∀ k, Disjoint (buffers k) K := fun k => (hbufN k).mono_right hKN
  have hconv : O1BoxConv cert.Z cert.profile cert.buffers :=
    ⟨fun x hx => hfK hx, hKN'⟩
  refine ⟨cert, hvalid, hconv, hconv.nonpos, fun x hx => ?_, fun x hx => ?_, hKq,
    fun i => (hleafKN i).mono_right hKN, fun i => ?_, hfsmooth, hfsupp, hTG,
    fun x hx => hwF x hx,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ⟨hLqU hx, hLqW hx⟩,
    fun i => (closure_mono inter_subset_left).trans (hgateW i), fun R s => ?_, ?_,
    fun x hx => ⟨hLqU (le_trans hx Fr.h₂₃.le), hLqW (le_trans hx Fr.h₂₃.le)⟩, hbufSub, rfl⟩
  · -- weight `≥ 1` where the profile is `≤ 0`
    show 1 ≤ Real.exp (-ξ * f x)
    apply Real.one_le_exp
    have : -ξ * f x = ξ * (-f x) := by ring
    rw [this]
    exact mul_nonneg hξ.le (by linarith)
  · exact (show Fr.q x ≤ ρ from ((show Fr.q x < Fr.r₀ from hKq hx).trans hρ0).le)
  · -- the closed leaf outer buffer lies above `r₀`, the carrier below
    rw [Set.disjoint_left]
    intro x hx hxK
    have hcl : closure (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}) ⊆ {y | Fr.r₀ ≤ Fr.q y} :=
      closure_minimal (fun y hy => show Fr.r₀ ≤ Fr.q y from le_of_lt hy.2)
        (isClosed_le continuous_const hqc)
    have h1 : Fr.r₀ ≤ Fr.q x := hcl hx
    have h2 : Fr.q x < Fr.r₀ := hKq hxK
    linarith
  · have h := (closure_minimal (inter_subset_right.trans
      fun y (hy : Fr.q y < Fr.r₀) => (show Fr.q y ≤ Fr.r₀ from hy.le))
      (isClosed_le hqc continuous_const) : closure (cutNbhdOf Fr.cut R s ∩
        {y | Fr.q y < Fr.r₀}) ⊆ {y | Fr.q y ≤ Fr.r₀})
    exact fun x hx => ⟨hLqU (hr₀Lq (h hx)), hLqW (hr₀Lq (h hx))⟩
  · rintro x (hx | hx)
    · exact ⟨hLqU hx, hLqW hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hgateW i (subset_closure (hholeL_gate i hi))

/-- **Probe: the walls of O1-Geo's certificate are thin and heavy** (O1-Cert's necessary condition
`o1cert_conv_thinWall` holds for it). Under the hypotheses of `o1geo_exists_cert_conv`, if one eligible contact
lies outside the body `L = {q ≤ r₂}`, then `aW < a/4` and `8A < B·a`: the insertion's access crosses the outer
wall at weight `≥ 1` (holes carry no discount), so (13.19) forces the wall to be thin, and (13.18) then forces
it to be heavy. -/
theorem o1geo_thinWall {n : ℕ} (hd : 0 < d)
    (D E : LSCMetric (Space d)) {cstar C ξ : ℝ}
    (hcomp : MetricComparable D.toExtMetric E.toExtMetric cstar C) (hcstar : 0 < cstar)
    (hξ : 0 < ξ) (hval : Continuous E.toExtMetric.val) (hG : S11.B_GeodesicInput E.toExtMetric)
    {Ann : Type*} (inner outer : Ann → RationalCube d) (work : Ann → Set (Space d))
    (success : Ann → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E.toExtMetric inner outer work success C0)
    {V U W : Set (Space d)} (hVU : IsOpen (V ∩ U)) (hVW : V ⊆ W)
    {aWall : ℝ} {a' : Fin n → ℝ}
    (Fr : S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D.toExtMetric E.toExtMetric U W
      aWall a')
    (hTVU : Fr.T ⊆ V ∩ U) (hTc : IsCompact Fr.T)
    (hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}) (hLVU : {y | Fr.q y ≤ Fr.r₃} ⊆ V ∩ U)
    {Tcore Net : Set (Space d)} (hTcore : IsCompact Tcore) (hTcoreT : Tcore ⊆ Fr.T)
    (hTcoreStub : ∀ i, Disjoint Tcore (Fr.stub i))
    (hcutCore : ∀ R j k, ∃ Q : Path (E.toExtMetric.pt (Fr.cut.xu R j))
      (E.toExtMetric.pt (Fr.cut.xv R k)),
      (∀ t, E.toExtMetric.val (Q t) ∈ Tcore) ∧ pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R))
    (hNet : IsCompact Net) (hNetCore : Disjoint Net Tcore)
    {LT : ℝ} (hLT : 0 ≤ LT)
    (hNetRoutes : ∀ i j, ∀ x ∈ Fr.stub i, ∀ y ∈ Fr.stub j, ∃ γ : Path (E.toExtMetric.pt x)
      (E.toExtMetric.pt y), (∀ t, E.toExtMetric.val (γ t) ∈ Net) ∧
        pathLength γ ≤ ENNReal.ofReal LT)
    {aW : ℝ} (haW : 0 < aW) (haWle : aW ≤ aWall)
    {A a ε₀ c1 cprime b rRest lam B Tch δ₀ δ ηcut η₀ : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hlam : 0 < lam) (hlam1 : lam < 1) (hB : 1 ≤ B) (hTch : 0 ≤ Tch)
    (hδ₀ : 0 < δ₀) (hδ₀δ : δ₀ < δ) (hηcut : 0 ≤ ηcut) (hη₀ : 0 ≤ η₀)
    (hcprime : 0 < cprime) (hcprime1 : cprime < c1)
    (hwall : 2 * A < B * aW)
    (hinsres : (2 * η₀ + lam * LT) / cstar < a / 2)
    (hshort : ∀ R, 2 * B * δ + lam * (Fr.cutLen R + 2 * ηcut) < cprime * lam * a' R)
    (hthr : ∀ R, b < lam * a' R)
    (hinact : (∑ i, (2 * δ + Fr.stubLen i)) < ε₀)
    (hgen : 2 * δ + LT < rRest)
    (hcutoff : C * A / lam ≤ Tch)
    (Ui : Set (Space d)) (eligible : Set (Space d × Space d))
    (hins : ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal LT ∧
      (∀ w : Space d → ℝ, (∀ z, w z ≤ B) → (∀ z, z ∉ V ∩ U → w z = 1) →
        (∀ z ∈ Fr.T, w z ≤ 1) →
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) left ≤
          ENNReal.ofReal η₀ ∧
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) right ≤
          ENNReal.ofReal η₀) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Tcore) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Ui))
    {x y : Space d} (hxy : (x, y) ∈ eligible) (hx : Fr.r₂ < Fr.q x) :
    aW < a / 4 ∧ 8 * A < B * a := by
  obtain ⟨cert, hv, -, hnonpos, hw1, -, -, -, -, -, -, -, -, -, hlamP, hBM, -, haWc, -, -, -, -, -, -, -, -, -, hAc, haC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL⟩ :=
    o1geo_exists_cert_conv hd D E hcomp hcstar hξ hval hG inner outer work success C0 hIO hband
      hdens hconn hVU hVW Fr hTVU hTc hLc hLVU hTcore hTcoreT hTcoreStub hcutCore hNet hNetCore
      hLT hNetRoutes haW haWle hA ha hlam hlam1 hB hTch hδ₀ hδ₀δ hηcut hη₀ hcprime hcprime1 hwall
      hinsres hshort hthr hinact hgen hcutoff Ui eligible hins
  have hxL : x ∉ cert.L := by
    rw [hL]; exact fun h => absurd (lt_of_lt_of_le hx h) (lt_irrefl _)
  have h := o1cert_conv_thinWall cert hv hval hnonpos hw1 (by rw [hBM]; exact hB)
    (by rw [hlamP]; exact hlam1) hxy hxL
  rw [haWc, haC, hBM, hAc] at h
  exact h

/-- **Probe: the reserves of `o1geo_exists_cert_conv` can be met in the source's order.** Given the
geometric inputs, `aW > 0`, `A ≥ 0`, `a > 0`, the cut lengths below `c'·a'`, the stub lengths below `ε₀`
and `2η₀/c* < a/2`, S17's `exists_reserve_numbers` (run with `aWall := aW`) chooses `λ, B, T, δ₀, δ, η_cut,
b, r_rest` so that every reserve holds; the insertion's accesses are then asked for every bound on the weight
(they run where the weight is `≤ 1`). -/
theorem o1geo_exists_cert_conv_auto {n : ℕ} (hd : 0 < d)
    (D E : LSCMetric (Space d)) {cstar C ξ : ℝ}
    (hcomp : MetricComparable D.toExtMetric E.toExtMetric cstar C) (hcstar : 0 < cstar)
    (hξ : 0 < ξ) (hval : Continuous E.toExtMetric.val) (hG : S11.B_GeodesicInput E.toExtMetric)
    {Ann : Type*} (inner outer : Ann → RationalCube d) (work : Ann → Set (Space d))
    (success : Ann → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E.toExtMetric inner outer work success C0)
    {V U W : Set (Space d)} (hVU : IsOpen (V ∩ U)) (hVW : V ⊆ W)
    {aWall : ℝ} {a' : Fin n → ℝ}
    (Fr : S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D.toExtMetric E.toExtMetric U W
      aWall a')
    (hTVU : Fr.T ⊆ V ∩ U) (hTc : IsCompact Fr.T)
    (hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}) (hLVU : {y | Fr.q y ≤ Fr.r₃} ⊆ V ∩ U)
    -- the discounted core and the separate network
    {Tcore Net : Set (Space d)} (hTcore : IsCompact Tcore) (hTcoreT : Tcore ⊆ Fr.T)
    (hTcoreStub : ∀ i, Disjoint Tcore (Fr.stub i))
    (hcutCore : ∀ R j k, ∃ Q : Path (E.toExtMetric.pt (Fr.cut.xu R j))
      (E.toExtMetric.pt (Fr.cut.xv R k)),
      (∀ t, E.toExtMetric.val (Q t) ∈ Tcore) ∧ pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R))
    (hNet : IsCompact Net) (hNetCore : Disjoint Net Tcore)
    {LT : ℝ} (hLT : 0 ≤ LT)
    (hNetRoutes : ∀ i j, ∀ x ∈ Fr.stub i, ∀ y ∈ Fr.stub j, ∃ γ : Path (E.toExtMetric.pt x)
      (E.toExtMetric.pt y), (∀ t, E.toExtMetric.val (γ t) ∈ Net) ∧
        pathLength γ ≤ ENNReal.ofReal LT)
    {aW : ℝ} (haW : 0 < aW) (haWle : aW ≤ aWall)
    {A a ε₀ c1 cprime η₀ : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (hη₀ : 0 ≤ η₀) (hcprime : 0 < cprime) (hcprime1 : cprime < c1)
    (ha' : ∀ R, 0 < a' R) (hcutc : ∀ R, Fr.cutLen R < cprime * a' R)
    (hstub : (∑ i, Fr.stubLen i) < ε₀) (hη₀a : 2 * η₀ / cstar < a / 2)
    (Ui : Set (Space d)) (eligible : Set (Space d × Space d))
    (hins : ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal LT ∧
      (∀ Bany : ℝ, ∀ w : Space d → ℝ, (∀ z, w z ≤ Bany) → (∀ z, z ∉ V ∩ U → w z = 1) →
        (∀ z ∈ Fr.T, w z ≤ 1) →
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) left ≤
          ENNReal.ofReal η₀ ∧
        HigherDimLQGMetric.pathWeightedLength (w ∘ E.toExtMetric.val) right ≤
          ENNReal.ofReal η₀) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Tcore) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Ui)) :
    ∃ cert : WallCertificate (Space d), cert.Valid D E eligible ∧
      O1BoxConv cert.Z cert.profile cert.buffers ∧
      (∀ k, ∀ x ∈ cert.buffers k, cert.profile x ≤ 0) ∧
      (∀ x, cert.profile x ≤ 0 → 1 ≤ cert.weight x) ∧
      cert.aWall = aW ∧ cert.LT = LT ∧ cert.η₀ = η₀ ∧ cert.cprime = cprime ∧ cert.ξ = ξ ∧
      cert.A = A ∧ cert.a = a ∧ cert.ε₀ = ε₀ ∧ cert.c1 = c1 ∧ cert.collector = V ∩ U ∧
      cert.W = W ∧ cert.U = U ∧ cert.Ui = Ui := by
  obtain ⟨lam, B, Tc, δ₀, δ, ηcut, b, rRest, hlam, hlam1, hB, hTc0, hδ₀, hδ₀δ, hηcut, -, hwall,
      hinsres, hshort, hthr, hinact, hgen, hcutoff⟩ :=
    exists_reserve_numbers (C := C) hA ha hcstar haW hLT hη₀ ha' hcutc hstub hη₀a
  obtain ⟨cert, hv, hconv, hnonpos, hw1, -, -, -, -, -, -, -, -, -, -, -, -, haWc, hLTc, hη₀c, -, -, -, hcpc, -, -, hξc, hAc, hac, hε₀c, hc1c, -, -, hcolc, hWc, hUc, hUic, -, -, -, -, -, -, -, -⟩ :=
    o1geo_exists_cert_conv hd D E hcomp hcstar hξ hval hG inner outer work success C0 hIO hband
      hdens hconn hVU hVW Fr hTVU hTc hLc hLVU hTcore hTcoreT hTcoreStub hcutCore hNet hNetCore
      hLT hNetRoutes haW haWle hA ha hlam hlam1 hB hTc0 hδ₀ hδ₀δ hηcut hη₀ hcprime hcprime1 hwall
      hinsres hshort hthr hinact hgen hcutoff Ui eligible
      (fun x y hxy => by
        obtain ⟨p, q, left, right, tree, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hins x y hxy
        exact ⟨p, q, left, right, tree, h1, h2, h3, fun w hw => h4 B w hw, h5, h6, h7, h8⟩)
  exact ⟨cert, hv, hconv, hnonpos, hw1, haWc, hLTc, hη₀c, hcpc, hξc, hAc, hac, hε₀c, hc1c, hcolc,
    hWc, hUc, hUic⟩

/-! ## The separate network exists in `d ≥ 3` -/

/-- **A general restoration network separate from the core, in `d ≥ 3`** (O1-CertS §4 item 1: "a general
network separate from the tube … possible in `d ≥ 3`"). Let the core be covered by finitely many embedded
intervals `A k` inside a connected open `O`, and let the stubs be compact, nonempty, in `O`, off the core, made of
nonsingular points, with their own routes. By Theorem B.8 (`finiteIntervalObstacle_complement_connected`) the
complement `O \ ⋃ A k` is open and connected, so a rectifiable connector joins a point of each stub to a point of
the first stub (`s16_nonsingular_rectifiable_connected`). The stubs with these connectors form a compact network in
`O`, disjoint from the core, joining any two stub points by a route of bounded length. -/
theorem o1geo_exists_network {n : ℕ} (hd : 3 ≤ d) (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {O : Set (Space d)} (hO : IsOpen O) (hOc : IsConnected O)
    {ι : Type*} (s : Finset ι) (A : ι → Set (Space d))
    (hA : ∀ k ∈ s, Appendix.IsEmbeddedIntervalSubset (A k))
    (stub : Fin n → Set (Space d)) (stubLen : Fin n → ℝ) (hstubLen : ∀ i, 0 ≤ stubLen i)
    (hstubc : ∀ i, IsCompact (stub i)) (hstubO : ∀ i, stub i ⊆ O)
    (hstubA : ∀ i, Disjoint (stub i) (⋃ k ∈ s, A k)) (hstubne : ∀ i, (stub i).Nonempty)
    (hns : ∀ i, ∀ x ∈ stub i, E.Nonsingular x)
    (hroutes : ∀ i, S16CarrierRoutes E (stub i) (ENNReal.ofReal (stubLen i))) :
    ∃ (Net : Set (Space d)) (LT : ℝ), IsCompact Net ∧ Net ⊆ O ∧ Disjoint Net (⋃ k ∈ s, A k) ∧
      (∀ i, stub i ⊆ Net) ∧ 0 ≤ LT ∧
      ∀ i j, ∀ x ∈ stub i, ∀ y ∈ stub j, ∃ γ : Path (E.pt x) (E.pt y),
        (∀ t, E.val (γ t) ∈ Net) ∧ pathLength γ ≤ ENNReal.ofReal LT := by
  classical
  obtain ⟨hGo, hGc⟩ := finiteIntervalObstacle_complement_connected hd hO hOc s A hA
  set G : Set (Space d) := O \ ⋃ k ∈ s, A k with hGdef
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨∅, 0, isCompact_empty, empty_subset _, Set.empty_disjoint _,
      fun i => i.elim0, le_rfl, fun i => i.elim0⟩
  choose x hx using hstubne
  have hxG : ∀ i, x i ∈ G := fun i =>
    ⟨hstubO i (hx i), fun h => disjoint_left.mp (hstubA i) (hx i) h⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hconn : ∀ i, ∃ P : Path (E.pt (x i)) (E.pt (x i₀)), (∀ t, E.val (P t) ∈ G) ∧
      pathLength P ≠ ∞ := fun i =>
    s16_nonsingular_rectifiable_connected E hbox hdense hGo hGc ⟨x i, hxG i⟩ ⟨x i₀, hxG i₀⟩
      (hns i _ (hx i)) (hns i₀ _ (hx i₀))
  choose P hPG hPfin using hconn
  let Net : Set (Space d) := (⋃ i, stub i) ∪ ⋃ i, range (fun t => E.val (P i t))
  let M : ℝ := ∑ i, (stubLen i + (pathLength (P i)).toReal)
  have hterm : ∀ i, stubLen i + (pathLength (P i)).toReal ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => stubLen i + (pathLength (P i)).toReal)
      (fun k _ => add_nonneg (hstubLen k) ENNReal.toReal_nonneg) (Finset.mem_univ i)
  have hM : 0 ≤ M := (add_nonneg (hstubLen i₀) ENNReal.toReal_nonneg).trans (hterm i₀)
  have hGsub : G ⊆ O := fun y hy => hy.1
  refine ⟨Net, 2 * M, ?_, ?_, ?_, fun i => fun y hy => Or.inl (mem_iUnion.mpr ⟨i, hy⟩),
    by positivity, ?_⟩
  · exact (isCompact_iUnion hstubc).union
      (isCompact_iUnion fun i => isCompact_range (hval.comp (P i).continuous))
  · rintro y (hy | hy)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact hstubO i hi
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hy
      exact hGsub (hPG i t)
  · rw [Set.disjoint_left]
    rintro y (hy | hy) hyA
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact disjoint_left.mp (hstubA i) hi hyA
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hy
      exact (hPG i t).2 hyA
  · intro i j y hy w hw
    obtain ⟨γ1, hγ1S, hγ1⟩ := hroutes i y hy (x i) (hx i)
    obtain ⟨γ4, hγ4S, hγ4⟩ := hroutes j (x j) (hx j) w hw
    refine ⟨((γ1.trans (P i)).trans (P j).symm).trans γ4, fun t => ?_, ?_⟩
    · have hz : (((γ1.trans (P i)).trans (P j).symm).trans γ4) t ∈
          range (((γ1.trans (P i)).trans (P j).symm).trans γ4) := mem_range_self _
      rw [Path.trans_range, Path.trans_range, Path.trans_range, Path.symm_range] at hz
      rcases hz with ((⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩) | ⟨u, hu⟩
      · rw [← hu]; exact Or.inl (mem_iUnion.mpr ⟨i, hγ1S u⟩)
      · rw [← hu]; exact Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩)
      · rw [← hu]; exact Or.inr (mem_iUnion.mpr ⟨j, u, rfl⟩)
      · rw [← hu]; exact Or.inl (mem_iUnion.mpr ⟨j, hγ4S u⟩)
    · rw [pathLength_trans, pathLength_trans, pathLength_trans, pathLength_symm,
        ← ENNReal.ofReal_toReal (hPfin i), ← ENNReal.ofReal_toReal (hPfin j)]
      calc pathLength γ1 + ENNReal.ofReal (pathLength (P i)).toReal +
            ENNReal.ofReal (pathLength (P j)).toReal + pathLength γ4
          ≤ ENNReal.ofReal (stubLen i) + ENNReal.ofReal (pathLength (P i)).toReal +
            ENNReal.ofReal (pathLength (P j)).toReal + ENNReal.ofReal (stubLen j) :=
            add_le_add (add_le_add (add_le_add hγ1 le_rfl) le_rfl) hγ4
        _ = ENNReal.ofReal (stubLen i + (pathLength (P i)).toReal +
            (pathLength (P j)).toReal + stubLen j) := by
            rw [ENNReal.ofReal_add (by positivity [hstubLen i]) (hstubLen j),
              ENNReal.ofReal_add (by positivity [hstubLen i]) ENNReal.toReal_nonneg,
              ENNReal.ofReal_add (hstubLen i) ENNReal.toReal_nonneg]
        _ ≤ ENNReal.ofReal (2 * M) := by
            apply ENNReal.ofReal_le_ofReal
            linarith [hterm i, hterm j]

/-! ## The assembly with a prescribed profile (for Lemma 13.28's placed templates)

`O1RealCertAt` asks for a certificate whose profile, regions, buffers and constants are those of a placed
template, fixed before the realization. So the certificate must be assembled around a GIVEN profile. Stage 1
(`o1geo_exists_charts`) chooses the leaf and cut holes with their charts (Lemma 13.12, as in S17), Stage 2
(`o1geo_cert_of_profile`) assembles a valid certificate from the frame, the charts, a network, the insertion
routes, the buffers and any profile with the weight bounds of Definition 13.24(5) relative to these holes. -/

/-- S16's signed frame with S16's anchor menus, on `Space d` with marks `Fin n`. -/
abbrev O1GeoFrame {n : ℕ} (D E : ExtMetric (Space d)) (U W : Set (Space d)) (aWall : ℝ)
    (a' : Fin n → ℝ) :=
  S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D E U W aWall a'

section Frame

variable {n : ℕ} {D E : ExtMetric (Space d)} {U W : Set (Space d)} {aWall : ℝ} {a' : Fin n → ℝ}

/-- The level `(r₀ + r₁)/2` from which the leaf anchors are taken. -/
def o1geoρ (Fr : O1GeoFrame D E U W aWall a') : ℝ := (Fr.r₀ + Fr.r₁) / 2

/-- The leaf constraint of O1-Geo: the gate closure above the tube's level `r₀`, with the whole stub. -/
def o1geoLeafK (Fr : O1GeoFrame D E U W aWall a') (i : Fin n) : Set (Space d) :=
  closure (Fr.cut.gate i) ∩ ({y | Fr.r₀ ≤ Fr.q y} ∪ Fr.stub i)

/-- The closed slab `|Φ| ≤ 1/2` of a cut coordinate. -/
def o1geoSlab (Fr : O1GeoFrame D E U W aWall a') (R : Fin n) (s : Bool) : Set (Space d) :=
  {y | cutCoordOf Fr.cut R s y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}

/-- **The holes and charts** of Lemma 13.12 for O1-Geo's certificate: one strict leaf chart per gate
(anchors the stub beyond `ρ`, connector constraint `o1geoLeafK`) and one cut chart per cut side (anchors the
tree in the slab), with cutoff `Tch` and contact threshold `δ₀`. -/
structure O1GeoCharts (Fr : O1GeoFrame D E U W aWall a') (δ₀ Tch : ℝ) where
  holeL : Fin n → Set (Space d)
  JL : Fin n → Set (Space d)
  holeL_open : ∀ i, IsOpen (holeL i)
  stub_holeL : ∀ i, Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y} ⊆ holeL i
  holeL_sub : ∀ i, holeL i ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}
  JL_compact : ∀ i, IsCompact (JL i)
  JL_sub : ∀ i, JL i ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}
  chartL : ∀ i, StrictGateAccess E (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}) (holeL i)
    (closedGateAccessSet E (o1geoLeafK Fr i) (JL i) (Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y}) δ₀) Tch
  holeC : Fin n → Bool → Set (Space d)
  JC : Fin n → Bool → Set (Space d)
  holeC_open : ∀ R s, IsOpen (holeC R s)
  T_holeC : ∀ R s, Fr.T ∩ o1geoSlab Fr R s ⊆ holeC R s
  holeC_sub : ∀ R s, holeC R s ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}
  JC_compact : ∀ R s, IsCompact (JC R s)
  JC_sub : ∀ R s, JC R s ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}
  chartC : ∀ R s, StrictGateAccess E (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}) (holeC R s)
    (closedGateAccessSet E {y | Fr.q y ≤ Fr.r₀} (JC R s) (Fr.T ∩ o1geoSlab Fr R s) δ₀) Tch

end Frame

/-- **Stage 1: the holes and charts exist** (Lemma 13.12 at the stub pieces beyond `ρ` and at the tree's
anchors in each cut slab; the proof of `o1geo_exists_cert_conv`, as in S17). -/
theorem o1geo_exists_charts {n : ℕ} (hd : 0 < d) {D : ExtMetric (Space d)} (E : ExtMetric (Space d))
    (hval : Continuous E.val) (hG : S11.B_GeodesicInput E)
    {Ann : Type*} (inner outer : Ann → RationalCube d) (work : Ann → Set (Space d))
    (success : Ann → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput E inner outer work success C0)
    {U W : Set (Space d)} {aWall : ℝ} {a' : Fin n → ℝ} (Fr : O1GeoFrame D E U W aWall a')
    (hTc : IsCompact Fr.T) {δ₀ Tch : ℝ} (hδ₀ : 0 < δ₀) (hTch : 0 ≤ Tch) :
    Nonempty (O1GeoCharts Fr δ₀ Tch) := by
  classical
  have hqc : Continuous Fr.q := Fr.continuous_q
  have hρ0 : Fr.r₀ < o1geoρ Fr := by simp only [o1geoρ]; linarith [Fr.h₀₁]
  have hOK : ∀ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ o1geoLeafK Fr i := fun i x hx =>
    ⟨subset_closure hx.1, Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hx.2)⟩
  have hleaf : ∀ i : Fin n, ∃ (hole J : Set (Space d)), IsOpen hole ∧
      Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y} ⊆ hole ∧ hole ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ∧
      IsCompact J ∧ J ⊆ Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ∧
      StrictGateAccess E (Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}) hole
        (closedGateAccessSet E (o1geoLeafK Fr i) J (Fr.stub i ∩ {y | o1geoρ Fr ≤ Fr.q y}) δ₀)
        Tch :=
    fun i => exists_strictChart_of_nonsingular hd E hval hG inner outer work success
      C0 hIO hband hdens hconn ((Fr.stub_compact i).inter_right (isClosed_le continuous_const hqc))
      ((Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc))
      (fun x hx => ⟨Fr.stub_gate i hx.1, lt_of_lt_of_le hρ0 hx.2⟩) (hOK i)
      (fun x hx => Fr.stub_nonsingular i x hx.1) hTch hδ₀
  choose holeL JL hholeL_open hSholeL hholeL_sub hJL_c hJL_sub hchartL using hleaf
  have hslabc : ∀ R s, IsClosed (o1geoSlab Fr R s) := fun R s =>
    isClosed_Icc.preimage (continuous_cutCoordOf Fr.cut R s)
  have hcutc : ∀ (R : Fin n) (s : Bool), ∃ (hole J : Set (Space d)), IsOpen hole ∧
      Fr.T ∩ o1geoSlab Fr R s ⊆ hole ∧ hole ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ∧
      IsCompact J ∧ J ⊆ cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀} ∧
      StrictGateAccess E (cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}) hole
        (closedGateAccessSet E {y | Fr.q y ≤ Fr.r₀} J (Fr.T ∩ o1geoSlab Fr R s) δ₀) Tch :=
    fun R s => exists_strictChart_of_nonsingular hd E hval hG inner outer work success
      C0 hIO hband hdens hconn (hTc.inter_right (hslabc R s))
      ((isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const))
      (fun y hy => ⟨(frame_cut_anchor Fr R s hy.1 hy.2).1,
        (frame_cut_anchor Fr R s hy.1 hy.2).2.2⟩)
      (fun y hy => (show Fr.q y < Fr.r₀ from hy.2).le)
      (fun y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.1) hTch hδ₀
  choose holeC JC hholeC_open hSholeC hholeC_sub hJC_c hJC_sub hchartC using hcutc
  exact ⟨{
      holeL := holeL, JL := JL, holeL_open := hholeL_open, stub_holeL := hSholeL,
      holeL_sub := hholeL_sub, JL_compact := hJL_c, JL_sub := hJL_sub, chartL := hchartL,
      holeC := holeC, JC := JC, holeC_open := hholeC_open, T_holeC := hSholeC,
      holeC_sub := hholeC_sub, JC_compact := hJC_c, JC_sub := hJC_sub, chartC := hchartC }⟩

/-- **Stage 2: the certificate around a prescribed profile.** From S16's frame, O1-Geo's charts, cut routes in
the upper tube `G` (inside `U`), a network `Net` joining any two stub points by routes of length `≤ L_T`,
buffers `buf`
containing the leaf constraints (at `leafIndex i` and at `genIndex`) and the network (at `genIndex`), and a
continuous profile `f` with the weight bounds of Definition 13.24(5) relative to the charts' holes
(`λ₋ ≤ w ≤ B₊`, `w ≤ λ₊` on `G`, `w ≥ B₋` on every wall slab outside its own holes), vanishing off `Col`, with
positive part in a compact `Z ⊆ L_in ∪ ⋃ holes`, and numbers with the strict reserves (13.18)–(13.21), there is
a valid Definition 13.24 certificate with exactly this profile, these buffers, regions and constants. -/
theorem o1geo_cert_of_profile {n : ℕ} (D E : LSCMetric (Space d)) {cstar C ξ : ℝ}
    (hcomp : MetricComparable D.toExtMetric E.toExtMetric cstar C) (hcstar : 0 < cstar)
    {U W : Set (Space d)} {aWall : ℝ} {a' : Fin n → ℝ}
    (Fr : O1GeoFrame D.toExtMetric E.toExtMetric U W aWall a')
    (hLc : IsCompact {y | Fr.q y ≤ Fr.r₃}) (hLUW : {y | Fr.q y ≤ Fr.r₃} ⊆ U ∩ W)
    {δ₀ Tch : ℝ} (Ch : O1GeoCharts Fr δ₀ Tch) {G Net : Set (Space d)}
    (hcut : ∀ R j k, ∃ Q : Path (E.toExtMetric.pt (Fr.cut.xu R j))
      (E.toExtMetric.pt (Fr.cut.xv R k)),
      (∀ t, E.toExtMetric.val (Q t) ∈ G ∩ U) ∧ pathLength Q ≤ ENNReal.ofReal (Fr.cutLen R))
    {LT : ℝ} (hLT : 0 ≤ LT)
    (hNetRoutes : ∀ i j, ∀ x ∈ Fr.stub i, ∀ y ∈ Fr.stub j, ∃ γ : Path (E.toExtMetric.pt x)
      (E.toExtMetric.pt y), (∀ t, E.toExtMetric.val (γ t) ∈ Net) ∧
        pathLength γ ≤ ENNReal.ofReal LT)
    (buf : ℕ → Set (Space d)) (leafIndex : Fin n → ℕ) (genIndex : ℕ)
    (hbufL : ∀ i, o1geoLeafK Fr i ⊆ buf (leafIndex i))
    (hbufG : ∀ i, o1geoLeafK Fr i ⊆ buf genIndex) (hNetG : Net ⊆ buf genIndex)
    (f : Space d → ℝ) (hfc : Continuous f) (Col : Set (Space d)) (hcol : ∀ x, x ∉ Col → f x = 0)
    {Z : Set (Space d)} (hZc : IsCompact Z) (hZpos : ∀ x, 0 < f x → x ∈ Z)
    (hZsub : Z ⊆ {y | Fr.q y ≤ o1geoρ Fr} ∪ ⋃ i, Ch.holeL i)
    {lamM lamP BM BP aW A a ε₀ c1 cprime b rRest δ ηcut η₀ : ℝ}
    (hwlow : ∀ x, lamM ≤ Real.exp (-ξ * f x)) (hwup : ∀ x, Real.exp (-ξ * f x) ≤ BP)
    (hwG : ∀ x ∈ G, Real.exp (-ξ * f x) ≤ lamP)
    (hwOut : ∀ x, Fr.q x ≤ Fr.r₃ → x ∉ ⋃ i, Ch.holeL i → Fr.r₁ ≤ Fr.q x → Fr.q x ≤ Fr.r₂ →
      BM ≤ Real.exp (-ξ * f x))
    (hwCut : ∀ R s x, Fr.q x ≤ Fr.r₃ → x ∉ Ch.holeC R s → x ∈ o1geoSlab Fr R s →
      BM ≤ Real.exp (-ξ * f x))
    (hlamM : 0 < lamM) (hlamP : 0 < lamP) (hBM : 0 < BM) (hBP : 0 ≤ BP)
    (haW : 0 < aW) (haWle : aW ≤ aWall) (hA : 0 ≤ A) (ha : 0 < a)
    (hδ₀ : 0 < δ₀) (hδ₀δ : δ₀ < δ) (hηcut : 0 ≤ ηcut) (hη₀ : 0 ≤ η₀)
    (hcprime : 0 < cprime) (hcprime1 : cprime < c1)
    (hwall : 2 * A < BM * aW)
    (hinsres : (2 * η₀ + lamP * LT) / cstar < a / 2)
    (hshort : ∀ R, 2 * BP * δ + lamP * (Fr.cutLen R + 2 * ηcut) < cprime * lamM * a' R)
    (hthr : ∀ R, b < lamM * a' R)
    (hinact : (∑ i, (2 * δ + Fr.stubLen i)) < ε₀)
    (hgen : 2 * δ + LT < rRest)
    (hcutoff : C * A / lamM ≤ Tch)
    (Ui : Set (Space d)) (eligible : Set (Space d × Space d))
    (hins : ∀ x y, (x, y) ∈ eligible → ∃ (p q : Space d)
      (left : Path (E.toExtMetric.pt x) (E.toExtMetric.pt p))
      (right : Path (E.toExtMetric.pt y) (E.toExtMetric.pt q))
      (tree : Path (E.toExtMetric.pt p) (E.toExtMetric.pt q)),
      pathLength left ≠ ∞ ∧ pathLength right ≠ ∞ ∧ pathLength tree ≤ ENNReal.ofReal LT ∧
      HigherDimLQGMetric.pathWeightedLength ((fun z => Real.exp (-ξ * f z)) ∘ E.toExtMetric.val)
        left ≤ ENNReal.ofReal η₀ ∧
      HigherDimLQGMetric.pathWeightedLength ((fun z => Real.exp (-ξ * f z)) ∘ E.toExtMetric.val)
        right ≤ ENNReal.ofReal η₀ ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ G) ∧
      (∀ t, E.toExtMetric.val (left t) ∈ Ui) ∧ (∀ t, E.toExtMetric.val (right t) ∈ Ui) ∧
      (∀ t, E.toExtMetric.val (tree t) ∈ Ui)) :
    ∃ cert : WallCertificate (Space d), cert.Valid D E eligible ∧
      cert.profile = f ∧ cert.ξ = ξ ∧ cert.buffers = buf ∧ cert.W = W ∧ cert.U = U ∧
      cert.Ui = Ui ∧ cert.A = A ∧ cert.a = a ∧ cert.b = b ∧ cert.c1 = c1 ∧ cert.ε₀ = ε₀ ∧
      cert.rRest = rRest ∧ cert.Z = Z ∧ cert.collector = Col ∧ cert.upperTube = G ∧
      cert.lamMinus = lamM ∧ cert.lamPlus = lamP ∧ cert.Bminus = BM ∧ cert.Bplus = BP ∧
      cert.aWall = aW ∧ cert.LT = LT ∧ cert.η₀ = η₀ ∧
      cert.outerWall.constraint ⊆ {y | Fr.q y ≤ Fr.r₃} ∧
      (∀ i, closure (cert.leafOuter i) ⊆ ⋃ i, closure (Fr.cut.gate i)) ∧
      (∀ R s, closure (cert.cutOuter R s) ⊆ {y | Fr.q y ≤ Fr.r₃}) ∧
      cert.body ⊆ {y | Fr.q y ≤ Fr.r₃} ∪ ⋃ i, closure (Fr.cut.gate i) ∧
      cert.L ⊆ {y | Fr.q y ≤ Fr.r₃} := by
  classical
  have hqc : Continuous Fr.q := Fr.continuous_q
  let Lq : Set (Space d) := {y | Fr.q y ≤ Fr.r₃}
  let ρ : ℝ := o1geoρ Fr
  have hρ1 : ρ < Fr.r₁ := by simp only [ρ, o1geoρ]; linarith [Fr.h₀₁]
  have h₀₃ : Fr.r₀ < Fr.r₃ := Fr.h₀₁.trans (Fr.h₁₂.trans Fr.h₂₃)
  have hLqW : Lq ⊆ W := fun y hy => (hLUW hy).2
  have hLqU : Lq ⊆ U := fun y hy => (hLUW hy).1
  have hr₀Lq : {y | Fr.q y ≤ Fr.r₀} ⊆ Lq := fun y hy => le_trans hy h₀₃.le
  have hgateW : ∀ i, closure (Fr.cut.gate i) ⊆ U ∩ W := Fr.cut.gate_buffer
  have hOK : ∀ i, Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y} ⊆ o1geoLeafK Fr i := fun i x hx =>
    ⟨subset_closure hx.1, Or.inl (show Fr.r₀ ≤ Fr.q x from le_of_lt hx.2)⟩
  have hstubK : ∀ i, Fr.stub i ⊆ o1geoLeafK Fr i := fun i x hx =>
    ⟨subset_closure (Fr.stub_gate i hx), Or.inr hx⟩
  have hleafKc : ∀ i, IsCompact (o1geoLeafK Fr i) := fun i =>
    (Fr.cut.compact_gate i).inter_right
      ((isClosed_le continuous_const hqc).union (Fr.stub_compact i).isClosed)
  let body : Set (Space d) := Lq ∪ ⋃ i, Ch.holeL i
  have hholeL_gate : ∀ i, Ch.holeL i ⊆ Fr.cut.gate i := fun i =>
    (Ch.holeL_sub i).trans inter_subset_left
  let outerWall : CoordinateWall (Space d) :=
    { coordinate := ⟨Fr.q, hqc⟩, low := Fr.r₁, high := Fr.r₂, low_lt_high := Fr.h₁₂,
      region := Lq, constraint := Lq, holes := ⋃ i, Ch.holeL i, compact_constraint := hLc,
      slab_confinement := fun x hx => hx.1 }
  have hcutconf : ∀ R s, body ∩ (⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩ :
      C(Space d, ℝ)) ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Lq := by
    rintro R s x ⟨hx | hx, hxs⟩
    · exact hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact absurd hxs (cutCoordOf_gate_not_slab Fr.cut R s (hholeL_gate i hi))
  let cutWall : Fin n → Bool → CoordinateWall (Space d) := fun R s =>
    { coordinate := ⟨cutCoordOf Fr.cut R s, continuous_cutCoordOf Fr.cut R s⟩,
      low := -(1 / 2), high := 1 / 2, low_lt_high := by norm_num,
      region := body, constraint := Lq, holes := Ch.holeC R s, compact_constraint := hLc,
      slab_confinement := hcutconf R s }
  let cert : WallCertificate (Space d) :=
    { cstar := cstar, C := C, ξ := ξ, A := A, a := a, ε₀ := ε₀, c1 := c1, cprime := cprime,
      b := b, rRest := rRest, lamMinus := lamM, lamPlus := lamP, Bminus := BM, Bplus := BP,
      T := Tch, δ₀ := δ₀, δ := δ, ηcut := ηcut, η₀ := η₀, LT := LT, aWall := aW,
      collector := Col, W := W, U := U, Ui := Ui, L := {y | Fr.q y ≤ Fr.r₂},
      Lin := {y | Fr.q y ≤ ρ}, body := body, profile := f, Z := Z, buffers := buf,
      m := n, nr := n,
      leafOuter := fun i => Fr.cut.gate i ∩ {y | Fr.r₀ < Fr.q y}, leafHole := Ch.holeL,
      leafK := o1geoLeafK Fr, leafJ := Ch.JL,
      leafH := fun i => Fr.stub i ∩ {y | ρ ≤ Fr.q y}, stub := Fr.stubLen,
      leafIndex := leafIndex, genIndex := genIndex, leafMark := id,
      outerWall := outerWall, cutWall := cutWall, cutWallLow := fun _ _ => aW,
      cutOuter := fun R s => cutNbhdOf Fr.cut R s ∩ {y | Fr.q y < Fr.r₀}, cutHole := Ch.holeC,
      cutKc := fun _ _ => {y | Fr.q y ≤ Fr.r₀}, cutJ := Ch.JC,
      cutH := fun R s => Fr.T ∩ o1geoSlab Fr R s,
      cutK := fun _ => Lq ∪ ⋃ i, closure (Fr.cut.gate i), cutLow := a',
      markUpper := Fr.cutLen, upperTube := G,
      cstar_pos := hcstar, A_nonneg := hA, a_pos := ha, lamMinus_pos := hlamM,
      lamPlus_pos := hlamP, Bminus_pos := hBM, Bplus_nonneg := hBP,
      δ₀_nonneg := hδ₀.le, δ₀_lt_δ := hδ₀δ, ηcut_nonneg := hηcut, η₀_nonneg := hη₀,
      LT_nonneg := hLT, cprime_pos := hcprime, cprime_lt := hcprime1,
      stub_nonneg := Fr.stubLen_nonneg, markUpper_nonneg := Fr.cutLen_nonneg,
      cutLow_pos := Fr.cut.positive_cutLower, aWall_pos := haW,
      cutWallLow_pos := fun _ _ => haW,
      reserve_wall := hwall, reserve_cutWall := fun _ _ => hwall, reserve_insertion := hinsres,
      reserve_shortcut := hshort, reserve_threshold := hthr, reserve_inactive := hinact,
      reserve_general := hgen, reserve_cutoff := hcutoff,
      weight_lower := hwlow, weight_upper := hwup,
      weight_tube := hwG,
      profile_continuous := hfc,
      profile_support := hcol,
      carrier_compact := hZc, carrier_pos := hZpos,
      carrier_sub := hZsub,
      wall_weight := fun x hx hxh h1 h2 => hwOut x hx hxh h1 h2,
      cutWall_weight := fun R s x hx hxh h1 h2 => hwCut R s x hx hxh ⟨h1, h2⟩,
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
      leafOuter_open := fun i => (Fr.cut.open_gate i).inter (isOpen_lt continuous_const hqc),
      leafHole_sub := Ch.holeL_sub,
      leafHole_body := fun i x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩),
      leafOuter_W := fun i => (closure_mono inter_subset_left).trans
        ((hgateW i).trans inter_subset_right),
      leafOuter_disjoint := fun i j hij =>
        (Fr.cut.gateDisjoint hij).mono inter_subset_left inter_subset_left,
      leafOuter_buffer := fun i => (hOK i).trans (hbufL i),
      leafOuter_gen := fun i => (hOK i).trans (hbufG i),
      leafK_buffer := hbufL,
      leafK_gen := hbufG,
      leafJ_K := fun i => (Ch.JL_sub i).trans (hOK i),
      leafH_K := fun i x hx => hstubK i hx.1,
      leafJ_outer := Ch.JL_sub, leafJ_compact := Ch.JL_compact,
      leafK_compact := hleafKc,
      leafH_compact := fun i =>
        (Fr.stub_compact i).inter_right (isClosed_le continuous_const hqc),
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
      cutOuter_open := fun R s =>
        (isOpen_cutNbhdOf Fr.cut R s).inter (isOpen_lt hqc continuous_const),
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
      cutH_K := fun R s y hy => (frame_cut_anchor Fr R s hy.1 hy.2).2.2.le,
      cutKc_U := fun R s => hr₀Lq.trans hLqU }
  have hvalid : cert.Valid D E eligible := by
    refine
      { comparable := hcomp,
        outerLower := fun x y hx hy => internal_lower_of_dist_lower _
          ((ENNReal.ofReal_le_ofReal haWle).trans (Fr.outerLower x.1 x.2 hx y.1 y.2 hy)),
        cutWallLower := ?_,
        cutLower := fun R x y _ _ hxJ hyJ => internal_lower_of_dist_lower _
          (cutLowerTest_of_nbhd Fr.cut R (Ch.JC_sub R false hxJ).1 (Ch.JC_sub R true hyJ).1),
        leafChart := Ch.chartL,
        cutChart := fun R s => (Ch.chartC R s).gate,
        stubRoute := fun i p q hp hq => route_of_carrierRoutes _ (Fr.stubRoutes i)
          (hstubK i) hp.1 hq.1,
        networkRoute := fun i j p q hp hq => by
          obtain ⟨γ, hγ, hl⟩ := hNetRoutes i j p hp.1 q hq.1
          exact ⟨γ, fun t => ⟨_, hNetG (hγ t), rfl⟩, hl⟩,
        cutMiddleRoute := ?_,
        insertionRoute := ?_ }
    · intro R s x y hx hy
      cases s
      · exact internal_lower_of_dist_lower _ ((ENNReal.ofReal_le_ofReal haWle).trans
          (Fr.cut.lower_u R x.1 x.2 hx y.1 y.2 hy))
      · exact internal_lower_of_dist_lower _ ((ENNReal.ofReal_le_ofReal haWle).trans
          (Fr.cut.lower_v R x.1 x.2 hx y.1 y.2 hy))
    · intro R p q hp hq
      obtain ⟨j, rfl⟩ := Fr.cutCover_u R p hp.1 hp.2
      obtain ⟨k, rfl⟩ := Fr.cutCover_v R q hq.1 hq.2
      obtain ⟨Q, hQ, hQlen⟩ := hcut R j k
      refine ⟨Q, hQ, hQlen.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      show Fr.cutLen R ≤ Fr.cutLen R + 2 * ηcut
      linarith
    · intro x y hxy
      obtain ⟨p, q, left, right, tree, hl, hr, ht, hwl, hwr, htT, hlU, hrU, htU⟩ := hins x y hxy
      exact ⟨p, q, left, right, tree, hl, hr, ht, hwl, hwr, htT, hlU, hrU, htU⟩
  refine ⟨cert, hvalid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, subset_rfl,
    fun i => (closure_mono inter_subset_left).trans (subset_iUnion (fun i => closure
      (Fr.cut.gate i)) i), fun R s => ?_, ?_, fun x hx => le_trans hx Fr.h₂₃.le⟩
  · exact (closure_minimal (inter_subset_right.trans
      fun y (hy : Fr.q y < Fr.r₀) => (show Fr.q y ≤ Fr.r₀ from hy.le))
      (isClosed_le hqc continuous_const)).trans hr₀Lq
  · rintro x (hx | hx)
    · exact Or.inl hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i, subset_closure (hholeL_gate i hi)⟩)

end PositiveQMetric

#print axioms PositiveQMetric.o1geo_exists_cert_conv
#print axioms PositiveQMetric.o1geo_exists_network
#print axioms PositiveQMetric.o1geo_exists_charts
#print axioms PositiveQMetric.o1geo_cert_of_profile
#print axioms PositiveQMetric.o1geo_thinWall
#print axioms PositiveQMetric.o1geo_exists_cert_conv_auto
