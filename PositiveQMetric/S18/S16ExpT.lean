import PositiveQMetric.S18.S16ExpTRoutes

/-!
# S16-Exp, part 2: `s16_exists_signed_frameT`, S16's signed frame re-exported with its tree structure

Repair of AUD-SPLIT4 §F (ruling Q73). `s16_exists_signed_frame` (`S16/CutFrame.lean:372`) builds its frame from
`s16_protected_star` (Lemma 13.17, paper 3562–3600) but exports only the frame's coordinate clauses. The structure
the star already has internally is lost: `T` is a finite topological tree, `T = central remainder ∪ ⋃ leaf stubs`,
the stubs are terminal (they come "before every branch and mark", paper 3614), and the cut routes run along the
protected middles, away from the stubs.

`s16_exists_signed_frameT` has the same hypotheses and **all** the conclusions of `s16_exists_signed_frame`, and
in addition:
* `Fr.T` is a finite topological tree; each port `p i` lies on its stub; the stubs are pairwise disjoint;
* a compact central part `Tc` with `Fr.T = Tc ∪ ⋃ stub i`, meeting stub `i` in exactly one junction point, with
  routes inside `Tc` at the tree's budget `Fr.LT`, and disjoint from all access arcs;
* a compact core `Tcore ⊆ Tc` disjoint from every stub, with routes inside it at a finite budget `LTc`, carrying
  every cut route `xu i j → xv i k` at length `≤ cutLen i` (so the cut routes lie in `Tc ∖ ⋃ stubs`), and covered
  by finitely many embedded intervals (the obstacle form of Theorem B.8, for the restoration network);
* attachment points `att i ∈ Tcore`, reached from the port `p i` inside `Fr.T` at lengths `attLen i ≥ 0` with
  `∑ attLen < κ`.

**Proof.** The construction of `s16_exists_signed_frame`, verbatim, except that the frame's leaf stubs are split
from the star's tree at `ς = (ςS + 1)/2` instead of the star's own `ςS`. The stubs only get shorter, so the stub
budget `< κ` is kept. Then:
* `Tc` is the central remainder at `ς`;
* `Tcore` is the star's central remainder at `ςS`, disjoint from the frame's stubs because `ςS < ς`
  (`s16t_central_stub_disjoint`);
* `att i = e i (ςS i)` is the star's own junction, reached along the star's stub `Fa i [σ i, 1] ∪ e i [ςS i, 1]`,
  whose total length is within the star's budget `< κ`;
* routes inside `Tc` and `Tcore` come from the tree's routes by collapsing excursions into the pendant pieces
  (`s16t_carrierRoutes_of_pendants`).
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open LQGMetric.MetricGeometry HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLFPP

/-- **S16's signed frame with its tree structure**: `s16_exists_signed_frame` plus the shape of
`s16_protected_star` (see the module doc). -/
theorem s16_exists_signed_frameT {d : ℕ} (hd : 3 ≤ d)
    (D : LSCMetric (Rd d)) (E : ExtMetric (Rd d)) (hEuclidean : Continuous E.val)
    (hbox : S16RationalBufferedBoxInput E) (hdense : S16LocalRationalDensityInput E)
    {V U W : Set (Rd d)} (hO : IsOpen (V ∩ U)) (hOc : IsConnected (V ∩ U)) (hVW : V ⊆ W)
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S Fa : I → S16JoiningArc E) (α β : I → ℝ)
    (hαβ : ∀ i, 0 < α i ∧ α i < β i ∧ β i < 1)
    (p r : I → Fin d → ℚ) (hp : ∀ i, (Fa i).curve 1 = ratPt (p i))
    (hr : ∀ i, (S i).curve 1 = ratPt (r i))
    (hSO : ∀ i, (S i).carrier ⊆ V ∩ U) (hpO : ∀ i, ratPt (p i) ∈ V ∩ U)
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (a : I → ℝ) {c₀ c₁ : ℝ} (hc : c₀ < c₁) (ha : ∀ i, 0 < a i)
    (hshort : ∀ i, E.len (S i).curve (α i) (β i) < ENNReal.ofReal (c₀ * a i))
    (hend : ∀ i, ENNReal.ofReal (a i) < D ((S i).curve (α i), (S i).curve (β i)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (cprime aWall : ℝ) (a' : I → ℝ)
      (Fr : S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D.toExtMetric E U W aWall a'),
      c₀ < cprime ∧ cprime < c₁ ∧ 0 < cprime ∧ 0 < aWall ∧
      (∀ i, 0 < a' i ∧ a' i < a i ∧ Fr.cutLen i < cprime * a' i) ∧
      (∑ i, Fr.stubLen i) < κ ∧
      Fr.T ⊆ V ∩ U ∧ IsCompact Fr.T ∧
      IsCompact {y | Fr.q y ≤ Fr.r₃} ∧ {y | Fr.q y ≤ Fr.r₃} ⊆ V ∩ U ∧
      Disjoint {y | Fr.q y ≤ Fr.r₃} (⋃ i, (Fa i).carrier) ∧
      (∀ i, ratPt (p i) ∈ Fr.T) ∧
      -- the tree structure of `s16_protected_star` (AUD-SPLIT4 §F, ruling Q73)
      Appendix.IsFiniteTopologicalTree ↥Fr.T ∧
      (∀ i, ratPt (p i) ∈ Fr.stub i) ∧
      (Pairwise fun i j => Disjoint (Fr.stub i) (Fr.stub j)) ∧
      ∃ (Tc Tcore : Set (Rd d)) (junction att : I → Rd d) (LTc : ℝ) (attLen : I → ℝ),
        IsCompact Tc ∧ Fr.T = Tc ∪ ⋃ i, Fr.stub i ∧
        (∀ i, Tc ∩ Fr.stub i = {junction i}) ∧
        S16CarrierRoutes E Tc (ENNReal.ofReal Fr.LT) ∧
        Disjoint Tc (⋃ i, (Fa i).carrier) ∧
        IsCompact Tcore ∧ Tcore ⊆ Tc ∧ (∀ i, Disjoint Tcore (Fr.stub i)) ∧
        0 ≤ LTc ∧ S16CarrierRoutes E Tcore (ENNReal.ofReal LTc) ∧
        (∀ i j k, ∃ Q : Path (E.pt (Fr.cut.xu i j)) (E.pt (Fr.cut.xv i k)),
          (∀ t, E.val (Q t) ∈ Tcore) ∧ pathLength Q ≤ ENNReal.ofReal (Fr.cutLen i)) ∧
        (∀ i, att i ∈ Tcore) ∧ (∀ i, 0 ≤ attLen i) ∧
        (∀ i, ∃ P : Path (E.pt (ratPt (p i))) (E.pt (att i)),
          (∀ t, E.val (P t) ∈ Fr.T) ∧ pathLength P ≤ ENNReal.ofReal (attLen i)) ∧
        (∑ i, attLen i) < κ ∧
        (∃ (m : ℕ) (A : Fin m → Set (Rd d)),
          (∀ k, Appendix.IsEmbeddedIntervalSubset (A k)) ∧ Tcore = ⋃ k, A k) := by
  classical
  -- (1) SV-16.6 with the prescribed stub budget
  obtain ⟨τ, θ, σ, γ, ςS, e, hub, edges, T, LT, hτ, hprops, hedisj, hγ, hTeq, hTtree, hTO,
    hLT, hTroutes, hprivate, hςS, hstubsumS, hTcentralS, hCencS, hCenFS⟩ :=
    s16_protected_star hd E hEuclidean hbox hdense hO hOc S Fa α β hαβ p r hp hr hSO hpO
      hSS hFF hSF hκ
  -- (1') the frame's stubs are split further out, at `ς = (ςS + 1)/2`: the star's own central
  -- remainder (at `ςS`) is then a core of the frame's tree, disjoint from the frame's stubs
  obtain ⟨ς, hςdef⟩ : ∃ ς : I → ℝ, ς = fun i => (ςS i + 1) / 2 := ⟨_, rfl⟩
  have hςSς (i : I) : ςS i < ς i := by rw [hςdef]; linarith [(hςS i).2]
  have hς (i : I) : 0 < ς i ∧ ς i < 1 := by
    rw [hςdef]; constructor <;> linarith [(hςS i).1, (hςS i).2]
  have hHF := s16t_hubArcs_access hCenFS
  have hTcentral : T = S16CentralRemainder S e ς hub edges ∪ ⋃ i, S16LeafStub Fa e σ ς i :=
    s16t_T_split hTeq ς fun i => ⟨(hς i).1.le, (hς i).2.le⟩
  have hCenc : IsCompact (S16CentralRemainder S e ς hub edges) := by
    refine (isCompact_iUnion fun i => ((S i).isCompact hEuclidean).union ?_).union
      (isCompact_singleton.union (s16_arcListCarrier_isCompact hEuclidean edges))
    exact isCompact_Icc.image_of_continuousOn
      ((hEuclidean.comp_continuousOn (e i).isCurve.2).mono (Icc_subset_Icc le_rfl (hς i).2.le))
  have hCenF : Disjoint (S16CentralRemainder S e ς hub edges) (⋃ i, (Fa i).carrier) :=
    s16t_central_access hprops hSF hHF ς fun i => (hς i).2
  have hstubsum : (∑ i, (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ς i) 1)) <
      ENNReal.ofReal κ :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
      add_le_add le_rfl (curveLength_mono _ (hςSς i).le le_rfl)) hstubsumS
  have hTc : IsCompact T := by
    have := hTtree.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  -- (2) SV-16.7
  obtain ⟨π, hπ⟩ := exists_ambient_tree_retraction T hTtree
  -- (3) slack in (13.13)
  let ℓ : I → ℝ := fun i => (E.len (S i).curve (α i) (β i)).toReal
  have hℓfin (i : I) : E.len (S i).curve (α i) (β i) ≠ ∞ := ne_top_of_lt (hshort i)
  have hℓshort (i : I) : ℓ i < c₀ * a i := by
    have h := hshort i
    have hpos : 0 < c₀ * a i := by
      by_contra hn
      rw [ENNReal.ofReal_of_nonpos (not_lt.mp hn)] at h
      exact (ENNReal.not_lt_zero h)
    exact (ENNReal.toReal_lt_toReal (hℓfin i) ENNReal.ofReal_ne_top).mpr h |>.trans_eq
      (ENNReal.toReal_ofReal hpos.le)
  obtain ⟨cprime, ηcut, a', OuE, OvE, hc₀c', hc'c₁, hc'0, hηcut, ha', hcutsl, hOE⟩ :=
    s16_exists_endpoint_cut_slack D (fun i => (S i).curve (α i)) (fun i => (S i).curve (β i))
      a ℓ hc ha (fun i => ENNReal.toReal_nonneg) hℓshort hend
  -- (4) two short successive cut arcs in each protected middle
  let cc : I → ℝ := fun i => (β i + γ i) / 2
  have hcc (i : I) : β i < cc i ∧ cc i < γ i := by
    constructor <;> (dsimp [cc]; linarith [(hγ i).1])
  have hθα (i : I) : θ i < α i := (hprops i).2.1
  have hwidth : ∀ i, ∃ ε : ℝ, 0 < ε ∧ θ i < α i - ε ∧ α i + ε < β i - ε ∧
      β i + ε < cc i ∧
      MapsTo (S i).curve (Icc (α i - ε) (α i + ε)) (OuE i) ∧
      MapsTo (S i).curve (Icc (β i - ε) (β i + ε)) (OvE i) ∧
      E.len (S i).curve (α i - ε) (α i + ε) < ENNReal.ofReal ηcut ∧
      E.len (S i).curve (β i - ε) (β i + ε) < ENNReal.ofReal ηcut := by
    intro i
    have hα01 : α i ∈ Ioo (0 : ℝ) 1 := ⟨(hαβ i).1, (hαβ i).2.1.trans (hαβ i).2.2⟩
    have hβ01 : β i ∈ Ioo (0 : ℝ) 1 := ⟨(hαβ i).1.trans (hαβ i).2.1, (hαβ i).2.2⟩
    obtain ⟨ρu, hρu, -, -, hρuG, hρuL⟩ := s16_exists_short_centered_subarc E hEuclidean
      (S i).curve (S i).isCurve (S i).finite hα01 (hOE i).1 (hOE i).2.2.1 hηcut
    obtain ⟨ρv, hρv, -, -, hρvG, hρvL⟩ := s16_exists_short_centered_subarc E hEuclidean
      (S i).curve (S i).isCurve (S i).finite hβ01 (hOE i).2.1 (hOE i).2.2.2.1 hηcut
    let ε := min (min ρu ρv) (min ((α i - θ i) / 2) (min ((β i - α i) / 4) ((cc i - β i) / 2)))
    have hε : 0 < ε := lt_min (lt_min hρu hρv) (lt_min (by linarith [hθα i])
      (lt_min (by linarith [(hαβ i).2.1]) (by linarith [(hcc i).1])))
    have hεu : ε ≤ ρu := (min_le_left _ _).trans (min_le_left _ _)
    have hεv : ε ≤ ρv := (min_le_left _ _).trans (min_le_right _ _)
    have hε1 : ε ≤ (α i - θ i) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (β i - α i) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε3 : ε ≤ (cc i - β i) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨ε, hε, by linarith, by linarith, by linarith,
      hρuG.mono_left (Icc_subset_Icc (by linarith) (by linarith)),
      hρvG.mono_left (Icc_subset_Icc (by linarith) (by linarith)),
      lt_of_le_of_lt (curveLength_mono _ (by linarith) (by linarith)) hρuL,
      lt_of_le_of_lt (curveLength_mono _ (by linarith) (by linarith)) hρvL⟩
  choose ε hε hεθ hεαβ hεc hεOu hεOv hεLu hεLv using hwidth
  have hθ0 (i : I) : 0 ≤ θ i := (hprops i).1.le
  have hθcc (i : I) : θ i < cc i := (hθα i).trans ((hαβ i).2.1.trans (hcc i).1)
  have hcc1 (i : I) : cc i ≤ 1 := ((hcc i).2.trans (hγ i).2).le
  let M : I → C(Icc (0 : ℝ) 1, Rd d) := fun i =>
    (S i).segmentMap hEuclidean (hθ0 i) (hθcc i).le (hcc1 i)
  let tp : I → ℝ → ℝ := fun i s => (s - θ i) / (cc i - θ i)
  have htp_lt (i : I) {s s' : ℝ} (h : s < s') : tp i s < tp i s' :=
    div_lt_div_of_pos_right (by linarith) (sub_pos.mpr (hθcc i))
  have htp_inv (i : I) (s : ℝ) : θ i + tp i s * (cc i - θ i) = s := by
    dsimp [tp]
    field_simp [(sub_pos.mpr (hθcc i)).ne']
    ring
  have htpθ (i : I) : tp i (θ i) = 0 := by simp [tp]
  have htpc (i : I) : tp i (cc i) = 1 := div_self (sub_pos.mpr (hθcc i)).ne'
  let au : I → ℝ := fun i => tp i (α i - ε i)
  let bu : I → ℝ := fun i => tp i (α i + ε i)
  let av : I → ℝ := fun i => tp i (β i - ε i)
  let bv : I → ℝ := fun i => tp i (β i + ε i)
  have hau (i : I) : 0 < au i := (htpθ i) ▸ htp_lt i (hεθ i)
  have hubu (i : I) : au i < bu i := htp_lt i (by linarith [hε i])
  have hgap (i : I) : bu i < av i := htp_lt i (hεαβ i)
  have hvbv (i : I) : av i < bv i := htp_lt i (by linarith [hε i])
  have hbv1 (i : I) : bv i < 1 := (htpc i) ▸ htp_lt i (hεc i)
  -- (5) the tree decomposition and the compatible cut coordinates
  have hτ0 : ∀ i, 0 < τ i := fun i => (hτ i).1
  have hdec := fun i => s16_star_cut_decomposition hEuclidean hτ0 hprops hedisj hSS hFF hSF
    hTeq hprivate i (hθcc i) (hcc i).2 (hγ i).2
  have hcuts := fun i => s16_exists_compatible_ambient_cuts (K := T) (M i)
    ((S i).segmentMap_injective hEuclidean (hθ0 i) (hθcc i) (hcc1 i))
    (hdec i).2.1 (hdec i).2.2.1 (hdec i).2.2.2.1 (hdec i).1 (hdec i).2.2.2.2.1
    (hdec i).2.2.2.2.2 π hπ (hau i) (hubu i) (hgap i) (hvbv i) (hbv1 i)
  choose cpos Φu Φv hcpos01 hΦform hΦrange hΦcompat hΦA hΦB hΦM hcA hcB using hcuts
  -- (6) the compact body around the central remainder, and the wall tests
  set Cen := S16CentralRemainder S e ς hub edges with hCen
  set Fset := ⋃ i, (Fa i).carrier with hFset
  have hFclosed : IsClosed Fset :=
    (isCompact_iUnion fun i => (Fa i).isCompact hEuclidean).isClosed
  have hCenT : Cen ⊆ T := by rw [hTcentral]; exact subset_union_left
  have hCenO : Cen ⊆ (V ∩ U) \ Fset := fun x hx =>
    ⟨hTO (hCenT hx), Set.disjoint_left.mp hCenF hx⟩
  have hCenne : Cen.Nonempty := ⟨hub, Or.inr (Or.inl rfl)⟩
  obtain ⟨ρ₀, hρ₀, hρsub⟩ := hCenc.exists_cthickening_subset_open (hO.sdiff hFclosed) hCenO
  let q : Rd d → ℝ := fun x => infDist x Cen
  have hq : Continuous q := continuous_infDist_pt Cen
  have hreal : {x | q x ≤ ρ₀} = cthickening ρ₀ Cen := by
    ext x
    rw [mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hCenne) hρ₀.le]
    rfl
  have hLc : IsCompact {x | q x ≤ ρ₀} := by rw [hreal]; exact hCenc.cthickening
  have hLsub : {x | q x ≤ ρ₀} ⊆ (V ∩ U) \ Fset := by rw [hreal]; exact hρsub
  have hlevel (c : ℝ) (hc : c ≤ ρ₀) : IsCompact {x | q x = c} :=
    hLc.of_isClosed_subset (isClosed_eq hq continuous_const) fun x hx => by
      change q x ≤ ρ₀; rw [show q x = c from hx]; exact hc
  obtain ⟨a₀, ha₀, htest₀⟩ := s16_compact_disjoint_lower_test D (hlevel (ρ₀ / 2) (by linarith))
    (hlevel (3 * ρ₀ / 4) (by linarith)) (by
      rw [Set.disjoint_left]; intro x hx hx'
      have h1 : q x = ρ₀ / 2 := hx
      have h2 : q x = 3 * ρ₀ / 4 := hx'
      linarith)
  have hcutlevel (f : Rd d → ℝ) (hf : Continuous f) (c : ℝ) :
      IsCompact ({x | q x ≤ ρ₀} ∩ {x | f x = c}) :=
    hLc.inter_right (isClosed_eq hf continuous_const)
  have hcuttest (f : Rd d → ℝ) (hf : Continuous f) :
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ {x | q x ≤ ρ₀} ∩ {x | f x = -(1 / 2)},
        ∀ y ∈ {x | q x ≤ ρ₀} ∩ {x | f x = 1 / 2}, ENNReal.ofReal a < D (x, y) :=
    s16_compact_disjoint_lower_test D (hcutlevel f hf _) (hcutlevel f hf _) (by
      rw [Set.disjoint_left]; intro x hx hx'
      have h1 : f x = -(1 / 2) := hx.2
      have h2 : f x = 1 / 2 := hx'.2
      linarith)
  have hcu := fun i => hcuttest (Φu i) (Φu i).continuous
  have hcv := fun i => hcuttest (Φv i) (Φv i).continuous
  choose atu hatu htestu using hcu
  choose atv hatv htestv using hcv
  let amin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => min (atu i) (atv i)
  have hamin : 0 < amin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => lt_min (hatu i) (hatv i)
  let aWall : ℝ := min a₀ amin
  have haWall : 0 < aWall := lt_min ha₀ hamin
  have haW0 : aWall ≤ a₀ := min_le_left _ _
  have haWu (i : I) : aWall ≤ atu i :=
    (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _))
  have haWv (i : I) : aWall ≤ atv i :=
    (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _))
  -- (7) a compactly closed buffer of the tree, and the leaf gates
  obtain ⟨Z, hZo, hTZ, hZcl, hZc⟩ := exists_open_between_and_isCompact_closure hTc hO hTO
  have hZUW : closure Z ⊆ U ∩ W := fun x hx => ⟨(hZcl hx).2, hVW (hZcl hx).1⟩
  let cp : I → Rd d → ℝ := fun i x => cpos i (π x)
  have hcp (i : I) : Continuous (cp i) := (cpos i).continuous.comp π.continuous
  have hcpT (i : I) (x : Rd d) (hx : x ∈ T) : cp i x = cpos i ⟨x, hx⟩ := by
    change cpos i (π x) = cpos i ⟨x, hx⟩
    rw [show π x = ⟨x, hx⟩ from hπ ⟨x, hx⟩]
  let gate : I → Set (Rd d) := fun i =>
    Z ∩ {x | cp i x < au i} ∩ ⋂ j, ⋂ (_ : j ≠ i), {x | bv j < cp j x}
  have hgo (i : I) : IsOpen (gate i) :=
    (hZo.inter (isOpen_lt (hcp i) continuous_const)).inter
      (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const (hcp j))
  have hgZ (i : I) : gate i ⊆ Z := fun x hx => hx.1.1
  have hgcl (i : I) : closure (gate i) ⊆ closure Z := closure_mono (hgZ i)
  -- (8) buffered cut anchors on the two cut arcs of each middle
  let tu : I → S16CutMenu → ℝ := fun i j => au i + ((j : ℝ) + 1) * (bu i - au i) / 2
  let tv : I → S16CutMenu → ℝ := fun i k => av i + ((k : ℝ) + 1) * (bv i - av i) / 2
  have hmenu (j : S16CutMenu) : (j : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [j.2.1], by linarith [j.2.2]⟩
  have htu (i : I) (j : S16CutMenu) : tu i j ∈ Icc (au i) (bu i) := by
    have h1 := (hmenu j).1
    have h2 := (hmenu j).2
    have hb := hubu i
    constructor <;> (dsimp [tu]; nlinarith)
  have htv (i : I) (k : S16CutMenu) : tv i k ∈ Icc (av i) (bv i) := by
    have h1 := (hmenu k).1
    have h2 := (hmenu k).2
    have hb := hvbv i
    constructor <;> (dsimp [tv]; nlinarith)
  have htuI (i : I) (j : S16CutMenu) : tu i j ∈ Icc (0 : ℝ) 1 :=
    ⟨(hau i).le.trans (htu i j).1,
      (htu i j).2.trans (((hgap i).trans (hvbv i)).le.trans (hbv1 i).le)⟩
  have htvI (i : I) (k : S16CutMenu) : tv i k ∈ Icc (0 : ℝ) 1 :=
    ⟨((hau i).trans ((hubu i).trans (hgap i))).le.trans (htv i k).1,
      (htv i k).2.trans (hbv1 i).le⟩
  let xu : I → S16CutMenu → Rd d := fun i j => M i ⟨tu i j, htuI i j⟩
  let xv : I → S16CutMenu → Rd d := fun i k => M i ⟨tv i k, htvI i k⟩
  have hpar (i : I) {t t' : ℝ} (h : t ≤ t') :
      θ i + t * (cc i - θ i) ≤ θ i + t' * (cc i - θ i) := by
    have := sub_pos.mpr (hθcc i)
    nlinarith
  have hsu (i : I) (j : S16CutMenu) :
      θ i + tu i j * (cc i - θ i) ∈ Icc (α i - ε i) (α i + ε i) := by
    constructor
    · calc α i - ε i = θ i + au i * (cc i - θ i) := (htp_inv i _).symm
        _ ≤ _ := hpar i (htu i j).1
    · calc θ i + tu i j * (cc i - θ i) ≤ θ i + bu i * (cc i - θ i) := hpar i (htu i j).2
        _ = α i + ε i := htp_inv i _
  have hsv (i : I) (k : S16CutMenu) :
      θ i + tv i k * (cc i - θ i) ∈ Icc (β i - ε i) (β i + ε i) := by
    constructor
    · calc β i - ε i = θ i + av i * (cc i - θ i) := (htp_inv i _).symm
        _ ≤ _ := hpar i (htv i k).1
    · calc θ i + tv i k * (cc i - θ i) ≤ θ i + bv i * (cc i - θ i) := hpar i (htv i k).2
        _ = β i + ε i := htp_inv i _
  have hS01 (i : I) {s : ℝ} (hs : s ∈ Icc (α i - ε i) (β i + ε i)) : s ∈ Icc (0 : ℝ) 1 :=
    ⟨(hθ0 i).trans ((hεθ i).le.trans hs.1), hs.2.trans ((hεc i).le.trans (hcc1 i))⟩
  have hsuI (i : I) (j : S16CutMenu) := hS01 i ⟨(hsu i j).1, (hsu i j).2.trans (by
    linarith [hεαβ i, hε i])⟩
  have hsvI (i : I) (k : S16CutMenu) := hS01 i ⟨(by linarith [hεαβ i, hε i] :
    α i - ε i ≤ β i - ε i).trans (hsv i k).1, (hsv i k).2⟩
  have hΦxu (i : I) (j : S16CutMenu) : Φu i (xu i j) = j := by
    rw [(hΦM i _).1]
    exact s16_cutRamp_affine_point (hubu i) (hmenu j)
  have hΦxv (i : I) (k : S16CutMenu) : Φv i (xv i k) = k := by
    rw [(hΦM i _).2]
    exact s16_cutRamp_affine_point (hvbv i) (hmenu k)
  have hSiT (i : I) : (S i).carrier ⊆ T := by
    intro x hx
    rw [hTeq]
    exact Or.inl (mem_iUnion.mpr ⟨i, Or.inl (Or.inl hx)⟩)
  have hxuT (i : I) (j : S16CutMenu) : xu i j ∈ T := hSiT i ⟨_, hsuI i j, rfl⟩
  have hxvT (i : I) (k : S16CutMenu) : xv i k ∈ T := hSiT i ⟨_, hsvI i k, rfl⟩
  let Ou : I → S16CutMenu → Set (Rd d) := fun i _ =>
    Z ∩ OuE i ∩ {x | Φu i x ∈ Ioo (-(3 / 4)) (3 / 4)}
  let Ov : I → S16CutMenu → Set (Rd d) := fun i _ =>
    Z ∩ OvE i ∩ {x | Φv i x ∈ Ioo (-(3 / 4)) (3 / 4)}
  have hOucl (i : I) (j : S16CutMenu) : closure (Ou i j) ⊆ closure Z :=
    closure_mono fun x hx => hx.1.1
  have hOvcl (i : I) (k : S16CutMenu) : closure (Ov i k) ⊆ closure Z :=
    closure_mono fun x hx => hx.1.1
  let cutG : S16CutFrameGeometry (I := I) (Ju := S16CutMenu) (Jv := S16CutMenu)
      D.toExtMetric E {y | q y ≤ ρ₀} U W aWall a' :=
    { gate := gate
      open_gate := hgo
      compact_gate := fun i => hZc.of_isClosed_subset isClosed_closure (hgcl i)
      gate_buffer := fun i => (hgcl i).trans hZUW
      gateDisjoint := by
        intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 : cp i x < au i := hxi.1.2
        have h2 : bv i < cp i x := mem_iInter₂.mp hxj.2 i hij
        linarith [hubu i, hgap i, hvbv i]
      u := fun i => Φu i
      v := fun i => Φv i
      range_u := fun i x => (hΦrange i x).1
      range_v := fun i x => (hΦrange i x).2
      continuous_u := fun i => (Φu i).continuous
      continuous_v := fun i => (Φv i).continuous
      compatible := fun i x => hΦcompat i x
      leafSigns := by
        intro i x hx
        have h1 : cp i x < au i := hx.1.2
        rw [(hΦform i x).1, (hΦform i x).2]
        exact ⟨s16_cutRamp_eq_neg_one (hubu i) h1.le,
          s16_cutRamp_eq_neg_one (hvbv i) (h1.trans ((hubu i).trans (hgap i))).le⟩
      centralSigns := by
        intro i j hij x hx
        have h2 : bv i < cp i x := mem_iInter₂.mp hx.2 i hij
        rw [(hΦform i x).1, (hΦform i x).2]
        exact ⟨s16_cutRamp_eq_one (hubu i) (((hgap i).trans (hvbv i)).trans h2).le,
          s16_cutRamp_eq_one (hvbv i) h2.le⟩
      xu := xu
      xv := xv
      Ou := Ou
      Ov := Ov
      nonsingular_xu := fun i j => (S i).nonsingular (hsuI i j)
      nonsingular_xv := fun i k => (S i).nonsingular (hsvI i k)
      open_Ou := fun i j => (hZo.inter (hOE i).1).inter (isOpen_Ioo.preimage (Φu i).continuous)
      open_Ov := fun i k => (hZo.inter (hOE i).2.1).inter
        (isOpen_Ioo.preimage (Φv i).continuous)
      compact_Ou := fun i j => hZc.of_isClosed_subset isClosed_closure (hOucl i j)
      compact_Ov := fun i k => hZc.of_isClosed_subset isClosed_closure (hOvcl i k)
      Ou_buffer := fun i j => (hOucl i j).trans hZUW
      Ov_buffer := fun i k => (hOvcl i k).trans hZUW
      positive_cutLower := fun i => (ha' i).1
      xu_mem := fun i j => ⟨⟨hTZ (hxuT i j), hεOu i (hsu i j)⟩, by
        show Φu i (xu i j) ∈ Ioo _ _
        rw [hΦxu]; exact j.2⟩
      xv_mem := fun i k => ⟨⟨hTZ (hxvT i k), hεOv i (hsv i k)⟩, by
        show Φv i (xv i k) ∈ Ioo _ _
        rw [hΦxv]; exact k.2⟩
      Ou_slab := fun i j x hx => hx.2
      Ov_slab := fun i k x hx => hx.2
      lower_u := fun i x hx hxu y hy hyu =>
        (ENNReal.ofReal_le_ofReal (haWu i)).trans (htestu i x ⟨hx, hxu⟩ y ⟨hy, hyu⟩).le
      lower_v := fun i x hx hxv y hy hyv =>
        (ENNReal.ofReal_le_ofReal (haWv i)).trans (htestv i x ⟨hx, hxv⟩ y ⟨hy, hyv⟩).le
      cutLowerTest := fun i j k x hx y hy => (hOE i).2.2.2.2.2 x hx.1.2 y hy.1.2
      body_U := fun x hx => (hLsub hx).1.2
      body_W := fun x hx => hVW (hLsub hx).1.1 }
  -- (9) leaf stubs, routes and coverage
  have hσ0 (i : I) : 0 ≤ σ i := ((hτ0 i).trans (hprops i).2.2.1).le
  have hσ1 (i : I) : σ i ≤ 1 := (hprops i).2.2.2.1
  have hstubT (i : I) : S16LeafStub Fa e σ ς i ⊆ T := by
    intro x hx
    rw [hTcentral]
    exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have hstubA (i : I) : S16LeafStub Fa e σ ς i ⊆ S16LeafSide S Fa e σ θ i := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl (image_mono (Icc_subset_Icc (hς i).1.le le_rfl) hx))
  have hstubLC (i : I) : S16LeafStub Fa e σ ς i ⊆ S16LeafComponent S Fa e σ i := by
    rintro x (hx | hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr (image_mono (Icc_subset_Icc (hς i).1.le le_rfl) hx))
  have hstubgate (i : I) : S16LeafStub Fa e σ ς i ⊆ gate i := by
    intro x hx
    have hxT := hstubT i hx
    refine ⟨⟨hTZ hxT, ?_⟩, mem_iInter₂.mpr fun j hji => ?_⟩
    · change cp i x < au i
      rw [hcpT i x hxT, hcA i ⟨x, hxT⟩ (hstubA i hx)]
      exact hau i
    · change bv j < cp j x
      rw [hcpT j x hxT, hcB j ⟨x, hxT⟩ (Or.inr (Or.inl (mem_iUnion.mpr
        ⟨i, mem_iUnion.mpr ⟨Ne.symm hji, hstubLC i hx⟩⟩)))]
      exact hbv1 j
  have hFσ (i : I) : E.IsCurve (Fa i).curve (σ i) 1 :=
    ⟨hσ1 i, (Fa i).isCurve.2.mono (Icc_subset_Icc (hσ0 i) le_rfl)⟩
  have heς (i : I) : E.IsCurve (e i).curve (ς i) 1 :=
    ⟨(hς i).2.le, (e i).isCurve.2.mono (Icc_subset_Icc (hς i).1.le le_rfl)⟩
  have hstubfin (i : I) : E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ς i) 1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (Fa i).finite (curveLength_mono _ (hσ0 i)
      le_rfl), ne_top_of_le_ne_top (e i).finite (curveLength_mono _ (hς i).1.le le_rfl)⟩
  have hcutfin (i : I) : E.len (S i).curve (α i - ε i) (β i + ε i) ≠ ∞ :=
    ne_top_of_le_ne_top (S i).finite (curveLength_mono _ (hS01 i ⟨le_rfl, by
      linarith [hεαβ i, hε i]⟩).1 (hS01 i ⟨by linarith [hεαβ i, hε i], le_rfl⟩).2)
  let Fr : S16SignedFrame (Ju := S16CutMenu) (Jv := S16CutMenu) D.toExtMetric E U W aWall a' :=
    { q := q
      continuous_q := hq
      r₀ := ρ₀ / 4
      r₁ := ρ₀ / 2
      r₂ := 3 * ρ₀ / 4
      r₃ := ρ₀
      h₀₁ := by linarith
      h₁₂ := by linarith
      h₂₃ := by linarith
      cut := cutG
      outerLower := fun y _ hy z _ hz =>
        (ENNReal.ofReal_le_ofReal haW0).trans (htest₀ y hy z hz).le
      T := T
      LT := LT.toReal
      LT_nonneg := ENNReal.toReal_nonneg
      treeRoutes := by rw [ENNReal.ofReal_toReal hLT]; exact hTroutes
      T_sub := fun x hx => hZUW (subset_closure (hTZ hx))
      stub := S16LeafStub Fa e σ ς
      stubLen := fun i => (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ς i) 1).toReal
      stubLen_nonneg := fun i => ENNReal.toReal_nonneg
      stub_compact := fun i =>
        (isCompact_Icc.image_of_continuousOn ((hEuclidean.comp_continuousOn
          (Fa i).isCurve.2).mono (Icc_subset_Icc (hσ0 i) le_rfl))).union
        (isCompact_Icc.image_of_continuousOn ((hEuclidean.comp_continuousOn
          (e i).isCurve.2).mono (Icc_subset_Icc (hς i).1.le le_rfl)))
      stub_gate := hstubgate
      stub_T := hstubT
      stub_nonsingular := by
        rintro i x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact (Fa i).nonsingular ⟨(hσ0 i).trans hu.1, hu.2⟩
        · exact (e i).nonsingular ⟨(hς i).1.le.trans hu.1, hu.2⟩
      stubRoutes := fun i => by
        rw [ENNReal.ofReal_toReal (hstubfin i)]
        exact s16_union_carrier_routes E (s16_curve_carrier_routes E (hFσ i))
          (s16_curve_carrier_routes E (heς i)) ⟨σ i, ⟨le_rfl, hσ1 i⟩, rfl⟩
          ⟨1, ⟨(hς i).2.le, le_rfl⟩, (hprops i).2.2.2.2.2.1⟩
      T_cover := by
        intro x hx
        rw [hTcentral] at hx
        rcases hx with hx | hx
        · left
          change infDist x Cen < ρ₀ / 4
          rw [infDist_zero_of_mem hx]
          linarith
        · exact Or.inr hx
      cutLen := fun i => (E.len (S i).curve (α i - ε i) (β i + ε i)).toReal
      cutLen_nonneg := fun i => ENNReal.toReal_nonneg
      cutRoutes := by
        intro i j k
        have hcurve : E.IsCurve (S i).curve (α i - ε i) (β i + ε i) :=
          ⟨by linarith [hεαβ i, hε i], (S i).isCurve.2.mono (Icc_subset_Icc
            (hS01 i ⟨le_rfl, by linarith [hεαβ i, hε i]⟩).1
            (hS01 i ⟨by linarith [hεαβ i, hε i], le_rfl⟩).2)⟩
        obtain ⟨Q, hQr, hQl⟩ := s16_path_between_curve_points E hcurve
          (s := θ i + tu i j * (cc i - θ i)) (t := θ i + tv i k * (cc i - θ i))
          ⟨(hsu i j).1, (hsu i j).2.trans (by linarith [hεαβ i, hε i])⟩
          ⟨(by linarith [hεαβ i, hε i] : α i - ε i ≤ β i - ε i).trans (hsv i k).1,
            (hsv i k).2⟩
        refine ⟨Q, fun u => ?_, ?_⟩
        · obtain ⟨v, hv, hve⟩ := hQr u
          exact hve ▸ hSiT i ⟨v, hS01 i hv, rfl⟩
        · rw [ENNReal.ofReal_toReal (hcutfin i)]
          exact hQl
      cutCover_u := by
        intro i y hyT hyu
        have hyT' := hyT
        rw [(hdec i).1] at hyT'
        rcases hyT' with (hA | ⟨t, rfl⟩) | hB
        · have h := (hΦA i y hA).1
          change Φu i y ∈ Icc _ _ at hyu
          rw [h] at hyu
          linarith [hyu.1]
        · change Φu i (M i t) ∈ Icc _ _ at hyu
          have hv := (hΦM i t).1
          rw [hv] at hyu
          obtain ⟨-, -, ht⟩ := s16_cutRamp_mid (hubu i) hyu
          refine ⟨⟨s16_cutRamp (au i) (bu i) t, by linarith [hyu.1], by linarith [hyu.2]⟩, ?_⟩
          change M i t = M i ⟨tu i _, htuI i _⟩
          congr 1
          exact Subtype.ext ht
        · have h := (hΦB i y hB).1
          change Φu i y ∈ Icc _ _ at hyu
          rw [h] at hyu
          linarith [hyu.2]
      cutCover_v := by
        intro i y hyT hyv
        have hyT' := hyT
        rw [(hdec i).1] at hyT'
        rcases hyT' with (hA | ⟨t, rfl⟩) | hB
        · have h := (hΦA i y hA).2
          change Φv i y ∈ Icc _ _ at hyv
          rw [h] at hyv
          linarith [hyv.1]
        · change Φv i (M i t) ∈ Icc _ _ at hyv
          have hv := (hΦM i t).2
          rw [hv] at hyv
          obtain ⟨-, -, ht⟩ := s16_cutRamp_mid (hvbv i) hyv
          refine ⟨⟨s16_cutRamp (av i) (bv i) t, by linarith [hyv.1], by linarith [hyv.2]⟩, ?_⟩
          change M i t = M i ⟨tv i _, htvI i _⟩
          congr 1
          exact Subtype.ext ht
        · have h := (hΦB i y hB).2
          change Φv i y ∈ Icc _ _ at hyv
          rw [h] at hyv
          linarith [hyv.2] }
  -- (10) the numerical and geometric conclusions
  have hcutLen (i : I) : Fr.cutLen i < cprime * a' i := by
    have hle : E.len (S i).curve (α i - ε i) (β i + ε i) ≤
        ENNReal.ofReal (ηcut + ℓ i + ηcut) := by
      have h1 : α i - ε i ≤ α i + ε i := by linarith [hε i]
      have h2 : α i + ε i ≤ β i - ε i := (hεαβ i).le
      have h3 : β i - ε i ≤ β i + ε i := by linarith [hε i]
      rw [← E.len_add _ (h1.trans h2) h3, ← E.len_add _ h1 h2]
      have hmid : E.len (S i).curve (α i + ε i) (β i - ε i) ≤ ENNReal.ofReal (ℓ i) := by
        rw [ENNReal.ofReal_toReal (hℓfin i)]
        exact curveLength_mono _ (by linarith [hε i]) (by linarith [hε i])
      rw [ENNReal.ofReal_add (by positivity) hηcut.le,
        ENNReal.ofReal_add hηcut.le ENNReal.toReal_nonneg]
      exact add_le_add (add_le_add (hεLu i).le hmid) (hεLv i).le
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    change (E.len (S i).curve (α i - ε i) (β i + ε i)).toReal < cprime * a' i
    linarith [hcutsl i]
  have hstubsum' : (∑ i, Fr.stubLen i) < κ := by
    change (∑ i, (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ς i) 1).toReal) < κ
    rw [← ENNReal.toReal_sum (fun i _ => hstubfin i)]
    exact (ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.mpr fun i _ => hstubfin i)
      ENNReal.ofReal_ne_top).mpr hstubsum |>.trans_eq (ENNReal.toReal_ofReal hκ.le)
  -- (11) the tree structure of the star, on the frame
  have hstubD := s16t_stub_disjoint hprops hσ0 hedisj hSS hFF hSF ς fun i => (hς i).1.le
  have hstubDS := s16t_stub_disjoint hprops hσ0 hedisj hSS hFF hSF ςS fun i => (hςS i).1.le
  have hjunc := s16t_central_stub hprops hedisj hSF hprivate hHF hσ0 ς hς
  have hjuncS := s16t_central_stub hprops hedisj hSF hprivate hHF hσ0 ςS hςS
  have hTroutes' : S16CarrierRoutes E T (ENNReal.ofReal LT.toReal) := by
    rw [ENNReal.ofReal_toReal hLT]; exact hTroutes
  have hTcR : S16CarrierRoutes E Cen (ENNReal.ofReal LT.toReal) :=
    s16t_carrierRoutes_of_pendants E hEuclidean (S16LeafStub Fa e σ ς)
      (fun i => (e i).curve (ς i)) hTroutes' hTcentral hCenc.isClosed
      (fun i => (s16t_stub_compact hEuclidean hσ0 ς (fun i => (hς i).1.le) i).isClosed) hjunc hstubD
  -- the core: the star's own central remainder (at `ςS`)
  have hTcoreC : S16CentralRemainder S e ςS hub edges ⊆ Cen := by
    rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases hi with hi | hi
      · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inl hi⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr (image_mono (Icc_subset_Icc le_rfl (hςSς i).le) hi)⟩)
    · exact Or.inr hx
  have hTcoreStub (i : I) :
      Disjoint (S16CentralRemainder S e ςS hub edges) (S16LeafStub Fa e σ ς i) :=
    s16t_central_stub_disjoint hprops hedisj hSF hprivate hHF hσ0 ςS ς (fun i => (hςS i).1.le)
      hςSς (fun i => (hς i).2.le) i
  have hTcoreR : S16CarrierRoutes E (S16CentralRemainder S e ςS hub edges)
      (ENNReal.ofReal LT.toReal) :=
    s16t_carrierRoutes_of_pendants E hEuclidean (S16LeafStub Fa e σ ςS)
      (fun i => (e i).curve (ςS i)) hTroutes' hTcentralS hCencS.isClosed
      (fun i => (s16t_stub_compact hEuclidean hσ0 ςS (fun i => (hςS i).1.le) i).isClosed) hjuncS
      hstubDS
  have hSiC (i : I) : (S i).carrier ⊆ S16CentralRemainder S e ςS hub edges := fun x hx =>
    Or.inl (mem_iUnion.mpr ⟨i, Or.inl hx⟩)
  -- the cut routes run along the protected middles, inside the core
  have hcutCore : ∀ i j k, ∃ Q : Path (E.pt (Fr.cut.xu i j)) (E.pt (Fr.cut.xv i k)),
      (∀ t, E.val (Q t) ∈ S16CentralRemainder S e ςS hub edges) ∧
        pathLength Q ≤ ENNReal.ofReal (Fr.cutLen i) := by
    intro i j k
    have hcurve : E.IsCurve (S i).curve (α i - ε i) (β i + ε i) :=
      ⟨by linarith [hεαβ i, hε i], (S i).isCurve.2.mono (Icc_subset_Icc
        (hS01 i ⟨le_rfl, by linarith [hεαβ i, hε i]⟩).1
        (hS01 i ⟨by linarith [hεαβ i, hε i], le_rfl⟩).2)⟩
    obtain ⟨Q, hQr, hQl⟩ := s16_path_between_curve_points E hcurve
      (s := θ i + tu i j * (cc i - θ i)) (t := θ i + tv i k * (cc i - θ i))
      ⟨(hsu i j).1, (hsu i j).2.trans (by linarith [hεαβ i, hε i])⟩
      ⟨(by linarith [hεαβ i, hε i] : α i - ε i ≤ β i - ε i).trans (hsv i k).1,
        (hsv i k).2⟩
    refine ⟨Q, fun u => ?_, ?_⟩
    · obtain ⟨v, hv, hve⟩ := hQr u
      exact hve ▸ hSiC i ⟨v, hS01 i hv, rfl⟩
    · change pathLength Q ≤ ENNReal.ofReal (E.len (S i).curve (α i - ε i) (β i + ε i)).toReal
      rw [ENNReal.ofReal_toReal (hcutfin i)]
      exact hQl
  -- the attachments: the star's junctions `e i (ςS i)`, along the star's stubs
  have heςS (i : I) : E.IsCurve (e i).curve (ςS i) 1 :=
    ⟨(hςS i).2.le, (e i).isCurve.2.mono (Icc_subset_Icc (hςS i).1.le le_rfl)⟩
  have hattfin (i : I) : E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ςS i) 1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (Fa i).finite (curveLength_mono _ (hσ0 i)
      le_rfl), ne_top_of_le_ne_top (e i).finite (curveLength_mono _ (hςS i).1.le le_rfl)⟩
  have hattRoute (i : I) : ∃ P : Path (E.pt (ratPt (p i))) (E.pt ((e i).curve (ςS i))),
      (∀ t, E.val (P t) ∈ T) ∧ pathLength P ≤
        ENNReal.ofReal (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ςS i) 1).toReal := by
    have hR := s16_union_carrier_routes E (s16_curve_carrier_routes E (hFσ i))
      (s16_curve_carrier_routes E (heςS i)) ⟨σ i, ⟨le_rfl, hσ1 i⟩, rfl⟩
      ⟨1, ⟨(hςS i).2.le, le_rfl⟩, (hprops i).2.2.2.2.2.1⟩
    obtain ⟨P, hP, hPl⟩ := hR (ratPt (p i)) (Or.inl ⟨1, ⟨hσ1 i, le_rfl⟩, hp i⟩)
      ((e i).curve (ςS i)) (Or.inr ⟨ςS i, ⟨le_rfl, (hςS i).2.le⟩, rfl⟩)
    refine ⟨P, fun t => ?_, ?_⟩
    · rw [hTcentralS]
      exact Or.inr (mem_iUnion.mpr ⟨i, hP t⟩)
    · rw [ENNReal.ofReal_toReal (hattfin i)]; exact hPl
  have hattsum : (∑ i, (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ςS i) 1).toReal) < κ := by
    rw [← ENNReal.toReal_sum (fun i _ => hattfin i)]
    exact (ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.mpr fun i _ => hattfin i)
      ENNReal.ofReal_ne_top).mpr hstubsumS |>.trans_eq (ENNReal.toReal_ofReal hκ.le)
  -- the core is a finite union of embedded intervals (obstacle form of Theorem B.8)
  have hcover : ∃ (m : ℕ) (A : Fin m → Set (Rd d)),
      (∀ k, Appendix.IsEmbeddedIntervalSubset (A k)) ∧
        S16CentralRemainder S e ςS hub edges = ⋃ k, A k := by
    let A : (I ⊕ I) ⊕ Option (Fin edges.length) → Set (Rd d) := fun k => match k with
      | Sum.inl (Sum.inl i) => (S i).carrier
      | Sum.inl (Sum.inr i) => (e i).curve '' Icc 0 (ςS i)
      | Sum.inr none => {hub}
      | Sum.inr (some n) => (edges.get n).carrier
    have hA : ∀ k, Appendix.IsEmbeddedIntervalSubset (A k) := by
      rintro ((i | i) | _ | n)
      · exact (S i).intervalObstacle hEuclidean le_rfl le_rfl
      · exact (e i).intervalObstacle hEuclidean le_rfl (hςS i).2.le
      · exact ⟨{0}, isCompact_singleton, ⟨Homeomorph.homeomorphOfUnique _ _⟩⟩
      · exact (edges.get n).intervalObstacle hEuclidean le_rfl le_rfl
    have hU : S16CentralRemainder S e ςS hub edges = ⋃ k, A k := by
      ext x
      simp only [S16CentralRemainder, mem_union, mem_iUnion]
      constructor
      · rintro (⟨i, hx | hx⟩ | hx | hx)
        · exact ⟨Sum.inl (Sum.inl i), hx⟩
        · exact ⟨Sum.inl (Sum.inr i), hx⟩
        · exact ⟨Sum.inr none, hx⟩
        · obtain ⟨a, ha, hxa⟩ := hx
          obtain ⟨n, rfl⟩ := List.mem_iff_get.mp ha
          exact ⟨Sum.inr (some n), hxa⟩
      · rintro ⟨((i | i) | _ | n), hx⟩
        · exact Or.inl ⟨i, Or.inl hx⟩
        · exact Or.inl ⟨i, Or.inr hx⟩
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr ⟨edges.get n, List.get_mem _ _, hx⟩)
    let eqv := Fintype.equivFin ((I ⊕ I) ⊕ Option (Fin edges.length))
    refine ⟨_, fun k => A (eqv.symm k), fun k => hA _, ?_⟩
    rw [hU]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨eqv k, by simpa using hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨eqv.symm k, hk⟩
  refine ⟨cprime, aWall, a', Fr, hc₀c', hc'c₁, hc'0, haWall,
    fun i => ⟨(ha' i).1, (ha' i).2.2, hcutLen i⟩, hstubsum', hTO, hTc, hLc,
    fun x hx => (hLsub hx).1, ?_, ?_, hTtree, fun i => Or.inl ⟨1, ⟨hσ1 i, le_rfl⟩, hp i⟩, hstubD,
    Cen, S16CentralRemainder S e ςS hub edges, fun i => (e i).curve (ς i),
    fun i => (e i).curve (ςS i), LT.toReal,
    fun i => (E.len (Fa i).curve (σ i) 1 + E.len (e i).curve (ςS i) 1).toReal,
    hCenc, hTcentral, hjunc, hTcR, hCenF, hCencS, hTcoreC, hTcoreStub, ENNReal.toReal_nonneg,
    hTcoreR, hcutCore,
    fun i => Or.inl (mem_iUnion.mpr ⟨i, Or.inr ⟨ςS i, ⟨(hςS i).1.le, le_rfl⟩, rfl⟩⟩),
    fun i => ENNReal.toReal_nonneg, hattRoute, hattsum, hcover⟩
  · rw [Set.disjoint_left]
    intro x hx hxF
    exact (hLsub hx).2 hxF
  · intro i
    change ratPt (p i) ∈ T
    rw [hTeq]
    exact Or.inl (mem_iUnion.mpr ⟨i, Or.inr ⟨1, ⟨hσ1 i, le_rfl⟩, hp i⟩⟩)

end PositiveQMetric

#print axioms PositiveQMetric.s16_exists_signed_frameT
