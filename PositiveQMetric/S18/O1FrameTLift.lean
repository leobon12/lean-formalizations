import PositiveQMetric.S18.S16ExpT
import PositiveQMetric.S18.O1FrameT
import PositiveQMetric.S18.O1FrameWit

/-!
# S16-Exp, part 3: piece (i) with the enriched bundle `O1FrameBundleT`

Repair of AUD-SPLIT4 §F (ruling Q73), on the producer side. `o1cfg_frame` (`S18/O1FrameCore.lean`) runs
`s16_exists_signed_frame` and packs an `O1FrameBundle`. `o1cfg_frameT` runs the re-export `s16_exists_signed_frameT`
(`S18/S16ExpT.lean`) on the same data and packs the enriched `O1FrameBundleT` (`S18/O1FrameT.lean`, frozen by
O1-Asm3). The fields come from:
* `Tc`, `T_eq`, `T_tree`: S16's central remainder at the frame's splitting parameter, and the star's tree;
* `Tcore`, `coreRoutes`, `cutCore`, `att`, `attRoute`, `attLen_sum`, `port_stub`: the star's own central remainder,
  its routes, the cut routes along the protected middles, and the star's junctions reached along the star's stubs;
* `Net`, `netRoutes`: `o1geo_exists_network` (`S18/O1GeoCert.lean:649`, codimension two, `d ≥ 3`) in the frame region
  `Wr`. Its obstacles are the embedded intervals covering `Tcore`, and its stubs are the frame's stubs. These are
  compact, nonempty (they hold the ports), nonsingular, off the core, and carry their own routes.

Then the probabilistic step is `o1frame_holds`, verbatim with `T`: `o1frameT_holds : O1MarkSupplyInputAll p →
O1FrameInputTAll p`, and with Lemma 13.30's witnesses `o1frameT_holds_wit : O1WitnessInputAll p → O1FrameInputTAll p`.
With O1-Asm3's corrected reduction `o1frameT_reduce` this gives `O1RealDataProbInputAll` from (ii), the witnesses and
(iii)T (`o1frameT_realData_wit`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

section Core

variable {d : ℕ}

/-- **Piece (i) with S16's protected star, in configuration form**: `o1cfg_frame` with the enriched bundle
`O1FrameBundleT`. Same hypotheses. -/
theorem o1cfg_frameT (hd : 3 ≤ d) (A : LSCMetric (Space d)) (B : ExtMetric (Space d))
    (hval : Continuous B.val) (hbox : S16RationalBufferedBoxInput B)
    (hdense : S16LocalRationalDensityInput B) (hG : S11.B_GeodesicInput B)
    {Ann : Type*} (inner outer : Ann → RationalCube d) (work : Ann → Set (Space d))
    (success : Ann → Prop) (C0 : ℝ≥0) (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work success)
    (hconn : S11.B_ActualConnectorInput B inner outer work success C0)
    {w : Space d} {r tol c₁ : ℝ} (hr : 0 < r) {eX : Set (Space d × Space d)} {N : ℕ}
    (M : O1PortMenu B w r tol eX) (hMN : M.n ≤ N) (Sup : O1MarkSupply A B w r c₁ N)
    {κ : ℝ} (hκ : 0 < κ) :
    Nonempty (O1FrameBundleT (D' := A.toExtMetric) M c₁ κ) := by
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  have hs := M.hs
  set Wr : Set (Space d) := t18o1Pt w r '' o1pShell 1 (2 - M.s) with hWr
  have hWo : IsOpen Wr := o1fc_placed_open w hr.ne' _ _
  have hWc : IsConnected Wr :=
    (o1fc_shell_connected hd2 zero_le_one (by linarith : (1 : ℝ) < 2 - M.s)).image _
      (o1fc_continuous w r).continuousOn
  have hinj := o1fc_injective w hr.ne'
  have hmarkW : ∀ i, (Sup.S i).carrier ⊆ Wr := fun i =>
    (Sup.hS i).trans (image_mono (o1fc_shell_mono le_rfl (by linarith)))
  have hportW : ∀ i, ratPt (M.p i) ∈ Wr := fun i =>
    image_mono (o1fc_shell_mono (by norm_num) le_rfl) (M.hport i)
  have hSF : ∀ i j, Disjoint (Sup.S i).carrier (M.Fa j).carrier := fun i j =>
    ((Set.disjoint_image_iff hinj).2 o1fc_trial_collar_disjoint).mono (Sup.hS i) (M.hcollar j)
  have : Nonempty (Fin M.n) := ⟨⟨0, M.hn⟩⟩
  have hcast := Fin.castLE_injective hMN
  obtain ⟨cprime, aWall, aa, Fr, -, hcc₁, hc0, haW, ha', hstub, hT, hTc, hLc, hLW, hLF, hpT,
    hTtree, hport, -, Tc, Tcore, -, att, LTc, attLen, hTcc, hTeq, -, -, -, hTcorec, hTcoreTc,
    hTcoreStub, -, hcoreR, hcutCore, hatt, hattLen0, hattR, hattsum, m, Aint, hAint, hTcoreU⟩ :=
    s16_exists_signed_frameT hd A B hval hbox hdense (V := Wr) (U := Wr) (W := Wr)
      (hWo.inter hWo) (by rw [inter_self]; exact hWc) subset_rfl
      (fun i => Sup.S (Fin.castLE hMN i)) M.Fa (fun i => Sup.α (Fin.castLE hMN i))
      (fun i => Sup.β (Fin.castLE hMN i)) (fun i => Sup.hαβ (Fin.castLE hMN i))
      M.p (fun i => Sup.q (Fin.castLE hMN i)) M.hp (fun i => Sup.hq (Fin.castLE hMN i))
      (fun i => subset_inter (hmarkW _) (hmarkW _)) (fun i => ⟨hportW i, hportW i⟩)
      (fun i j hij => Sup.hSS fun h => hij (hcast h)) M.hFF (fun i j => hSF _ j)
      (fun i => Sup.a (Fin.castLE hMN i)) Sup.hc₀ (fun i => Sup.ha (Fin.castLE hMN i))
      (fun i => Sup.hshort (Fin.castLE hMN i)) (fun i => Sup.hend (Fin.castLE hMN i)) hκ
  -- the general restoration network, off the core (Theorem B.8's obstacles: the core's intervals)
  have hTW : Fr.T ⊆ Wr := hT.trans inter_subset_left
  have hAU : (⋃ k ∈ (Finset.univ : Finset (Fin m)), Aint k) = Tcore := by
    rw [hTcoreU]
    simp only [Finset.mem_univ, iUnion_true]
  obtain ⟨Net, LTn, hNetc, hNetW, hNetA, -, -, hNetR⟩ :=
    o1geo_exists_network hd B hval hbox hdense hWo hWc (Finset.univ : Finset (Fin m)) Aint
      (fun k _ => hAint k) Fr.stub Fr.stubLen Fr.stubLen_nonneg Fr.stub_compact
      (fun i => (Fr.stub_T i).trans hTW) (fun i => by rw [hAU]; exact (hTcoreStub i).symm)
      (fun i => ⟨_, hport i⟩) Fr.stub_nonsingular Fr.stubRoutes
  rw [hAU] at hNetA
  exact ⟨{ toO1FrameBundle := O1FrameBundle.mk Wr hWo subset_rfl aWall cprime aa Fr ⟨hc0, hcc₁⟩ haW
              (fun i => ⟨(ha' i).1, (ha' i).2.2⟩) hstub hTW hTc hLc
              (hLW.trans inter_subset_left) hLF hpT
              (fun δ₀ Tch hδ₀ hTch =>
                o1geo_exists_charts hd0 B hval hG inner outer work success C0 hIO hband hdens hconn Fr
                  hTc hδ₀ hTch)
           Tc := Tc
           Tc_compact := hTcc
           T_eq := hTeq
           T_tree := hTtree
           Tcore := Tcore
           Tcore_compact := hTcorec
           Tcore_Tc := hTcoreTc
           Tcore_stub := hTcoreStub
           LTc := LTc
           coreRoutes := hcoreR
           cutCore := hcutCore
           port_stub := hport
           att := att
           att_core := hatt
           attLen := attLen
           attLen_nonneg := hattLen0
           attRoute := hattR
           attLen_sum := hattsum
           Net := Net
           Net_compact := hNetc
           Net_Wr := hNetW
           Net_core := hNetA
           LTn := LTn
           netRoutes := hNetR }⟩

/-- **The enriched frame step from the regularity bundle** (`O1FrameReg`, its own annuli). -/
theorem o1cfg_frameT_of_reg (hd : 3 ≤ d) (A : LSCMetric (Space d)) {B : ExtMetric (Space d)}
    (hreg : O1FrameReg B) {w : Space d} {r tol c₁ : ℝ} (hr : 0 < r) {eX : Set (Space d × Space d)}
    {N : ℕ} (M : O1PortMenu B w r tol eX) (hMN : M.n ≤ N) (Sup : O1MarkSupply A B w r c₁ N)
    {κ : ℝ} (hκ : 0 < κ) :
    Nonempty (O1FrameBundleT (D' := A.toExtMetric) M c₁ κ) := by
  obtain ⟨hval, hbox, hden, hG, Ann, inner, outer, work, success, C0, hIO, hband, hdens, hconn⟩ := hreg
  exact o1cfg_frameT hd A B hval hbox hden hG inner outer work success C0 hIO hband hdens hconn hr M hMN
    Sup hκ

/-- In an enriched bundle the cut routes lie in the central part minus the stubs (AUD-SPLIT4 §F, repair item 3). -/
theorem O1FrameBundleT.cutRoutes_central {D' E' : ExtMetric (Space d)} {w : Space d} {r tol : ℝ}
    {eX : Set (Space d × Space d)} {M : O1PortMenu E' w r tol eX} {c₁ κ : ℝ}
    (B : O1FrameBundleT (D' := D') M c₁ κ) (R : Fin M.n) (j k : S16CutMenu) :
    ∃ Q : Path (E'.pt (B.Fr.cut.xu R j)) (E'.pt (B.Fr.cut.xv R k)),
      (∀ s, E'.val (Q s) ∈ B.Tc \ ⋃ i, B.Fr.stub i) ∧
        pathLength Q ≤ ENNReal.ofReal (B.Fr.cutLen R) := by
  obtain ⟨Q, hQ, hQl⟩ := B.cutCore R j k
  refine ⟨Q, fun s => ⟨B.Tcore_Tc (hQ s), fun hs => ?_⟩, hQl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs
  exact Set.disjoint_left.mp (B.Tcore_stub i) (hQ s) hi

end Core

/-! ## Piece (i)T at the levels -/

/-- On the mark-supply event, where the realization inputs hold at the placement, the enriched frame event holds. -/
theorem o1frameT_mem {p : Parameters} {D E : Rule p} {c₁ : ℝ} {cfun : ℝ → ℝ} {K₀ : T18C7Consts} {N : ℕ}
    {w : Space p.d} {r : ℝ} (hr : 0 < r) {h : Distribution p.d}
    (hm : h ∈ o1fMarkSet p D E c₁ N w r) (hreg : O1FrameReg (E (t18wlRec r w h)).toExtMetric) :
    h ∈ o1pFrameTSet p D E cfun c₁ K₀ N w r := by
  intro tol M hMN κ hκ
  obtain ⟨Sup⟩ := hm
  exact o1cfg_frameT_of_reg p.dimension _ hreg hr M hMN Sup hκ

/-- **Piece (i)T from the mark supply**: `O1MarkSupplyInputAll p → O1FrameInputTAll p`. The frame, star and charts
are `o1cfg_frameT`, and the realization inputs hold on one conull set at every placement (`o1fs_reg_ae`). -/
theorem o1frameT_holds (p : Parameters) (H : O1MarkSupplyInputAll p) : O1FrameInputTAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  obtain ⟨G, -, HG⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  refine ⟨G, fun σ hσ β hβ j hj z => ?_⟩
  have hnull : i11Law p {h | ¬ ∀ (r : ℝ) (w : Space p.d),
      O1FrameReg (E (t18wlRec r w h)).toExtMetric} = 0 :=
    ae_iff.mp (o1fs_reg_ae p hQ hE hEpre)
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  have hsub : o1slackEvent p D E c ARev b₂ G σ β z j ∩
      (o1pFrameTSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ⊆
      (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ∪
      {h | ¬ ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric} := by
    rintro h ⟨hev, hnf⟩
    by_cases hR : ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric
    · by_cases hm : h ∈ o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ))
      · exact absurd (o1frameT_mem hr hm (hR _ _)) hnf
      · exact Or.inl ⟨hev, hm⟩
    · exact Or.inr hR
  calc i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1pFrameTSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)
      ≤ i11Law p ((o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ∪
        {h | ¬ ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal η' + 0 :=
        (measure_union_le _ _).trans (add_le_add (HG σ hσ β hβ j hj z) hnull.le)
    _ = ENNReal.ofReal η' := add_zero _

/-- **Piece (i)T from Lemma 13.30 amplified** (`o1fw_supply_holds`). -/
theorem o1frameT_holds_wit (p : Parameters) (H : O1WitnessInputAll p) : O1FrameInputTAll p :=
  o1frameT_holds p (o1fw_supply_holds p H)

/-- **`O1RealDataProbInputAll` from (ii), the mark supply and (iii)T** (`o1frameT_reduce` with `o1frameT_holds`). -/
theorem o1frameT_realData (p : Parameters) (Hii : O1PortsInputAll p) (Hm : O1MarkSupplyInputAll p)
    (Hiii : O1AssemblyInputTAll p) : O1RealDataProbInputAll p :=
  o1frameT_reduce p Hii (o1frameT_holds p Hm) Hiii

/-- **`O1RealDataProbInputAll` from (ii), Lemma 13.30 amplified, and (iii)T.** -/
theorem o1frameT_realData_wit (p : Parameters) (Hii : O1PortsInputAll p) (Hw : O1WitnessInputAll p)
    (Hiii : O1AssemblyInputTAll p) : O1RealDataProbInputAll p :=
  o1frameT_reduce p Hii (o1frameT_holds_wit p Hw) Hiii

end PositiveQMetric

#print axioms PositiveQMetric.o1cfg_frameT
#print axioms PositiveQMetric.o1cfg_frameT_of_reg
#print axioms PositiveQMetric.O1FrameBundleT.cutRoutes_central
#print axioms PositiveQMetric.o1frameT_mem
#print axioms PositiveQMetric.o1frameT_holds
#print axioms PositiveQMetric.o1frameT_holds_wit
#print axioms PositiveQMetric.o1frameT_realData
#print axioms PositiveQMetric.o1frameT_realData_wit
