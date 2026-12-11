import PositiveQMetric.S18.O1FrameScale

/-!
# O1-Geo, round 5, part 2: piece (i) — S16's frame and Lemma 13.12's charts, in configuration form

**Configuration form** (QAUDIT-9 §N, N4.2; ruling Q72). `o1cfg_frame` is deterministic and holds for an
**arbitrary** metric pair `(A, B)`, which plays the roles of `(D, E)`, at any placement `(w, r)` (the unit placement is
`(0, 1)`). The annulus family with its **success set prescribed** is a parameter: `inner, outer, work, success, C0`,
with density `hdens` and connectors `hconn` on that success set. Lemma 13.12's charts are built only from annuli
in it. So the same step serves the per-level construction (the success set of `B` itself) and the limit pair (the
annuli where the approximants succeed, 3805–3808, 4158–4161).

From a port menu `M` with `M.n ≤ N` arcs (piece (ii)) and a supply of `N` **globally protected marks** in the trial
shell `1 < |u| < 7/4` (`O1MarkSupply`, the conclusion of Lemma 13.30 amplified, 4129–4140, 4249–4266) it gives a
frame bundle (`O1FrameBundle`) at every stub budget. The steps:
* the frame region is the open, connected shell `Wr = 1 < |u| < 2 − s` (`cubical_open_shell_isConnected`);
* the marks are disjoint from the menu's arcs, which lie in the access collar `7/4 < |u| < 5`;
* `s16_exists_signed_frame` is run with `V = U = W = Wr`;
* `o1geo_exists_charts` is run on the prescribed annuli.

**Piece (i) at the levels** (`o1frame_holds : O1MarkSupplyInputAll p → O1FrameInputAll p`): the realization inputs
of the recentred metric hold a.s. at every placement (`o1fs_reg_ae`, `S18/O1FrameScale.lean`). The one named input
is the probabilistic mark supply `O1MarkSupplyInputAll`. With `G.v J = 64^J • G.v 0`, as §N asks, `G` is chosen
from class constants.

**Why the marks must be globally protected.** The marks event in `o1slackEvent` (`o1pMarks`, `T18D1R4DistRW`) is
Lemma 13.30's *input*: a capped witness with `ρ b₂ · E_int < D_int`, internal to the small constraint
`cappedConstraint x R`. S16's frame needs (13.13)'s *global* endpoint bound (`s16_exists_signed_frame`'s `hend`).
Lemma 13.30's *output* supplies it: the exit tests make the local endpoint test global (4345–4356;
Lean: `global_lower_of_local_test`). So N4.2's event `o1cfgEvent` must carry Lemma 13.30's exit-tested witnesses,
not the capped ones.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

section Core

variable {d : ℕ}

/-! ## §1. Placed shells -/

theorem o1fc_continuous (w : Space d) (r : ℝ) : Continuous (t18o1Pt w r) :=
  continuous_const.add (continuous_id.const_smul r)

/-- The placed image of a set is the preimage under the inverse placement. -/
theorem o1fc_image_eq (w : Space d) {r : ℝ} (hr : r ≠ 0) (S : Set (Space d)) :
    t18o1Pt w r '' S = (fun x => r⁻¹ • (x - w)) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    show r⁻¹ • (w + r • u - w) ∈ S
    rw [add_sub_cancel_left, inv_smul_smul₀ hr]
    exact hu
  · intro hx
    refine ⟨r⁻¹ • (x - w), hx, ?_⟩
    show w + r • r⁻¹ • (x - w) = x
    rw [smul_inv_smul₀ hr, add_sub_cancel]

theorem o1fc_injective (w : Space d) {r : ℝ} (hr : r ≠ 0) : Function.Injective (t18o1Pt w r) := by
  intro u v h
  have h' : r • u = r • v := add_left_cancel h
  have := congrArg (fun x => r⁻¹ • x) h'
  simpa only [inv_smul_smul₀ hr] using this

theorem o1fc_shell_open (lo hi : ℝ) : IsOpen (o1pShell lo hi : Set (Space d)) := by
  have h1 : IsOpen {u : Space d | lo < cubicalRadius u} :=
    isOpen_lt continuous_const continuous_cubicalRadius
  have h2 : IsOpen {u : Space d | cubicalRadius u < hi} :=
    isOpen_lt continuous_cubicalRadius continuous_const
  exact h1.inter h2

theorem o1fc_placed_open (w : Space d) {r : ℝ} (hr : r ≠ 0) (lo hi : ℝ) :
    IsOpen (t18o1Pt w r '' o1pShell lo hi) := by
  rw [o1fc_image_eq w hr]
  have hc : Continuous fun x : Space d => r⁻¹ • (x - w) :=
    (continuous_id.sub continuous_const).const_smul r⁻¹
  exact (o1fc_shell_open lo hi).preimage hc

theorem o1fc_shell_connected (hd : 2 ≤ d) {lo hi : ℝ} (h0 : 0 ≤ lo) (h : lo < hi) :
    IsConnected (o1pShell lo hi : Set (Space d)) := by
  have := cubical_open_shell_isConnected hd (c := (0 : Space d)) h0 h
  show IsConnected {u : Space d | lo < cubicalRadius u ∧ cubicalRadius u < hi}
  simpa only [sub_zero] using this

theorem o1fc_shell_mono {lo hi lo' hi' : ℝ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    (o1pShell lo hi : Set (Space d)) ⊆ o1pShell lo' hi' :=
  fun _ hu => ⟨lt_of_le_of_lt hlo hu.1, lt_of_lt_of_le hu.2 hhi⟩

theorem o1fc_trial_collar_disjoint :
    Disjoint (o1pShell 1 (7 / 4) : Set (Space d)) (o1pShell (7 / 4) 5) :=
  Set.disjoint_left.2 fun _ h1 h2 => lt_irrefl _ (h1.2.trans h2.1)

/-! ## §2. The mark supply and the configuration-form frame -/

/-- **A supply of `N` globally protected marks** in the trial shell `1 < |u| < 7/4` of the placement `(w, r)`, for
the metric pair `(A, B)` (roles `(D, E)`): disjoint `B`-joining arcs `S i` ending at rational points. Each has a
protected middle `[α i, β i]` with `B`-length `< c₀ a i` and **global** `A`-distance between its ends `> a i`,
with `c₀ < c₁`. This is (13.13) (3605–3606) at Lemma 13.30's witnesses (4258–4266). -/
structure O1MarkSupply (A : LSCMetric (Space d)) (B : ExtMetric (Space d)) (w : Space d) (r c₁ : ℝ)
    (N : ℕ) where
  S : Fin N → S16JoiningArc B
  α : Fin N → ℝ
  β : Fin N → ℝ
  hαβ : ∀ i, 0 < α i ∧ α i < β i ∧ β i < 1
  q : Fin N → Fin d → ℚ
  hq : ∀ i, (S i).curve 1 = ratPt (q i)
  hS : ∀ i, (S i).carrier ⊆ t18o1Pt w r '' o1pShell 1 (7 / 4)
  hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier
  a : Fin N → ℝ
  ha : ∀ i, 0 < a i
  c₀ : ℝ
  hc₀ : c₀ < c₁
  hshort : ∀ i, B.len (S i).curve (α i) (β i) < ENNReal.ofReal (c₀ * a i)
  hend : ∀ i, ENNReal.ofReal (a i) < A ((S i).curve (α i), (S i).curve (β i))

/-- **Piece (i) in configuration form** (QAUDIT-9 §N, N4.2's frame and charts). It is deterministic, for an
arbitrary metric pair `(A, B)` at any placement. The annuli and their success set are prescribed (`hdens`,
`hconn`). From the realization inputs of `B`, a port menu with `M.n ≤ N` arcs and a supply of `N` globally
protected marks, it gives a frame bundle at every stub budget `κ`. The bundle's charts at every threshold and
cutoff are built from the prescribed annuli. -/
theorem o1cfg_frame (hd : 3 ≤ d) (A : LSCMetric (Space d)) (B : ExtMetric (Space d))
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
    Nonempty (O1FrameBundle (D' := A.toExtMetric) M c₁ κ) := by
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
  obtain ⟨cprime, aWall, aa, Fr, -, hcc₁, hc0, haW, ha', hstub, hT, hTc, hLc, hLW, hLF, hpT⟩ :=
    s16_exists_signed_frame hd A B hval hbox hdense (V := Wr) (U := Wr) (W := Wr)
      (hWo.inter hWo) (by rw [inter_self]; exact hWc) subset_rfl
      (fun i => Sup.S (Fin.castLE hMN i)) M.Fa (fun i => Sup.α (Fin.castLE hMN i))
      (fun i => Sup.β (Fin.castLE hMN i)) (fun i => Sup.hαβ (Fin.castLE hMN i))
      M.p (fun i => Sup.q (Fin.castLE hMN i)) M.hp (fun i => Sup.hq (Fin.castLE hMN i))
      (fun i => subset_inter (hmarkW _) (hmarkW _)) (fun i => ⟨hportW i, hportW i⟩)
      (fun i j hij => Sup.hSS fun h => hij (hcast h)) M.hFF (fun i j => hSF _ j)
      (fun i => Sup.a (Fin.castLE hMN i)) Sup.hc₀ (fun i => Sup.ha (Fin.castLE hMN i))
      (fun i => Sup.hshort (Fin.castLE hMN i)) (fun i => Sup.hend (Fin.castLE hMN i)) hκ
  exact ⟨O1FrameBundle.mk Wr hWo subset_rfl aWall cprime aa Fr ⟨hc0, hcc₁⟩ haW
    (fun i => ⟨(ha' i).1, (ha' i).2.2⟩) hstub (hT.trans inter_subset_left) hTc hLc
    (hLW.trans inter_subset_left) hLF hpT
    (fun δ₀ Tch hδ₀ hTch =>
      o1geo_exists_charts hd0 B hval hG inner outer work success C0 hIO hband hdens hconn Fr hTc
        hδ₀ hTch)⟩

/-- **The frame step from the regularity bundle** (`O1FrameReg`, its own annuli). -/
theorem o1cfg_frame_of_reg (hd : 3 ≤ d) (A : LSCMetric (Space d)) {B : ExtMetric (Space d)}
    (hreg : O1FrameReg B) {w : Space d} {r tol c₁ : ℝ} (hr : 0 < r) {eX : Set (Space d × Space d)}
    {N : ℕ} (M : O1PortMenu B w r tol eX) (hMN : M.n ≤ N) (Sup : O1MarkSupply A B w r c₁ N)
    {κ : ℝ} (hκ : 0 < κ) :
    Nonempty (O1FrameBundle (D' := A.toExtMetric) M c₁ κ) := by
  obtain ⟨hval, hbox, hden, hG, Ann, inner, outer, work, success, C0, hIO, hband, hdens, hconn⟩ := hreg
  exact o1cfg_frame hd A B hval hbox hden hG inner outer work success C0 hIO hband hdens hconn hr M hMN
    Sup hκ

end Core

/-! ## §3. Piece (i) at the levels -/

/-- The mark-supply event at the placement `(w, r)`: `N` globally protected marks for the recentred pair. -/
def o1fMarkSet (p : Parameters) (D E : Rule p) (c₁ : ℝ) (N : ℕ) (w : Space p.d) (r : ℝ) :
    Set (Distribution p.d) :=
  {h | Nonempty (O1MarkSupply (D (t18wlRec r w h)) (E (t18wlRec r w h)).toExtMetric w r c₁ N)}

/-- **The named input of piece (i): Lemma 13.30's globally protected witnesses, amplified into the trial shell**
(4129–4140 with 4249–4266). For every failure `η' > 0` and count `N` there is a geometry `G` with
`G.v J = 64^J • G.v 0` (QAUDIT-9 §N). On marks ∩ scale, at every `σ ≥ σR`, `β > 0`, capped level and centre,
`N` globally protected marks exist in the trial shell outside probability `η'`. -/
def O1MarkSupplyInputAll (p : Parameters) : Prop :=
  0 < Q p → ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p E c → ∀ (ARev pRev : ℝ), 0 < pRev → pRev ≤ 1 →
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∀ c₁ : ℝ, 1 < c₁ * b₂ → ∀ K₀ : T18C7Consts,
    ∀ η' : ℝ, 0 < η' → ∀ N : ℕ, ∃ G : O1SlackGeom p.d K₀, (∀ J : ℤ, G.v J = (64 : ℝ) ^ J • G.v 0) ∧
      ∀ σ : ℤ, G.σR ≤ σ → ∀ β : ℝ, 0 < β → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        ∀ z : Space p.d,
          i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
            (o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ≤ ENNReal.ofReal η'

/-- On the mark-supply event, where the realization inputs hold at the placement, the frame event holds. -/
theorem o1frame_mem {p : Parameters} {D E : Rule p} {c₁ : ℝ} {cfun : ℝ → ℝ} {K₀ : T18C7Consts} {N : ℕ}
    {w : Space p.d} {r : ℝ} (hr : 0 < r) {h : Distribution p.d}
    (hm : h ∈ o1fMarkSet p D E c₁ N w r) (hreg : O1FrameReg (E (t18wlRec r w h)).toExtMetric) :
    h ∈ o1pFrameSet p D E cfun c₁ K₀ N w r := by
  intro tol M hMN κ hκ
  obtain ⟨Sup⟩ := hm
  exact o1cfg_frame_of_reg p.dimension _ hreg hr M hMN Sup hκ

/-- **Piece (i) from the mark supply**: `O1MarkSupplyInputAll p → O1FrameInputAll p`. The frame and charts are
`o1cfg_frame`, and the realization inputs hold on one conull set at every placement (`o1fs_reg_ae`). -/
theorem o1frame_holds (p : Parameters) (H : O1MarkSupplyInputAll p) : O1FrameInputAll p := by
  intro hQ D E hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  obtain ⟨G, -, HG⟩ := H hQ hD hDpre hE hEpre c hc ARev pRev hp0 hp1 b₂ hb₂ c₁ hc₁ K₀ η' hη' N
  refine ⟨G, fun σ hσ β hβ j hj z => ?_⟩
  have hnull : i11Law p {h | ¬ ∀ (r : ℝ) (w : Space p.d),
      O1FrameReg (E (t18wlRec r w h)).toExtMetric} = 0 :=
    ae_iff.mp (o1fs_reg_ae p hQ hE hEpre)
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  have hsub : o1slackEvent p D E c ARev b₂ G σ β z j ∩
      (o1pFrameSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ ⊆
      (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ∪
      {h | ¬ ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric} := by
    rintro h ⟨hev, hnf⟩
    by_cases hR : ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric
    · by_cases hm : h ∈ o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ))
      · exact absurd (o1frame_mem hr hm (hR _ _)) hnf
      · exact Or.inl ⟨hev, hm⟩
    · exact Or.inr hR
  calc i11Law p (o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1pFrameSet p D E c c₁ K₀ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ)
      ≤ i11Law p ((o1slackEvent p D E c ARev b₂ G σ β z j ∩
        (o1fMarkSet p D E c₁ N (z + G.v (j + σ)) ((64 : ℝ) ^ (j + σ)))ᶜ) ∪
        {h | ¬ ∀ (r : ℝ) (w : Space p.d), O1FrameReg (E (t18wlRec r w h)).toExtMetric}) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal η' + 0 :=
        (measure_union_le _ _).trans (add_le_add (HG σ hσ β hβ j hj z) hnull.le)
    _ = ENNReal.ofReal η' := add_zero _

/-- **`O1RealDataProbInputAll` from (ii), the mark supply and (iii)** (`o1parts_reduce` with `o1frame_holds`). -/
theorem o1frame_realData (p : Parameters) (Hii : O1PortsInputAll p) (Hm : O1MarkSupplyInputAll p)
    (Hiii : O1AssemblyInputAll p) : O1RealDataProbInputAll p :=
  o1parts_reduce p Hii (o1frame_holds p Hm) Hiii

end PositiveQMetric

#print axioms PositiveQMetric.o1cfg_frame
#print axioms PositiveQMetric.o1cfg_frame_of_reg
#print axioms PositiveQMetric.o1frame_mem
#print axioms PositiveQMetric.o1frame_holds
#print axioms PositiveQMetric.o1frame_realData
