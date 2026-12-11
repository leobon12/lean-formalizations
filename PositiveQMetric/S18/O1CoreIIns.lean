import PositiveQMetric.S18.O1CoreIClass
import PositiveQMetric.S18.O1CfgPersChart

/-!
# O1-CoreI, step D: Lemma 13.23's insertion datum from strict insertion internals

`o1coreI_datum` builds O1-InsP's datum `o1insPLim … y cert θ` (finitely many exposed retained charts covering the
limit contacts, rational ports, routes strictly below their bounds in open sets, tree routes strictly below `L_T`, the
strict budget, Lemma 13.21's compactness) from:

* the class facts (`θ.K` compact, `θ.A0`, `θ.A1`, `θ.El` closed, the class's codes in `θ.K` compact, C7's one-code
  clause with `β > 0`, `ℓm > 0`) — `S18/O1CoreIClass.lean`;
* the limit's B-regularity (continuity, geodesic input, rational density) and the retained annuli;
* **strict insertion internals**: an open region `Sh ⊆ Ui`, an open tube `G ⊆ upperTube`, finitely many nonsingular
  attachment points `a i ∈ G ∩ Sh` of weight `≤ 1`, routes between them inside `G ∩ Sh` of length `≤ LT0 < L_T`, and
  from every limit contact a path to some `a i` inside `Sh`, of weight `≤ 1`, of length `≤ η₀ − g` (`g > 0`).

**The construction.** Choose `λ = 1 + η` (`η` small), `s > 0` small, and a cube size `ρmax` with
`H (2√d ρmax)^β < ℓm` (exit) and `Cs·H (2√d ρmax)^β ≤ s` (occupation). The region is
`O := Sh ∩ {weight < λ}`. At every contact there is an exposed chart (`o1cp_exists_chart`) inside
`O ∩ obox(x, ρmax)`, re-anchored at a rational point (`O1CPChart.anchor`). Finitely many of them cover the compact
contact set. Ports are rational points within `s` of the attachment points, inside `G ∩ Sh ∩ {weight < λ}` (rational
density). A route is anchor leg + side path + port leg, of length `< s + (η₀ − g) + s`. A tree route is port leg +
core route + port leg, of length `< LT0 + 2s ≤ L_T`. The budget is `λ (Cs·Locc + s) + λ (2s + η₀ − g) < η₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-! ## §1. Small tools -/

/-- A concatenation stays in a set containing both pieces. -/
theorem o1coreI_trans_mem {X : Type*} [TopologicalSpace X] {x y z : X} {γ : Path x y} {γ' : Path y z}
    {f : X → Space d} {S : Set (Space d)} (h1 : ∀ t, f (γ t) ∈ S) (h2 : ∀ t, f (γ' t) ∈ S) :
    ∀ t, f ((γ.trans γ') t) ∈ S := by
  intro t
  have hz : (γ.trans γ') t ∈ range (γ.trans γ') := mem_range_self _
  rw [Path.trans_range] at hz
  rcases hz with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [← hu]; exact h1 u
  · rw [← hu]; exact h2 u

/-- A point chart in a smaller region is a point chart in a larger one (same hole). -/
def o1coreI_pcMono {A : Type*} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O O' : Set (Space d)}
    (h : O' ⊆ O) (pc : O1PersPointChart E inner outer work success C0 T δ₀ O') :
    O1PersPointChart E inner outer work success C0 T δ₀ O :=
  { c := pc.c, ρ := pc.ρ, ρ_pos := pc.ρ_pos, cbox_sub := pc.cbox_sub.trans h, q := pc.q, N := pc.N,
    N_pos := pc.N_pos, ann := pc.ann, succ := pc.succ, mem_inner := pc.mem_inner, outer_sub := pc.outer_sub,
    work_sub := pc.work_sub, disj := pc.disj, R := pc.R, R_curve := pc.R_curve, R_zero := pc.R_zero,
    R_exit := pc.R_exit, R_maps := pc.R_maps.mono_right h, ref := pc.ref, ref_nonneg := pc.ref_nonneg,
    R_len := pc.R_len, num := pc.num }

/-- The limit contacts: both contacts of every eligible pair. -/
def o1coreIContacts (A : LSCMetric (Space d)) (θ : T18PDc3bArmData d) : Set (Space d) :=
  (fun PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) => PQ.1.1 0) '' o1cfgEligible A θ ∪
    (fun PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) => PQ.2.1 1) '' o1cfgEligible A θ

/-- The contact set is compact when the eligible codes are. -/
theorem o1coreI_isCompact_contacts {A : LSCMetric (Space d)} {θ : T18PDc3bArmData d}
    (h : IsCompact (o1cfgEligible A θ)) : IsCompact (o1coreIContacts A θ) :=
  (h.image ((continuous_eval_const 0).comp (continuous_fst.comp continuous_fst))).union
    (h.image ((continuous_eval_const 1).comp (continuous_fst.comp continuous_snd)))

/-- A small cube parameter: `2√d ρ ≤ 1` and `H (2√d ρ)^β < m`. -/
theorem o1coreI_exists_rho (hd : 0 < d) {H β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * (Real.sqrt d * ρ) ≤ 1 ∧ H * (2 * (Real.sqrt d * ρ)) ^ β < m := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  set f : ℝ → ℝ := fun ρ => H * (2 * (Real.sqrt d * ρ)) ^ β with hfdef
  have hc : ContinuousAt f 0 :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr hβ.le)).comp
      (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)))
  have h0 : f 0 = 0 := by simp [hfdef, Real.zero_rpow hβ.ne']
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at h1
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), f ρ < m := hlim.eventually (gt_mem_nhds hm)
  have e2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 (1 / (2 * Real.sqrt d)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨ρ, h1, h2⟩ := (e1.and e2).exists
  refine ⟨ρ, h2.1, ?_, h1⟩
  have := h2.2
  rw [lt_div_iff₀ (by positivity)] at this
  nlinarith

/-! ## §2. The datum -/

/-- **Lemma 13.23's insertion datum from strict insertion internals.** -/
theorem o1coreI_datum {A : Type} (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (code : A → ℕ) (C0 : ℝ≥0) (Cs : ℝ) (y : O1Cfg d) (cert : WallCertificate (Space d))
    (θ : T18PDc3bArmData d) (hd : 0 < d)
    (hval : Continuous y.B.toExtMetric.val) (hG : S11.B_GeodesicInput y.B.toExtMetric)
    (hrd : S16LocalRationalDensityInput y.B.toExtMetric)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hdens : S11.B_AnnularDensityInput inner work (fun a => y.bit (code a) = true))
    (hK : IsCompact θ.K) (hA0 : IsClosed θ.A0) (hA1 : IsClosed θ.A1)
    (hElK : IsCompact {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
      PQ ∈ θ.base.El ∧ range PQ.1.1 ⊆ θ.K ∧ range PQ.2.1 ⊆ θ.K})
    (hElig : IsCompact (o1cfgEligible y.A θ))
    {H α β ℓm ℓp : ℝ} (hH : 0 ≤ H) (hβ : 0 < β) (hℓm : 0 < ℓm)
    (hElC : ∀ PQ ∈ θ.base.El, PQ.1 ∈ o1coreIC H α β ℓm ℓp ∧ t18pdc3bRev PQ.2 ∈ o1coreIC H α β ℓm ℓp)
    (hCs : 0 ≤ Cs)
    {Sh G : Set (Space d)} (hSh : IsOpen Sh) (hShU : Sh ⊆ cert.Ui) (hGo : IsOpen G)
    (hGT : G ⊆ cert.upperTube) (hw : Continuous cert.weight)
    {m : ℕ} (a : Fin m → Space d) (haG : ∀ i, a i ∈ G ∩ Sh) (haw : ∀ i, cert.weight (a i) ≤ 1)
    (hans : ∀ i, y.B.toExtMetric.Nonsingular (a i))
    {LT0 : ℝ} (hLT0nn : 0 ≤ LT0) (hLT0 : LT0 < cert.LT)
    (hcore : ∀ i i', ∃ Q : Path (y.B.toExtMetric.pt (a i)) (y.B.toExtMetric.pt (a i')),
      (∀ t, y.B.toExtMetric.val (Q t) ∈ G ∩ Sh) ∧ pathLength Q ≤ ENNReal.ofReal LT0)
    {g : ℝ} (hg : 0 < g) (hgη : g ≤ cert.η₀)
    (hside : ∀ x ∈ o1coreIContacts y.A θ, ∃ i, ∃ γ : Path (y.B.toExtMetric.pt x) (y.B.toExtMetric.pt (a i)),
      (∀ t, y.B.toExtMetric.val (γ t) ∈ Sh ∧ cert.weight (y.B.toExtMetric.val (γ t)) ≤ 1) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.η₀ - g))
    (hns : ∀ x ∈ o1coreIContacts y.A θ, y.B.toExtMetric.Nonsingular x) :
    o1insPLim inner outer work code C0 Cs y cert θ := by
  classical
  set E := y.B.toExtMetric with hEdef
  set η₀ := cert.η₀ with hη₀def
  -- the constants
  set η : ℝ := min 1 (g / (2 * (η₀ + 1))) with hηdef
  have hη₀0 : 0 < η₀ := hg.trans_le hgη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ g / (2 * (η₀ + 1)) := min_le_right _ _
  set lam : ℝ := 1 + η with hlamdef
  have hlam1 : 1 < lam := by linarith
  have hlam2 : lam ≤ 2 := by linarith
  set s : ℝ := min (g / 40) ((cert.LT - LT0) / 2) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (by linarith)
  have hs1 : s ≤ g / 40 := min_le_left _ _
  have hs2 : s ≤ (cert.LT - LT0) / 2 := min_le_right _ _
  obtain ⟨ρm, hρm0, hρm1, hρm2⟩ := o1coreI_exists_rho hd (H := H) hβ
    (lt_min hℓm (by positivity : 0 < s / (Cs + 1)) : 0 < min ℓm (s / (Cs + 1)))
  set Locc : ℝ := H * (2 * (Real.sqrt d * ρm)) ^ β with hLoccdef
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hδm0 : 0 < 2 * (Real.sqrt d * ρm) := by positivity
  have hLocc0 : 0 ≤ Locc := mul_nonneg hH (Real.rpow_nonneg hδm0.le _)
  have hLoccℓ : Locc < ℓm := hρm2.trans_le (min_le_left _ _)
  have hLoccs : Cs * Locc ≤ s := by
    have h1 : Locc < s / (Cs + 1) := hρm2.trans_le (min_le_right _ _)
    have h2 : Cs * Locc ≤ Cs * (s / (Cs + 1)) := mul_le_mul_of_nonneg_left h1.le hCs
    have h3 : Cs * (s / (Cs + 1)) ≤ s := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  set T : ℝ := Cs * Locc with hTdef
  have hT0 : 0 ≤ T := mul_nonneg hCs hLocc0
  -- the region
  set O : Set (Space d) := Sh ∩ {z | cert.weight z < lam} with hOdef
  have hOo : IsOpen O := hSh.inter (isOpen_lt hw continuous_const)
  have hOU : O ⊆ cert.Ui := fun z hz => hShU hz.1
  have hOw : ∀ z ∈ O, cert.weight z ≤ lam := fun z hz => le_of_lt hz.2
  -- the contacts
  set Cset := o1coreIContacts y.A θ with hCsetdef
  have hCc : IsCompact Cset := o1coreI_isCompact_contacts hElig
  have hxO : ∀ x ∈ Cset, x ∈ O := by
    intro x hx
    obtain ⟨i, γ, hγ, -⟩ := hside x hx
    have h0 := hγ 0
    rw [Path.source] at h0
    exact ⟨h0.1, lt_of_le_of_lt h0.2 hlam1⟩
  -- the charts
  have hchart : ∀ x : Cset, ∃ pc : O1PersPointChart E inner outer work (fun a => y.bit (code a) = true) C0 T
      s O, pc.c = x ∧ (x : Space d) ∈ pc.hole ∧ IsOpen pc.hole ∧ cbox pc.c pc.ρ ⊆ obox (x : Space d) ρm ∧
      ∃ γ : Path (E.pt (HigherDimLFPP.ratPt pc.q)) (E.pt x), (∀ t, E.val (γ t) ∈ O) ∧
        pathLength γ < ENNReal.ofReal s := by
    intro x
    have hOx : IsOpen (O ∩ obox (x : Space d) ρm) := hOo.inter (isOpen_obox _ _)
    have hxOx : (x : Space d) ∈ O ∩ obox (x : Space d) ρm := ⟨hxO x x.2, mem_obox_self _ hρm0⟩
    obtain ⟨ch, hch⟩ := o1cp_exists_chart hd E hval hG inner outer work (fun a => y.bit (code a) = true) C0
      hIO hband hdens hOx (T := T) hs0 hxOx (hns x x.2)
    obtain ⟨pc', hc', -, hh', -, γ, hγ, hγlen⟩ := ch.anchor hrd hOx hIO isOpen_univ (mem_univ _) hs0
    refine ⟨o1coreI_pcMono inter_subset_left pc', ?_, ?_, ?_, ?_, ?_⟩
    · show pc'.c = x
      rw [hc', hch]
    · show (x : Space d) ∈ pc'.hole
      rw [hh']
      have h := ch.c_mem_hole
      rw [hch] at h
      exact h
    · show IsOpen pc'.hole
      rw [hh']
      exact ch.isOpen_hole
    · show cbox pc'.c pc'.ρ ⊆ obox (x : Space d) ρm
      exact pc'.cbox_sub.trans inter_subset_right
    · refine ⟨γ.cast rfl (by show E.pt (x : Space d) = E.pt ch.c; rw [hch]), fun t => ?_, ?_⟩
      · exact (hγ t).1.2.1
      · exact hγlen
  choose pcx hpcx_c hpcx_mem hpcx_open hpcx_box hpcx_γ using hchart
  choose γa hγa hγalen using hpcx_γ
  -- a finite subcover
  have hcover : Cset ⊆ ⋃ x : Cset, (pcx x).hole := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpcx_mem ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hCc.elim_finite_subcover (fun x : Cset => (pcx x).hole) hpcx_open hcover
  set n := F.card with hndef
  let e : Fin n ≃ F := F.equivFin.symm
  let xc : Fin n → Cset := fun j => (e j).1
  -- the ports at the attachment points
  set Up : Set (Space d) := G ∩ Sh ∩ {z | cert.weight z < lam} with hUpdef
  have hUpo : IsOpen Up := (hGo.inter hSh).inter (isOpen_lt hw continuous_const)
  have haUp : ∀ i, a i ∈ Up := fun i => ⟨haG i, lt_of_le_of_lt (haw i) hlam1⟩
  have hport : ∀ i, ∃ P : Fin d → ℚ, ∃ li : Path (E.pt (a i)) (E.pt (HigherDimLFPP.ratPt P)),
      (∀ t, E.val (li t) ∈ Up) ∧ pathLength li < ENNReal.ofReal s := by
    intro i
    obtain ⟨q, hq, hqint⟩ := hrd Up hUpo ⟨a i, haUp i⟩ (hans i) s hs0
    obtain ⟨γ, hγ, hγlen⟩ := S17.exists_path_of_internalEDist_lt (E := E) (A := Up) hqint
    exact ⟨q, γ, hγ, hγlen⟩
  choose P lpth hlpth hlpthlen using hport
  -- the side data of the chart centres
  have hsidex : ∀ j : Fin n, ∃ i, ∃ γ : Path (E.pt (xc j : Space d)) (E.pt (a i)),
      (∀ t, E.val (γ t) ∈ Sh ∧ cert.weight (E.val (γ t)) ≤ 1) ∧ pathLength γ ≤ ENNReal.ofReal (η₀ - g) :=
    fun j => hside _ (xc j).2
  choose ij γs hγs hγslen using hsidex
  -- the numbers
  set Lr : ℝ := s + (η₀ - g) + s with hLrdef
  have hg0' : 0 ≤ η₀ - g := by linarith
  -- the datum
  refine ⟨{
    K_compact := hK
    A0_closed := hA0
    A1_closed := hA1
    El_compact := hElK
    n := n
    T := T
    T_nonneg := hT0
    δ₀ := s
    O := O
    O_open := hOo
    pc := fun j => pcx (xc j)
    cover := ?_
    Locc := Locc
    Locc_nonneg := hLocc0
    exit := ?_
    occ := ?_
    cutoff := le_rfl
    port := fun j => P (ij j)
    R := fun _ => O
    R_open := fun _ => hOo
    Lr := fun _ => Lr
    route := ?_
    Otree := G ∩ Sh
    Otree_open := hGo.inter hSh
    Otree_sub := fun z hz => ⟨hGT hz.1, hShU hz.2⟩
    tree := ?_
    O_Ui := hOU
    R_Ui := fun _ => hOU
    lamO := lam
    lamR := lam
    lamO_nonneg := by linarith
    lamR_nonneg := by linarith
    wO := hOw
    wR := fun _ => hOw
    budget := ?_ }⟩
  -- the cover
  · intro PQ hPQ
    have hmem : ∀ x ∈ Cset, x ∈ ⋃ j, (pcx (xc j)).hole := by
      intro x hx
      obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF hx)
      refine mem_iUnion.mpr ⟨e.symm ⟨z, hzF⟩, ?_⟩
      show x ∈ (pcx (e (e.symm ⟨z, hzF⟩)).1).hole
      rw [Equiv.apply_symm_apply]
      exact hxz
    exact ⟨hmem _ (Or.inl ⟨PQ, hPQ, rfl⟩), hmem _ (Or.inr ⟨PQ, hPQ, rfl⟩)⟩
  -- exit
  · intro PQ hPQ c hc j hcj
    have hcC : c ∈ o1coreIC H α β ℓm ℓp := by
      rcases hc with rfl | rfl
      · exact (hElC PQ hPQ).1
      · exact (hElC PQ hPQ).2
    have hbox := hpcx_box (xc j)
    have hc0 : c.1 0 ∈ cbox (xc j : Space d) ρm :=
      obox_subset_cbox _ _ (hbox (obox_subset_cbox _ _ (o1insP_hole_obox (pcx (xc j)) hIO hcj)))
    obtain ⟨t, ht⟩ := o1coreI_exit hcC hδm0 hρm0.le hρm1 hLoccℓ hc0
    exact ⟨t, fun h' => ht (hbox (obox_subset_cbox _ _ h'))⟩
  -- occupation
  · intro PQ hPQ c hc j hcj t ht
    have hcC : c ∈ o1coreIC H α β ℓm ℓp := by
      rcases hc with rfl | rfl
      · exact (hElC PQ hPQ).1
      · exact (hElC PQ hPQ).2
    have hbox := hpcx_box (xc j)
    have hc0 : c.1 0 ∈ cbox (xc j : Space d) ρm :=
      obox_subset_cbox _ _ (hbox (obox_subset_cbox _ _ (o1insP_hole_obox (pcx (xc j)) hIO hcj)))
    exact o1coreI_occ hcC hδm0 hρm0.le hρm1 hc0 t fun s hs => obox_subset_cbox _ _ (hbox (ht s hs))
  -- the routes
  · intro j
    refine ⟨((γa (xc j)).trans (γs j)).trans (lpth (ij j)), ?_, ?_⟩
    · refine o1coreI_trans_mem (o1coreI_trans_mem (fun t => hγa (xc j) t) fun t => ?_) fun t => ?_
      · exact ⟨(hγs j t).1, lt_of_le_of_lt (hγs j t).2 hlam1⟩
      · exact ⟨(hlpth (ij j) t).1.2, (hlpth (ij j) t).2⟩
    · rw [pathLength_trans, pathLength_trans]
      calc pathLength (γa (xc j)) + pathLength (γs j) + pathLength (lpth (ij j))
          ≤ pathLength (γa (xc j)) + ENNReal.ofReal (η₀ - g) + pathLength (lpth (ij j)) := by
            gcongr; exact hγslen j
        _ < ENNReal.ofReal s + ENNReal.ofReal (η₀ - g) + ENNReal.ofReal s :=
            ENNReal.add_lt_add (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hγalen (xc j)))
              (hlpthlen (ij j))
        _ = ENNReal.ofReal Lr := by
            rw [← ENNReal.ofReal_add hs0.le hg0', ← ENNReal.ofReal_add (by linarith) hs0.le]
  -- the tree
  · intro j j'
    refine ⟨((lpth (ij j)).symm.trans (Classical.choose (hcore (ij j) (ij j')))).trans (lpth (ij j')), ?_, ?_⟩
    · have hQ := (Classical.choose_spec (hcore (ij j) (ij j'))).1
      refine o1coreI_trans_mem (o1coreI_trans_mem (fun t => ?_) hQ) fun t => ?_
      · exact (hlpth (ij j) _).1
      · exact (hlpth (ij j') t).1
    · have hQl := (Classical.choose_spec (hcore (ij j) (ij j'))).2
      rw [pathLength_trans, pathLength_trans, pathLength_symm]
      calc pathLength (lpth (ij j)) + pathLength (Classical.choose (hcore (ij j) (ij j'))) +
            pathLength (lpth (ij j'))
          ≤ pathLength (lpth (ij j)) + ENNReal.ofReal LT0 + pathLength (lpth (ij j')) := by
            gcongr
        _ < ENNReal.ofReal s + ENNReal.ofReal LT0 + ENNReal.ofReal s :=
            ENNReal.add_lt_add (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hlpthlen (ij j)))
              (hlpthlen (ij j'))
        _ = ENNReal.ofReal (s + LT0 + s) := by
            rw [← ENNReal.ofReal_add hs0.le hLT0nn, ← ENNReal.ofReal_add (by linarith) hs0.le]
        _ ≤ ENNReal.ofReal cert.LT := ENNReal.ofReal_le_ofReal (by linarith)
  -- the budget
  · intro j
    show lam * (Cs * Locc + s) + lam * Lr < η₀
    have h1 : lam * (Cs * Locc + s) ≤ 2 * (2 * s) :=
      mul_le_mul hlam2 (by linarith) (by linarith) (by norm_num)
    have h3 : η * (η₀ - g) < g / 2 := by
      have hq : 0 < 2 * (η₀ + 1) := by positivity
      have h4 : η * (η₀ - g) ≤ g / (2 * (η₀ + 1)) * (η₀ - g) := mul_le_mul_of_nonneg_right hη2 hg0'
      have h5 : g / (2 * (η₀ + 1)) * (η₀ - g) < g / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hq]
        nlinarith
      linarith
    have h2 : lam * Lr = lam * (2 * s) + (η₀ - g) + η * (η₀ - g) := by
      rw [hLrdef, hlamdef]; ring
    have h6 : lam * (2 * s) ≤ 2 * (2 * s) := mul_le_mul_of_nonneg_right hlam2 (by linarith)
    linarith

end PositiveQMetric

#print axioms PositiveQMetric.o1coreI_trans_mem
#print axioms PositiveQMetric.o1coreI_isCompact_contacts
#print axioms PositiveQMetric.o1coreI_exists_rho
#print axioms PositiveQMetric.o1coreI_datum
