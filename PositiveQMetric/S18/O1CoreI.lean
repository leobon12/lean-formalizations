import PositiveQMetric.S18.O1CoreIIns
import PositiveQMetric.S18.O1CoreIData
import PositiveQMetric.S18.O1CoreICert
import PositiveQMetric.S18.O1InsPGlue
import PositiveQMetric.S18.O1CfgPers

/-!
# O1-CoreI: the construction's certificate carries Lemma 13.23's insertion datum (`o1persCoreI_holds`)

O1-InsP's room input `O1PersCoreInputI` (`S18/O1InsPGlue.lean:50`) asks the construction for a persistable
certificate whose insertion datum is `o1insPLim` (finitely many exposed retained charts covering the limit contacts,
rational ports, routes strictly below bounds inside open sets, tree routes strictly below `L_T`, the strict budget,
Lemma 13.21's compactness).

**Result.** `o1persCoreI_holdsK` proves it for every record `K₀` whose unit arm class is closed and compact on the
template's collar (`O1C7UnitClassOK`); `o1c7UnitClassOK_of_clk` proves that whenever `K₀.ℓp ≤ K₀.Hm`. So
`o1persCoreI_holds : (∀ K₀, O1C7UnitClassOK p.d K₀) → O1PersCoreInputI p` and `o1persCoreI_holds_clk` (the input
restricted to records with `ℓp ≤ Hm`, no hypothesis).

**Why a hypothesis on the record.** Lemma 13.21's compactness (`El_compact`) is a field of the datum. C7's formal
arm class is not closed in general (O1-Box Finding F4, `o1box_modulusC7_not_isClosed`): at the endpoint `δ = 1` of the
occupation clause, a uniform limit of codes leaving the unit ball can stay in it with a clock above `H`. When
`ℓp ≤ H` the clause at `δ = 1` holds for every clock of the class and the class is closed and (Arzelà–Ascoli)
compact on the collar `2 ≤ |u| ≤ 4` (`S18/O1CoreIClass.lean`). C7's record does not bound `ℓp` by `Hm`, and the
template's record must agree with `K₀` (`O1TplBnd`), so the construction cannot change the class.

**The room** (`S18/O1CoreIIns.lean`): the construction's side route from a contact to the core — access path
(`< tol`), joining arc (`≤ tol`), attachment route (`≤ attLen i`) — has plain length `≤ 2·tol + Σ attLen = η₀ − g`
with `g = κ − Σ attLen > 0`, at weight `≤ 1` (profile `0` off `Wr`, weight `≤ 1` on the arcs and the tree). The
datum's budget `λ(Cs·Locc + δ₀) + λ·Lr < η₀` follows with `λ = 1 + η` close to `1` and `δ₀`, `Cs·Locc`, the anchor and
port legs all below `g/40`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-! ## §1. The class hypothesis -/

/-- **Lemma 13.21 for C7's unit class** (the named hypothesis on the record): the unit-placed class is closed, and
its codes with values in the collar `2 ≤ |u| ≤ 4` form a compact set. -/
def O1C7UnitClassOK (d : ℕ) (K₀ : T18C7Consts) : Prop :=
  IsClosed (t18CodeClassC7 (0 : Space d) 1 1 K₀.ρc K₀.Hm K₀.αm K₀.βm K₀.ℓm K₀.ℓp) ∧
    IsCompact {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
      PQ ∈ t18CodeClassC7 (0 : Space d) 1 1 K₀.ρc K₀.Hm K₀.αm K₀.βm K₀.ℓm K₀.ℓp ∧
        range PQ.1.1 ⊆ {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4} ∧
        range PQ.2.1 ⊆ {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4}}

/-- The collar `2 ≤ |u| ≤ 4` is compact. -/
theorem o1coreI_isCompact_shell : IsCompact {u : Space d | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_cubicalRadius).inter
      (isClosed_le continuous_cubicalRadius continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Space d)) (r := Real.sqrt d * 4)).subset fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_mul_cubicalRadius u).trans (mul_le_mul_of_nonneg_left hu.2 (Real.sqrt_nonneg _))

/-- **The class hypothesis holds when `ℓp ≤ Hm`.** -/
theorem o1c7UnitClassOK_of_clk (K₀ : T18C7Consts) (h : K₀.ℓp ≤ K₀.Hm) : O1C7UnitClassOK d K₀ :=
  ⟨o1coreI_isClosed_El K₀.h_clk.1.le h,
    o1coreI_isCompact_ElK K₀.h_mod.2.1 K₀.h_clk.1.le h o1coreI_isCompact_shell⟩

/-! ## §2. Small tools -/

/-- The unit placement is the identity. -/
theorem o1coreI_pt01 (S : Set (Space d)) : t18o1Pt (0 : Space d) 1 '' S = S := by
  ext u
  simp [t18o1Pt]

/-- Unit eligibility reads only the class, the constraint and the end sets. -/
theorem o1coreI_elig_congr (A : LSCMetric (Space d)) {θ θ' : T18PDc3bArmData d}
    (hEl : θ.base.El = θ'.base.El) (hK : θ.K = θ'.K) (hA0 : θ.A0 = θ'.A0) (hA1 : θ.A1 = θ'.A1) :
    o1cfgEligible A θ = o1cfgEligible A θ' := by
  unfold o1cfgEligible
  rw [hEl, hK, hA0, hA1]

/-- **The construction's side route, in plain length**: access path (`< tol`, in `Acc`), joining arc (`≤ tol`, in
`Arc`), attachment route (`≤ La`, in `T`), at weight `≤ 1` on all three. The contact lies in `Acc`. -/
theorem o1coreI_side {E : ExtMetric (Space d)} {wt : Space d → ℝ} {Acc Arc T Sh : Set (Space d)}
    {x q pp a : Space d} {tol La : ℝ} (htol : 0 ≤ tol) (hLa : 0 ≤ La)
    (hwAcc : ∀ z ∈ Acc, wt z ≤ 1) (hwArc : ∀ z ∈ Arc, wt z ≤ 1) (hwT : ∀ z ∈ T, wt z ≤ 1)
    (hAcc : Acc ⊆ Sh) (hArc : Arc ⊆ Sh) (hT : T ⊆ Sh)
    (hacc : internalEDist (E.pt '' Acc) (E.pt x) (E.pt q) < ENNReal.ofReal tol)
    {F : ℝ → Space d} (hF : E.IsCurve F 0 1) (hF0 : F 0 = q) (hF1 : F 1 = pp)
    (hFN : MapsTo F (Icc 0 1) Arc) (hFlen : E.len F 0 1 ≤ ENNReal.ofReal tol)
    (P : Path (E.pt pp) (E.pt a)) (hPT : ∀ t, E.val (P t) ∈ T)
    (hPlen : pathLength P ≤ ENNReal.ofReal La) :
    x ∈ Acc ∧ ∃ γ : Path (E.pt x) (E.pt a), (∀ t, E.val (γ t) ∈ Sh ∧ wt (E.val (γ t)) ≤ 1) ∧
      pathLength γ ≤ ENNReal.ofReal (2 * tol + La) := by
  obtain ⟨α, hαA, hαlen⟩ := S17.exists_path_of_internalEDist_lt hacc
  obtain ⟨β, hβN, hβlen⟩ := S17.exists_path_of_isCurve hF hF0 hF1 hFN
  have hβle : pathLength β ≤ ENNReal.ofReal tol := hβlen ▸ hFlen
  refine ⟨?_, (α.trans β).trans P, ?_, ?_⟩
  · have h0 := hαA 0
    rw [Path.source] at h0
    exact h0
  · show ∀ t, E.val (((α.trans β).trans P) t) ∈ {z | z ∈ Sh ∧ wt z ≤ 1}
    refine o1coreI_trans_mem (o1coreI_trans_mem (fun t => ?_) fun t => ?_) fun t => ?_
    · exact ⟨hAcc (hαA t), hwAcc _ (hαA t)⟩
    · exact ⟨hArc (hβN t), hwArc _ (hβN t)⟩
    · exact ⟨hT (hPT t), hwT _ (hPT t)⟩
  · rw [pathLength_trans, pathLength_trans]
    calc pathLength α + pathLength β + pathLength P
        ≤ ENNReal.ofReal tol + ENNReal.ofReal tol + ENNReal.ofReal La :=
          add_le_add (add_le_add hαlen.le hβle) hPlen
      _ = ENNReal.ofReal (2 * tol + La) := by
          rw [← ENNReal.ofReal_add htol htol, ← ENNReal.ofReal_add (by linarith) hLa]
          congr 1
          ring

/-! ## §3. The construction with the insertion datum -/

/-- **`O1PersCoreInputI` for one record with the class hypothesis.** Every configuration in `O1CfgRegB … c* C N`
with the retained-annulus inputs has, at some `Λ, κ > 0`, a persistable unit certificate carrying Lemma 13.23's
insertion datum (`o1insPLim … C0 C`). -/
theorem o1persCoreI_holdsK (p : Parameters) (K₀ : T18C7Consts) (hK₀ : O1C7UnitClassOK p.d K₀)
    (c₁ cstar C : ℝ) (N : ℕ) {A : Type} (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d))
    (code : A → ℕ) (C0 : ℝ≥0) (y : O1Cfg p.d) (hy : O1CfgRegB p K₀ c₁ cstar C N y)
    (hann : O1CfgAnnRet inner outer work code C0 y) :
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      y ∈ o1persGoodP K₀ p.ξ.1 c₁ inner outer work code C0 cstar C (o1insPLim inner outer work code C0 C) Λ κ := by
  classical
  have hd : 0 < p.d := lt_of_lt_of_le (by norm_num) p.dimension
  have hcs : 0 < cstar := hy.asm.comp.lower_pos
  have hcsC : cstar ≤ C := hy.asm.comp.constants_le
  have ha'0 : 0 < K₀.a' := K₀.h_thr.1
  have hrI0 : 0 < K₀.rI := K₀.h_thr.2.2.2.1
  have hval : Continuous y.B.toExtMetric.val := hy.asm.Bval
  have hG : S11.B_GeodesicInput y.B.toExtMetric := hy.frame.2.2.2.1
  have hrd : S16LocalRationalDensityInput y.B.toExtMetric := hy.frame.2.2.1
  -- the marks, the port menu and the frame bundle (as in `o1persCoreB_holds`)
  obtain ⟨Mreg, a, L, c₀, hc₀, ha, hL, hM, hMM, hW⟩ := hy.marks
  obtain ⟨Sup⟩ := o1fw_supply y.A y.B.toExtMetric hy.asm.Bval Mreg a L c₀ hc₀ ha hL hM hMM
    fun i => (hW i).some
  obtain ⟨m, ann, good, C0', δ, hmN, hC0, hδ, hres, Hch⟩ := hy.ports
  obtain ⟨M, hMn⟩ := o1ports_menu_of_charts hC0 hδ hres Hch
  set κ0 : ℝ := min (K₀.rI * 1 / 2) (cstar * K₀.a' * 1 / 32) with hκdef
  have hκ0 : 0 < κ0 := lt_min (by positivity) (by positivity)
  obtain ⟨Bdl⟩ := o1cfg_frameT_of_reg p.dimension y.A hy.frame one_pos M (hMn.trans hmN) Sup hκ0
  let chX : ∀ δ₀ Tch : ℝ, 0 < δ₀ → 0 ≤ Tch →
      O1CPCharts Bdl.Fr inner outer work (fun a => y.bit (code a) = true) C0 δ₀ Tch :=
    fun δ₀ Tch hδ₀ _ => Classical.choice (o1cp_exists_charts hd y.B.toExtMetric hval hG inner outer work _ C0
      hann.io hann.band hann.dens Bdl.Fr Bdl.hTc hδ₀)
  let chs : ∀ δ₀ Tch : ℝ, 0 < δ₀ → 0 ≤ Tch → O1GeoCharts Bdl.Fr δ₀ Tch :=
    fun δ₀ Tch hδ₀ hT => (chX δ₀ Tch hδ₀ hT).toCharts hval hann.conn hann.band hann.io hT
  -- step 2 with the template and the insertion constants exposed
  obtain ⟨Out, hOcs, hOC, hOη, hρc, hHm, hαm, hβm, hℓm, hℓp, hτK, hτA0, hτA1, hτUi⟩ :=
    o1coreI_dataX K₀ (fun _ => y.A) (fun _ => y.B) (fun _ => 1) 0 1 0 one_pos one_pos hy.asm M hκ0
      (min_le_left _ _) (min_le_right _ _) Bdl chs
  -- steps 3–4 with the certificate's insertion fields exposed
  obtain ⟨cert, eX, κ, hκ, hcw, hsl, hmar, hpc, hcsE, hCE, hηE, hUT, t, ht, hLTE⟩ :=
    o1coreI_cert (p := p) (D := fun _ => y.A) (E := fun _ => y.B) (r := 1) (w := 0)
      (θ := o1asm3Xθ p (fun _ => 1) c₁ Out.τ 0 1) (h := 0) (Fr := Bdl.Fr)
      (chX Out.δ₀ Out.Tch Out.hδ₀ Out.hTch) hval hann.conn hann.band hann.io Out.hTch Out.Dat
      hrd Bdl.hWo Out.hU Out.hW Out.hGo Out.hstrict Out.hZρ Out.V Out.hVc.isClosed
      (by rw [Out.hNet]; exact Out.hVint) (fun i => by rw [Out.hleafIndex i]; exact Out.hbufLX i)
      (by rw [Out.hgenIndex]; exact Out.hbufGX) p.ξ.1
  refine ⟨Out.Λ, κ, Out.hbnd.2.1, hκ, ?_⟩
  refine ⟨Out.τ, cert, eX, Out.hbnd, hcw, hsl, hmar, hy.asm.Aval, hpc, by rw [hcsE, hOcs]; exact hcs,
    by rw [hcsE, hOcs], by rw [hCE, hOC], ?_⟩
  -- the insertion datum
  set θ : T18PDc3bArmData p.d := o1certPlaceC7S p.ξ.1 (fun _ => 1) c₁ Out.τ 0 1 with hθdef
  set θc : T18PDc3bArmData p.d := o1boxPlaceC7 p.ξ.1 (fun _ => 1) c₁ K₀ (o1pCanon K₀) 0 1 with hθcdef
  have hcw' := hcw
  obtain ⟨hcwW, -, -, -, hcwUi, -⟩ := hcw'
  -- the class facts
  have hθEl : θ.base.El = t18CodeClassC7 (0 : Space p.d) 1 1 K₀.ρc K₀.Hm K₀.αm K₀.βm K₀.ℓm K₀.ℓp := by
    show t18CodeClassC7 (0 : Space p.d) 1 1 Out.τ.1.ρc Out.τ.1.Hm Out.τ.1.αm Out.τ.1.βm Out.τ.1.ℓm
      Out.τ.1.ℓp = _
    rw [hρc, hHm, hαm, hβm, hℓm, hℓp]
  have hθcEl : θc.base.El = t18CodeClassC7 (0 : Space p.d) 1 1 K₀.ρc K₀.Hm K₀.αm K₀.βm K₀.ℓm K₀.ℓp := rfl
  have hθK : θ.K = {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4} := by
    show t18o1Pt (0 : Space p.d) 1 '' Out.τ.2.1.K = _
    rw [hτK, o1coreI_pt01]
  have hθA0 : θ.A0 = {u | cubicalRadius u = 2} := by
    show t18o1Pt (0 : Space p.d) 1 '' Out.τ.2.1.A0 = _
    rw [hτA0, o1coreI_pt01]
  have hθA1 : θ.A1 = {u | cubicalRadius u = 4} := by
    show t18o1Pt (0 : Space p.d) 1 '' Out.τ.2.1.A1 = _
    rw [hτA1, o1coreI_pt01]
  have hθcK : θc.K = {u | 2 ≤ cubicalRadius u ∧ cubicalRadius u ≤ 4} := by
    show t18o1Pt (0 : Space p.d) 1 '' (o1pCanon K₀).K = _
    rw [o1coreI_pt01]
    rfl
  have hθcA0 : θc.A0 = {u | cubicalRadius u = 2} := by
    show t18o1Pt (0 : Space p.d) 1 '' (o1pCanon K₀).A0 = _
    rw [o1coreI_pt01]
    rfl
  have hθcA1 : θc.A1 = {u | cubicalRadius u = 4} := by
    show t18o1Pt (0 : Space p.d) 1 '' (o1pCanon K₀).A1 = _
    rw [o1coreI_pt01]
    rfl
  have hθUi : θ.base.Ui = o1pShell (1 / 2) 5 := by
    show t18o1Pt (0 : Space p.d) 1 '' Out.τ.2.1.Ui = _
    rw [hτUi, o1coreI_pt01]
  have hKc : IsCompact θ.K := by rw [hθK]; exact o1coreI_isCompact_shell
  have hA0c : IsClosed θ.A0 := by rw [hθA0]; exact isClosed_eq continuous_cubicalRadius continuous_const
  have hA1c : IsClosed θ.A1 := by rw [hθA1]; exact isClosed_eq continuous_cubicalRadius continuous_const
  have hElc : IsClosed θ.base.El := by rw [hθEl]; exact hK₀.1
  have hElK : IsCompact {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d) |
      PQ ∈ θ.base.El ∧ range PQ.1.1 ⊆ θ.K ∧ range PQ.2.1 ⊆ θ.K} := by
    rw [hθEl, hθK]; exact hK₀.2
  have hElig : IsCompact (o1cfgEligible y.A θ) := o1coreI_isCompact_elig y θ hKc hElc hA0c hA1c hElK
  have hElC : ∀ PQ ∈ θ.base.El, PQ.1 ∈ o1coreIC K₀.Hm K₀.αm K₀.βm K₀.ℓm K₀.ℓp ∧
      t18pdc3bRev PQ.2 ∈ o1coreIC K₀.Hm K₀.αm K₀.βm K₀.ℓm K₀.ℓp := by
    intro PQ hPQ
    rw [hθEl, o1coreI_El_eq] at hPQ
    exact ⟨hPQ.1, hPQ.2.1⟩
  -- the limit contacts are the menu's contacts
  have hEligEq : o1cfgEligible y.A θ = o1cfgEligible y.A θc :=
    o1coreI_elig_congr y.A (hθEl.trans hθcEl.symm) (hθK.trans hθcK.symm) (hθA0.trans hθcA0.symm)
      (hθA1.trans hθcA1.symm)
  have hcontact : ∀ PQ ∈ o1cfgEligible y.A θ,
      (PQ.1.1 0, PQ.2.1 1) ∈ o1pContacts p (fun _ => y.A) (fun _ => 1) c₁ K₀ 0 1 0 := by
    intro PQ hPQ
    rw [hEligEq] at hPQ
    exact ⟨PQ, hPQ, rfl⟩
  -- the weight
  have hwt : ∀ z, cert.weight z = Real.exp (-p.ξ.1 * θ.base.f z) := by
    intro z
    have h1 := congrFun (hcwW.trans Out.Dat.hw) z
    rw [h1, Out.hξ]
  have hwc : Continuous cert.weight := by rw [hcwW]; exact ContinuousMap.continuous _
  have hwOff : ∀ z, z ∉ Bdl.Wr → cert.weight z ≤ 1 := by
    intro z hz
    rw [hwt, Out.hfOff z hz, mul_zero, Real.exp_zero]
  have hwT : ∀ z ∈ Bdl.Fr.T, cert.weight z ≤ 1 := fun z hz => by rw [hwt]; exact Out.hwT z hz
  have hwArc : ∀ i, ∀ z ∈ (M.Fa i).carrier, cert.weight z ≤ 1 := fun i z hz => by
    rw [hwt]; exact Out.hwArc i z hz
  -- the regions
  obtain ⟨hs0, hs1⟩ := M.hs
  have hWsh : ∀ z ∈ Bdl.Wr, 1 < cubicalRadius z ∧ cubicalRadius z < 2 - M.s := by
    intro z hz
    have h1 := Bdl.hWsub hz
    rw [o1coreI_pt01] at h1
    exact h1
  have hSho : IsOpen (o1pShell (1 / 2) 5 : Set (Space p.d)) :=
    (isOpen_lt continuous_const continuous_cubicalRadius).inter (isOpen_lt continuous_cubicalRadius continuous_const)
  have hShU : (o1pShell (1 / 2) 5 : Set (Space p.d)) ⊆ cert.Ui := by rw [hcwUi, hθUi]
  have hWSh : Bdl.Wr ⊆ (o1pShell (1 / 2) 5 : Set (Space p.d)) := fun z hz =>
    ⟨by linarith [(hWsh z hz).1], by linarith [(hWsh z hz).2]⟩
  have hTSh : Bdl.Fr.T ⊆ (o1pShell (1 / 2) 5 : Set (Space p.d)) := Bdl.hT.trans hWSh
  have hTcoreT : Bdl.Tcore ⊆ Bdl.Fr.T := fun z hz => by
    rw [Bdl.T_eq]; exact Or.inl (Bdl.Tcore_Tc hz)
  have hattW : ∀ i, Bdl.att i ∈ Bdl.Wr := fun i => Bdl.hT (hTcoreT (Bdl.att_core i))
  have hGT : Out.Dat.G ⊆ cert.upperTube := by rw [hUT]
  -- the attachment points
  have haG : ∀ i, Bdl.att i ∈ Out.Dat.G ∩ (o1pShell (1 / 2) 5 : Set (Space p.d)) := fun i =>
    ⟨Out.hTcoreG (Bdl.att_core i), hTSh (hTcoreT (Bdl.att_core i))⟩
  have haw : ∀ i, cert.weight (Bdl.att i) ≤ 1 := fun i => hwT _ (hTcoreT (Bdl.att_core i))
  have hans : ∀ i, y.B.toExtMetric.Nonsingular (Bdl.att i) := by
    intro i
    obtain ⟨P, -, hPlen⟩ := Bdl.attRoute i
    refine ⟨HigherDimLFPP.ratPt (M.p i), fun h => ?_, ?_⟩
    · exact disjoint_left.mp (Bdl.Tcore_stub i) (Bdl.att_core i) (h ▸ Bdl.port_stub i)
    · show edist (y.B.toExtMetric.pt (Bdl.att i)) (y.B.toExtMetric.pt (HigherDimLFPP.ratPt (M.p i))) < ⊤
      rw [edist_comm]
      exact (edist_le_pathLength P).trans_lt (hPlen.trans_lt ENNReal.ofReal_lt_top)
  -- the core routes
  have hLT0 : Out.Dat.LT < cert.LT := by rw [hLTE]; linarith
  have hcore : ∀ i i', ∃ Q : Path (y.B.toExtMetric.pt (Bdl.att i)) (y.B.toExtMetric.pt (Bdl.att i')),
      (∀ t, y.B.toExtMetric.val (Q t) ∈ Out.Dat.G ∩ (o1pShell (1 / 2) 5 : Set (Space p.d))) ∧
        pathLength Q ≤ ENNReal.ofReal Out.Dat.LT := by
    intro i i'
    obtain ⟨Q, hQ, hQl⟩ := Bdl.coreRoutes (Bdl.att i) (Bdl.att_core i) (Bdl.att i') (Bdl.att_core i')
    exact ⟨Q, fun t => ⟨Out.hTcoreG (hQ t), hTSh (hTcoreT (hQ t))⟩,
      hQl.trans (ENNReal.ofReal_le_ofReal Out.hLT.1)⟩
  -- the side routes
  have htol0 : 0 ≤ cstar * K₀.a' / 16 * 1 := by positivity
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = κ0 - ∑ i, Bdl.attLen i := ⟨_, rfl⟩
  have hg : 0 < g := by rw [hgdef]; linarith [Bdl.attLen_sum]
  have hη : cert.η₀ = 2 * (cstar * K₀.a' / 16 * 1) + κ0 := by
    rw [hηE]
    exact hOη
  have hsum0 : 0 ≤ ∑ i, Bdl.attLen i := Finset.sum_nonneg fun i _ => Bdl.attLen_nonneg i
  have hgη : g ≤ cert.η₀ := by rw [hη, hgdef]; linarith
  have hsideAll : ∀ x ∈ o1coreIContacts y.A θ, x ∉ Bdl.Wr ∧ ∃ i,
      ∃ γ : Path (y.B.toExtMetric.pt x) (y.B.toExtMetric.pt (Bdl.att i)),
        (∀ t, y.B.toExtMetric.val (γ t) ∈ (o1pShell (1 / 2) 5 : Set (Space p.d)) ∧
          cert.weight (y.B.toExtMetric.val (γ t)) ≤ 1) ∧
        pathLength γ ≤ ENNReal.ofReal (cert.η₀ - g) := by
    have hAcc : t18o1Pt (0 : Space p.d) 1 '' o1pShell (2 - M.s) 5 ⊆
        (o1pShell (1 / 2) 5 : Set (Space p.d)) := by
      rw [o1coreI_pt01]
      exact fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hAccW : ∀ z ∈ t18o1Pt (0 : Space p.d) 1 '' o1pShell (2 - M.s) 5, z ∉ Bdl.Wr := by
      intro z hz hzW
      rw [o1coreI_pt01] at hz
      linarith [hz.1, (hWsh z hzW).2]
    have hArc : ∀ i, (M.Fa i).carrier ⊆ (o1pShell (1 / 2) 5 : Set (Space p.d)) := fun i z hz => by
      have h1 := M.hcollar i hz
      rw [o1coreI_pt01] at h1
      exact ⟨by linarith [h1.1], h1.2⟩
    have key : ∀ x, (∃ i, internalEDist
        (y.B.toExtMetric.pt '' (t18o1Pt (0 : Space p.d) 1 '' o1pShell (2 - M.s) 5))
        (y.B.toExtMetric.pt x) (y.B.toExtMetric.pt ((M.Fa i).curve 0)) <
          ENNReal.ofReal (cstar * K₀.a' / 16 * 1)) → x ∉ Bdl.Wr ∧ ∃ i,
        ∃ γ : Path (y.B.toExtMetric.pt x) (y.B.toExtMetric.pt (Bdl.att i)),
          (∀ t, y.B.toExtMetric.val (γ t) ∈ (o1pShell (1 / 2) 5 : Set (Space p.d)) ∧
            cert.weight (y.B.toExtMetric.val (γ t)) ≤ 1) ∧
          pathLength γ ≤ ENNReal.ofReal (cert.η₀ - g) := by
      rintro x ⟨i, hi⟩
      obtain ⟨P, hPT, hPlen⟩ := Bdl.attRoute i
      obtain ⟨hxA, γ, hγ, hγl⟩ := o1coreI_side (E := y.B.toExtMetric) (wt := cert.weight) htol0
        (Bdl.attLen_nonneg i)
        (fun z hz => hwOff z (hAccW z hz)) (hwArc i) hwT hAcc (hArc i) hTSh hi (M.Fa i).isCurve rfl
        (M.hp i) (fun t ht => ⟨t, ht, rfl⟩) (M.hlen i) P hPT hPlen
      refine ⟨hAccW x hxA, i, γ, hγ, hγl.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have := Finset.single_le_sum (fun j _ => Bdl.attLen_nonneg j) (Finset.mem_univ i)
      rw [hη, hgdef]
      linarith
    rintro x (⟨PQ, hPQ, rfl⟩ | ⟨PQ, hPQ, rfl⟩)
    · exact key _ (M.hcover _ (hcontact PQ hPQ)).1
    · exact key _ (M.hcover _ (hcontact PQ hPQ)).2
  have hside : ∀ x ∈ o1coreIContacts y.A θ, ∃ i,
      ∃ γ : Path (y.B.toExtMetric.pt x) (y.B.toExtMetric.pt (Bdl.att i)),
      (∀ t, y.B.toExtMetric.val (γ t) ∈ (o1pShell (1 / 2) 5 : Set (Space p.d)) ∧
        cert.weight (y.B.toExtMetric.val (γ t)) ≤ 1) ∧
      pathLength γ ≤ ENNReal.ofReal (cert.η₀ - g) := fun x hx => (hsideAll x hx).2
  have hns : ∀ x ∈ o1coreIContacts y.A θ, y.B.toExtMetric.Nonsingular x := by
    intro x hx
    obtain ⟨hxW, i, γ, -, hγl⟩ := hsideAll x hx
    refine ⟨Bdl.att i, fun h => hxW (h ▸ hattW i), ?_⟩
    show edist (y.B.toExtMetric.pt x) (y.B.toExtMetric.pt (Bdl.att i)) < ⊤
    exact (edist_le_pathLength γ).trans_lt (hγl.trans_lt ENNReal.ofReal_lt_top)
  -- Lemma 13.23's datum
  exact o1coreI_datum inner outer work code C0 C y cert θ hd hval hG hrd hann.io hann.band hann.dens hKc
    hA0c hA1c hElK hElig K₀.h_mod.1.le K₀.h_mod.2.2.2.1 K₀.h_clk.1 hElC (by linarith) hSho hShU Out.hGo hGT
    hwc Bdl.att haG haw hans Out.Dat.hLT hLT0 hcore hg hgη hside hns

/-- **`O1PersCoreInputI` under the class hypothesis on every record.** -/
theorem o1persCoreI_holds (p : Parameters) (HK : ∀ K₀ : T18C7Consts, O1C7UnitClassOK p.d K₀) :
    O1PersCoreInputI p := by
  intro K₀ c₁ cstar C N A inner outer work code C0 y hy hann
  exact o1persCoreI_holdsK p K₀ (HK K₀) c₁ cstar C N inner outer work code C0 y hy hann

/-- **`O1PersCoreInputI` restricted to records with `ℓp ≤ Hm`, PROVED** (no hypothesis). -/
theorem o1persCoreI_holds_clk (p : Parameters) (K₀ : T18C7Consts) (hclk : K₀.ℓp ≤ K₀.Hm)
    (c₁ cstar C : ℝ) (N : ℕ) {A : Type} (inner outer : A → RationalCube p.d) (work : A → Set (Space p.d))
    (code : A → ℕ) (C0 : ℝ≥0) (y : O1Cfg p.d) (hy : O1CfgRegB p K₀ c₁ cstar C N y)
    (hann : O1CfgAnnRet inner outer work code C0 y) :
    ∃ Λ κ : ℝ, 0 < Λ ∧ 0 < κ ∧
      y ∈ o1persGoodP K₀ p.ξ.1 c₁ inner outer work code C0 cstar C (o1insPLim inner outer work code C0 C) Λ κ :=
  o1persCoreI_holdsK p K₀ (o1c7UnitClassOK_of_clk K₀ hclk) c₁ cstar C N inner outer work code C0 y hy hann

end PositiveQMetric

#print axioms PositiveQMetric.o1c7UnitClassOK_of_clk
#print axioms PositiveQMetric.o1coreI_side
#print axioms PositiveQMetric.o1persCoreI_holdsK
#print axioms PositiveQMetric.o1persCoreI_holds
#print axioms PositiveQMetric.o1persCoreI_holds_clk
