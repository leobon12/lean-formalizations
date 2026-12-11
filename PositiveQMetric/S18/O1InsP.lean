import PositiveQMetric.S18.O1Pers2Lim
import PositiveQMetric.S18.O1PersLimit
import PositiveQMetric.S18.O1PortsArm
import PositiveQMetric.S18.AssemblyUnitPath

/-!
# O1-InsP: insertion persistence for Lemma 13.28's uniformity (Lemmas 13.23 and 13.25)

The persistence of the limit's certificate (`o1persGen_persist`, `S18/O1PersGen.lean`) leaves one input,
`O1PersN47InsInput RegAS Reg InsLim` (`S18/O1PersN47.lean`): the limit's insertion datum `InsLim` must give the
insertion clause of `Valid` (`O1PersIns`) for every late approximant, for the approximant's OWN eligible contacts.
This file chooses `InsLim` and proves the input.

**Why the limit's own certificate is not enough.** The landed choice `o1persInsCW` (the limit's `O1CfgCertWith`)
gives, at each LIMIT contact, insertion routes whose weighted costs are only `≤ η₀` and whose tree routes lie in
`cert.upperTube`, an arbitrary set. Neither bound has room: an approximant contact is only near a limit contact, its
access costs a positive amount, and recovered paths exceed the limit lengths by a positive amount (Lemma 13.22 needs
strict bounds and OPEN buffers). So the datum must be the paper's own (Lemma 13.23, 3844–3868): a finite rational
port menu with strict bounds, and finitely many retained successful annuli around the limit contacts.
(AUD-P, ruling Q76, shows `O1PersN47InsInput … o1persInsCW` FALSE as typed by the scaled sequence `(1+1/k)·y∞`,
and flags the arbitrary arm data; the datum below carries the strict room and the compactness of the arm class, so
`O1PersN47InsInput … o1insPLim` is the corrected form, proved here. The placed-template restriction is
`O1PersN47InsInputS`, `S18/O1InsPGlue.lean`.)

**The datum `O1InsPData`** (`InsLim := o1insPLim`), for the limit configuration `y`, the certificate `cert` and the
arm datum `θ`:
* the compactness of the arm class (Lemma 13.21's compact enhancement): `θ.K` compact, `θ.A0`, `θ.A1` closed, and
  the eligible codes with ranges in `θ.K` a compact set;
* finitely many EXPOSED point charts of `y.B` (`O1PersPointChart`, O1-Pers) whose annuli are retained successes
  (`y.bit (code a) = true`), whose open holes cover every eligible contact of the limit (both sides);
* the arms' occupation of each chart box (Definition 13.20's occupation clause, in box form) and their exit from it;
* a rational interior port per chart, joined in the limit to the chart's rational anchor by a route inside an open
  set, strictly below a budget `Lr j`;
* tree routes between any two interior ports inside an open subset of `upperTube ∩ Ui`, strictly below `L_T`;
* weight bounds on the access region and the routes, and the strict insertion budget
  `λ_O (C·L_occ + δ₀) + λ_R Lr j < η₀`.

**The proof** (`o1insP_holds_gen`; the paper's 3838–3868 with S17's/O1-Pers's persistence tools):
1. *Cover* (`o1insP_cover`): late approximant contacts lie in the union of the holes. Otherwise an uncovered sequence
   of eligible codes has a convergent subsequence (compactness), whose limit is eligible for the limit
   (`o1pers_armSpeed_closed_joint`, N4.5(c)), hence covered; the holes are open — contradiction.
2. *Charts persist* (`o1pers_pointChart_persist`): the retained annuli succeed in the approximants, their connectors
   hold (RegAS), and the germ from the rational anchor is recovered.
3. *One side* (`o1insP_side`): the approximant's arm leaves its chart box at a first time `τ` with `E`-length
   `≤ C·L_occ ≤ T` (occupation clause, speed bound, comparability), so it meets the chart's contact test: a point of
   the arm with access `≤ δ₀` to a rational anchor. Arm piece + access + the recovered anchor-to-port route form the
   side route, of weighted cost `< η₀`.
4. *Tree* (`o1pers_routes_finite`): the tree routes between the finitely many rational ports are recovered.

## Main results

* `O1InsPData`, `o1insPLim` — the insertion datum;
* `o1insP_side`, `o1insP_cover` — the two steps;
* **`o1insP_holds_gen`** — `O1PersN47InsInput (o1persRegASc …) Reg (o1insPLim …)` for every `Reg ⊆ o1persReg`;
* **`o1insP_holds`** — the instance on the cube menu and the assembly's sets (`o1persRegAS …`,
  `o1persReg ∩ o1pers2RegC …`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLFPP.DGZ S17

variable {d : ℕ}

/-! ## §1. The datum -/

/-- **Lemma 13.23's persistable insertion datum** of the configuration `y`, for the certificate `cert` and the arm
datum `θ`, relative to the annulus family `(inner, outer, work)` coded into the bits by `code` (connector constant
`C0`) and the comparison constant `Cs` of the approximants. -/
structure O1InsPData {A : Type} (inner outer : A → RationalCube d) (work : A → Set (Space d)) (code : A → ℕ)
    (C0 : ℝ≥0) (Cs : ℝ) (y : O1Cfg d) (cert : WallCertificate (Space d)) (θ : T18PDc3bArmData d) where
  /-- Lemma 13.21: the arm constraint is compact, the end sets closed -/
  K_compact : IsCompact θ.K
  A0_closed : IsClosed θ.A0
  A1_closed : IsClosed θ.A1
  /-- Lemma 13.21: the eligible codes whose ranges lie in `θ.K` form a compact set -/
  El_compact : IsCompact {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
    PQ ∈ θ.base.El ∧ range PQ.1.1 ⊆ θ.K ∧ range PQ.2.1 ⊆ θ.K}
  /-- the chart family: arm cutoff `T`, contact threshold `δ₀`, open chart region `O` -/
  n : ℕ
  T : ℝ
  T_nonneg : 0 ≤ T
  δ₀ : ℝ
  O : Set (Space d)
  O_open : IsOpen O
  pc : Fin n → O1PersPointChart y.B.toExtMetric inner outer work (fun a => y.bit (code a) = true) C0 T δ₀ O
  /-- the holes cover the limit's eligible contacts, on both sides -/
  cover : ∀ PQ ∈ o1cfgEligible y.A θ, PQ.1.1 0 ∈ ⋃ j, (pc j).hole ∧ PQ.2.1 1 ∈ ⋃ j, (pc j).hole
  /-- Definition 13.20's occupation clause, in box form, and the exit of the arms from the chart boxes -/
  Locc : ℝ
  Locc_nonneg : 0 ≤ Locc
  exit : ∀ PQ ∈ θ.base.El, ∀ c : S17.ArmCode (Space d), (c = PQ.1 ∨ c = t18pdc3bRev PQ.2) →
    ∀ j, c.1 0 ∈ (pc j).hole → ∃ t, c.1 t ∉ obox (pc j).c (pc j).ρ
  occ : ∀ PQ ∈ θ.base.El, ∀ c : S17.ArmCode (Space d), (c = PQ.1 ∨ c = t18pdc3bRev PQ.2) →
    ∀ j, c.1 0 ∈ (pc j).hole → ∀ t : unitInterval, (∀ s ≤ t, c.1 s ∈ cbox (pc j).c (pc j).ρ) →
      (t : ℝ) * c.2 ≤ Locc
  cutoff : Cs * Locc ≤ T
  /-- one rational interior port per chart, reached from the chart's rational anchor -/
  port : Fin n → Fin d → ℚ
  R : Fin n → Set (Space d)
  R_open : ∀ j, IsOpen (R j)
  Lr : Fin n → ℝ
  route : ∀ j, ∃ γ : Path (y.B.toExtMetric.pt (HigherDimLFPP.ratPt (pc j).q))
      (y.B.toExtMetric.pt (HigherDimLFPP.ratPt (port j))),
    (∀ t, y.B.toExtMetric.val (γ t) ∈ R j) ∧ pathLength γ < ENNReal.ofReal (Lr j)
  /-- tree routes between any two interior ports, in an open part of the upper tube -/
  Otree : Set (Space d)
  Otree_open : IsOpen Otree
  Otree_sub : Otree ⊆ cert.upperTube ∩ cert.Ui
  tree : ∀ j j', ∃ γ : Path (y.B.toExtMetric.pt (HigherDimLFPP.ratPt (port j)))
      (y.B.toExtMetric.pt (HigherDimLFPP.ratPt (port j'))),
    (∀ t, y.B.toExtMetric.val (γ t) ∈ Otree) ∧ pathLength γ < ENNReal.ofReal cert.LT
  /-- regions, weights and the strict insertion budget -/
  O_Ui : O ⊆ cert.Ui
  R_Ui : ∀ j, R j ⊆ cert.Ui
  lamO : ℝ
  lamR : ℝ
  lamO_nonneg : 0 ≤ lamO
  lamR_nonneg : 0 ≤ lamR
  wO : ∀ z ∈ O, cert.weight z ≤ lamO
  wR : ∀ j, ∀ z ∈ R j, cert.weight z ≤ lamR
  budget : ∀ j, lamO * (Cs * Locc + δ₀) + lamR * Lr j < cert.η₀

/-- **The insertion datum** `InsLim` of `O1PersN47InsInput`: Lemma 13.23's persistable datum exists. -/
def o1insPLim {A : Type} (inner outer : A → RationalCube d) (work : A → Set (Space d)) (code : A → ℕ)
    (C0 : ℝ≥0) (Cs : ℝ) : O1Cfg d → WallCertificate (Space d) → T18PDc3bArmData d → Prop :=
  fun y cert θ => Nonempty (O1InsPData inner outer work code C0 Cs y cert θ)

/-! ## §2. Small facts -/

/-- The hole of a point chart lies in its open box. -/
theorem o1insP_hole_obox {A : Type} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}
    (pc : O1PersPointChart E inner outer work success C0 T δ₀ O)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) : pc.hole ⊆ obox pc.c pc.ρ := fun _ hx =>
  pc.outer_sub ⟨0, pc.N_pos⟩ (hIO _ (subset_closure (mem_iInter.mp hx ⟨0, pc.N_pos⟩)))

/-- The hole of a point chart lies in the chart region. -/
theorem o1insP_hole_O {A : Type} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}
    (pc : O1PersPointChart E inner outer work success C0 T δ₀ O)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet) : pc.hole ⊆ O :=
  ((o1insP_hole_obox pc hIO).trans (obox_subset_cbox _ _)).trans pc.cbox_sub

/-- The contact threshold of a point chart is positive. -/
theorem o1insP_δ₀_pos {A : Type} {E : ExtMetric (Space d)} {inner outer : A → RationalCube d}
    {work : A → Set (Space d)} {success : A → Prop} {C0 : ℝ≥0} {T δ₀ : ℝ} {O : Set (Space d)}
    (pc : O1PersPointChart E inner outer work success C0 T δ₀ O) (hT : 0 ≤ T) : 0 < δ₀ := by
  have hN : (0 : ℝ) < pc.N := by exact_mod_cast pc.N_pos
  have h1 : 0 ≤ (C0 : ℝ) * (pc.ref + T) / pc.N :=
    div_nonneg (mul_nonneg (NNReal.coe_nonneg C0) (add_nonneg pc.ref_nonneg hT)) hN.le
  linarith [pc.num, pc.ref_nonneg]

/-- The reversed code starts at the code's end. -/
theorem o1insP_rev_zero (c : S17.ArmCode (Space d)) : (t18pdc3bRev c).1 0 = c.1 1 := by
  show c.1 (unitInterval.symm 0) = c.1 1
  rw [unitInterval.symm_zero]

/-- The extension of a code at `0`. -/
theorem o1insP_ext_zero (P : C(unitInterval, Space d)) : IccExtend zero_le_one P 0 = P 0 := by
  rw [IccExtend_of_mem _ _ (left_mem_Icc.2 zero_le_one)]
  rfl

/-- **The values of an arm of the class lie in the constraint** (finite arm-metric distances). -/
theorem o1insP_range_K {A : LSCMetric (Space d)} {K A0 A1 : Set (Space d)} {c : S17.ArmCode (Space d)}
    (h : T18PDc3bArm (fun x z => A.toExtMetric.weightedDistOn (fun _ => 1) K (x, z)) A0 A1 c) :
    range c.1 ⊆ K := by
  rintro _ ⟨u, rfl⟩
  have hu : (u : ℝ) ∈ Icc (0 : ℝ) 1 := u.2
  have hb := h.2.2 u hu u hu
  have hfin : A.toExtMetric.weightedDistOn (fun _ => 1) K
      (IccExtend zero_le_one c.1 u, IccExtend zero_le_one c.1 u) ≠ ⊤ := by
    refine (hb.trans_lt ?_).ne
    exact ENNReal.ofReal_lt_top
  obtain ⟨⟨us, husK, hus⟩, -⟩ := o1pers_weyl_mem hfin
  have hus' : us = IccExtend zero_le_one c.1 u := hus
  rw [IccExtend_val] at hus'
  exact hus' ▸ husK

/-- The outgoing code's range, through its reversal. -/
theorem o1insP_range_rev {K : Set (Space d)} {c : S17.ArmCode (Space d)} (h : range (t18pdc3bRev c).1 ⊆ K) :
    range c.1 ⊆ K := by
  rintro _ ⟨u, rfl⟩
  have := h ⟨unitInterval.symm u, rfl⟩
  show c.1 u ∈ K
  have e : (t18pdc3bRev c).1 (unitInterval.symm u) = c.1 u := by
    show c.1 (unitInterval.symm (unitInterval.symm u)) = c.1 u
    rw [unitInterval.symm_symm]
  rwa [e] at this

/-! ## §3. One side of the insertion in an approximant -/

/-- **The arm leaves the chart box early** (Definition 13.20's occupation clause, box form): an arm code with the
`Ak`-speed of its clock, starting in the open box and leaving it, has a first exit time `τ`; before `τ` it is in the
open box, up to `τ` in the closed box, it is a `Bk`-curve on `[0, τ]`, and its `Bk`-length there is at most
`Cs · L_occ` (`Bk ≤ Cs · Ak`). -/
theorem o1insP_exit {Ak Bk : ExtMetric (Space d)} {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hEC : ∀ x y, Bk (x, y) ≤ ENNReal.ofReal Cs * Ak (x, y)) {c : S17.ArmCode (Space d)}
    (hspeed : Appendix.MetricSpeedBound (fun a b => Ak (a, b)) (IccExtend zero_le_one c.1) c.2.toNNReal 0 1)
    {cc : Space d} {ρ Locc : ℝ} (hLocc : 0 ≤ Locc) (h0 : c.1 0 ∈ obox cc ρ) (hex : ∃ t, c.1 t ∉ obox cc ρ)
    (hocc : ∀ t : unitInterval, (∀ s ≤ t, c.1 s ∈ cbox cc ρ) → (t : ℝ) * c.2 ≤ Locc) :
    ∃ τ ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one c.1 τ ∉ obox cc ρ ∧
      MapsTo (IccExtend zero_le_one c.1) (Ico 0 τ) (obox cc ρ) ∧
      MapsTo (IccExtend zero_le_one c.1) (Icc 0 τ) (cbox cc ρ) ∧
      Bk.IsCurve (IccExtend zero_le_one c.1) 0 τ ∧
      Bk.len (IccExtend zero_le_one c.1) 0 τ ≤ ENNReal.ofReal (Cs * Locc) := by
  have hPc : Continuous (IccExtend zero_le_one c.1) := continuous_IccExtend_iff.mpr c.1.continuous
  set Pe : ℝ → Space d := IccExtend zero_le_one c.1 with hPe
  set Tset : Set ℝ := Icc 0 1 ∩ Pe ⁻¹' (obox cc ρ)ᶜ with hT
  have hTc : IsClosed Tset := isClosed_Icc.inter ((isOpen_obox cc ρ).isClosed_compl.preimage hPc)
  obtain ⟨t1, ht1⟩ := hex
  have ht1T : (t1 : ℝ) ∈ Tset := ⟨t1.2, by
    show Pe t1 ∉ obox cc ρ
    rw [hPe, IccExtend_val]
    exact ht1⟩
  have hbdd : BddBelow Tset := ⟨0, fun s hs => hs.1.1⟩
  set τ := sInf Tset with hτdef
  have hτT : τ ∈ Tset := hTc.csInf_mem ⟨_, ht1T⟩ hbdd
  have hτ0 : 0 ≤ τ := hτT.1.1
  have hτ1 : τ ≤ 1 := hτT.1.2
  have hlt : MapsTo Pe (Ico 0 τ) (obox cc ρ) := by
    intro s hs
    by_contra hcon
    exact absurd (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hτ1⟩, hcon⟩) (not_le.mpr hs.2)
  have hP0 : Pe 0 = c.1 0 := o1insP_ext_zero c.1
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := hτT.2
      rw [← h] at h2
      exact h2 (hP0 ▸ h0)
  have hcb : MapsTo Pe (Icc 0 τ) (cbox cc ρ) := by
    have hA : IsClosed (Icc 0 τ ∩ Pe ⁻¹' cbox cc ρ) :=
      isClosed_Icc.inter ((HigherDimLQGMetric.DGZ.isCompact_cbox cc ρ).isClosed.preimage hPc)
    have hsub : Ico 0 τ ⊆ Icc 0 τ ∩ Pe ⁻¹' cbox cc ρ := fun s hs =>
      ⟨Ico_subset_Icc_self hs, obox_subset_cbox _ _ (hlt hs)⟩
    intro s hs
    have hcl := closure_minimal hsub hA
    rw [closure_Ico hτpos.ne] at hcl
    exact (hcl hs).2
  have hoccτ : τ * c.2 ≤ Locc := by
    refine hocc ⟨τ, hτ0, hτ1⟩ fun s hs => ?_
    have hs' : (s : ℝ) ∈ Icc 0 τ := ⟨s.2.1, hs⟩
    have h3 := hcb hs'
    rwa [hPe, IccExtend_val] at h3
  have hcurve : Bk.IsCurve Pe 0 τ :=
    ⟨hτ0, (o1ports_contOn_of_speed hEC hspeed).mono (Icc_subset_Icc le_rfl hτ1)⟩
  refine ⟨τ, ⟨hτ0, hτ1⟩, hτT.2, hlt, hcb, hcurve, ?_⟩
  calc Bk.len Pe 0 τ ≤ ENNReal.ofReal Cs * Ak.len Pe 0 τ := ExtMetric.len_le_mul_of_dist_le hEC Pe 0 τ
    _ ≤ ENNReal.ofReal Cs * ENNReal.ofReal (c.2.toNNReal * (τ - 0)) := by
        gcongr
        exact s18_len_le_of_speedBound Ak Pe hspeed le_rfl hτ0 hτ1
    _ ≤ ENNReal.ofReal (Cs * Locc) := by
        rw [← ENNReal.ofReal_mul hCs]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ hCs
        rw [sub_zero, Real.coe_toNNReal']
        rcases le_total 0 c.2 with h | h
        · rw [max_eq_left h, mul_comm]
          exact hoccτ
        · rw [max_eq_right h, zero_mul]
          exact hLocc

/-- **One side of the insertion for a metric pair `(Ak, Bk)` with `Bk ≤ Cs · Ak`** (Lemma 13.23, 3838–3868): if the
chart family of an insertion datum is a family of charts for `Bk` (the contact test of chart `j` reads `Bk`-access
`≤ δ₀` inside the chart region to the rational anchors), and the anchor-to-port routes exist for `Bk` below their
budgets, then the contact `c.1 0` of every eligible code covered by a hole has a route to a rational interior port,
of finite length, weighted cost `≤ η₀`, inside `Ui`. The route: the arm up to its contact-test point, the access
path to an anchor, the anchor's route. -/
theorem o1insP_side {A : Type} {inner outer : A → RationalCube d} {work : A → Set (Space d)} {code : A → ℕ}
    {C0 : ℝ≥0} {Cs : ℝ} {yinf : O1Cfg d} {cert : WallCertificate (Space d)} {θ : T18PDc3bArmData d}
    (X : O1InsPData inner outer work code C0 Cs yinf cert θ)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    {Ak Bk : ExtMetric (Space d)} (hCs : 0 ≤ Cs) (hEC : ∀ x y, Bk (x, y) ≤ ENNReal.ofReal Cs * Ak (x, y))
    (hgate : ∀ j, GateAccessProperty Bk (obox (X.pc j).c (X.pc j).ρ) (X.pc j).hole
      (closedGateAccessSet Bk X.O (X.pc j).loc (range fun j' => HigherDimLFPP.ratPt (X.pc j').q) X.δ₀) X.T)
    (hroute : ∀ j, ∃ γ : Path (Bk.pt (HigherDimLFPP.ratPt (X.pc j).q)) (Bk.pt (HigherDimLFPP.ratPt (X.port j))),
      (∀ t, Bk.val (γ t) ∈ X.R j) ∧ pathLength γ ≤ ENNReal.ofReal (X.Lr j))
    {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d)} (hEl : PQ ∈ θ.base.El) {c : S17.ArmCode (Space d)}
    (hc : c = PQ.1 ∨ c = t18pdc3bRev PQ.2)
    (hspeed : Appendix.MetricSpeedBound (fun a b => Ak (a, b)) (IccExtend zero_le_one c.1) c.2.toNNReal 0 1)
    (hcov : c.1 0 ∈ ⋃ j, (X.pc j).hole) :
    ∃ (j : Fin X.n) (γ : Path (Bk.pt (c.1 0)) (Bk.pt (HigherDimLFPP.ratPt (X.port j)))),
      pathLength γ ≠ ∞ ∧
      HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ Bk.val) γ ≤ ENNReal.ofReal cert.η₀ ∧
      ∀ t, Bk.val (γ t) ∈ cert.Ui := by
  classical
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcov
  have hPc : Continuous (IccExtend zero_le_one c.1) := continuous_IccExtend_iff.mpr c.1.continuous
  have hP0 : IccExtend zero_le_one c.1 0 = c.1 0 := o1insP_ext_zero c.1
  obtain ⟨τ, hτ, hτout, hτmaps, hτcb, hcurve, hlen⟩ := o1insP_exit hCs hEC hspeed X.Locc_nonneg
    (o1insP_hole_obox (X.pc j) hIO hj) (X.exit PQ hEl c hc j hj) (X.occ PQ hEl c hc j hj)
  set Pe : ℝ → Space d := IccExtend zero_le_one c.1 with hPe
  -- the contact test of chart `j`
  obtain ⟨s, hs, hsΓ⟩ := hgate j Pe 0 τ hτ.1 hPc.continuousOn hcurve
    (hlen.trans (ENNReal.ofReal_le_ofReal X.cutoff)) (Or.inr ⟨hP0 ▸ hj, hτout, hτmaps⟩)
  obtain ⟨hsloc, h, hhH, hacc⟩ := hsΓ
  obtain ⟨j', rfl⟩ := hhH
  have hsO : Pe s ∈ X.O := (X.pc j).loc_sub hsloc
  have hhO : HigherDimLFPP.ratPt (X.pc j').q ∈ X.O :=
    o1insP_hole_O (X.pc j') hIO (X.pc j').anchor_mem_hole
  -- the slack
  have hδ₀ : 0 < X.δ₀ := o1insP_δ₀_pos (X.pc j) X.T_nonneg
  set gap := cert.η₀ - (X.lamO * (Cs * X.Locc + X.δ₀) + X.lamR * X.Lr j') with hgap
  have hgap0 : 0 < gap := by
    have := X.budget j'
    rw [hgap]
    linarith
  have hl1 : 0 < X.lamO + 1 := by linarith [X.lamO_nonneg]
  set ε := gap / (X.lamO + 1) with hεdef
  have hε : 0 < ε := div_pos hgap0 hl1
  have hlamε : X.lamO * ε ≤ gap := by
    rw [hεdef, mul_div_assoc', div_le_iff₀ hl1]
    nlinarith [X.lamO_nonneg]
  -- the access path from the arm to the anchor
  have hint : Bk.internal X.O (⟨Pe s, hsO⟩, ⟨_, hhO⟩) < ENNReal.ofReal (X.δ₀ + ε) := by
    rw [← constrainedSpeedInf_eq_internal Bk X.O ⟨Pe s, hsO⟩ ⟨_, hhO⟩]
    exact hacc.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨acc, haccO, hacclen⟩ :=
    exists_path_of_internalEDist_lt (E := Bk) (A := X.O) (x := Pe s)
      (y := HigherDimLFPP.ratPt (X.pc j').q) hint
  -- the arm piece
  have hsτ : Icc 0 s ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hs.2
  obtain ⟨γa, hγalen, hγarange⟩ := exists_path_of_curve (X := Bk.Space) (P := Bk.pt ∘ Pe) hs.1
    (hcurve.2.mono hsτ)
  let γa' : Path (Bk.pt (c.1 0)) (Bk.pt (Pe s)) :=
    γa.cast (show Bk.pt (c.1 0) = Bk.pt (Pe 0) by rw [hP0]) rfl
  have hγa'O : ∀ t, Bk.val (γa' t) ∈ X.O := by
    intro t
    obtain ⟨u, hu, hue⟩ := hγarange (mem_range_self t)
    have e : Bk.val (γa' t) = Pe u := by
      show Bk.val (γa t) = Pe u
      rw [← hue]
      rfl
    rw [e]
    exact (X.pc j).cbox_sub (hτcb (hsτ hu))
  have hγa'len : pathLength γa' ≤ ENNReal.ofReal (Cs * X.Locc) := by
    show pathLength γa ≤ _
    rw [hγalen]
    calc curveLength (Bk.pt ∘ Pe) 0 s = Bk.len Pe 0 s := rfl
      _ ≤ Bk.len Pe 0 s + Bk.len Pe s τ := le_self_add
      _ = Bk.len Pe 0 τ := Bk.len_add Pe hs.1 hs.2
      _ ≤ _ := hlen
  -- the anchor's route
  obtain ⟨ρt, hρtR, hρtlen⟩ := hroute j'
  have hLr : 0 ≤ X.Lr j' := by
    obtain ⟨γ, -, hγ⟩ := X.route j'
    exact (ENNReal.ofReal_pos.mp ((by simp : (0 : ℝ≥0∞) ≤ pathLength γ).trans_lt hγ)).le
  refine ⟨j', γa'.trans (acc.trans ρt), ?_, ?_, ?_⟩
  · rw [pathLength_trans, pathLength_trans]
    exact ENNReal.add_ne_top.mpr ⟨(hγa'len.trans_lt ENNReal.ofReal_lt_top).ne,
      ENNReal.add_ne_top.mpr ⟨(hacclen.trans ENNReal.ofReal_lt_top).ne,
        (hρtlen.trans_lt ENNReal.ofReal_lt_top).ne⟩⟩
  · rw [HigherDimLQGMetric.pathWeightedLength_trans, HigherDimLQGMetric.pathWeightedLength_trans]
    have hw1 : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ Bk.val) γa' ≤
        ENNReal.ofReal (X.lamO * (Cs * X.Locc)) := by
      refine (pathWeightedLength_le_mul γa' fun t => X.wO _ (hγa'O t)).trans ?_
      rw [ENNReal.ofReal_mul X.lamO_nonneg]
      exact mul_le_mul' le_rfl hγa'len
    have hw2 : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ Bk.val) acc ≤
        ENNReal.ofReal (X.lamO * (X.δ₀ + ε)) := by
      refine (pathWeightedLength_le_mul acc fun t => X.wO _ (haccO t)).trans ?_
      rw [ENNReal.ofReal_mul X.lamO_nonneg]
      exact mul_le_mul' le_rfl hacclen.le
    have hw3 : HigherDimLQGMetric.pathWeightedLength (cert.weight ∘ Bk.val) ρt ≤
        ENNReal.ofReal (X.lamR * X.Lr j') := by
      refine (pathWeightedLength_le_mul ρt fun t => X.wR j' _ (hρtR t)).trans ?_
      rw [ENNReal.ofReal_mul X.lamR_nonneg]
      exact mul_le_mul' le_rfl hρtlen
    have ha : 0 ≤ X.lamO * (Cs * X.Locc) := mul_nonneg X.lamO_nonneg (mul_nonneg hCs X.Locc_nonneg)
    have hb : 0 ≤ X.lamO * (X.δ₀ + ε) := mul_nonneg X.lamO_nonneg (by linarith)
    have hc3 : 0 ≤ X.lamR * X.Lr j' := mul_nonneg X.lamR_nonneg hLr
    calc _ ≤ ENNReal.ofReal (X.lamO * (Cs * X.Locc)) +
          (ENNReal.ofReal (X.lamO * (X.δ₀ + ε)) + ENNReal.ofReal (X.lamR * X.Lr j')) :=
          add_le_add hw1 (add_le_add hw2 hw3)
      _ = ENNReal.ofReal (X.lamO * (Cs * X.Locc) + (X.lamO * (X.δ₀ + ε) + X.lamR * X.Lr j')) := by
          rw [ENNReal.ofReal_add ha (add_nonneg hb hc3), ENNReal.ofReal_add hb hc3]
      _ ≤ ENNReal.ofReal cert.η₀ := by
          apply ENNReal.ofReal_le_ofReal
          have e1 : X.lamO * (X.δ₀ + ε) = X.lamO * X.δ₀ + X.lamO * ε := by ring
          have e2 : X.lamO * (Cs * X.Locc + X.δ₀) = X.lamO * (Cs * X.Locc) + X.lamO * X.δ₀ := by ring
          rw [hgap, e2] at hlamε
          rw [e1]
          linarith
  · intro t
    have ht : (γa'.trans (acc.trans ρt)) t ∈ range (γa'.trans (acc.trans ρt)) := mem_range_self t
    rw [Path.trans_range, Path.trans_range] at ht
    rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      exact X.O_Ui (hγa'O u)
    · rw [← hu]
      exact X.O_Ui (haccO u)
    · rw [← hu]
      exact X.R_Ui j' (hρtR u)

/-! ## §4. The cover of the approximants' contacts -/

/-- The arm metric dominates the metric: an arm of the class has the `A`-speed of its clock. -/
theorem o1insP_speed {A : LSCMetric (Space d)} {K A0 A1 : Set (Space d)} {c : S17.ArmCode (Space d)}
    (h : T18PDc3bArm (fun x z => A.toExtMetric.weightedDistOn (fun _ => 1) K (x, z)) A0 A1 c) :
    Appendix.MetricSpeedBound (fun a b => A.toExtMetric (a, b)) (IccExtend zero_le_one c.1) c.2.toNNReal 0 1 := by
  intro s hs t ht
  have h1 := t18pdc3bR4_le_weightedDistOn A.toExtMetric (fun _ => (1 : ℝ)) K (fun _ _ => le_rfl)
    (IccExtend zero_le_one c.1 s) (IccExtend zero_le_one c.1 t)
  rw [ENNReal.ofReal_one, one_mul] at h1
  exact h1.trans (h.2.2 s hs t ht)

/-- **Late approximant contacts are covered** (Lemma 13.23, 3851–3853: "Every contact of `K_n` is in this finite
union for late `n`: otherwise an uncovered sequence has, by Hausdorff compactness, an uncovered limiting arm in
`K`"). If the limit's eligible contacts (both sides) lie in an open set, so do the eligible contacts of every late
configuration: an uncovered sequence of eligible codes has a convergent subsequence in the compact set of eligible
codes with ranges in `θ.K`, whose limit is eligible for the limit (`o1pers_armSpeed_closed_joint`, N4.5(c)). -/
theorem o1insP_cover {y : ℕ → O1Cfg d} {yinf : O1Cfg d} (hconv : O1CfgConv y yinf) {θ : T18PDc3bArmData d}
    (hK : IsCompact θ.K) (hA0 : IsClosed θ.A0) (hA1 : IsClosed θ.A1)
    (hS : IsCompact {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
      PQ ∈ θ.base.El ∧ range PQ.1.1 ⊆ θ.K ∧ range PQ.2.1 ⊆ θ.K})
    {Hole : Set (Space d)} (hHole : IsOpen Hole)
    (hcov : ∀ PQ ∈ o1cfgEligible yinf.A θ, PQ.1.1 0 ∈ Hole ∧ PQ.2.1 1 ∈ Hole) :
    ∀ᶠ k in atTop, ∀ PQ ∈ o1cfgEligible (y k).A θ, PQ.1.1 0 ∈ Hole ∧ PQ.2.1 1 ∈ Hole := by
  classical
  by_contra hne
  rw [Filter.not_eventually] at hne
  have hne' : ∃ᶠ k in atTop, ∃ PQ, PQ ∈ o1cfgEligible (y k).A θ ∧
      ¬ (PQ.1.1 0 ∈ Hole ∧ PQ.2.1 1 ∈ Hole) :=
    hne.mono fun k hk => by
      by_contra hno
      exact hk fun PQ hPQ => by
        by_contra hb
        exact hno ⟨PQ, hPQ, hb⟩
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hne'
  choose PQ hPQel hPQbad using hφP
  have hmemS : ∀ n, PQ n ∈ {PQ : S17.ArmCode (Space d) × S17.ArmCode (Space d) |
      PQ ∈ θ.base.El ∧ range PQ.1.1 ⊆ θ.K ∧ range PQ.2.1 ⊆ θ.K} := fun n =>
    ⟨(hPQel n).1, o1insP_range_K (hPQel n).2.1, o1insP_range_rev (o1insP_range_K (hPQel n).2.2)⟩
  obtain ⟨PQi, hPQiS, ψ, hψ, hlim⟩ := hS.tendsto_subseq hmemS
  have hepi : Tendsto (fun n => o1cfgEpi (y (φ (ψ n))).A) atTop (𝓝 (o1cfgEpi yinf.A)) :=
    hconv.1.comp (hφ.comp hψ).tendsto_atTop
  -- the arm class passes to the limit along the subsequence
  have harm : ∀ {ck : ℕ → S17.ArmCode (Space d)} {c : S17.ArmCode (Space d)}, Tendsto ck atTop (𝓝 c) →
      (∀ n, T18PDc3bArm (fun x z => (y (φ (ψ n))).A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z))
        θ.A0 θ.A1 (ck n)) →
      T18PDc3bArm (fun x z => yinf.A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1 c := by
    intro ck c hc hall
    have hfr : ∃ᶠ n in atTop, T18PDc3bArm
        (fun x z => (y (φ (ψ n))).A.toExtMetric.weightedDistOn (fun _ => 1) θ.K (x, z)) θ.A0 θ.A1 (ck n) :=
      (Eventually.of_forall hall).frequently
    have hpt : ∀ u : unitInterval, Tendsto (fun k => (ck k).1 u) atTop (𝓝 (c.1 u)) := fun u =>
      ((continuous_eval_const u).tendsto c.1).comp ((continuous_fst.tendsto c).comp hc)
    refine ⟨hA0.mem_of_frequently_of_tendsto (hfr.mono fun _ hk => hk.1) (hpt 0),
      hA1.mem_of_frequently_of_tendsto (hfr.mono fun _ hk => hk.2.1) (hpt 1), ?_⟩
    refine o1pers_armSpeed_closed_joint hepi hK (Pk := fun k => IccExtend zero_le_one (ck k).1)
      (fun s _ => ?_) ?_ (hfr.mono fun _ hk => hk.2.2)
    · simp only [IccExtend_apply]
      exact hpt _
    · exact (continuous_real_toNNReal.tendsto c.2).comp ((continuous_snd.tendsto c).comp hc)
  have hlim1 : Tendsto (fun n => (PQ (ψ n)).1) atTop (𝓝 PQi.1) := (continuous_fst.tendsto _).comp hlim
  have hlim2 : Tendsto (fun n => (PQ (ψ n)).2) atTop (𝓝 PQi.2) := (continuous_snd.tendsto _).comp hlim
  have helig : PQi ∈ o1cfgEligible yinf.A θ :=
    ⟨hPQiS.1, harm hlim1 fun n => (hPQel (ψ n)).2.1,
      harm ((t18d1r4r_continuous_rev.tendsto PQi.2).comp hlim2) fun n => (hPQel (ψ n)).2.2⟩
  obtain ⟨h1, h2⟩ := hcov PQi helig
  have e1 : ∀ᶠ n in atTop, (PQ (ψ n)).1.1 0 ∈ Hole :=
    (((continuous_eval_const (0 : unitInterval)).tendsto PQi.1.1).comp
      ((continuous_fst.tendsto _).comp hlim1)).eventually_mem (hHole.mem_nhds h1)
  have e2 : ∀ᶠ n in atTop, (PQ (ψ n)).2.1 1 ∈ Hole :=
    (((continuous_eval_const (1 : unitInterval)).tendsto PQi.2.1).comp
      ((continuous_fst.tendsto _).comp hlim2)).eventually_mem (hHole.mem_nhds h2)
  obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
  exact hPQbad (ψ n) ⟨hn1, hn2⟩

/-! ## §5. Insertion persistence -/

/-- **Insertion persistence (Lemma 13.23 with Lemma 13.25's insertion transfer), general form.** Along a convergent
sequence of configurations whose late members are in the coded regularity set `o1persRegASc` (length metric `B`,
bounded balls, comparability `(cs, Cs)`, connectors at the annuli with bit `true`) and whose limit is in a set
`Reg ⊆ o1persReg` (bounded balls, rational density), Lemma 13.23's persistable insertion datum of the limit
(`o1insPLim`) gives the insertion clause of `Valid` for every late approximant and its own eligible contacts. -/
theorem o1insP_holds_gen {A : Type} (inner outer : A → RationalCube d) (work : A → Set (Space d))
    (code : A → ℕ) (C0 : ℝ≥0) (cs Cs : ℝ)
    (hband : ∀ a, S11.B_band (inner a) (outer a) ⊆ work a)
    (hIO : ∀ a, closure (inner a).openSet ⊆ (outer a).openSet)
    (Reg : ℤ → ℝ → Set (O1Cfg d)) (hReg : ∀ σ β, Reg σ β ⊆ o1persReg) :
    O1PersN47InsInput (o1persRegASc inner outer work code C0 cs Cs) Reg
      (o1insPLim inner outer work code C0 Cs) := by
  classical
  intro σ β y yinf hconv hreg hRegT cert θ hX
  obtain ⟨X⟩ := hX
  obtain ⟨-, hRegB, hRegD⟩ := hReg σ β hRegT
  obtain ⟨N, hN⟩ := eventually_atTop.mp hreg
  have hreg' : ∀ k, y (k + N) ∈ o1persRegASc inner outer work code C0 cs Cs := fun k => hN (k + N) (by omega)
  have hconv' := o1persN47_conv_shift hconv N
  refine o1persN47_unshift N ?_
  have hval : Continuous yinf.B.toExtMetric.val :=
    yinf.B.continuous_val_of_bounded_balls (o1persN47_balls hRegB)
  have hquant := o1pers_quantInput hconv'.2.1 hconv'.2.2.2.1 (fun k => (hreg' k).1)
    (fun k x => o1persN47_balls (hreg' k).2.2.1 x) (o1persN47_balls hRegB) (o1persN47_dens hRegD)
  have hHO : (range fun j' => HigherDimLFPP.ratPt (X.pc j').q) ⊆ X.O := by
    rintro _ ⟨j', rfl⟩
    exact o1insP_hole_O (X.pc j') hIO (X.pc j').anchor_mem_hole
  -- the charts persist
  have hgate : ∀ᶠ k in atTop, ∀ j, GateAccessProperty (y (k + N)).B.toExtMetric
      (obox (X.pc j).c (X.pc j).ρ) (X.pc j).hole
      (closedGateAccessSet (y (k + N)).B.toExtMetric X.O (X.pc j).loc
        (range fun j' => HigherDimLFPP.ratPt (X.pc j').q) X.δ₀) X.T :=
    Filter.eventually_all.mpr fun j => o1pers_pointChart_persist (X.pc j) hval hquant X.O_open
      (fun k a => (y (k + N)).bit (code a) = true) (fun k => (hreg' k).2.2.2.2)
      (o1pers_bits_eventually hconv' (fun i => code ((X.pc j).ann i)) fun i => (X.pc j).succ i) hband hIO
      X.T_nonneg subset_rfl subset_rfl (mem_range_self j) hHO
  -- the anchor routes and the tree routes are recovered
  have hroutes := o1pers_routes_finite (En := fun k => (y (k + N)).B.toExtMetric) hval hquant
    (fun j => (X.pc j).q) X.port X.R X.R_open (fun j => ENNReal.ofReal (X.Lr j)) X.route
  have htrees := o1pers_routes_finite (En := fun k => (y (k + N)).B.toExtMetric) hval hquant
    (ι := Fin X.n × Fin X.n) (fun jj => X.port jj.1) (fun jj => X.port jj.2) (fun _ => X.Otree)
    (fun _ => X.Otree_open) (fun _ => ENNReal.ofReal cert.LT) (fun jj => X.tree jj.1 jj.2)
  -- the contacts are covered
  have hcov := o1insP_cover hconv' X.K_compact X.A0_closed X.A1_closed X.El_compact
    (isOpen_iUnion fun j => (X.pc j).isOpen_hole) X.cover
  filter_upwards [hgate, hroutes, htrees, hcov] with k hg hr ht hc
  intro x y' hxy'
  obtain ⟨PQ, hPQ, hxy⟩ := hxy'
  have hx : x = PQ.1.1 0 := (congrArg Prod.fst hxy).symm
  have hy : y' = PQ.2.1 1 := (congrArg Prod.snd hxy).symm
  subst hx hy
  have hcomp := (hreg' k).2.2.2.1
  have hCs : 0 ≤ Cs := hcomp.lower_pos.le.trans hcomp.constants_le
  obtain ⟨j1, γ1, h1f, h1w, h1U⟩ := o1insP_side X hIO hCs hcomp.upper hg hr hPQ.1 (Or.inl rfl)
    (o1insP_speed hPQ.2.1) (hc PQ hPQ).1
  obtain ⟨j2, γ2, h2f, h2w, h2U⟩ := o1insP_side X hIO hCs hcomp.upper hg hr hPQ.1 (Or.inr rfl)
    (o1insP_speed hPQ.2.2) (by rw [o1insP_rev_zero]; exact (hc PQ hPQ).2)
  obtain ⟨tr, htrO, htrlen⟩ := ht (j1, j2)
  refine ⟨_, _, γ1, γ2.cast (by rw [o1insP_rev_zero]) rfl, tr, h1f, h2f, htrlen, h1w, h2w,
    fun t => (X.Otree_sub (htrO t)).1, h1U, h2U, fun t => (X.Otree_sub (htrO t)).2⟩

/-- **`O1PersN47InsInput` on the assembly's sets** (`o1pers2B_persist`'s input with the insertion datum
`o1insPLim`): the cube menu `m` with the doubled cubes, the working sets `o1Work`, the identity code, the
approximants' set `o1persRegAS …` and the limit's set `o1persReg ∩ o1pers2RegC …`. -/
theorem o1insP_holds (p : Parameters) (K₀ : T18C7Consts) (c₁ cs Cs : ℝ) (N : ℕ) (m : ℕ → RationalCube p.d)
    (C0 : ℝ≥0) :
    O1PersN47InsInput (o1persRegAS m (o1persMenuOuter m) (o1persMenuWork m) C0 cs Cs)
      (fun _ _ => o1persReg ∩ o1pers2RegC p K₀ c₁ cs Cs N m C0)
      (o1insPLim m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 Cs) :=
  o1insP_holds_gen m (o1persMenuOuter m) (o1persMenuWork m) (fun i => i) C0 cs Cs (o1persN47_menu_band m)
    (o1persN47_menu_IO m) _ fun _ _ => inter_subset_left

end PositiveQMetric

#print axioms PositiveQMetric.o1insP_hole_obox
#print axioms PositiveQMetric.o1insP_hole_O
#print axioms PositiveQMetric.o1insP_δ₀_pos
#print axioms PositiveQMetric.o1insP_rev_zero
#print axioms PositiveQMetric.o1insP_ext_zero
#print axioms PositiveQMetric.o1insP_range_K
#print axioms PositiveQMetric.o1insP_range_rev
#print axioms PositiveQMetric.o1insP_exit
#print axioms PositiveQMetric.o1insP_side
#print axioms PositiveQMetric.o1insP_speed
#print axioms PositiveQMetric.o1insP_cover
#print axioms PositiveQMetric.o1insP_holds_gen
#print axioms PositiveQMetric.o1insP_holds
