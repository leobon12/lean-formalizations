import PositiveQMetric.S18.AssemblyLedgerWindows
import PositiveQMetric.S18.AssemblyLedgerLabelData
import PositiveQMetric.S18.AssemblyLowerDrop
import PositiveQMetric.S18.AssemblySurvivorLabelCore
import PositiveQMetric.S18.AssemblySceneRecord

/-!
# The ledger side's label data without the hybrid-cost clause

`S18LedgerLabelCore` is `S18LedgerLabelData` with its clause `hhyb` (the per-output
`S18HybridLedgerData` for every choice of active labels and shortcuts) replaced by:
- the profile sums `F_Z = Σ_{i∈Z} f_i` and the unit at the shifted fields (`u(h + F_Z) = S`);
- the restoration windows `[ra Z i, rb Z i]` of the common path: every visit of the insertion
  region `s18CBall (z i) (wm rad i)` lies in the window, its endpoints are in that region and
  outside S17's working region `W i`, windows of one output are disjoint;
- S17's data per label: the positive support inside `W i`, the weight bound on the window
  (`wS ≤ W₀`, `W₀ (rb − ra) ≤ A`), the other labels' activity regions inside `Oth`, the buffers
  (inside the insertion region and `K`, `f_i ≤ 0` there) and S17's hybrid obligation.

`S18LedgerLabelCore.data` rebuilds `S18LedgerLabelData` at a realization where `D` and `E` are good
(`s18GoodField`), `E ≤ Cl·D`, the selector returns constrained geodesics, and every output of the
family is in its full output event (whose drop and near-maximal clauses give the lower bound,
`i11_hlower_of_fullEvent2`). The weight separation, nesting, window codes, their continuity and
admissibility and the endpoint costs are derived (`s18_hybridLedgerData_windows`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The ledger side's label data proper at one realization.** -/
structure S18LedgerLabelCore (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (R : ℝ)
    (x y : cappedConstraint (0 : Space p.d) R)
    (h : Distribution p.d) {α : Type*} [DecidableEq α] (U : α → Set (Space p.d))
    (f : α → Space p.d → ℝ) (labels : Finset α) (fam : Finset (Finset α))
    (u : Distribution p.d → ℝ) (bA : ℝ) (n : ℕ) (q δ Cl c₁ Arest bl H₀ : ℝ)
    (Fof : Finset α → C(Space p.d, ℝ)) (c : ℝ → ℝ) where
  hfin : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤
  z : α → Space p.d
  rad : α → ℝ
  m : α → ℝ
  gm : ℝ
  wm : ℝ
  hgm : 2 ≤ gm
  hgw : gm ≤ wm
  hrad : ∀ i ∈ labels, 0 < rad i
  hcolor : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → wm * (rad i + rad j) < cubicalRadius (z i - z j)
  hUsub : ∀ j ∈ labels, U j ⊆ s18CBall (z j) (wm * rad j)
  hlo : ∀ i ∈ labels, R / 4 + wm * rad i ≤ cubicalRadius (z i - 0)
  hhi : ∀ i ∈ labels, cubicalRadius (z i - 0) + wm * rad i ≤ 4 * R
  hposf : ∀ i ∈ labels, ∀ w, 0 < f i w → cubicalRadius (w - z i) < rad i / 2
  hyfar : ∀ i ∈ labels, 3 * rad i ≤ cubicalRadius ((y : Space p.d) - z i)
  hlow : ∀ i ∈ labels, MiddleShellLowerCrossing (D h).toExtMetric (z i) (rad i) (m i)
  charge : ℝ
  M : ℝ
  S : ℝ
  hq : 0 < q
  hS : 0 < S
  hcharge : 0 < charge
  hm : ∀ i ∈ labels, charge * q * S ≤ m i
  hM0 : 0 ≤ M
  hcap : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
    ENNReal.ofReal (M * S)
  hH₀ : M / charge ≤ H₀
  hbS : bl * q * S ≤ bA * u h
  -- the outputs' profile sums and units
  hfamL : ∀ Z ∈ fam, Z ⊆ labels
  hFof : ∀ Z ∈ fam, ∀ w, Fof Z w = ∑ i ∈ Z, f i w
  huF : ∀ Z ∈ fam, i11RawUnit p c R 0 (addFun h (Fof Z)) = S
  -- restoration windows
  ra : Finset α → α → ℝ
  rb : Finset α → α → ℝ
  hrab : ∀ Z ∈ fam, ∀ i ∈ Z, ra Z i < rb Z i
  hsubZ : ∀ Z ∈ fam, ∀ i ∈ Z, 0 ≤ ra Z i ∧
    rb Z i ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h
  hdisjZZ : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' →
    Disjoint (Icc (ra Z i) (rb Z i)) (Icc (ra Z i') (rb Z i'))
  hra : ∀ Z ∈ fam, ∀ i ∈ Z, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h
    (ra Z i) ∈ s18CBall (z i) (wm * rad i)
  hrb : ∀ Z ∈ fam, ∀ i ∈ Z, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h
    (rb Z i) ∈ s18CBall (z i) (wm * rad i)
  hout : ∀ Z ∈ fam, ∀ i ∈ Z,
    ∀ τ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈
      s18CBall (z i) (wm * rad i) → τ ∈ Icc (ra Z i) (rb Z i)
  -- S17's data
  wS : α → Space p.d → ℝ
  B : α → Set (Space p.d)
  W : α → Set (Space p.d)
  Bt : α → Set (Space p.d)
  U' : α → Set (Space p.d)
  A : α → ℝ
  b' : α → ℝ
  c1' : α → ℝ
  W₀ : α → ℝ
  hposW : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ W i
  hendW : ∀ Z ∈ fam, ∀ i ∈ Z,
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h (ra Z i) ∉ W i ∧
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h (rb Z i) ∉ W i
  hW₀ : ∀ i ∈ labels, 0 ≤ W₀ i
  hwS : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ τ ∈ Icc (ra Z i) (rb Z i),
    wS i (s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ) ≤ W₀ i
  hAw : ∀ Z ∈ fam, ∀ i ∈ Z, W₀ i * (rb Z i - ra Z i) ≤ A i
  Oth : Finset α → α → Set (Space p.d)
  hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ labels \ Z, U j ⊆ Oth Z i
  buffers : α → ℕ → Set (Space p.d)
  hbufK : ∀ i ∈ labels, ∀ k, buffers i k ⊆ cappedConstraint (0 : Space p.d) R
  hbufB : ∀ i ∈ labels, ∀ k, buffers i k ⊆ s18CBall (z i) (wm * rad i)
  hbuff : ∀ i ∈ labels, ∀ k, ∀ w ∈ buffers i k, f i w ≤ 0
  rI : α → ℝ≥0∞
  hobl : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (k : ℕ) (cd : S17.FiniteHybridCode (Space p.d) k),
    (h, cd) ∈ S17.localHybridDomain D E (wS i) (B i) (W i) (Bt i) (A i) (fun _ => Oth Z i) →
    (h, cd) ∈ S17.localHybridObligation D E (wS i) (U' i) (b' i) (c1' i) (f i) (buffers i) (rI i)
      (ENNReal.ofReal (2 * Arest * q * S))

/-- The shifted field's metric at a good field: `D_{h+F} = D_h^{e^{ξF}}`. -/
theorem s18_shiftField_eq_weighted (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) :
    (D (addFun h F)).toExtMetric =
      (D h).toExtMetric.weighted (fun z => Real.exp (p.ξ.1 * F z))
        ((Real.continuous_exp.comp (continuous_const.mul F.continuous)).comp hg.2.2)
        (fun _ => Real.exp_pos _) := by
  ext ⟨x, y⟩
  rw [ExtMetric.weighted_apply]
  change D (addFun h F) (x, y) = _
  rw [hg.1 F x y]

/-- The positive support of `f_i` lies in the insertion region. -/
theorem S18LedgerLabelCore.hposB {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCore p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c) :
    ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ s18CBall (L.z i) (L.wm * L.rad i) := by
  intro i hi w hw
  have h1 := L.hposf i hi w hw
  have h2 := L.hrad i hi
  have h3 : (2 : ℝ) ≤ L.wm := L.hgm.trans L.hgw
  show cubicalRadius (w - L.z i) ≤ L.wm * L.rad i
  nlinarith

open Classical in
/-- **The ledger label data from the core** at a good realization. -/
theorem S18LedgerLabelCore.data {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCore p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
    (hgD : h ∈ s18GoodField p D) (hgE : h ∈ s18GoodField p E)
    (hcomp : ∀ a a', (E h).toExtMetric (a, a') ≤ ENNReal.ofReal Cl * (D h).toExtMetric (a, a'))
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    (hCl : 0 ≤ Cl) (hc₁ : 0 ≤ c₁) (hArest : 0 ≤ Arest) (hδ : 0 ≤ δ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hcR : 0 ≤ c R)
    (hfamEv : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11FullOutputEvent2 p D E Sel f U Z (Fof Z)
      (cappedConstraint (0 : Space p.d) R) x y c R θ bA c₁ n Cl δ) :
    Nonempty (S18LedgerLabelData p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀) := by
  have hK : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  have hpin := s18_pin_eq p D hgD
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p D Sel hK x y hxy hSelRel h (Real.exp_pos _) hpin L.hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγ
  set Lc : ℝ := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h with hLdef
  have hLL' : (L' : ℝ) = Lc := by
    rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < Lc := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / Lc) := fun _ => rfl
  obtain ⟨-, hPK, hunit, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D h).toExtMetric x y γ hγc hγK hγ0 hγ1 hLL' hL
      hspeed hIL P hPγ
  have hγcont : Continuous γ := (ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous
  have hPc : Continuous P := hγcont.comp (continuous_id.div_const Lc)
  have hLint : (D h).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) = ENNReal.ofReal Lc := by
    rw [hLdef, s18CommonLength, ENNReal.ofReal_toReal L.hfin.ne]
  have hbudget : 0 ≤ 2 * Arest * q * L.S := by
    have := L.hq.le; have := L.hS.le; positivity
  -- the near-maximal lower bound at every output
  have hlower : ∀ Z ∈ fam, ENNReal.ofReal (Cl * Lc - δ * L.S) ≤
      (E h).toExtMetric.weightedDistOn (fun w => Real.exp (p.ξ.1 * Fof Z w)) (cappedConstraint (0 : Space p.d) R) (P 0, P Lc) := by
    intro Z hZ
    have hθu : 0 ≤ θ * i11RawUnit p c R 0 (addFun h (Fof Z)) :=
      mul_nonneg hθ (mul_nonneg hcR (Real.exp_pos _).le)
    have h1 := i11_hlower_of_fullEvent2 p D E h Sel f U Z (Fof Z) (cappedConstraint (0 : Space p.d) R) x y c R θ bA c₁ n hCl
      (mul_nonneg hδ L.hS.le) (hfamEv Z hZ) hθu _ (s18_shiftField_eq_weighted p E hgE (Fof Z))
      (L.huF Z hZ) hLint
    rw [hP0, hPL]
    exact h1
  refine ⟨{
    hfin := L.hfin
    z := L.z
    rad := L.rad
    m := L.m
    gm := L.gm
    wm := L.wm
    hgm := L.hgm
    hgw := L.hgw
    hrad := L.hrad
    hcolor := L.hcolor
    hUsub := L.hUsub
    hlo := L.hlo
    hhi := L.hhi
    hposf := L.hposf
    hyfar := L.hyfar
    hlow := L.hlow
    charge := L.charge
    M := L.M
    S := L.S
    hq := L.hq
    hS := L.hS
    hcharge := L.hcharge
    hm := L.hm
    hM0 := L.hM0
    hcap := L.hcap
    hH₀ := L.hH₀
    hbS := L.hbS
    hhyb := ?_ }⟩
  intro activeOf sa sb hactZ hbd hsdisj
  have hActL : ∀ j ∈ fam.biUnion activeOf, j ∈ labels := by
    intro j hj
    obtain ⟨Z, hZ, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact L.hfamL Z hZ ((hactZ Z hZ).1 hjZ)
  exact s18_hybridLedgerData_windows D E h hgE.2.2 (cappedConstraint (0 : Space p.d) R) labels fam L.hfamL hCl hc₁ hbudget
    (p.ξ.2.le) hcomp P hPc hunit hPK activeOf (fun Z hZ => (hactZ Z hZ).1) sa sb U
    (fun j hj => (hbd j hj).2.1) (fun j hj => (hbd j hj).2.2.2.2.1)
    (fun j hj => (hbd j hj).2.2.2.2.2) hsdisj
    (fun j hj => ⟨(hbd j hj).1, (hbd j hj).2.2.1⟩)
    (fun j hj => (L.hUsub j (hActL j hj)).trans
      (s18CBall_subset_capped (L.hlo j (hActL j hj)) (L.hhi j (hActL j hj))))
    L.z L.rad L.wm L.hcolor L.hUsub f L.hposB (fun Z w => Fof Z w) L.hFof L.ra L.rb L.hrab L.hsubZ
    L.hdisjZZ L.hra L.hrb L.hout L.wS L.B L.W L.Bt L.U' L.A L.b' L.c1' L.W₀ L.hposW L.hendW L.hW₀
    L.hwS L.hAw L.Oth
    (fun Z hZ i hi j hj => L.hOth Z hZ i hi j (Finset.mem_sdiff.mpr
      ⟨hActL j (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2⟩))
    L.buffers L.hbufK L.hbufB L.hbuff L.rI L.hobl hlower

end PositiveQMetric

#print axioms PositiveQMetric.s18_shiftField_eq_weighted
#print axioms PositiveQMetric.S18LedgerLabelCore.data
