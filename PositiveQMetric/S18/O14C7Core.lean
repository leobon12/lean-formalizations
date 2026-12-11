import PositiveQMetric.S18.O14C7Hybrid
import PositiveQMetric.S18.AssemblyLedgerLabelCoreWV

/-!
# O14C7, part 2: the ledger cores with restoration at the evaluated field (QAUDIT-9 §K″2, item 6b)

QAUDIT-9 §L1 (ruling Q65): `S18LedgerLabelCoreWV.hobl` becomes `localHybridObligationB` with restoration
in `E (addFun h (Fof Z))`, the base field of the counted output `Z` (O6C7r's `S18HoblC7r`, produced by
`s18HoblC7r_of_certs`). The chain after it is copied with that field:

* `S18LedgerLabelCoreVC7` (`S18LedgerLabelCoreV`) and `S18LedgerLabelCoreVC7.data`: the same
  `S18LedgerLabelData` (hence `I11LedgerInputs`) as the original; the hybrid data come from
  `o14c7_hybridLedgerData_windowsV` with `Er Z := fun g => E (addFun g (Fof Z))`, whose endpoint-cost
  input `hEr` is the identity `E (h + F_Z) = (E h)^{e^{ξ F_Z}}` at the good field `h`
  (`s18_shiftField_eq_weighted`) read through `ExtMetric.internal_weighted`;
* `S18LedgerLabelCoreWVC7` (`S18LedgerLabelCoreWV`), `.core`, `.toCoreV` (verbatim proofs), and the
  consumers `.labelData`, `.inputs`.

**`hbuff`.** Kept as a field in both structures (QAUDIT-9 §L1: "hbuff stays for the retained pieces").
Checked here: in the original chain `hbuff` is used exactly once, in `s18_hybridLedgerData_windowsV`'s
endpoint-cost step `hcostT` (`AssemblyLedgerWindowsV.lean:166–175`, with `hbufB`, to get
`e^{ξ F_Z} ≤ 1` on label `i`'s buffers so that the target-weighted distance is at most the restoration
cost in `E h`); `AssemblyLedgerBuild` never uses it, and the retained pieces' weight bound (`hweight`,
`hwU`) comes from `hposW`/`hposf`/`hcolor` (`hUoff`, `hinwin`), not from `hbuff`. With restoration in
`E (h + F_Z)` that step is the identity, so in the C7 chain `hbuff` (and `hbufB`) is carried but unused.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The ledger label core with windows of the working regions, C7** (`S18LedgerLabelCoreV` with
`hobl` retyped per QAUDIT-9 §L1: restoration in `E (h + F_Z)`, `S18HoblC7r`; every other field
verbatim, `hbuff` kept). -/
structure S18LedgerLabelCoreVC7 (p : Parameters) (D E : Rule p)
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
  wS : α → Space p.d → ℝ
  B : α → Set (Space p.d)
  W : α → Set (Space p.d)
  hWsub : ∀ i ∈ labels, W i ⊆ s18CBall (z i) (wm * rad i)
  Bt : α → Set (Space p.d)
  U' : α → Set (Space p.d)
  A : α → ℝ
  b' : α → ℝ
  c1' : α → ℝ
  W₀ : α → ℝ
  hposW : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ W i
  hra : ∀ Z ∈ fam, ∀ i ∈ Z, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h
    (ra Z i) ∈ closure (W i)
  hrb : ∀ Z ∈ fam, ∀ i ∈ Z, s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h
    (rb Z i) ∈ closure (W i)
  hout : ∀ Z ∈ fam, ∀ i ∈ Z,
    ∀ τ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ ∈
      closure (W i) → τ ∈ Icc (ra Z i) (rb Z i)
  -- S17's data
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
  -- QAUDIT-9 §L1 / §K″2 item 6b: both restorations in `E (h + F_Z)`, the base field of output `Z`
  hobl : S18HoblC7r p D E h fam Fof wS B W Bt U' A b' c1' f buffers Oth rI Arest q S

open Classical in
/-- **The ledger label data from the C7 core** at a good realization (`S18LedgerLabelCoreV.data`
with the restorations in `E (h + F_Z)`): the endpoint-cost step reads the restoration metric as
`(E h)^{e^{ξ F_Z}}` (`s18_shiftField_eq_weighted`, `ExtMetric.internal_weighted`), so the buffer
sign `hbuff` is not used. -/
theorem S18LedgerLabelCoreVC7.data {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreVC7 p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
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
  -- §L1: the restoration metric of output `Z` is `(E h)^{e^{ξ F_Z}}`; its intrinsic buffer distance
  -- is the target-weighted distance in the buffer
  have hEr : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ k x y, x ∈ L.buffers i k → y ∈ L.buffers i k →
      (E h).toExtMetric.weightedDistOn (fun x => Real.exp (p.ξ.1 * Fof Z x)) (L.buffers i k)
          (x, y) ≤
        S17.restorationEndpointCost (E (addFun h (Fof Z))).toExtMetric (L.buffers i k) x y := by
    intro Z _ i _ k x y hx hy
    have hint := ExtMetric.internal_weighted (E h).toExtMetric
      (fun z => Real.exp (p.ξ.1 * Fof Z z))
      ((Real.continuous_exp.comp (continuous_const.mul (Fof Z).continuous)).comp hgE.2.2)
      (fun _ => Real.exp_pos _) (L.buffers i k) ⟨x, hx⟩ ⟨y, hy⟩
    rw [s18_shiftField_eq_weighted p E hgE (Fof Z)]
    exact le_of_eq hint.symm
  have hActL : ∀ j ∈ fam.biUnion activeOf, j ∈ labels := by
    intro j hj
    obtain ⟨Z, hZ, hjZ⟩ := Finset.mem_biUnion.mp hj
    exact L.hfamL Z hZ ((hactZ Z hZ).1 hjZ)
  exact o14c7_hybridLedgerData_windowsV D E h hgE.2.2 (cappedConstraint (0 : Space p.d) R) labels fam L.hfamL hCl hc₁ hbudget
    (p.ξ.2.le) hcomp P hPc hunit hPK activeOf (fun Z hZ => (hactZ Z hZ).1) sa sb U
    (fun j hj => (hbd j hj).2.1) (fun j hj => (hbd j hj).2.2.2.2.1)
    (fun j hj => (hbd j hj).2.2.2.2.2) hsdisj
    (fun j hj => ⟨(hbd j hj).1, (hbd j hj).2.2.1⟩)
    (fun j hj => (L.hUsub j (hActL j hj)).trans
      (s18CBall_subset_capped (L.hlo j (hActL j hj)) (L.hhi j (hActL j hj))))
    L.z L.rad L.wm L.hcolor L.hUsub f (fun i => closure (L.W i))
    (fun i hi => closure_minimal (L.hWsub i hi) (isClosed_s18CBall _ _))
    (fun i hi w hw => subset_closure (L.hposW i hi w hw)) (fun Z w => Fof Z w) L.hFof L.ra L.rb L.hrab L.hsubZ
    L.hdisjZZ L.hra L.hrb L.hout L.wS L.B L.W L.Bt L.U' L.A L.b' L.c1' L.W₀ L.hposW L.hendW L.hW₀
    L.hwS L.hAw L.Oth
    (fun Z hZ i hi j hj => L.hOth Z hZ i hi j (Finset.mem_sdiff.mpr
      ⟨hActL j (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2⟩))
    L.buffers L.hbufK (fun Z g => (E (addFun g (Fof Z))).toExtMetric) hEr L.rI L.hobl hlower

/-- **The ledger side's label data with constructed working-region windows, C7**
(`S18LedgerLabelCoreWV` with `hobl` retyped per QAUDIT-9 §L1 / §K″2 item 6b: `localHybridObligationB`
with both restorations in `E (addFun h (Fof Z))`, i.e. `S18HoblC7r`; every other field verbatim, `hbuff`
kept). -/
structure S18LedgerLabelCoreWVC7 (p : Parameters) (D E : Rule p)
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
  wS : α → Space p.d → ℝ
  B : α → Set (Space p.d)
  W : α → Set (Space p.d)
  hWsub : ∀ i ∈ labels, W i ⊆ s18CBall (z i) (wm * rad i)
  Bt : α → Set (Space p.d)
  U' : α → Set (Space p.d)
  A : α → ℝ
  b' : α → ℝ
  c1' : α → ℝ
  W₀ : α → ℝ
  hposW : ∀ i ∈ labels, ∀ w, 0 < f i w → w ∈ W i
  hW₀ : ∀ i ∈ labels, 0 ≤ W₀ i
  Oth : Finset α → α → Set (Space p.d)
  hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ j ∈ labels \ Z, U j ⊆ Oth Z i
  buffers : α → ℕ → Set (Space p.d)
  hbufK : ∀ i ∈ labels, ∀ k, buffers i k ⊆ cappedConstraint (0 : Space p.d) R
  hbufB : ∀ i ∈ labels, ∀ k, buffers i k ⊆ s18CBall (z i) (wm * rad i)
  hbuff : ∀ i ∈ labels, ∀ k, ∀ w ∈ buffers i k, f i w ≤ 0
  rI : α → ℝ≥0∞
  -- QAUDIT-9 §L1 / §K″2 item 6b: both restorations in `E (h + F_Z)`, the base field of output `Z`
  hobl : S18HoblC7r p D E h fam Fof wS B W Bt U' A b' c1' f buffers Oth rI Arest q S
  -- constructed windows: S17's open working regions, endpoints, non-interleaving and spans
  hWopen : ∀ i ∈ labels, IsOpen (W i)
  hxW : ∀ i ∈ labels, (x : Space p.d) ∉ W i
  hyW : ∀ i ∈ labels, (y : Space p.d) ∉ W i
  hinter : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ,
    τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h) → τ₃ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h) → τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ₁ ∈ closure (W i) →
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ₂ ∈ closure (W i') →
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ₃ ∈ closure (W i) → False
  hwSb : ∀ i ∈ labels, ∀ w, wS i w ≤ W₀ i
  Λw : α → ℝ
  hspanB : ∀ i ∈ labels, ∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h), ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h),
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ₁ ∈ closure (W i) →
    s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h τ₂ ∈ closure (W i) → τ₂ - τ₁ ≤ Λw i
  hAΛ : ∀ i ∈ labels, W₀ i * Λw i ≤ A i

open Classical in
/-- **The ledger core with windows of the working regions, constructed**: first and last visits of
`closure (W i)` along the common path (`s18_firstLast_window`), disjoint by non-interleaving,
admissible by the span bound (C7 copy of `S18LedgerLabelCoreWV.core`). -/
theorem S18LedgerLabelCoreWVC7.core {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreWVC7 p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
    (hLpos : 0 < s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h)
    (hP0 : s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h 0 = x)
    (hPL : s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h) = y)
    (hfamV : ∀ Z ∈ fam, addFun h (Fof Z) ∈ s18VisitEvent Sel f Z (Fof Z)) :
    Nonempty (S18LedgerLabelCoreVC7 p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c) := by
  set Lc : ℝ := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h with hLc
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h with hPdef
  have hPc : ContinuousOn P (Icc 0 Lc) :=
    ((ContinuousMap.IccExtendCM (Sel (s18Pin h))).continuous.comp
      (continuous_id.div_const _)).continuousOn
  have hvis := s18_common_visits Sel f Fof h fam hfamV
  have hwin : ∀ i, ∃ ra rb : ℝ, (∃ τv ∈ Icc 0 Lc, P τv ∈ L.W i) → i ∈ labels →
      ra < rb ∧ 0 ≤ ra ∧ rb ≤ Lc ∧ P ra ∈ closure (L.W i) ∧
      P rb ∈ closure (L.W i) ∧ P ra ∉ L.W i ∧ P rb ∉ L.W i ∧
      ∀ τ ∈ Icc 0 Lc, P τ ∈ closure (L.W i) → τ ∈ Icc ra rb := by
    intro i
    by_cases hv : ∃ τv ∈ Icc 0 Lc, P τv ∈ L.W i
    · by_cases hi : i ∈ labels
      · obtain ⟨τv, hτv, hPv⟩ := hv
        have h0 : P 0 ∉ L.W i := by rw [hP0]; exact L.hxW i hi
        have hL : P Lc ∉ L.W i := by rw [hPL]; exact L.hyW i hi
        obtain ⟨ra, rb, h1⟩ := s18_firstLast_window P hPc _ _ isClosed_closure
          (L.hWopen i hi) subset_closure h0 hL hτv hPv
        exact ⟨ra, rb, fun _ _ => h1⟩
      · exact ⟨0, 0, fun _ h' => absurd h' hi⟩
    · exact ⟨0, 0, fun h' => absurd h' hv⟩
  choose ra rb hrab using hwin
  have hvisW : ∀ Z ∈ fam, ∀ i ∈ Z, ∃ τv ∈ Icc 0 Lc, P τv ∈ L.W i := by
    intro Z hZ i hi
    obtain ⟨t, ht⟩ := hvis Z hZ i hi
    refine ⟨Lc * (t : ℝ), ⟨mul_nonneg hLpos.le t.2.1, by nlinarith [t.2.2]⟩, ?_⟩
    have hPt : P (Lc * (t : ℝ)) = Sel (s18Pin h) t := by
      simp only [hPdef, s18CommonUnitPath]
      rw [← hLc]
      have : Lc * (t : ℝ) / Lc = t := by field_simp
      rw [this, Set.IccExtend_val]
    rw [hPt]
    exact L.hposW i (L.hfamL Z hZ hi) _ ht
  have hW := fun Z (hZ : Z ∈ fam) i (hi : i ∈ Z) => hrab i (hvisW Z hZ i hi) (L.hfamL Z hZ hi)
  exact ⟨{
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
    hfamL := L.hfamL
    hFof := L.hFof
    huF := L.huF
    wS := L.wS
    B := L.B
    W := L.W
    hWsub := L.hWsub
    Bt := L.Bt
    U' := L.U'
    A := L.A
    b' := L.b'
    c1' := L.c1'
    W₀ := L.W₀
    hposW := L.hposW
    hW₀ := L.hW₀
    Oth := L.Oth
    hOth := L.hOth
    buffers := L.buffers
    hbufK := L.hbufK
    hbufB := L.hbufB
    hbuff := L.hbuff
    rI := L.rI
    hobl := L.hobl
    ra := fun _ i => ra i
    rb := fun _ i => rb i
    hrab := fun Z hZ i hi => (hW Z hZ i hi).1
    hsubZ := fun Z hZ i hi => ⟨(hW Z hZ i hi).2.1, (hW Z hZ i hi).2.2.1⟩
    hdisjZZ := fun Z hZ i hi i' hi' hii' => s18_windows_disjoint P _ _ (hW Z hZ i hi).2.1
      (hW Z hZ i hi).2.2.1 (hW Z hZ i' hi').2.1 (hW Z hZ i' hi').2.2.1 (hW Z hZ i hi).2.2.2.1
      (hW Z hZ i hi).2.2.2.2.1 (hW Z hZ i' hi').2.2.2.1 (hW Z hZ i' hi').2.2.2.2.1
      (L.hinter Z hZ i hi i' hi' hii') (L.hinter Z hZ i' hi' i hi (Ne.symm hii'))
    hra := fun Z hZ i hi => (hW Z hZ i hi).2.2.2.1
    hrb := fun Z hZ i hi => (hW Z hZ i hi).2.2.2.2.1
    hout := fun Z hZ i hi => (hW Z hZ i hi).2.2.2.2.2.2.2
    hendW := fun Z hZ i hi => ⟨(hW Z hZ i hi).2.2.2.2.2.1, (hW Z hZ i hi).2.2.2.2.2.2.1⟩
    hwS := fun Z hZ i hi τ _ => L.hwSb i (L.hfamL Z hZ hi) _
    hAw := fun Z hZ i hi => by
      have hi' := L.hfamL Z hZ hi
      have h1 := hW Z hZ i hi
      have hsp := L.hspanB i hi' (ra i) ⟨h1.2.1, h1.1.le.trans h1.2.2.1⟩ (rb i)
        ⟨h1.2.1.trans h1.1.le, h1.2.2.1⟩ h1.2.2.2.1 h1.2.2.2.2.1
      calc L.W₀ i * (rb i - ra i) ≤ L.W₀ i * L.Λw i :=
            mul_le_mul_of_nonneg_left hsp (L.hW₀ i hi')
        _ ≤ L.A i := L.hAΛ i hi' }⟩

/-- **A C7 ledger core with constructed working-region windows gives a `S18LedgerLabelCoreVC7`** at a good field. -/
theorem S18LedgerLabelCoreWVC7.toCoreV {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreWVC7 p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
    (hgD : h ∈ s18GoodField p D)
    (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) x y))
    {θ : ℝ}
    (hfamEv : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11FullOutputEvent2 p D E Sel f U Z (Fof Z)
      (cappedConstraint (0 : Space p.d) R) x y c R θ bA c₁ n Cl δ) :
    Nonempty (S18LedgerLabelCoreVC7 p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀
      Fof c) := by
  have hK : IsCompact (cappedConstraint (0 : Space p.d) R) := isCompact_cappedConstraint _ _
  have hpin := s18_pin_eq p D hgD
  obtain ⟨L', hL'pos, hIL, hγc, hγK, hγ0, hγ1, hspeed⟩ :=
    i11_commonPath_speed p D Sel hK x y hxy hSelRel h (Real.exp_pos _) hpin L.hfin
  set γ : ℝ → Space p.d := Set.IccExtend zero_le_one (Sel (s18Pin h)) with hγ
  set Lc : ℝ := s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h with hLdef
  have hLL' : (L' : ℝ) = Lc := by
    rw [hLdef, s18CommonLength, hIL, ENNReal.coe_toReal]
  have hL : 0 < Lc := hLL' ▸ hL'pos
  set P : ℝ → Space p.d := s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h
    with hPdef
  have hPγ : ∀ τ, P τ = γ (τ / Lc) := fun _ => rfl
  obtain ⟨-, -, -, hP0, hPL⟩ :=
    s18_unitPath_of_geodesic (D h).toExtMetric x y γ hγc hγK hγ0 hγ1 hLL' hL
      hspeed hIL P hPγ
  exact L.core hL hP0 hPL (fun Z hZ => (hfamEv Z hZ).1.1.1)


open Classical in
/-- **The ledger label data from a C7 ledger core** at a good realization whose counted outputs lie in
event 2 (`toCoreV`, then `S18LedgerLabelCoreVC7.data`): the same `S18LedgerLabelData` as the
original chain produces, so every consumer downstream of the ledger is unchanged. -/
theorem S18LedgerLabelCoreWVC7.labelData {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreWVC7 p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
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
  obtain ⟨L'⟩ := L.toCoreV hgD hxy hSelRel hfamEv
  exact L'.data hgD hgE hcomp hxy hSelRel hCl hc₁ hArest hδ hθ hcR hfamEv

open Classical in
/-- **The ledger inputs from a C7 ledger core** (`labelData`, then `S18LedgerLabelData.inputs`). -/
theorem S18LedgerLabelCoreWVC7.inputs {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreWVC7 p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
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
    Nonempty (I11LedgerInputs p D E Sel (cappedConstraint (0 : Space p.d) R) x y h U f labels fam u
      bA n q δ Cl c₁ Arest bl H₀) := by
  obtain ⟨Ld⟩ := L.labelData hgD hgE hcomp hxy hSelRel hCl hc₁ hArest hδ hθ hcR hfamEv
  exact Ld.inputs

end PositiveQMetric

#print axioms PositiveQMetric.S18LedgerLabelCoreVC7.data
#print axioms PositiveQMetric.S18LedgerLabelCoreWVC7.core
#print axioms PositiveQMetric.S18LedgerLabelCoreWVC7.toCoreV
#print axioms PositiveQMetric.S18LedgerLabelCoreWVC7.labelData
#print axioms PositiveQMetric.S18LedgerLabelCoreWVC7.inputs
