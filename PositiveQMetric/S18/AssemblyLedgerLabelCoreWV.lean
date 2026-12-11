import PositiveQMetric.S18.AssemblyLedgerLabelCoreV
import PositiveQMetric.S18.AssemblyRecordCoreLW

/-!
# Ledger cores with constructed windows of S17's working regions

`S18LedgerLabelCoreWV` is `S18LedgerLabelCoreV` without the restoration windows: they are the first
and last visits of `closure (W i)` along the common path. Non-interleaving and the span bound are
stated for `closure (W i)`, which is smaller than the insertion region, so these hypotheses are
weaker than `S18LedgerLabelCoreW`'s. `s18_hlabL_of_coreWV` gives the record's ledger clause `hlabL`
(the binder of `…_of_coresRL`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The ledger side's label data with constructed working-region windows.** -/
structure S18LedgerLabelCoreWV (p : Parameters) (D E : Rule p)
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
  hobl : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (k : ℕ) (cd : S17.FiniteHybridCode (Space p.d) k),
    (h, cd) ∈ S17.localHybridDomain D E (wS i) (B i) (W i) (Bt i) (A i) (fun _ => Oth Z i) →
    (h, cd) ∈ S17.localHybridObligation D E (wS i) (U' i) (b' i) (c1' i) (f i) (buffers i) (rI i)
      (ENNReal.ofReal (2 * Arest * q * S))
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
admissible by the span bound. -/
theorem S18LedgerLabelCoreWV.core {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreWV p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
    (hLpos : 0 < s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h)
    (hP0 : s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h 0 = x)
    (hPL : s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y h (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y h) = y)
    (hfamV : ∀ Z ∈ fam, addFun h (Fof Z) ∈ s18VisitEvent Sel f Z (Fof Z)) :
    Nonempty (S18LedgerLabelCoreV p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c) := by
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

/-- **A ledger core with constructed working-region windows gives a `S18LedgerLabelCoreV`** at a good field. -/
theorem S18LedgerLabelCoreWV.toCoreV {p : Parameters} {D E : Rule p}
    {Sel : Distribution p.d → C(unitInterval, Space p.d)} {R : ℝ}
    {x y : cappedConstraint (0 : Space p.d) R} {h : Distribution p.d} {α : Type*} [DecidableEq α]
    {U : α → Set (Space p.d)} {f : α → Space p.d → ℝ} {labels : Finset α}
    {fam : Finset (Finset α)} {u : Distribution p.d → ℝ} {bA : ℝ} {n : ℕ}
    {q δ Cl c₁ Arest bl H₀ : ℝ} {Fof : Finset α → C(Space p.d, ℝ)} {c : ℝ → ℝ}
    (L : S18LedgerLabelCoreWV p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀ Fof c)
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
    Nonempty (S18LedgerLabelCoreV p D E Sel R x y h U f labels fam u bA n q δ Cl c₁ Arest bl H₀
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
/-- **The record's ledger clause from ledger cores with constructed working-region windows.** -/
theorem s18_hlabL_of_coreWV (p : Parameters) (H : XferS11Inputs p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C : ℝ} (hC : 0 < C)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ κ : ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hArest : 0 ≤ Arest) (εMax₀ : ℝ)
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelCoreWV p D E (Sel R e)
        R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀ (F ε R e b m) c)) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerLabelData p D E (Sel R e)
        R ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        (grid ε R e b)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀) := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hlabLCV Sel hSel ε hε R hR hdens e he b hb m hm, s18GoodField_ae p H hD hDpre,
    s18GoodField_ae p H hE hEpre, hup.2] with ω hL hgD hgE hcomp
  obtain ⟨L₀⟩ := hL
  obtain ⟨L⟩ := L₀.toCoreV hgD (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg)
    (fun Z hZ => (Finset.mem_filter.mp hZ).2)
  exact L.data hgD hgE (hcomp ·) (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg) hC.le hc₁ hArest
    (Real.rpow_nonneg hε.1.le _) (hθb b) (hc R)
    (fun Z hZ => (Finset.mem_filter.mp hZ).2)

end PositiveQMetric

#print axioms PositiveQMetric.S18LedgerLabelCoreWV.core
#print axioms PositiveQMetric.S18LedgerLabelCoreWV.toCoreV
#print axioms PositiveQMetric.s18_hlabL_of_coreWV
