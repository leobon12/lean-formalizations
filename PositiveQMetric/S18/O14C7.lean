import PositiveQMetric.S18.O14C7Core
import PositiveQMetric.S18.PathInsertFieldDC5
import PositiveQMetric.S18.T18PDc3cLinkC4

/-!
# O14C7: field 4's ledger clause at the C7 radii, restoration at the evaluated field

QAUDIT-9 §K5 item 8 (reason corrected in §K″0) with §K″2 item 6b (§L1). The C4/C5 ledger clause
`t18pdd_hlabLCV_E4` (`T18LedgerC4.lean`) re-elaborated at C7:

* **event 4 C7** (`o14c7Event4`, §K2): event 3 with the crossing at the **outer charged shell**,
  radius `4 r_i` (`radR := fun i => 4 * rL i`), the certificate `t18Cert` at the label radius `r_i`,
  and the span event (`i11SpanEvent`) at the label radius `r_i` (units unchanged);
* **the ledger core** is the C7 core `S18LedgerLabelCoreWVC7` (`O14C7Core.lean`: `hobl` retyped to
  restoration in `E (h + F_Z)`), at ledger radius `rad i = 4 r_i`, `gm = 2`, `wm = K.wm / 4`;
  its `hyfar` is `3 · (4 r_i) = 12 r_i ≤ ρ(y − z_i)`;
* `hobl` comes from O6C7r's `s18HoblC7r_of_certs` (`Arest ≥ K.rG`, no `e^{ξ fb}`; activity threshold
  `K.b' · u_i`, inactive budget `K.rI · u_i`), the label data's geometry from the C7 contract
  `T18C7CtrR` (`hsuppA`, `hWin`, `band`, `hsupp`, `hother`, `hbuff`, `adm`).

Main results:
* `o14c7_core_build` (deterministic, one realization), `o14c7_core_of_events` (from event 4 C7);
* `o14c7_hlabLCV` (the record's clause for any label type, sites `zR`, label radii `rL`);
* **`o14c7_holds`**: the clause at `zR := t18c4zR`, `rL := t18c4radR`, label data `t18c4Θ Θ` and the
  record's contract `∀ z J k, T18C7CtrR … (Θ z J k) z (64^J) …` (QAUDIT-9 §K′1);
* `o14c7_far_of_meso`: `12 r ≤ ρ(y − z)` from D3a's ends `R/16 ≤ ρ(y − z)`, `r ≤ εR`, `ε ≤ 1/192`
  (§K″0's corrected reason).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## Event 4 at C7 and the far-end arithmetic -/

/-- **Event 4 at C7** (QAUDIT-9 §K2): event 3 with the crossing of the outer charged shell
`[4 r_i, 8 r_i]` (radius `4 · rL i`), the label's certificate at its own radius `rL i`, and the span
event at the label radius `rL i` with the windows `(Θ i).base.W`. -/
def o14c7Event4 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (Z : Finset Lab) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ)
    (AUpη : ℝ) (zR : Lab → Space p.d) (rL : Lab → ℝ) (aD q : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ) : Set (Distribution p.d) :=
  i11FullOutputEvent3 p D E Sel f U Z F K x y c R θ b c1 n C δ AUpη zR (fun i => 4 * rL i) aD q
      (t18Cert D E zR rL Θ) ∩
    i11SpanEvent p D Sel Z F K x y c R zR rL Λ' q (fun i => (Θ i).base.W)

/-- Event 4 at C7 lies in event 2. -/
theorem o14c7Event4_subset2 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (Z : Finset Lab) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ)
    (AUpη : ℝ) (zR : Lab → Space p.d) (rL : Lab → ℝ) (aD q : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ) :
    o14c7Event4 p D E Sel f U Z F K x y c R θ b c1 n C δ AUpη zR rL aD q Θ Λ' ⊆
      i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ :=
  fun _ hg => hg.1.1.1.1

/-- **`hyfar` at `12 r`** (QAUDIT-9 §K″0): D3a's ends are at `ρ(y − z) ≥ R/16`, and a label of the
window has `r = 64^{j+1} ≤ εR` with `ε ≤ 1/192`, so `192 r ≤ R` and `12 r ≤ R/16 ≤ ρ(y − z)`. -/
theorem o14c7_far_of_meso {d : ℕ} {z y : Space d} {r ε R : ℝ} (hR : 0 < R) (hε : ε ≤ 1 / 192)
    (hr : r ≤ ε * R) (hfar : R / 16 ≤ cubicalRadius (y - z)) : 12 * r ≤ cubicalRadius (y - z) := by
  have h1 : ε * R ≤ 1 / 192 * R := mul_le_mul_of_nonneg_right hε hR.le
  linarith

/-! ## The ledger core at one realization -/

open Classical in
/-- **The C7 ledger core at one realization** (QAUDIT-9 §K5 item 8, deterministic; the C7 copy of
`t18ledger_core_build`). Labels in one separated bin universe `G` with the C7 contract at their own
radius `rL i`; ledger radius `4 rL i`, `gm = 2`, `wm = K.wm / 4`. `hobl` is O6C7r's
`s18HoblC7r_of_certs` (restoration in `E (ω + F_Z)`, threshold `K.b' u_i`, inactive budget
`K.rI u_i`, `Arest ≥ K.rG`); `hspanB`, `hinter` are the span event read at `(ω + F_Z) − F_Z = ω`;
`Λw i` is the least label budget `K.Λ' u_i(ω + F_Z)` over the counted outputs containing `i`. -/
theorem o14c7_core_build (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) {Lab : Type} [DecidableEq Lab] (G : Finset Lab)
    (U : Lab → Set (Space p.d)) (f : Lab → Space p.d → ℝ) (Fof : Finset Lab → C(Space p.d, ℝ))
    (c : ℝ → ℝ) (bA : ℝ) (n : ℕ) (q δ Cl c₁ Arest bl H₀ : ℝ) (K : T18C7Consts)
    (zR : Lab → Space p.d) (rL : Lab → ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (ω : Distribution p.d) (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hsph : ∃ a, Tendsto (sphereAvgSeq ω R 0) atTop (𝓝 a))
    (hq : 0 < q) (hcR : 0 < c R) (hc : ∀ r, 0 ≤ c r)
    -- the labels: the C7 contract at the label radius `rL i`
    (hrL : ∀ i, 0 < rL i)
    (hΘ : ∀ i ∈ G, T18C7CtrR p.ξ.1 c K (Θ i) (zR i) (rL i) (Θ i).base.f (Θ i).base.U
      (Θ i).base.c1)
    (hfΘ : ∀ i ∈ G, ∀ w, (Θ i).base.f w = f i w)
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → K.wm * (rL i + rL j) < cubicalRadius (zR i - zR j))
    (hUsub : ∀ j ∈ G, U j ⊆ s18CBall (zR j) (K.wm * rL j))
    (hlo : ∀ i ∈ G, R / 4 + K.wm * rL i ≤ cubicalRadius (zR i - 0))
    (hhi : ∀ i ∈ G, cubicalRadius (zR i - 0) + K.wm * rL i ≤ 4 * R)
    (hxfar : ∀ i ∈ G, 12 * rL i ≤ cubicalRadius ((x : Space p.d) - zR i))
    (hyfar : ∀ i ∈ G, 12 * rL i ≤ cubicalRadius ((y : Space p.d) - zR i))
    (hvanR : ∀ i ∈ G, ∀ u : Space p.d, ‖u‖ = 1 → f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ Z, ∀ w, Fof Z w = ∑ i ∈ Z, f i w)
    (hbA : bl * q ≤ bA) (hArest : K.rG ≤ Arest)
    -- the charge and the cap
    (charge M : ℝ) (hcharge : 0 < charge) (hM0 : 0 ≤ M)
    (hcap : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      ENNReal.ofReal (M * i11RawUnit p c R 0 ω))
    (hH₀ : M / charge ≤ H₀)
    -- the counted outputs
    (fam : Finset (Finset Lab)) (hfamG : ∀ Z ∈ fam, Z ⊆ G)
    (hcert : ∀ Z ∈ fam, ∀ i ∈ Z, addFun ω (Fof Z) ∈ t18Cert D E zR rL Θ i)
    (hspan : ∀ Z ∈ fam, addFun ω (Fof Z) ∈
      t18LedgerSpanEvent p D Sel R x y (fun i => (Θ i).base.W) zR rL c K.Λ' q Z (Fof Z))
    (hlowC : ∀ i ∈ fam.biUnion id, MiddleShellLowerCrossing (D ω).toExtMetric (zR i) (4 * rL i)
      (charge * q * i11RawUnit p c R 0 ω)) :
    ∃ L : S18LedgerLabelCoreWVC7 p D E Sel R x y ω U f (fam.biUnion id) fam
      (i11RawUnit p c R 0) bA n q δ Cl c₁ Arest bl H₀ Fof c,
      L.z = zR ∧ L.rad = (fun i => 4 * rL i) ∧ L.gm = 2 ∧ L.wm = K.wm / 4 := by
  set S : ℝ := i11RawUnit p c R 0 ω with hSdef
  have hS : 0 < S := by
    rw [hSdef]; unfold i11RawUnit; exact mul_pos hcR (Real.exp_pos _)
  have hwm8 : 8 ≤ K.wm := K.wm_ge
  have hρc : K.ρc = 2 := K.ρc_eq
  have hwm4 : ∀ t : ℝ, K.wm / 4 * (4 * t) = K.wm * t := fun t => by ring
  have hlabG : ∀ i ∈ fam.biUnion id, i ∈ G := by
    intro i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    exact hfamG Z hZ hiZ
  -- the label's profile lives in the annulus `r < ρ < 2r` (`hsuppA`, `ρc = 2`)
  have hsuppA : ∀ i ∈ G, ∀ w, f i w ≠ 0 →
      rL i < cubicalRadius (w - zR i) ∧ cubicalRadius (w - zR i) < 2 * rL i := by
    intro i hi w hw
    have hw' : (Θ i).base.f w ≠ 0 := by rw [hfΘ i hi w]; exact hw
    have h := (hΘ i hi).hsuppA (subset_tsupport _ (Function.mem_support.mpr hw'))
    rw [hρc] at h
    exact h
  -- the data region lies in the `K.wm`-ball (`band`, `b_f ≤ wm`)
  have hBball : ∀ i ∈ G, ∀ w ∈ (Θ i).base.B, cubicalRadius (w - zR i) ≤ K.wm * rL i := by
    intro i hi w hw
    have h1 := (hΘ i hi).band (subset_closure (Or.inl (Or.inl hw)))
    exact h1.2.trans (mul_le_mul_of_nonneg_right K.h_band.2.2.2 (hrL i).le)
  -- the summed profile is the label's own on its `K.wm`-ball
  have hFown : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ w, cubicalRadius (w - zR i) ≤ K.wm * rL i →
      Fof Z w = f i w := by
    intro Z hZ i hi w hw
    rw [hFsum]
    refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd hi h)
    by_contra hne
    have hjG := hfamG Z hZ hj
    have hiG := hfamG Z hZ hi
    have h1 := (hsuppA j hjG w hne).2
    have h2 := hsep i hiG j hjG (Ne.symm hji)
    have h3 := cubicalRadius_sub_le (zR i) w (zR j)
    rw [cubicalRadius_sub_comm (zR i) w] at h3
    have hrj := hrL j
    rw [mul_add] at h2
    nlinarith
  -- the profile sum vanishes on the label's Euclidean sphere (`r < ρ` on the support)
  have hFS : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ w ∈ Metric.sphere (zR i) (rL i), Fof Z w = 0 := by
    intro Z hZ i hi w hw
    have hiG := hfamG Z hZ hi
    have hρ : cubicalRadius (w - zR i) ≤ rL i := by
      have h1 := t18pdc3a_cubicalRadius_le_norm (w - zR i)
      rw [mem_sphere_iff_norm] at hw
      linarith
    have hri := hrL i
    rw [hFown Z hZ i hi w (hρ.trans (by nlinarith))]
    by_contra hne
    have := (hsuppA i hiG w hne).1
    linarith
  have hu_eq : ∀ Z ∈ fam, ∀ i ∈ Z,
      i11RawUnit p c (rL i) (zR i) (addFun ω (Fof Z)) = i11RawUnit p c (rL i) (zR i) ω :=
    fun Z hZ i hi => t18o6_unit_addFun_eq p c (hrL i) (zR i) ω (Fof Z) (hFS Z hZ i hi)
  have hu0 : ∀ i, 0 ≤ i11RawUnit p c (rL i) (zR i) ω := fun i => by
    unfold i11RawUnit; exact mul_nonneg (hc _) (Real.exp_pos _).le
  -- the macro unit is unchanged by every counted shift (SV-18.20)
  have huF : ∀ Z ∈ fam, i11RawUnit p c R 0 (addFun ω (Fof Z)) = S := by
    intro Z hZ
    obtain ⟨a, ha⟩ := hsph
    have hv : ∀ u : Space p.d, ‖u‖ = 1 → Fof Z ((0 : Space p.d) + R • u) = 0 := by
      intro u hu
      rw [hFsum]
      exact Finset.sum_eq_zero fun i hi => hvanR i (hfamG Z hZ hi) u hu
    exact unit_addFun_eq_of_vanish ha (Fof Z) hv (c R) p.ξ.1
  -- the least label budget over the counted outputs containing `i`
  have hΛ' : 0 ≤ K.Λ' := K.h_span.1.le
  set bud : Lab → Finset Lab → ℝ := fun i Z => K.Λ' * i11RawUnit p c (rL i) (zR i)
    (addFun ω (Fof Z)) with hbud
  have hbud0 : ∀ i Z, 0 ≤ bud i Z := by
    intro i Z
    simp only [hbud, i11RawUnit]
    exact mul_nonneg hΛ' (mul_nonneg (hc _) (Real.exp_pos _).le)
  set Λw : Lab → ℝ := fun i => sInf (((fam.filter (fun Z => i ∈ Z)).image (bud i) : Finset ℝ) :
    Set ℝ) with hΛw
  have hΛle : ∀ i, ∀ Z ∈ fam, i ∈ Z → Λw i ≤ bud i Z := by
    intro i Z hZ hiZ
    refine csInf_le (Finset.bddBelow _) ?_
    rw [Finset.mem_coe]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hZ, hiZ⟩)
  have hleΛ : ∀ i ∈ fam.biUnion id, ∀ t : ℝ, (∀ Z ∈ fam, i ∈ Z → t ≤ bud i Z) → t ≤ Λw i := by
    intro i hi t ht
    obtain ⟨Z₀, hZ₀, hiZ₀⟩ := Finset.mem_biUnion.mp hi
    refine le_csInf ?_ ?_
    · refine ⟨bud i Z₀, ?_⟩
      rw [Finset.mem_coe]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hZ₀, hiZ₀⟩)
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_image] at hv
      obtain ⟨Z, hZ, rfl⟩ := hv
      obtain ⟨hZf, hiZ⟩ := Finset.mem_filter.mp hZ
      exact ht Z hZf hiZ
  -- O6C7r's inputs
  have hA : ∀ Z ∈ fam, ∀ i ∈ Z, Λw i ≤ K.A' * i11RawUnit p c (rL i) (zR i) ω := by
    intro Z hZ i hi
    calc Λw i ≤ bud i Z := hΛle i Z hZ hi
      _ = K.Λ' * i11RawUnit p c (rL i) (zR i) ω := by simp only [hbud]; rw [hu_eq Z hZ i hi]
      _ ≤ K.A' * i11RawUnit p c (rL i) (zR i) ω :=
          mul_le_mul_of_nonneg_right K.h_span.2 (hu0 i)
  have hunit : ∀ Z ∈ fam, ∀ i ∈ Z, i11RawUnit p c (rL i) (zR i) ω ≤ 2 * q * S := by
    intro Z hZ i hi
    have h := ((hspan Z hZ) i hi).2.2
    rw [huF Z hZ, hu_eq Z hZ i hi] at h
    exact h
  have hFB : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ w ∈ (Θ i).base.B, Fof Z w = (Θ i).base.f w := by
    intro Z hZ i hi w hw
    have hiG := hfamG Z hZ hi
    rw [hFown Z hZ i hi w (hBball i hiG w hw), hfΘ i hiG w]
  have hOth : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ (n' : ℕ) (j' : Fin n'),
      (⋃ j ∈ (fam.biUnion id) \ Z, U j) ⊆ (Θ i).base.other n' j' := by
    intro Z hZ i hi n' j'
    refine iUnion₂_subset fun j hj => ?_
    obtain ⟨hjl, hjZ⟩ := Finset.mem_sdiff.mp hj
    have hiG := hfamG Z hZ hi
    have hjG := hlabG j hjl
    have hij : i ≠ j := fun h => hjZ (h ▸ hi)
    intro w hw
    refine (hΘ i hiG).hother n' j' ?_
    have h1 : cubicalRadius (w - zR j) ≤ K.wm * rL j := hUsub j hjG hw
    have h2 := hsep i hiG j hjG hij
    have h3 := cubicalRadius_sub_le (zR i) w (zR j)
    rw [cubicalRadius_sub_comm (zR i) w] at h3
    rw [mul_add] at h2
    show K.wm * rL i < cubicalRadius (w - zR i)
    linarith
  have hobl0 := s18HoblC7r_of_certs p c K ω hωD hωE fam Fof zR rL Θ
    (fun Z _ => ⋃ j ∈ (fam.biUnion id) \ Z, U j) Λw (Arest := Arest) (q := q) (S := S)
    (fun _ _ i _ => hrL i) (fun Z hZ i hi => hΘ i (hfamG Z hZ hi)) hFB hFS hcert hOth hA hArest
    (fun _ _ i _ => hu0 i) hunit
  refine ⟨{
    hfin := hfin
    z := zR
    rad := fun i => 4 * rL i
    m := fun _ => charge * q * S
    gm := 2
    wm := K.wm / 4
    hgm := le_rfl
    hgw := by linarith
    hrad := fun i _ => mul_pos four_pos (hrL i)
    hcolor := fun i hi j hj hij => by
      show K.wm / 4 * (4 * rL i + 4 * rL j) < cubicalRadius (zR i - zR j)
      rw [show K.wm / 4 * (4 * rL i + 4 * rL j) = K.wm * (rL i + rL j) by ring]
      exact hsep i (hlabG i hi) j (hlabG j hj) hij
    hUsub := fun j hj => by
      show U j ⊆ s18CBall (zR j) (K.wm / 4 * (4 * rL j))
      rw [hwm4]
      exact hUsub j (hlabG j hj)
    hlo := fun i hi => by
      show R / 4 + K.wm / 4 * (4 * rL i) ≤ cubicalRadius (zR i - 0)
      rw [hwm4]
      exact hlo i (hlabG i hi)
    hhi := fun i hi => by
      show cubicalRadius (zR i - 0) + K.wm / 4 * (4 * rL i) ≤ 4 * R
      rw [hwm4]
      exact hhi i (hlabG i hi)
    hposf := fun i hi w hw => by
      show cubicalRadius (w - zR i) < 4 * rL i / 2
      have := (hsuppA i (hlabG i hi) w hw.ne').2
      linarith
    hyfar := fun i hi => by
      show 3 * (4 * rL i) ≤ cubicalRadius ((y : Space p.d) - zR i)
      have := hyfar i (hlabG i hi)
      linarith
    hlow := hlowC
    charge := charge
    M := M
    S := S
    hq := hq
    hS := hS
    hcharge := hcharge
    hm := fun _ _ => le_rfl
    hM0 := hM0
    hcap := hcap
    hH₀ := hH₀
    hbS := mul_le_mul_of_nonneg_right hbA hS.le
    hfamL := fun Z hZ => Finset.subset_biUnion_of_mem id hZ
    hFof := fun Z _ w => hFsum Z w
    huF := huF
    wS := fun _ _ => 1
    B := fun i => (Θ i).base.B
    W := fun i => (Θ i).base.W
    hWsub := fun i hi => by
      intro w hw
      show cubicalRadius (w - zR i) ≤ K.wm / 4 * (4 * rL i)
      rw [hwm4]
      have h := (hΘ i (hlabG i hi)).hWin hw
      rw [hρc] at h
      have h' : cubicalRadius (w - zR i) < 2 * rL i := h
      have hri := hrL i
      nlinarith
    Bt := fun i => (Θ i).base.Bt
    U' := fun i => (Θ i).base.U
    A := Λw
    b' := fun i => K.b' * i11RawUnit p c (rL i) (zR i) ω
    c1' := fun i => (Θ i).base.c1
    W₀ := fun _ => 1
    hposW := fun i hi w hw' => by
      have hiG := hlabG i hi
      have hne : (Θ i).base.f w ≠ 0 := by rw [hfΘ i hiG w]; exact hw'.ne'
      exact ((hΘ i hiG).hsupp (subset_tsupport _ (Function.mem_support.mpr hne))).1
    hW₀ := fun _ _ => zero_le_one
    Oth := fun Z _ => ⋃ j ∈ (fam.biUnion id) \ Z, U j
    hOth := fun Z _ i _ j hj => subset_biUnion_of_mem (u := fun j => U j) hj
    buffers := fun i => (Θ i).base.buffers
    hbufK := fun i hi k => by
      intro w hw
      have hiG := hlabG i hi
      exact s18CBall_subset_capped (hlo i hiG) (hhi i hiG)
        (hBball i hiG w ((hΘ i hiG).adm.hbufB k hw))
    hbufB := fun i hi k => by
      intro w hw
      have hiG := hlabG i hi
      show cubicalRadius (w - zR i) ≤ K.wm / 4 * (4 * rL i)
      rw [hwm4]
      exact hBball i hiG w ((hΘ i hiG).adm.hbufB k hw)
    hbuff := fun i hi k w hw => by
      rw [← hfΘ i (hlabG i hi) w]
      exact (hΘ i (hlabG i hi)).hbuff k w hw
    rI := fun i => ENNReal.ofReal (K.rI * i11RawUnit p c (rL i) (zR i) ω)
    hobl := by
      intro Z hZ i hi k cd hdom
      have h := hobl0 Z hZ i hi k cd hdom
      have hfeq : (Θ i).base.f = f i := funext (hfΘ i (hfamG Z hZ hi))
      rw [← hfeq]
      exact h
    hWopen := fun i hi => (hΘ i (hlabG i hi)).adm.hW
    hxW := fun i hi hxW => by
      have h := (hΘ i (hlabG i hi)).hWin hxW
      rw [hρc] at h
      have h' : cubicalRadius ((x : Space p.d) - zR i) < 2 * rL i := h
      have := hxfar i (hlabG i hi)
      have := hrL i
      linarith
    hyW := fun i hi hyW => by
      have h := (hΘ i (hlabG i hi)).hWin hyW
      rw [hρc] at h
      have h' : cubicalRadius ((y : Space p.d) - zR i) < 2 * rL i := h
      have := hyfar i (hlabG i hi)
      have := hrL i
      linarith
    hinter := by
      intro Z hZ i hi i' hi' hii' τ₁ τ₂ τ₃ hτ₁ hτ₃ h12 h23 hP1 hP2 hP3
      have h := ((hspan Z hZ) i hi).2.1
      simp only [addFun_neg] at h
      exact h i' hi' hii' τ₁ τ₂ τ₃ hτ₁ hτ₃ h12 h23 hP1 hP2 hP3
    hwSb := fun _ _ _ => le_rfl
    Λw := Λw
    hspanB := by
      intro i hi τ₁ hτ₁ τ₂ hτ₂ hP1 hP2
      rcases le_or_gt τ₁ τ₂ with hle | hlt
      · refine hleΛ i hi _ fun Z hZ hiZ => ?_
        have h := ((hspan Z hZ) i hiZ).1
        simp only [addFun_neg] at h
        exact h τ₁ hτ₁ τ₂ hτ₂ hle hP1 hP2
      · have h0 : 0 ≤ Λw i := hleΛ i hi 0 fun Z _ _ => hbud0 i Z
        linarith
    hAΛ := fun i _ => by simp only [one_mul]; exact le_rfl }, rfl, rfl, rfl, rfl⟩

open Classical in
/-- **The C7 ledger core at one realization from event 4 C7** (the C7 copy of
`t18ledger_core_of_events`). If `fam = ∅` the core has no labels (charge chosen so that `hcap`,
`hH₀` hold with `M = D_ω[K](x, y)/S`). Otherwise the charge is the event's `aD` and `M = AUpη`: the cap
and the outer-shell crossing (radius `4 r_i`) are read off event 3 at `g = ω + F_Z`, with
`D_{g − F_Z} = D_ω` and `u(g) = S`. -/
theorem o14c7_core_of_events (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) {Lab : Type} [DecidableEq Lab] (G : Finset Lab)
    (U : Lab → Set (Space p.d)) (f : Lab → Space p.d → ℝ) (Fof : Finset Lab → C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θd bA : ℝ) (n : ℕ) (q δ Cl c₁ Arest bl H₀ AUpη aD : ℝ) (K : T18C7Consts)
    (zR : Lab → Space p.d) (rL : Lab → ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (ω : Distribution p.d) (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hsph : ∃ a, Tendsto (sphereAvgSeq ω R 0) atTop (𝓝 a))
    (hq : 0 < q) (hcR : 0 < c R) (hc : ∀ r, 0 ≤ c r)
    (hrL : ∀ i, 0 < rL i)
    (hΘ : ∀ i ∈ G, T18C7CtrR p.ξ.1 c K (Θ i) (zR i) (rL i) (Θ i).base.f (Θ i).base.U
      (Θ i).base.c1)
    (hfΘ : ∀ i ∈ G, ∀ w, (Θ i).base.f w = f i w)
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → K.wm * (rL i + rL j) < cubicalRadius (zR i - zR j))
    (hUsub : ∀ j ∈ G, U j ⊆ s18CBall (zR j) (K.wm * rL j))
    (hlo : ∀ i ∈ G, R / 4 + K.wm * rL i ≤ cubicalRadius (zR i - 0))
    (hhi : ∀ i ∈ G, cubicalRadius (zR i - 0) + K.wm * rL i ≤ 4 * R)
    (hxfar : ∀ i ∈ G, 12 * rL i ≤ cubicalRadius ((x : Space p.d) - zR i))
    (hyfar : ∀ i ∈ G, 12 * rL i ≤ cubicalRadius ((y : Space p.d) - zR i))
    (hvanR : ∀ i ∈ G, ∀ u : Space p.d, ‖u‖ = 1 → f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ Z, ∀ w, Fof Z w = ∑ i ∈ Z, f i w)
    (hbA : bl * q ≤ bA) (hArest : K.rG ≤ Arest)
    (haD : 0 < aD) (hAUpη : 0 < AUpη) (hH₀ : AUpη / aD ≤ H₀)
    (fam : Finset (Finset Lab)) (hfamG : ∀ Z ∈ fam, Z ⊆ G)
    (hfam4 : ∀ Z ∈ fam, addFun ω (Fof Z) ∈ o14c7Event4 p D E Sel f U Z (Fof Z)
      (cappedConstraint (0 : Space p.d) R) x y c R θd bA c₁ n Cl δ AUpη zR rL aD q Θ K.Λ') :
    ∃ L : S18LedgerLabelCoreWVC7 p D E Sel R x y ω U f (fam.biUnion id) fam
      (i11RawUnit p c R 0) bA n q δ Cl c₁ Arest bl H₀ Fof c,
      L.z = zR ∧ L.rad = (fun i => 4 * rL i) ∧ L.gm = 2 ∧ L.wm = K.wm / 4 := by
  set S : ℝ := i11RawUnit p c R 0 ω with hSdef
  have hS : 0 < S := by
    rw [hSdef]; unfold i11RawUnit; exact mul_pos hcR (Real.exp_pos _)
  have hH₀pos : 0 < H₀ := lt_of_lt_of_le (div_pos hAUpη haD) hH₀
  have hcert : ∀ Z ∈ fam, ∀ i ∈ Z, addFun ω (Fof Z) ∈ t18Cert D E zR rL Θ i :=
    fun Z hZ i hi => (hfam4 Z hZ).1.2 i hi
  have hspan : ∀ Z ∈ fam, addFun ω (Fof Z) ∈
      t18LedgerSpanEvent p D Sel R x y (fun i => (Θ i).base.W) zR rL c K.Λ' q Z (Fof Z) :=
    fun Z hZ => (hfam4 Z hZ).2
  have huF : ∀ Z ∈ fam, i11RawUnit p c R 0 (addFun ω (Fof Z)) = S := by
    intro Z hZ
    obtain ⟨a, ha⟩ := hsph
    have hv : ∀ u : Space p.d, ‖u‖ = 1 → Fof Z ((0 : Space p.d) + R • u) = 0 := by
      intro u hu
      rw [hFsum]
      exact Finset.sum_eq_zero fun i hi => hvanR i (hfamG Z hZ hi) u hu
    exact unit_addFun_eq_of_vanish ha (Fof Z) hv (c R) p.ξ.1
  by_cases hfam : fam = ∅
  · -- no counted output: no labels
    set M₀ : ℝ := ((D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y)).toReal / S
      with hM₀
    have hM₀0 : 0 ≤ M₀ := div_nonneg ENNReal.toReal_nonneg hS.le
    refine o14c7_core_build p D E Sel x y G U f Fof c bA n q δ Cl c₁ Arest bl H₀ K zR rL Θ ω hωD
      hωE hfin hsph hq hcR hc hrL hΘ hfΘ hsep hUsub hlo hhi hxfar hyfar hvanR hFsum hbA hArest
      ((M₀ + 1) / H₀) M₀ (div_pos (by linarith) hH₀pos) hM₀0 ?_ ?_ fam hfamG hcert hspan ?_
    · rw [hM₀, div_mul_cancel₀ _ hS.ne', ENNReal.ofReal_toReal hfin.ne]
    · rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    · intro i hi
      rw [hfam] at hi
      simp at hi
  · -- some counted output: the event's charge `aD` and cap `AUpη`
    obtain ⟨Z₀, hZ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hfam
    refine o14c7_core_build p D E Sel x y G U f Fof c bA n q δ Cl c₁ Arest bl H₀ K zR rL Θ ω hωD
      hωE hfin hsph hq hcR hc hrL hΘ hfΘ hsep hUsub hlo hhi hxfar hyfar hvanR hFsum hbA hArest
      aD AUpη haD hAUpη.le ?_ hH₀ fam hfamG hcert hspan ?_
    · have hmem := hfam4 Z₀ hZ₀
      have hcap := hmem.1.1.1.2
      have hdrop := hmem.1.1.1.1.1.1.2
      simp only [mem_ofPred_eq] at hcap
      rw [huF Z₀ hZ₀] at hcap
      have hdrop' : (D (addFun (addFun ω (Fof Z₀)) (-Fof Z₀))).toExtMetric.internal
          (cappedConstraint (0 : Space p.d) R) (x, y) +
          ENNReal.ofReal (θd * i11RawUnit p c R 0 (addFun ω (Fof Z₀))) ≤
          (D (addFun ω (Fof Z₀))).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
            (x, y) := hdrop
      rw [addFun_neg] at hdrop'
      exact le_trans (le_trans le_self_add hdrop') hcap
    · intro i hi
      obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
      have hcr := (hfam4 Z hZ).1.1.2 i hiZ
      rw [addFun_neg, huF Z hZ] at hcr
      exact hcr

/-! ## The record's clause at C7 -/

open Classical in
/-- **O14C7 for any label type** (QAUDIT-9 §K5 item 8, §K″0, §K″2 item 6b): the C4 clause
`t18pdd_hlabLCV_E4` re-elaborated at C7. For record data with the C7 contract at the label radius
`rL i` and the separations, ends and macro-sphere vanishing of the bin universes, at a.s. good fields
with a.s. finite constrained menu distances: almost surely, for the counted outputs of event 4 C7, a
C7 ledger core (restoration at `E (ω + F_Z)`) exists, at ledger radius `4 rL i`, `gm = 2`,
`wm = K.wm / 4`. No named hypothesis. -/
theorem o14c7_hlabLCV (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C : ℝ)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
    (c₁ bl Arest H₀ εMax₀ : ℝ) (K : T18C7Consts) (zR : Lab → Space p.d) (rL : Lab → ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (aD : ℝ)
    -- the three almost-sure facts
    (hgDae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D)
    (hgEae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E)
    (hfinae : ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤)
    -- the unit profile
    (hcpos : ∀ R, 0 < R → 0 < c R) (hc : ∀ r, 0 ≤ c r)
    -- the labels: radii, the C7 contract, the profile
    (hrL : ∀ i, 0 < rL i)
    (hΘ : ∀ i, T18C7CtrR p.ξ.1 c K (Θ i) (zR i) (rL i) (Θ i).base.f (Θ i).base.U (Θ i).base.c1)
    (hfΘ : ∀ i w, (Θ i).base.f w = f i w)
    -- the bin universes
    (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
      K.wm * (rL i + rL j) < cubicalRadius (zR i - zR j))
    (hUsub : ∀ j, U j ⊆ s18CBall (zR j) (K.wm * rL j))
    (hlo : ∀ ε R e b, ∀ i ∈ grid ε R e b, R / 4 + K.wm * rL i ≤ cubicalRadius (zR i - 0))
    (hhi : ∀ ε R e b, ∀ i ∈ grid ε R e b, cubicalRadius (zR i - 0) + K.wm * rL i ≤ 4 * R)
    (hxfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, 12 * rL i ≤ cubicalRadius (pt₁ R e.1 - zR i))
    (hyfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, 12 * rL i ≤ cubicalRadius (pt₂ R e.2 - zR i))
    (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
      f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w)
    (hbA : ∀ b, bl * assemblyQ b ≤ bA b) (hArest : K.rG ≤ Arest)
    -- the charges
    (hAUp : 0 < AUp) (haD : 0 < aD)
    (hH₀ : ∀ ε ∈ Ioo 0 εMax₀, (AUp + 2 * s18RecEta B₀ C ε) / aD ≤ H₀) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        o14c7Event4 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR rL aD (assemblyQ b) Θ K.Λ')
      ∃ L : S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c,
        L.z = zR ∧ L.rad = (fun i => 4 * rL i) ∧ L.gm = 2 ∧ L.wm = K.wm / 4 := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hgDae, hgEae, hfinae R hR e,
    (i11_isNormalizedLGF_id p).1.ae_exists_tendsto_sphereAvgSeq (i11_two_le_dim p) hR 0]
    with ω hωD hωE hfin hsph
  intro fam
  have hη : 0 ≤ s18RecEta B₀ C ε := le_max_right _ _
  exact o14c7_core_of_events p D E (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
    ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (grid ε R e b) U f (F ε R e b m) c (θb b) (bA b) ⌈κ * (m : ℝ)⌉₊
    (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (AUp + 2 * s18RecEta B₀ C ε) aD K zR rL Θ ω
    hωD hωE hfin hsph (assemblyQ_pos b) (hcpos R hR) hc hrL (fun i _ => hΘ i) (fun i _ => hfΘ i)
    (hsep ε R e b) (fun j _ => hUsub j) (hlo ε R e b) (hhi ε R e b) (hxfar ε R e b)
    (hyfar ε R e b) (hvanR ε R e b) (hFsum ε R e b m) (hbA b) hArest haD (by linarith)
    (hH₀ ε hε) fam
    (fun Z hZ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1)
    (fun Z hZ => (Finset.mem_filter.mp hZ).2)

open Classical in
/-- **O14C7** (QAUDIT-9 §K5 item 8, reason corrected in §K″0; §K″2 item 6b): `t18pdd_hlabLCV_E4` at
C7, on D3c's labels `T18C4Lab` with sites `t18c4zR`, label radii `t18c4radR` and label data
`t18c4Θ Θ`, under the record's contract `∀ z J k, T18C7CtrR … (Θ z J k) z (64^J) …` (§K′1).
Event 4 C7 has the crossing at the outer shell `4 · t18c4radR i`; the ledger core
(`S18LedgerLabelCoreWVC7`, restoration at `E (ω + F_Z)`) is at ledger radius
`fun i => 4 * t18c4radR i`, `gm = 2`, `wm = K.wm / 4`, with `hyfar` from the ends at
`12 · t18c4radR i` (`o14c7_far_of_meso`: `192 r ≤ R` on the window). -/
theorem o14c7_holds (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ)
    (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C : ℝ)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (B₀ : ℝ) (nc J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ →
      Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ →
      Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
    (c₁ bl Arest H₀ εMax₀ : ℝ) (K : T18C7Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (hgDae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D)
    (hgEae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E)
    (hfinae : ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤)
    (hcpos : ∀ R, 0 < R → 0 < c R) (hc : ∀ r, 0 ≤ c r)
    -- the record's contract (QAUDIT-9 §K′1) and the labels' profiles
    (hΘ : ∀ z J k, T18C7CtrR p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
      (Θ z J k).base.U (Θ z J k).base.c1)
    (hfΘ : ∀ i w, (t18c4Θ Θ i).base.f w = f i w)
    (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
      K.wm * (t18c4radR i + t18c4radR j) < cubicalRadius (t18c4zR i - t18c4zR j))
    (hUsub : ∀ j, U j ⊆ s18CBall (t18c4zR j) (K.wm * t18c4radR j))
    (hlo : ∀ ε R e b, ∀ i ∈ grid ε R e b,
      R / 4 + K.wm * t18c4radR i ≤ cubicalRadius (t18c4zR i - 0))
    (hhi : ∀ ε R e b, ∀ i ∈ grid ε R e b,
      cubicalRadius (t18c4zR i - 0) + K.wm * t18c4radR i ≤ 4 * R)
    (hxfar : ∀ ε R e b, ∀ i ∈ grid ε R e b,
      12 * t18c4radR i ≤ cubicalRadius (pt₁ R e.1 - t18c4zR i))
    (hyfar : ∀ ε R e b, ∀ i ∈ grid ε R e b,
      12 * t18c4radR i ≤ cubicalRadius (pt₂ R e.2 - t18c4zR i))
    (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
      f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w)
    (hbA : ∀ b, bl * assemblyQ b ≤ bA b) (hArest : K.rG ≤ Arest)
    (hAUp : 0 < AUp) (haD : 0 < aD)
    (hH₀ : ∀ ε ∈ Ioo 0 εMax₀, (AUp + 2 * s18RecEta B₀ C ε) / aD ≤ H₀) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        o14c7Event4 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) t18c4zR t18c4radR aD (assemblyQ b) (t18c4Θ Θ) K.Λ')
      ∃ L : S18LedgerLabelCoreWVC7 p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c,
        L.z = t18c4zR ∧ L.rad = (fun i => 4 * t18c4radR i) ∧ L.gm = 2 ∧ L.wm = K.wm / 4 :=
  o14c7_hlabLCV p D E c AUp ARev pRev pt₁ pt₂ Wm₁ Wm₂ C hpt₁ hpt₂ B₀ nc J θ₀ grid f U F σ r k θ κ
    θb bA c₁ bl Arest H₀ εMax₀ K t18c4zR t18c4radR (t18c4Θ Θ) aD hgDae hgEae hfinae hcpos hc
    t18c4radR_pos (fun i => hΘ i.1 (i.2.1 + 1) i.2.2) hfΘ hsep hUsub hlo hhi hxfar hyfar hvanR
    hFsum hbA hArest hAUp haD hH₀

end PositiveQMetric

end

#print axioms PositiveQMetric.o14c7Event4_subset2
#print axioms PositiveQMetric.o14c7_far_of_meso
#print axioms PositiveQMetric.o14c7_core_build
#print axioms PositiveQMetric.o14c7_core_of_events
#print axioms PositiveQMetric.o14c7_hlabLCV
#print axioms PositiveQMetric.o14c7_holds
