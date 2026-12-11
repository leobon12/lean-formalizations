import PositiveQMetric.S18.PathInsertFieldDC4
import PositiveQMetric.S18.T18Transport
import PositiveQMetric.S18.UnitInvariance

/-!
# D4-LedgerC4: field 4's ledger clause `hlabLCV` of the C4 record

The target `t18pdd_hlabLCV_C4` is the clause `hlabLCV` of `S18PairPredecessorDataRPdC4`
(`S18/PathInsertFieldDC4.lean`): almost surely, a ledger core `S18LedgerLabelCoreWV` over the labels
`fam.biUnion id` of the counted outputs `fam` (outputs in `i11FullOutputEvent3`).

* `t18LedgerSpanEvent`: the per-label clauses an output must carry for the ledger (QAUDIT-9 §I5's
  span clause, in the form `t18sd_commonUnitPath_span_base` gives, with §I5's label-relative bound
  `Λ' · u_{r_i}(z_i)`; the non-interleaving of the labels' working regions; the dyadic unit bin
  `u_{r_i}(z_i) ≤ 2 q S`);
* `t18ledger_core_build`: the ledger core at one realization from the certificates, the crossing,
  the cap and the span event (deterministic; `hobl` by L2 `t18_certificate_transport`);
* `t18ledger_core_of_events`: the same from event 3 and the span event (two cases: `fam = ∅` and not);
* **`t18pdd_hlabLCV_C4`**: the record's clause, from data hypotheses, the three a.s. facts and the
  one named hypothesis `T18LedgerSpanInput` (the span event at every counted output);
* `t18pdd_hlabLCV_E4`: the same clause for the output events `event 3 ∩ span event` (the final
  design's event), with no named hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## The span event -/

/-- **The ledger's per-label output clauses** (QAUDIT-9 §I5, and the two clauses §I's O14 reads but
event 4 lacks; report `D4-LedgerC4.md`). At an output field `g` with profile sum `F`, along the
common discounted unit-speed path `P = s18CommonUnitPath D Sel K x y (g − F)` on `[0, Lc]`, for every
label `i ∈ Z`:
* (span) two visits of `closure (W i)` are at most `Λ' · u_{r_i}(z_i)(g)` apart;
* (non-interleaving) no visit of `closure (W i')`, `i' ∈ Z`, `i' ≠ i`, lies between two visits of
  `closure (W i)`;
* (unit) the label's unit is in the bin: `u_{r_i}(z_i)(g) ≤ 2 q · u_R(0)(g)`. -/
def t18LedgerSpanEvent (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) (R : ℝ)
    (x y : cappedConstraint (0 : Space p.d) R) {Lab : Type} (W : Lab → Set (Space p.d))
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (c : ℝ → ℝ) (Λ' q : ℝ) (Z : Finset Lab)
    (F : C(Space p.d, ℝ)) : Set (Distribution p.d) :=
  {g | ∀ i ∈ Z,
    (∀ τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F))),
      ∀ τ₂ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F))),
      τ₁ ≤ τ₂ →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F)) τ₁ ∈
        closure (W i) →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F)) τ₂ ∈
        closure (W i) →
      τ₂ - τ₁ ≤ Λ' * i11RawUnit p c (radR i) (zR i) g) ∧
    (∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ,
      τ₁ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F))) →
      τ₃ ∈ Icc 0 (s18CommonLength D (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F))) →
      τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F)) τ₁ ∈
        closure (W i) →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F)) τ₂ ∈
        closure (W i') →
      s18CommonUnitPath D Sel (cappedConstraint (0 : Space p.d) R) x y (addFun g (-F)) τ₃ ∈
        closure (W i) → False) ∧
    i11RawUnit p c (radR i) (zR i) g ≤ 2 * q * i11RawUnit p c R 0 g}

/-! ## Deterministic helpers -/

/-- A summed profile equals the label's own profile on the label's ball: the other bumps of a
separated set miss the cubical ball of radius `wm · r_i` about `z_i`. -/
theorem t18ledger_sum_eq_own {d : ℕ} {Lab : Type} [DecidableEq Lab] (f : Lab → Space d → ℝ)
    (G Z : Finset Lab) (hZ : Z ⊆ G) (zR : Lab → Space d) (radR : Lab → ℝ)
    (hradR : ∀ i, 0 < radR i) {wm : ℝ} (hwm : 1 ≤ wm)
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
    {i : Lab} (hi : i ∈ Z) {w : Space d} (hw : w ∈ s18CBall (zR i) (wm * radR i)) :
    ∑ j ∈ Z, f j w = f i w := by
  refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd hi h)
  by_contra hne
  have hsup : w ∈ tsupport (f j) := subset_tsupport _ (Function.mem_support.mpr hne)
  have h1 : cubicalRadius (w - zR j) < radR j := hsuppR j hsup
  have h2 := hsep i (hZ hi) j (hZ hj) (Ne.symm hji)
  have h3 := cubicalRadius_sub_le (zR i) w (zR j)
  rw [cubicalRadius_sub_comm (zR i) w] at h3
  have hw' : cubicalRadius (w - zR i) ≤ wm * radR i := hw
  have hrj := hradR j
  nlinarith

/-! ## The ledger core at one realization -/

open Classical in
/-- **The ledger core at one realization** (QAUDIT-9 §I10 O14, deterministic): from the labels'
certificates at the outputs, the crossing at the base field, the cap and the span event of every
counted output, with the labels inside one separated bin universe `G`. `hobl` is L2
(`t18_certificate_transport`) at weight 1; `hspanB`, `hinter` are the span event read at
`(ω + F_Z) − F_Z = ω`; `Λw i = A i` is the least label budget `Λ' u_{r_i}(z_i)(ω + F_Z)` over the
counted outputs containing `i`. -/
theorem t18ledger_core_build (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) {Lab : Type} [DecidableEq Lab] (G : Finset Lab)
    (U : Lab → Set (Space p.d)) (f : Lab → Space p.d → ℝ) (Fof : Finset Lab → C(Space p.d, ℝ))
    (c : ℝ → ℝ) (bA : ℝ) (n : ℕ) (q δ Cl c₁ Arest bl H₀ : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (ω : Distribution p.d) (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hsph : ∃ a, Tendsto (sphereAvgSeq ω R 0) atTop (𝓝 a))
    (hq : 0 < q) (hcR : 0 < c R) (hc : ∀ r, 0 ≤ c r)
    -- the labels' geometry
    (gm wm : ℝ) (hgm : 2 ≤ gm) (hgw : gm ≤ wm)
    (hradR : ∀ i, 0 < radR i)
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
    (hUsub : ∀ j ∈ G, U j ⊆ s18CBall (zR j) (wm * radR j))
    (hlo : ∀ i ∈ G, R / 4 + wm * radR i ≤ cubicalRadius (zR i - 0))
    (hhi : ∀ i ∈ G, cubicalRadius (zR i - 0) + wm * radR i ≤ 4 * R)
    (hposf : ∀ i ∈ G, ∀ w, 0 < f i w → cubicalRadius (w - zR i) < radR i / 2)
    (hxfar : ∀ i ∈ G, wm * radR i < cubicalRadius ((x : Space p.d) - zR i))
    (hyfar : ∀ i ∈ G, wm * radR i < cubicalRadius ((y : Space p.d) - zR i))
    (hyfar3 : ∀ i ∈ G, 3 * radR i ≤ cubicalRadius ((y : Space p.d) - zR i))
    (hvanR : ∀ i ∈ G, ∀ u : Space p.d, ‖u‖ = 1 → f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ Z, ∀ w, Fof Z w = ∑ i ∈ Z, f i w)
    (hbA : bl * q ≤ bA)
    -- the labels' working data
    (hWopen : ∀ i, IsOpen (Θ i).base.W)
    (hWsub : ∀ i ∈ G, (Θ i).base.W ⊆ s18CBall (zR i) (wm * radR i))
    (hBsub : ∀ i ∈ G, (Θ i).base.B ⊆ s18CBall (zR i) (wm * radR i))
    (hbufB : ∀ i k, (Θ i).base.buffers k ⊆ (Θ i).base.B)
    (hbufK : ∀ i ∈ G, ∀ k, (Θ i).base.buffers k ⊆ cappedConstraint (0 : Space p.d) R)
    (hbuff : ∀ i k, ∀ w ∈ (Θ i).base.buffers k, f i w ≤ 0)
    (hposW : ∀ i w, 0 < f i w → w ∈ (Θ i).base.W)
    (hw : ∀ i w, (Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hfΘ : ∀ i w, (Θ i).base.f w ≤ 0 → f i w ≤ 0)
    (fb : ℝ) (hfb : ∀ i w, -fb ≤ f i w)
    (hΛ' : 0 ≤ Λ') (hAΘ : ∀ i, Λ' * c (radR i) ≤ (Θ i).base.A)
    (rGL : ℝ) (hrGL : 0 ≤ rGL)
    (hrGΘ : ∀ i, (Θ i).base.rGeneral ≤ ENNReal.ofReal (rGL * c (radR i)))
    (hrGA : Real.exp (p.ξ.1 * fb) * rGL ≤ Arest)
    (hUoth : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → ∀ (k : ℕ) (j' : Fin k), U j ⊆ (Θ i).base.other k j')
    -- the charge and the cap
    (charge M : ℝ) (hcharge : 0 < charge) (hM0 : 0 ≤ M)
    (hcap : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) ≤
      ENNReal.ofReal (M * i11RawUnit p c R 0 ω))
    (hH₀ : M / charge ≤ H₀)
    -- the counted outputs
    (fam : Finset (Finset Lab)) (hfamG : ∀ Z ∈ fam, Z ⊆ G)
    (hcert : ∀ Z ∈ fam, ∀ i ∈ Z, addFun ω (Fof Z) ∈ t18Cert D E zR radR Θ i)
    (hspan : ∀ Z ∈ fam, addFun ω (Fof Z) ∈
      t18LedgerSpanEvent p D Sel R x y (fun i => (Θ i).base.W) zR radR c Λ' q Z (Fof Z))
    (hlowC : ∀ i ∈ fam.biUnion id, MiddleShellLowerCrossing (D ω).toExtMetric (zR i) (radR i)
      (charge * q * i11RawUnit p c R 0 ω)) :
    Nonempty (S18LedgerLabelCoreWV p D E Sel R x y ω U f (fam.biUnion id) fam
      (i11RawUnit p c R 0) bA n q δ Cl c₁ Arest bl H₀ Fof c) := by
  set S : ℝ := i11RawUnit p c R 0 ω with hSdef
  have hS : 0 < S := by
    rw [hSdef]; unfold i11RawUnit; exact mul_pos hcR (Real.exp_pos _)
  have hwm1 : 1 ≤ wm := by linarith
  have hlabG : ∀ i ∈ fam.biUnion id, i ∈ G := by
    intro i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    exact hfamG Z hZ hiZ
  have hFown : ∀ Z ∈ fam, ∀ i ∈ Z, ∀ w ∈ s18CBall (zR i) (wm * radR i), Fof Z w = f i w := by
    intro Z hZ i hi w hwB
    rw [hFsum]
    exact t18ledger_sum_eq_own f G Z (hfamG Z hZ) zR radR hradR hwm1 hsuppR hsep hi hwB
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
  set bud : Lab → Finset Lab → ℝ := fun i Z => Λ' * i11RawUnit p c (radR i) (zR i)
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
  exact ⟨{
    hfin := hfin
    z := zR
    rad := radR
    m := fun _ => charge * q * S
    gm := gm
    wm := wm
    hgm := hgm
    hgw := hgw
    hrad := fun i _ => hradR i
    hcolor := fun i hi j hj hij => hsep i (hlabG i hi) j (hlabG j hj) hij
    hUsub := fun j hj => hUsub j (hlabG j hj)
    hlo := fun i hi => hlo i (hlabG i hi)
    hhi := fun i hi => hhi i (hlabG i hi)
    hposf := fun i hi => hposf i (hlabG i hi)
    hyfar := fun i hi => hyfar3 i (hlabG i hi)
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
    hWsub := fun i hi => hWsub i (hlabG i hi)
    Bt := fun i => (Θ i).base.Bt
    U' := fun i => (Θ i).base.U
    A := Λw
    b' := fun i => (Θ i).base.b
    c1' := fun i => (Θ i).base.c1
    W₀ := fun _ => 1
    hposW := fun i _ w hw' => hposW i w hw'
    hW₀ := fun _ _ => zero_le_one
    Oth := fun Z _ => ⋃ j ∈ (fam.biUnion id) \ Z, U j
    hOth := fun Z _ i _ j hj => subset_biUnion_of_mem (u := fun j => U j) hj
    buffers := fun i => (Θ i).base.buffers
    hbufK := fun i hi => hbufK i (hlabG i hi)
    hbufB := fun i hi k => (hbufB i k).trans (hBsub i (hlabG i hi))
    hbuff := fun i _ k => hbuff i k
    rI := fun _ => ⊤
    hobl := by
      intro Z hZ i hi k cd hdom
      have hiG : i ∈ G := hfamG Z hZ hi
      set cZ : ℝ := sphereAvg (addFun ω (Fof Z)) (radR i) (zR i) with hcZ
      have hBown : ∀ w ∈ (Θ i).base.B, Fof Z w = f i w :=
        fun w hwB => hFown Z hZ i hi w (hBsub i hiG hwB)
      have hwF : ∀ w ∈ (Θ i).base.B,
          (Θ i).base.w.toContinuousMap w * Real.exp (p.ξ.1 * Fof Z w) = 1 := by
        intro w hwB
        rw [hw i w, hBown w hwB, ← Real.exp_add]
        rw [show -p.ξ.1 * f i w + p.ξ.1 * f i w = 0 by ring, Real.exp_zero]
      have hfbZ : ∀ k', ∀ w ∈ (Θ i).base.buffers k', -fb ≤ Fof Z w := by
        intro k' w hwb
        rw [hBown w (hbufB i k' hwb)]
        exact hfb i w
      have hOthZ : ∀ (k' : ℕ) (j' : Fin k'),
          (⋃ j ∈ (fam.biUnion id) \ Z, U j) ⊆ (Θ i).base.other k' j' := by
        intro k' j'
        refine iUnion₂_subset fun j hj => ?_
        obtain ⟨hjl, hjZ⟩ := Finset.mem_sdiff.mp hj
        exact hUoth i hiG j (hlabG j hjl) (fun hij => hjZ (hij ▸ hi)) k' j'
      have hA' : Real.exp (-(p.ξ.1 * cZ)) * Λw i ≤ (Θ i).base.A := by
        have h1 : Λw i ≤ Λ' * (c (radR i) * Real.exp (p.ξ.1 * cZ)) := hΛle i Z hZ hi
        have h2 : Real.exp (-(p.ξ.1 * cZ)) * (Λ' * (c (radR i) * Real.exp (p.ξ.1 * cZ))) =
            Λ' * c (radR i) := by
          rw [show Real.exp (-(p.ξ.1 * cZ)) * (Λ' * (c (radR i) * Real.exp (p.ξ.1 * cZ))) =
              Λ' * c (radR i) * (Real.exp (-(p.ξ.1 * cZ)) * Real.exp (p.ξ.1 * cZ)) by ring,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        calc Real.exp (-(p.ξ.1 * cZ)) * Λw i
            ≤ Real.exp (-(p.ξ.1 * cZ)) * (Λ' * (c (radR i) * Real.exp (p.ξ.1 * cZ))) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = Λ' * c (radR i) := h2
          _ ≤ (Θ i).base.A := hAΘ i
      have hunit : c (radR i) * Real.exp (p.ξ.1 * cZ) ≤ 2 * q * S := by
        have h := ((hspan Z hZ) i hi).2.2
        rw [huF Z hZ] at h
        exact h
      have hrG : ENNReal.ofReal (Real.exp (p.ξ.1 * (cZ + fb))) * (Θ i).base.rGeneral ≤
          ENNReal.ofReal (2 * Arest * q * S) := by
        calc ENNReal.ofReal (Real.exp (p.ξ.1 * (cZ + fb))) * (Θ i).base.rGeneral
            ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * (cZ + fb))) *
                ENNReal.ofReal (rGL * c (radR i)) := by gcongr; exact hrGΘ i
          _ = ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * rGL *
                (c (radR i) * Real.exp (p.ξ.1 * cZ))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 1
              rw [show p.ξ.1 * (cZ + fb) = p.ξ.1 * cZ + p.ξ.1 * fb by ring, Real.exp_add]
              ring
          _ ≤ ENNReal.ofReal (Arest * (2 * q * S)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h0 : 0 ≤ c (radR i) * Real.exp (p.ξ.1 * cZ) :=
                mul_nonneg (hc _) (Real.exp_pos _).le
              have h0' : 0 ≤ Real.exp (p.ξ.1 * fb) * rGL :=
                mul_nonneg (Real.exp_pos _).le hrGL
              have h2qS : 0 ≤ 2 * q * S := by positivity
              calc Real.exp (p.ξ.1 * fb) * rGL * (c (radR i) * Real.exp (p.ξ.1 * cZ))
                  ≤ Real.exp (p.ξ.1 * fb) * rGL * (2 * q * S) :=
                    mul_le_mul_of_nonneg_left hunit h0'
                _ ≤ Arest * (2 * q * S) := mul_le_mul_of_nonneg_right hrGA h2qS
          _ = ENNReal.ofReal (2 * Arest * q * S) := by congr 1; ring
      exact t18_certificate_transport p D E hωD hωE (Fof Z) (hcert Z hZ i hi) hwF hfbZ
        (hfΘ i) hOthZ hA' hrG ((Θ i).base.U) ((Θ i).base.b) ((Θ i).base.c1) k cd hdom
    hWopen := fun i _ => hWopen i
    hxW := fun i hi hxW => by
      have h := hWsub i (hlabG i hi) hxW
      have h' : cubicalRadius ((x : Space p.d) - zR i) ≤ wm * radR i := h
      linarith [hxfar i (hlabG i hi)]
    hyW := fun i hi hyW => by
      have h := hWsub i (hlabG i hi) hyW
      have h' : cubicalRadius ((y : Space p.d) - zR i) ≤ wm * radR i := h
      linarith [hyfar i (hlabG i hi)]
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
    hAΛ := fun i _ => by simp only [one_mul]; exact le_rfl }⟩


open Classical in
/-- **The ledger core at one realization from event 3 and the span event.** If `fam = ∅` the core
has no labels: its charge is chosen so that `hcap` and `hH₀` hold with `M = D_ω[K](x, y)/S`. Otherwise
the charge is the event's `aD` and `M = AUp + 2η`: the cap and the crossing are read off event 3 at
`g = ω + F_Z`, with `D_{g − F_Z} = D_ω` and `u(g) = S` (`huF`), as `t18pdc4_ledger_hlow_of_event3`. -/
theorem t18ledger_core_of_events (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {R : ℝ}
    (x y : cappedConstraint (0 : Space p.d) R) {Lab : Type} [DecidableEq Lab] (G : Finset Lab)
    (U : Lab → Set (Space p.d)) (f : Lab → Space p.d → ℝ) (Fof : Finset Lab → C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θd bA : ℝ) (n : ℕ) (q δ Cl c₁ Arest bl H₀ AUpη aD : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (ω : Distribution p.d) (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E)
    (hfin : (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R) (x, y) < ⊤)
    (hsph : ∃ a, Tendsto (sphereAvgSeq ω R 0) atTop (𝓝 a))
    (hq : 0 < q) (hcR : 0 < c R) (hc : ∀ r, 0 ≤ c r)
    (gm wm : ℝ) (hgm : 2 ≤ gm) (hgw : gm ≤ wm)
    (hradR : ∀ i, 0 < radR i)
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
    (hsep : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
    (hUsub : ∀ j ∈ G, U j ⊆ s18CBall (zR j) (wm * radR j))
    (hlo : ∀ i ∈ G, R / 4 + wm * radR i ≤ cubicalRadius (zR i - 0))
    (hhi : ∀ i ∈ G, cubicalRadius (zR i - 0) + wm * radR i ≤ 4 * R)
    (hposf : ∀ i ∈ G, ∀ w, 0 < f i w → cubicalRadius (w - zR i) < radR i / 2)
    (hxfar : ∀ i ∈ G, wm * radR i < cubicalRadius ((x : Space p.d) - zR i))
    (hyfar : ∀ i ∈ G, wm * radR i < cubicalRadius ((y : Space p.d) - zR i))
    (hyfar3 : ∀ i ∈ G, 3 * radR i ≤ cubicalRadius ((y : Space p.d) - zR i))
    (hvanR : ∀ i ∈ G, ∀ u : Space p.d, ‖u‖ = 1 → f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ Z, ∀ w, Fof Z w = ∑ i ∈ Z, f i w)
    (hbA : bl * q ≤ bA)
    (hWopen : ∀ i, IsOpen (Θ i).base.W)
    (hWsub : ∀ i ∈ G, (Θ i).base.W ⊆ s18CBall (zR i) (wm * radR i))
    (hBsub : ∀ i ∈ G, (Θ i).base.B ⊆ s18CBall (zR i) (wm * radR i))
    (hbufB : ∀ i k, (Θ i).base.buffers k ⊆ (Θ i).base.B)
    (hbufK : ∀ i ∈ G, ∀ k, (Θ i).base.buffers k ⊆ cappedConstraint (0 : Space p.d) R)
    (hbuff : ∀ i k, ∀ w ∈ (Θ i).base.buffers k, f i w ≤ 0)
    (hposW : ∀ i w, 0 < f i w → w ∈ (Θ i).base.W)
    (hw : ∀ i w, (Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hfΘ : ∀ i w, (Θ i).base.f w ≤ 0 → f i w ≤ 0)
    (fb : ℝ) (hfb : ∀ i w, -fb ≤ f i w)
    (hΛ' : 0 ≤ Λ') (hAΘ : ∀ i, Λ' * c (radR i) ≤ (Θ i).base.A)
    (rGL : ℝ) (hrGL : 0 ≤ rGL)
    (hrGΘ : ∀ i, (Θ i).base.rGeneral ≤ ENNReal.ofReal (rGL * c (radR i)))
    (hrGA : Real.exp (p.ξ.1 * fb) * rGL ≤ Arest)
    (hUoth : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → ∀ (k : ℕ) (j' : Fin k), U j ⊆ (Θ i).base.other k j')
    (haD : 0 < aD) (hAUpη : 0 < AUpη) (hH₀ : AUpη / aD ≤ H₀)
    (fam : Finset (Finset Lab)) (hfamG : ∀ Z ∈ fam, Z ⊆ G)
    (hfam3 : ∀ Z ∈ fam, addFun ω (Fof Z) ∈ i11FullOutputEvent3 p D E Sel f U Z (Fof Z)
      (cappedConstraint (0 : Space p.d) R) x y c R θd bA c₁ n Cl δ AUpη zR radR aD q
      (t18Cert D E zR radR Θ))
    (hspan : ∀ Z ∈ fam, addFun ω (Fof Z) ∈
      t18LedgerSpanEvent p D Sel R x y (fun i => (Θ i).base.W) zR radR c Λ' q Z (Fof Z)) :
    Nonempty (S18LedgerLabelCoreWV p D E Sel R x y ω U f (fam.biUnion id) fam
      (i11RawUnit p c R 0) bA n q δ Cl c₁ Arest bl H₀ Fof c) := by
  set S : ℝ := i11RawUnit p c R 0 ω with hSdef
  have hS : 0 < S := by
    rw [hSdef]; unfold i11RawUnit; exact mul_pos hcR (Real.exp_pos _)
  have hH₀pos : 0 < H₀ := lt_of_lt_of_le (div_pos hAUpη haD) hH₀
  have hcert : ∀ Z ∈ fam, ∀ i ∈ Z, addFun ω (Fof Z) ∈ t18Cert D E zR radR Θ i :=
    fun Z hZ i hi => (hfam3 Z hZ).2 i hi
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
    refine t18ledger_core_build p D E Sel x y G U f Fof c bA n q δ Cl c₁ Arest bl H₀ zR radR Θ Λ'
      ω hωD hωE hfin hsph hq hcR hc gm wm hgm hgw hradR hsuppR hsep hUsub hlo hhi hposf hxfar
      hyfar hyfar3 hvanR hFsum hbA hWopen hWsub hBsub hbufB hbufK hbuff hposW hw hfΘ fb hfb hΛ'
      hAΘ rGL hrGL hrGΘ hrGA hUoth ((M₀ + 1) / H₀) M₀ (div_pos (by linarith) hH₀pos) hM₀0 ?_ ?_
      fam hfamG hcert hspan ?_
    · rw [hM₀, div_mul_cancel₀ _ hS.ne', ENNReal.ofReal_toReal hfin.ne]
    · rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    · intro i hi
      rw [hfam] at hi
      simp at hi
  · -- some counted output: the event's charge `aD` and cap `AUpη`
    obtain ⟨Z₀, hZ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hfam
    refine t18ledger_core_build p D E Sel x y G U f Fof c bA n q δ Cl c₁ Arest bl H₀ zR radR Θ Λ'
      ω hωD hωE hfin hsph hq hcR hc gm wm hgm hgw hradR hsuppR hsep hUsub hlo hhi hposf hxfar
      hyfar hyfar3 hvanR hFsum hbA hWopen hWsub hBsub hbufB hbufK hbuff hposW hw hfΘ fb hfb hΛ'
      hAΘ rGL hrGL hrGΘ hrGA hUoth aD AUpη haD hAUpη.le ?_ hH₀ fam hfamG hcert hspan ?_
    · have hmem := hfam3 Z₀ hZ₀
      have hcap := hmem.1.1.2
      have hdrop := hmem.1.1.1.1.1.2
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
      have hcr := (hfam3 Z hZ).1.2 i hiZ
      rw [addFun_neg, huF Z hZ] at hcr
      exact hcr

/-! ## The record's clause -/

open Classical in
/-- **The one named hypothesis** (QAUDIT-9 §I5; L3-Span finding D): almost surely, every counted
output of the C4 record's `hlabLCV` (output field `ω + F_Z` in `i11FullOutputEvent3`) carries the
span event `t18LedgerSpanEvent` at its labels' working regions `(Θ i).base.W`. Field 4's final design
adds these clauses to the output event (event 4), where this hypothesis holds by membership
(`t18pdd_hlabLCV_E4`). Same binder prefix as `hlabLCV`. -/
def T18LedgerSpanInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Θ : Lab → T18PDc3bArmData p.d) (aD Λ' : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
    ∀ Z ∈ ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ)),
      addFun ω (F ε R e b m Z) ∈ t18LedgerSpanEvent p D (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun i => (Θ i).base.W) zR radR c Λ' (assemblyQ b) Z
        (F ε R e b m Z)

open Classical in
/-- **D4-LedgerC4: the C4 record's ledger clause `hlabLCV`** (QAUDIT-9 §H4 "D4", §I10 O14), verbatim,
for record data satisfying the design hypotheses (labels' geometry, the bin universe's separation,
the label data's regions, weight and thresholds in the label unit, the profile sums), at a.s. good
fields with a.s. finite constrained menu distances, from the one named hypothesis
`T18LedgerSpanInput` (the span event at every counted output). -/
theorem t18pdd_hlabLCV_C4 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C : ℝ)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
    (c₁ bl Arest H₀ εMax₀ : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (aD : ℝ)
    -- the three almost-sure facts
    (hgDae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D)
    (hgEae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E)
    (hfinae : ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤)
    -- the unit profile
    (hcpos : ∀ R, 0 < R → 0 < c R) (hc : ∀ r, 0 ≤ c r)
    -- the labels' geometry and the bin universes
    (gm wm : ℝ) (hgm : 2 ≤ gm) (hgw : gm ≤ wm)
    (hradR : ∀ i, 0 < radR i)
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
    (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
      wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
    (hUsub : ∀ j, U j ⊆ s18CBall (zR j) (wm * radR j))
    (hlo : ∀ ε R e b, ∀ i ∈ grid ε R e b, R / 4 + wm * radR i ≤ cubicalRadius (zR i - 0))
    (hhi : ∀ ε R e b, ∀ i ∈ grid ε R e b, cubicalRadius (zR i - 0) + wm * radR i ≤ 4 * R)
    (hposf : ∀ i w, 0 < f i w → cubicalRadius (w - zR i) < radR i / 2)
    (hxfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, wm * radR i < cubicalRadius (pt₁ R e.1 - zR i))
    (hyfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, wm * radR i < cubicalRadius (pt₂ R e.2 - zR i))
    (hyfar3 : ∀ ε R e b, ∀ i ∈ grid ε R e b, 3 * radR i ≤ cubicalRadius (pt₂ R e.2 - zR i))
    (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
      f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w)
    (hbA : ∀ b, bl * assemblyQ b ≤ bA b)
    -- the labels' working data
    (hWopen : ∀ i, IsOpen (Θ i).base.W)
    (hWsub : ∀ i, (Θ i).base.W ⊆ s18CBall (zR i) (wm * radR i))
    (hBsub : ∀ i, (Θ i).base.B ⊆ s18CBall (zR i) (wm * radR i))
    (hbufB : ∀ i k, (Θ i).base.buffers k ⊆ (Θ i).base.B)
    (hbufK : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ k,
      (Θ i).base.buffers k ⊆ cappedConstraint (0 : Space p.d) R)
    (hbuff : ∀ i k, ∀ w ∈ (Θ i).base.buffers k, f i w ≤ 0)
    (hposW : ∀ i w, 0 < f i w → w ∈ (Θ i).base.W)
    (hw : ∀ i w, (Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hfΘ : ∀ i w, (Θ i).base.f w ≤ 0 → f i w ≤ 0)
    (fb : ℝ) (hfb : ∀ i w, -fb ≤ f i w)
    (Λ' : ℝ) (hΛ' : 0 ≤ Λ') (hAΘ : ∀ i, Λ' * c (radR i) ≤ (Θ i).base.A)
    (rGL : ℝ) (hrGL : 0 ≤ rGL)
    (hrGΘ : ∀ i, (Θ i).base.rGeneral ≤ ENNReal.ofReal (rGL * c (radR i)))
    (hrGA : Real.exp (p.ξ.1 * fb) * rGL ≤ Arest)
    (hUoth : ∀ i j, i ≠ j → ∀ (k : ℕ) (j' : Fin k), U j ⊆ (Θ i).base.other k j')
    -- the charges
    (hAUp : 0 < AUp) (haD : 0 < aD)
    (hH₀ : ∀ ε ∈ Ioo 0 εMax₀, (AUp + 2 * s18RecEta B₀ C ε) / aD ≤ H₀)
    -- the one named hypothesis: the span event at every counted output
    (hspanIn : T18LedgerSpanInput p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ nc J θ₀
      grid f U F σ r k θ κ θb bA c₁ εMax₀ zR radR Θ aD Λ') :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c) := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hgDae, hgEae, hfinae R hR e,
    (i11_isNormalizedLGF_id p).1.ae_exists_tendsto_sphereAvgSeq (i11_two_le_dim p) hR 0,
    hspanIn Sel hSel ε hε R hR hdens e he b hb m hm] with ω hωD hωE hfin hsph hspan
  intro fam
  have hη : 0 ≤ s18RecEta B₀ C ε := le_max_right _ _
  exact t18ledger_core_of_events p D E (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
    ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (grid ε R e b) U f (F ε R e b m) c (θb b) (bA b) ⌈κ * (m : ℝ)⌉₊
    (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (AUp + 2 * s18RecEta B₀ C ε) aD zR radR Θ Λ' ω
    hωD hωE hfin hsph (assemblyQ_pos b) (hcpos R hR) hc gm wm hgm hgw hradR hsuppR
    (hsep ε R e b) (fun j _ => hUsub j) (hlo ε R e b) (hhi ε R e b) (fun i _ => hposf i)
    (hxfar ε R e b) (hyfar ε R e b) (hyfar3 ε R e b) (hvanR ε R e b) (hFsum ε R e b m) (hbA b)
    hWopen (fun i _ => hWsub i) (fun i _ => hBsub i) hbufB (hbufK ε R e b) hbuff hposW hw hfΘ
    fb hfb hΛ' hAΘ rGL hrGL hrGΘ hrGA (fun i _ j _ hij => hUoth i j hij) haD (by linarith)
    (hH₀ ε hε) fam
    (fun Z hZ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1)
    (fun Z hZ => (Finset.mem_filter.mp hZ).2) hspan

open Classical in
/-- **The ledger clause for the final design's output event** `event 3 ∩ t18LedgerSpanEvent`
(QAUDIT-9 §I5's event 4 with the non-interleaving and unit clauses): `hlabLCV`'s form with this event,
with no named hypothesis. -/
theorem t18pdd_hlabLCV_E4 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (AUp ARev pRev : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C : ℝ)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
    (c₁ bl Arest H₀ εMax₀ : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (aD : ℝ)
    (hgDae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D)
    (hgEae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E)
    (hfinae : ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤)
    (hcpos : ∀ R, 0 < R → 0 < c R) (hc : ∀ r, 0 ≤ c r)
    (gm wm : ℝ) (hgm : 2 ≤ gm) (hgw : gm ≤ wm)
    (hradR : ∀ i, 0 < radR i)
    (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i})
    (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
      wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
    (hUsub : ∀ j, U j ⊆ s18CBall (zR j) (wm * radR j))
    (hlo : ∀ ε R e b, ∀ i ∈ grid ε R e b, R / 4 + wm * radR i ≤ cubicalRadius (zR i - 0))
    (hhi : ∀ ε R e b, ∀ i ∈ grid ε R e b, cubicalRadius (zR i - 0) + wm * radR i ≤ 4 * R)
    (hposf : ∀ i w, 0 < f i w → cubicalRadius (w - zR i) < radR i / 2)
    (hxfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, wm * radR i < cubicalRadius (pt₁ R e.1 - zR i))
    (hyfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, wm * radR i < cubicalRadius (pt₂ R e.2 - zR i))
    (hyfar3 : ∀ ε R e b, ∀ i ∈ grid ε R e b, 3 * radR i ≤ cubicalRadius (pt₂ R e.2 - zR i))
    (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
      f i ((0 : Space p.d) + R • u) = 0)
    (hFsum : ∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w)
    (hbA : ∀ b, bl * assemblyQ b ≤ bA b)
    (hWopen : ∀ i, IsOpen (Θ i).base.W)
    (hWsub : ∀ i, (Θ i).base.W ⊆ s18CBall (zR i) (wm * radR i))
    (hBsub : ∀ i, (Θ i).base.B ⊆ s18CBall (zR i) (wm * radR i))
    (hbufB : ∀ i k, (Θ i).base.buffers k ⊆ (Θ i).base.B)
    (hbufK : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ k,
      (Θ i).base.buffers k ⊆ cappedConstraint (0 : Space p.d) R)
    (hbuff : ∀ i k, ∀ w ∈ (Θ i).base.buffers k, f i w ≤ 0)
    (hposW : ∀ i w, 0 < f i w → w ∈ (Θ i).base.W)
    (hw : ∀ i w, (Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w))
    (hfΘ : ∀ i w, (Θ i).base.f w ≤ 0 → f i w ≤ 0)
    (fb : ℝ) (hfb : ∀ i w, -fb ≤ f i w)
    (Λ' : ℝ) (hΛ' : 0 ≤ Λ') (hAΘ : ∀ i, Λ' * c (radR i) ≤ (Θ i).base.A)
    (rGL : ℝ) (hrGL : 0 ≤ rGL)
    (hrGΘ : ∀ i, (Θ i).base.rGeneral ≤ ENNReal.ofReal (rGL * c (radR i)))
    (hrGA : Real.exp (p.ξ.1 * fb) * rGL ≤ Arest)
    (hUoth : ∀ i j, i ≠ j → ∀ (k : ℕ) (j' : Fin k), U j ⊆ (Θ i).base.other k j')
    (hAUp : 0 < AUp) (haD : 0 < aD)
    (hH₀ : ∀ ε ∈ Ioo 0 εMax₀, (AUp + 2 * s18RecEta B₀ C ε) / aD ≤ H₀) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) ∩
        t18LedgerSpanEvent p D (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
          (fun i => (Θ i).base.W) zR radR c Λ' (assemblyQ b) Z (F ε R e b m Z))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c) := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hgDae, hgEae, hfinae R hR e,
    (i11_isNormalizedLGF_id p).1.ae_exists_tendsto_sphereAvgSeq (i11_two_le_dim p) hR 0]
    with ω hωD hωE hfin hsph
  intro fam
  have hη : 0 ≤ s18RecEta B₀ C ε := le_max_right _ _
  exact t18ledger_core_of_events p D E (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
    ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (grid ε R e b) U f (F ε R e b m) c (θb b) (bA b) ⌈κ * (m : ℝ)⌉₊
    (assemblyQ b) (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (AUp + 2 * s18RecEta B₀ C ε) aD zR radR Θ Λ' ω
    hωD hωE hfin hsph (assemblyQ_pos b) (hcpos R hR) hc gm wm hgm hgw hradR hsuppR
    (hsep ε R e b) (fun j _ => hUsub j) (hlo ε R e b) (hhi ε R e b) (fun i _ => hposf i)
    (hxfar ε R e b) (hyfar ε R e b) (hyfar3 ε R e b) (hvanR ε R e b) (hFsum ε R e b m) (hbA b)
    hWopen (fun i _ => hWsub i) (fun i _ => hBsub i) hbufB (hbufK ε R e b) hbuff hposW hw hfΘ
    fb hfb hΛ' hAΘ rGL hrGL hrGΘ hrGA (fun i _ j _ hij => hUoth i j hij) haD (by linarith)
    (hH₀ ε hε) fam
    (fun Z hZ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1)
    (fun Z hZ => ((Finset.mem_filter.mp hZ).2).1) (fun Z hZ => ((Finset.mem_filter.mp hZ).2).2)

end PositiveQMetric

end

#print axioms PositiveQMetric.t18ledger_sum_eq_own
#print axioms PositiveQMetric.t18ledger_core_build
#print axioms PositiveQMetric.t18ledger_core_of_events
#print axioms PositiveQMetric.t18pdd_hlabLCV_C4
#print axioms PositiveQMetric.t18pdd_hlabLCV_E4
