import PositiveQMetric.S18.O1FrameWit

/-!
# O1-Geo, round 6 (b): the amplification with the middle crossing retained

A first reduction of `O1WitnessInputAll` through O1-Placed's amplified event `T18D1R4DistRW` would need Lemma
13.30 to localize from that event. **It cannot.** `T18D1R4DistRW` is the *distance form* of the capped witness.
It keeps only two points `a`, `b` on the middle boundaries and the internal distances in the whole constraint
`K = {R/4 ≤ |· − x| ≤ 4R}`. The capped witness's middle crossing, which lies in `{R ≤ |·| ≤ 2R}`, is lost.
Lemma 13.30's localization (4285–4300) cuts that middle crossing into short pieces. The pieces lie in the middle
shell, so a short global `D`-path between their ends cannot leave `K`, and the constrained discrepancy becomes a
global one. From the distance form alone, the `E`-near-geodesic in `K` may run along `∂K`, where the constrained
discrepancy says nothing about global distances.

**Repair (this file).** Keep the middle crossing in a Weyl-robust form. Use the *middle distance witness*
`O1MidWitness`: two points of the middle shell `Mid = {R ≤ |· − x| ≤ 2R}` whose `E`-internal distance **in
`Mid`** is capped and, scaled by `c`, strictly below their `D`-internal distance **in `K`**. Then:
* the capped witness gives it (`o1w_capped_midWitness`: the internal distance in `Mid` is at most the length of
  the middle crossing);
* Weyl scaling moves it by the same factors as the distance form (`o1w_midWitness_transfer`,
  `o1w_mid_sandwich`);
* it is universally measurable (`o1w_uMeasurable_midFineEv`);
* it is local (`o1w_midFineEv_congr`).

So D1-R4's fine transfer and O1-Placed's amplification go through verbatim (`o1w_mid_fineTransfer`,
`o1w_mid_outer_trials`; the proofs are those of `t18d1r4_fineTransfer` and `o1p_outer_trials` with the event
replaced). The reduction `o1wit_of_midLoc : O1MidLocInput p → O1WitnessInputAll p` (`O1WitAmp.lean`) then needs only
Lemma 13.30's localization from the middle distance witness, which is proved there almost surely
(`o1w_midLoc_holds`, deterministic core `o1w_loc_det` in `O1WitLoc.lean`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology ProbabilityTheory LQGMetric.MetricGeometry HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. The middle distance witness -/

/-- The middle shell `{R ≤ |· − x| ≤ 2R}` of the capped witness's middle crossing. -/
def o1wMid1 {d : ℕ} (x : Space d) (R : ℝ) : Set (Space d) :=
  {y | R ≤ cubicalRadius (y - x) ∧ cubicalRadius (y - x) ≤ 2 * R}

theorem o1wMid1_sub {d : ℕ} (x : Space d) (R : ℝ) : o1wMid1 x R ⊆ cappedConstraint x R := by
  intro y hy
  have hR : 0 ≤ R := by linarith [hy.1.trans hy.2]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem isCompact_o1wMid1 {d : ℕ} (x : Space d) (R : ℝ) : IsCompact (o1wMid1 x R) := by
  have hc := s18_continuous_cubicalRadius_sub x
  have hcl : IsClosed (o1wMid1 x R) :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  exact (isCompact_cappedConstraint x R).of_isClosed_subset hcl (o1wMid1_sub x R)

/-- The inclusion of the middle shell into the constraint. -/
def o1wInc {d : ℕ} {x : Space d} {R : ℝ} (a : o1wMid1 x R) : cappedConstraint x R :=
  ⟨a, o1wMid1_sub x R a.2⟩

/-- **The middle distance witness** at `(x, R)`: points `a, b` of the middle shell whose `A`-internal distance in
the middle shell is at most `AH s` and, scaled by `c`, strictly below their `B`-internal distance in the
constraint. -/
def O1MidWitness {d : ℕ} (A B : ExtMetric (Space d)) (x : Space d) (R c s AH : ℝ) : Prop :=
  ∃ a b : o1wMid1 x R,
    A.internal (o1wMid1 x R) (a, b) ≤ ENNReal.ofReal (AH * s) ∧
    ENNReal.ofReal c * A.internal (o1wMid1 x R) (a, b) <
      B.internal (cappedConstraint x R) (o1wInc a, o1wInc b)

/-- **The relaxed middle event** (reserve `ρ`): the middle distance witness of the reverse pair `(E, D)` at the
trial centre `x`, radius `64^j`, threshold `ρ b₂`, cap `ARev / ρ`, raw unit `s_{64^j}(x)`. -/
def o1wMidRW (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ : ℝ) :
    ℝ → Space p.d → ℤ → Set (Distribution p.d) :=
  fun b₂ x j => {h | O1MidWitness (i11Metric E h) (i11Metric D h) x ((64 : ℝ) ^ j)
    (ρ * b₂) (i11RawUnit p c ((64 : ℝ) ^ j) x h) (ARev / ρ)}

/-- The fine middle event: the middle distance witness of the field itself, constants `(c₁, AH₁)`. -/
def o1wMidFineEv (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (x : Space p.d) (R c₁ AH₁ : ℝ) :
    Set (Distribution p.d) :=
  {φ | O1MidWitness (i11Metric E φ) (i11Metric D φ) x R c₁ (i11RawUnit p c R x φ) AH₁}

/-- The trial form of the marks event with the relaxed middle event. -/
def o1wMidTrialMarks (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) {m n : ℕ}
    (zc : Fin m → Fin n → Space p.d) (j : ℤ) : Set (Distribution p.d) :=
  ⋂ i : Fin m, ⋃ k : Fin n, o1wMidRW p D E c ARev ρ b₂ (zc i k) j

/-- **A capped witness is a middle distance witness** with the same constants: its middle crossing is a curve in
the middle shell, so the internal distance there is at most its length. -/
theorem o1w_capped_midWitness {d : ℕ} {A B : ExtMetric (Space d)} {x : Space d}
    {R c s AH : ℝ} (h : CappedWitness A B x R c s AH) :
    O1MidWitness A B x R c s AH := by
  obtain ⟨a, b, P, u, v, hab, -, hunit, -, hlen, -, -, hau, huv, hvb, -, -, hmid, hlt⟩ := h
  have hlenuv : A.len (fun t => (P t : Space d)) u v = ENNReal.ofReal (v - u) :=
    e24_unitSpeed_len A hunit hau huv.le hvb
  have hcont : ContinuousOn (A.pt ∘ fun t => (P t : Space d)) (Icc u v) :=
    (t18d1r4_continuousOn_of_unitSpeed hunit).mono (Icc_subset_Icc hau hvb)
  have hmaps : MapsTo (fun t => (P t : Space d)) (Icc u v) (o1wMid1 x R) := fun t ht => hmid t ht
  have hint := A.internal_le_len (o1wMid1 x R) ⟨huv.le, hcont⟩ hmaps
  refine ⟨⟨P u, hmaps (left_mem_Icc.2 huv.le)⟩, ⟨P v, hmaps (right_mem_Icc.2 huv.le)⟩, ?_, ?_⟩
  · refine hint.trans ?_
    rw [hlenuv]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact lt_of_le_of_lt (by gcongr) hlt

/-- **Exact transfer of the middle distance witness** under two-sided comparison of the internal metrics
(`A' ≤ e^β A` on the middle shell, `B' ≥ e^α B` on the constraint) and a unit moved by `e^γ`. -/
theorem o1w_midWitness_transfer {d : ℕ} {A B A' B' : ExtMetric (Space d)} {x : Space d}
    {R c s AH s' kc kA α β γ : ℝ}
    (hW : O1MidWitness A B x R c s AH)
    (hA : ∀ u v : o1wMid1 x R, A'.internal (o1wMid1 x R) (u, v) ≤
      ENNReal.ofReal (Real.exp β) * A.internal (o1wMid1 x R) (u, v))
    (hB : ∀ u v : cappedConstraint x R, ENNReal.ofReal (Real.exp α) *
      B.internal (cappedConstraint x R) (u, v) ≤ B'.internal (cappedConstraint x R) (u, v))
    (hs : s' = s * Real.exp γ) (hkc0 : 0 ≤ kc) (hkc : kc ≤ Real.exp (α - β))
    (hkA : Real.exp (β - γ) ≤ kA) :
    O1MidWitness A' B' x R (c * kc) s' (AH * kA) := by
  obtain ⟨a, b, hlen, hlt⟩ := hW
  refine ⟨a, b, ?_, ?_⟩
  · calc A'.internal _ (a, b) ≤ ENNReal.ofReal (Real.exp β) * A.internal _ (a, b) := hA a b
      _ ≤ ENNReal.ofReal (Real.exp β) * ENNReal.ofReal (AH * s) := by gcongr
      _ = ENNReal.ofReal (AH * s' * Real.exp (β - γ)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos β).le, hs]
          congr 1
          rw [Real.exp_sub]
          field_simp
      _ ≤ ENNReal.ofReal (AH * s' * kA) := t18d1r4_ofReal_mul_mono _ (Real.exp_pos _).le hkA
      _ = ENNReal.ofReal (AH * kA * s') := by ring_nf
  · have hpos : ENNReal.ofReal (Real.exp α) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos α
    have htop : ENNReal.ofReal (Real.exp α) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ENNReal.ofReal (c * kc) * A'.internal _ (a, b)
        ≤ ENNReal.ofReal (c * Real.exp (α - β)) *
            (ENNReal.ofReal (Real.exp β) * A.internal _ (a, b)) :=
          mul_le_mul' (t18d1r4_ofReal_mul_mono c hkc0 hkc) (hA a b)
      _ = ENNReal.ofReal (Real.exp α) * (ENNReal.ofReal c * A.internal _ (a, b)) := by
          rcases le_total 0 c with hc | hc
          · rw [ENNReal.ofReal_mul hc, ← mul_assoc, mul_assoc (ENNReal.ofReal c),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]
            ring
          · rw [ENNReal.ofReal_of_nonpos hc, ENNReal.ofReal_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le)]
            simp
      _ < ENNReal.ofReal (Real.exp α) * B.internal _ (o1wInc a, o1wInc b) := by
          rw [mul_comm (ENNReal.ofReal (Real.exp α)), mul_comm (ENNReal.ofReal (Real.exp α))]
          exact ENNReal.mul_lt_mul_left hpos htop hlt
      _ ≤ B'.internal _ (o1wInc a, o1wInc b) := hB (o1wInc a) (o1wInc b)

/-! ## §2. The deterministic sandwich (as `t18d1r4_sandwich`) -/

theorem o1w_mid_sandwich (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) {x : Space p.d}
    {R ρ' δ : ℝ} (hρ' : 0 < ρ') (hcap : cappedConstraint x R ⊆ Metric.ball x ρ')
    (hsph : Metric.sphere x |R| ⊆ Metric.ball x ρ') (φ : Distribution p.d)
    (g₀ : C(Space p.d, ℝ)) (hG : T18D1R4PairGood p D E R x (t18taNorm (φ + ofCont g₀)))
    (hosc : ∀ y ∈ Metric.ball x ρ', ∀ z ∈ Metric.ball x ρ', |g₀ y - g₀ z| ≤ δ) (b₂ ARev : ℝ) :
    (t18taNorm (φ + ofCont g₀) ∈ s18CappedEvent p E D c x R b₂ ARev →
      φ ∈ o1wMidFineEv p D E c x R (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))))
        (ARev * Real.exp (2 * (p.ξ.1 * δ)))) ∧
    (φ ∈ o1wMidFineEv p D E c x R (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))))
        (ARev * Real.exp (2 * (p.ξ.1 * δ))) →
      O1MidWitness (i11Metric E (t18taNorm (φ + ofCont g₀)))
        (i11Metric D (t18taNorm (φ + ofCont g₀))) x R
        (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))) * Real.exp (-(2 * (p.ξ.1 * δ))))
        (i11RawUnit p c R x (t18taNorm (φ + ofCont g₀)))
        (ARev * Real.exp (2 * (p.ξ.1 * δ)) * Real.exp (2 * (p.ξ.1 * δ)))) := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  set X := t18taNorm (φ + ofCont g₀) with hX
  set C := sphereAvg (φ + ofCont g₀) 1 0 with hC
  set f : C(Space p.d, ℝ) := ContinuousMap.const (Space p.d) C - g₀ with hf
  have hφ : addFun X f = φ := t18d1r4_fine_eq φ g₀
  have hfz : ∀ z, f z = C - g₀ z := fun z => rfl
  set m := g₀ x with hm
  have hxb : x ∈ Metric.ball x ρ' := Metric.mem_ball_self hρ'
  have hgb : ∀ z ∈ Metric.ball x ρ', m - δ ≤ g₀ z ∧ g₀ z ≤ m + δ := by
    intro z hz
    have := hosc z hz x hxb
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  set lo := p.ξ.1 * (C - m - δ) with hlo
  set hi := p.ξ.1 * (C - m + δ) with hhi
  have hlo' : ∀ z ∈ cappedConstraint x R, lo ≤ p.ξ.1 * f z := by
    intro z hz
    rw [hfz]
    exact mul_le_mul_of_nonneg_left (by linarith [(hgb z (hcap hz)).2]) hξ
  have hhi' : ∀ z ∈ cappedConstraint x R, p.ξ.1 * f z ≤ hi := by
    intro z hz
    rw [hfz]
    exact mul_le_mul_of_nonneg_left (by linarith [(hgb z (hcap hz)).1]) hξ
  have heqD : ∀ u v, D φ (u, v) =
      (D X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v) := by
    intro u v
    have := hG.weylD f u v
    rwa [hφ] at this
  have heqE : ∀ u v, E φ (u, v) =
      (E X).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (u, v) := by
    intro u v
    have := hG.weylE f u v
    rwa [hφ] at this
  have hWD := fun u v => t18d1r4_weyl_internal (D X) (D φ) hG.valD p.ξ.1 f heqD
    (cappedConstraint x R) hlo' hhi' u v
  have hWE := fun u v => t18d1r4_weyl_internal (E X) (E φ) hG.valE p.ξ.1 f heqE
    (o1wMid1 x R) (fun z hz => hlo' z (o1wMid1_sub x R hz))
    (fun z hz => hhi' z (o1wMid1_sub x R hz)) u v
  -- the unit
  set ι := ∫ u, f (x + R • u) ∂(unitSphereProb p.d) with hι
  have hιb := t18d1r4_sphere_integral_bounds hd f x R (lo := C - m - δ) (hi := C - m + δ)
    (fun y hy => by rw [hfz]; linarith [(hgb y (hsph hy)).2])
    (fun y hy => by rw [hfz]; linarith [(hgb y (hsph hy)).1])
  have hunit : i11RawUnit p c R x φ = i11RawUnit p c R x X * Real.exp (p.ξ.1 * ι) := by
    rw [← t18d1r4_unit_rel p c R x hG.conv f, hφ]
  have hunit' : i11RawUnit p c R x X = i11RawUnit p c R x φ * Real.exp (-(p.ξ.1 * ι)) := by
    rw [hunit, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hlohi : lo - hi = -(2 * (p.ξ.1 * δ)) := by rw [hlo, hhi]; ring
  constructor
  · intro hcapX
    have hW0 := o1w_capped_midWitness hcapX
    exact o1w_midWitness_transfer (α := lo) (β := hi) (γ := p.ξ.1 * ι) hW0
      (fun u v => (hWE u v).2) (fun u v => (hWD u v).1) hunit (Real.exp_pos _).le
      (by rw [hlohi])
      (Real.exp_le_exp.2 (by
        have : p.ξ.1 * (C - m - δ) ≤ p.ξ.1 * ι := mul_le_mul_of_nonneg_left hιb.1 hξ
        rw [hhi]; nlinarith))
  · intro hFine
    exact o1w_midWitness_transfer (α := -hi) (β := -lo) (γ := -(p.ξ.1 * ι)) hFine
      (fun u v => t18d1r4_le_exp_neg_mul (hWE u v).1)
      (fun u v => t18d1r4_exp_neg_mul_le (hWD u v).2) hunit' (Real.exp_pos _).le
      (by rw [show -hi - -lo = lo - hi by ring, hlohi])
      (Real.exp_le_exp.2 (by
        have : p.ξ.1 * ι ≤ p.ξ.1 * (C - m + δ) := mul_le_mul_of_nonneg_left hιb.2 hξ
        rw [hlo]; nlinarith))


/-! ## §3. Measurability and locality of the fine middle event -/

/-- **The fine middle event is universally measurable**: the projection over point pairs of a Borel set built
from A.2's constrained speed infimum on the two compact sets (as `t18d1r4_uMeasurable_fineEv`). -/
theorem o1w_uMeasurable_midFineEv (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (c : ℝ → ℝ) (x : Space p.d) (R c₁ AH₁ : ℝ) :
    LQGMetric.UMeasurableSet (o1wMidFineEv p D E c x R c₁ AH₁) := by
  have hKc : IsCompact (cappedConstraint x R) := isCompact_cappedConstraint x R
  have hMc : IsCompact (o1wMid1 x R) := isCompact_o1wMid1 x R
  have hMm : MeasurableSet (o1wMid1 x R) := hMc.isClosed.measurableSet
  let csiM : Rule p → Distribution p.d × (Space p.d × Space p.d) → ℝ≥0∞ := fun M q =>
    Appendix.constrainedSpeedInf (fun u v => (M q.1).toExtMetric (u, v)) (o1wMid1 x R) q.2.1 q.2.2
  let csiK : Rule p → Distribution p.d × (Space p.d × Space p.d) → ℝ≥0∞ := fun M q =>
    Appendix.constrainedSpeedInf (fun u v => (M q.1).toExtMetric (u, v)) (cappedConstraint x R)
      q.2.1 q.2.2
  have hcsiM : ∀ M : Rule p, BorelRule M → Measurable (csiM M) := fun M hM => by
    have hc : Measurable (fun q : Distribution p.d × (Space p.d × Space p.d) =>
        ((M q.1, q.2) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) :=
      ((s18_measurable_rule hM).comp measurable_fst).prodMk measurable_snd
    have h2 := (t18d1r4_measurable_csi (d := p.d) hMc).comp hc
    exact h2
  have hcsiK : ∀ M : Rule p, BorelRule M → Measurable (csiK M) := fun M hM => by
    have hc : Measurable (fun q : Distribution p.d × (Space p.d × Space p.d) =>
        ((M q.1, q.2) : LSCMetric (Space p.d) × (Space p.d × Space p.d))) :=
      ((s18_measurable_rule hM).comp measurable_fst).prodMk measurable_snd
    have h2 := (t18d1r4_measurable_csi (d := p.d) hKc).comp hc
    exact h2
  have hunit : Measurable fun q : Distribution p.d × (Space p.d × Space p.d) =>
      ENNReal.ofReal (AH₁ * i11RawUnit p c R x q.1) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_sphereAvg_left R x).comp measurable_fst)))
  let S : Set (Distribution p.d × (Space p.d × Space p.d)) :=
    {q | q.2.1 ∈ o1wMid1 x R} ∩ {q | q.2.2 ∈ o1wMid1 x R} ∩
      {q | csiM E q ≤ ENNReal.ofReal (AH₁ * i11RawUnit p c R x q.1)} ∩
      {q | ENNReal.ofReal c₁ * csiM E q < csiK D q}
  have hS : MeasurableSet S := by
    refine ((((measurable_fst.comp measurable_snd) hMm).inter
      ((measurable_snd.comp measurable_snd) hMm)).inter
      (measurableSet_le (hcsiM E hE) hunit)).inter
      (measurableSet_lt (measurable_const.mul (hcsiM E hE)) (hcsiK D hD))
  have hmem : ∀ φ : Distribution p.d, φ ∈ o1wMidFineEv p D E c x R c₁ AH₁ ↔ ∃ ab, (φ, ab) ∈ S := by
    intro φ
    constructor
    · rintro ⟨a, b, hlen, hlt⟩
      refine ⟨((a : Space p.d), (b : Space p.d)), ⟨⟨⟨a.2, b.2⟩, ?_⟩, ?_⟩⟩
      · show Appendix.constrainedSpeedInf (fun u v => (E φ).toExtMetric (u, v)) (o1wMid1 x R) a b ≤ _
        rw [e24_csi_eq_internal (E φ).toExtMetric (o1wMid1 x R) a b]
        exact hlen
      · show ENNReal.ofReal c₁ * Appendix.constrainedSpeedInf (fun u v => (E φ).toExtMetric (u, v))
            (o1wMid1 x R) a b < Appendix.constrainedSpeedInf (fun u v => (D φ).toExtMetric (u, v))
            (cappedConstraint x R) (o1wInc a) (o1wInc b)
        rw [e24_csi_eq_internal (E φ).toExtMetric (o1wMid1 x R) a b,
          e24_csi_eq_internal (D φ).toExtMetric (cappedConstraint x R) (o1wInc a) (o1wInc b)]
        exact hlt
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, hlen⟩, hlt⟩⟩
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, ?_⟩
      · have h1 : Appendix.constrainedSpeedInf (fun u v => (E φ).toExtMetric (u, v)) (o1wMid1 x R)
            (⟨a, ha⟩ : o1wMid1 x R) (⟨b, hb⟩ : o1wMid1 x R) ≤
            ENNReal.ofReal (AH₁ * i11RawUnit p c R x φ) := hlen
        rw [e24_csi_eq_internal (E φ).toExtMetric (o1wMid1 x R)] at h1
        exact h1
      · have h1 : ENNReal.ofReal c₁ * Appendix.constrainedSpeedInf
            (fun u v => (E φ).toExtMetric (u, v)) (o1wMid1 x R)
            (⟨a, ha⟩ : o1wMid1 x R) (⟨b, hb⟩ : o1wMid1 x R) <
            Appendix.constrainedSpeedInf (fun u v => (D φ).toExtMetric (u, v))
            (cappedConstraint x R) (o1wInc (⟨a, ha⟩ : o1wMid1 x R))
            (o1wInc (⟨b, hb⟩ : o1wMid1 x R)) := hlt
        rw [e24_csi_eq_internal (E φ).toExtMetric (o1wMid1 x R),
          e24_csi_eq_internal (D φ).toExtMetric (cappedConstraint x R)] at h1
        exact h1
  have heq : o1wMidFineEv p D E c x R c₁ AH₁ = {φ | ∃ ab, (φ, ab) ∈ S} := by
    ext φ
    exact hmem φ
  rw [heq]
  exact LQGMetric.UMeasurableSet.setOf_exists hS

/-- **The fine middle event is constant on the fibres of the restriction to an open `U`** containing the
constraint and the unit's sphere, wherever both rules' internal metrics on `U` agree. -/
theorem o1w_midFineEv_congr (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) {x : Space p.d}
    {R : ℝ} (U : TopologicalSpace.Opens (Space p.d))
    (hKU : cappedConstraint x R ⊆ (U : Set (Space p.d)))
    (hSU : Metric.sphere x |R| ⊆ (U : Set (Space p.d))) {φ φ' : Distribution p.d}
    (hD : ∀ e : U × U, (D φ).toExtMetric.internal U e = (D φ').toExtMetric.internal U e)
    (hE : ∀ e : U × U, (E φ).toExtMetric.internal U e = (E φ').toExtMetric.internal U e)
    (hr : restrictTo U φ = restrictTo U φ') (c₁ AH₁ : ℝ) :
    φ ∈ o1wMidFineEv p D E c x R c₁ AH₁ ↔ φ' ∈ o1wMidFineEv p D E c x R c₁ AH₁ := by
  have hKD := S14.constrained_eq_of_internal_eq (D φ).toExtMetric (D φ').toExtMetric hKU hD
  have hKE := S14.constrained_eq_of_internal_eq (E φ).toExtMetric (E φ').toExtMetric
    ((o1wMid1_sub x R).trans hKU) hE
  obtain ⟨Fs, -, hFs⟩ := exists_measurable_sphereAvg_eq_restrictTo (U := U) (r := R) (z := x) hSU
  have hu : i11RawUnit p c R x φ = i11RawUnit p c R x φ' := by
    unfold i11RawUnit
    rw [hFs φ, hFs φ', hr]
  simp only [o1wMidFineEv, O1MidWitness, mem_ofPred_eq, i11Metric, hKD, hKE, hu]

/-! ## §4. The fine transfer (as `t18d1r4_fineTransfer`) -/

theorem o1w_mid_fineTransfer (p : Parameters) {D E : Rule p}
    (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (ARev pRev : ℝ) (T : Set ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    T18TAFineTransferOn p D E c ARev pRev T (Real.sqrt p.d)
      (fun b₂ x j => s18CappedEvent p E D c x ((64 : ℝ) ^ j) b₂ ARev)
      (o1wMidRW p D E c ARev ρ) := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  set t : ℝ := -Real.log ρ / 4 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  set δ : ℝ := t / p.ξ.1 with hδdef
  have hδ0 : 0 < δ := div_pos ht0 hξ
  have hξδ : p.ξ.1 * δ = t := by rw [hδdef]; field_simp
  have hρexp : ρ = Real.exp (-(2 * t)) * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add, show -(2 * t) + -(2 * t) = Real.log ρ by rw [ht]; ring,
      Real.exp_log hρ0]
  have hcρ : ∀ b₂ : ℝ, b₂ * Real.exp (-(2 * (p.ξ.1 * δ))) * Real.exp (-(2 * (p.ξ.1 * δ))) =
      ρ * b₂ := fun b₂ => by rw [hξδ, hρexp]; ring
  have hAρ : ARev * Real.exp (2 * (p.ξ.1 * δ)) * Real.exp (2 * (p.ξ.1 * δ)) = ARev / ρ := by
    rw [hξδ, hρexp, Real.exp_neg]
    field_simp
  intro η hη
  refine ⟨δ, hδ0, ?_⟩
  intro Ω _ P _ F g hF hg hlgf b₂ _ j _ x
  -- geometry of the footprint
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  have hsd : 1 ≤ Real.sqrt p.d := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p.d))
  set ρ' : ℝ := 5 * (Real.sqrt p.d * R) with hρ'def
  have hρ' : 0 < ρ' := by positivity
  let U : TopologicalSpace.Opens (Space p.d) := ⟨Metric.ball x ρ', Metric.isOpen_ball⟩
  have hcap : cappedConstraint x R ⊆ Metric.ball x ρ' := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ Real.sqrt p.d * cubicalRadius (y - x) := norm_le_sqrt_mul_cubicalRadius _
      _ ≤ Real.sqrt p.d * (4 * R) := mul_le_mul_of_nonneg_left hy.2 (Real.sqrt_nonneg _)
      _ < ρ' := by rw [hρ'def]; nlinarith
  have hsph : Metric.sphere x |R| ⊆ Metric.ball x ρ' := by
    intro y hy
    rw [Metric.mem_sphere, abs_of_pos hR] at hy
    rw [Metric.mem_ball, hy, hρ'def]
    nlinarith
  -- the law of the pair (fine field, coarse field)
  let Ψ : Ω → Distribution p.d × C(Space p.d, ℝ) := fun ω => (F ω, g ω)
  have hΨ : Measurable Ψ := hF.prodMk hg
  let ν : Measure (Distribution p.d × C(Space p.d, ℝ)) := P.map Ψ
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  have : Nonempty (Distribution p.d × C(Space p.d, ℝ)) := ⟨(0, 0)⟩
  let H : Distribution p.d × C(Space p.d, ℝ) → Distribution p.d := fun q => q.1 + ofCont q.2
  have hHm : Measurable H := measurable_addFun
  have hνH : ν.map H = P.map (fun ω => F ω + ofCont (g ω)) := Measure.map_map hHm hΨ
  have hHlgf : IsWholeSpaceLGF H ν :=
    S13.isWholeSpaceLGF_of_map hHm (by rw [hνH]; exact hlgf.map_id)
  have hfst : IsLGFPlusCont (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1) ν := by
    refine ⟨measurable_fst, fun q => -(q.2), measurable_snd.neg, ?_⟩
    have he : (fun q : Distribution p.d × C(Space p.d, ℝ) => q.1 - ofCont (-(q.2))) = H := by
      funext q
      simp only [H, ofCont_neg, sub_neg_eq_add]
    rw [he]
    exact hHlgf
  let X : Distribution p.d × C(Space p.d, ℝ) → Distribution p.d := fun q => t18taNorm (H q)
  have hXlgf : IsWholeSpaceLGF X ν :=
    hHlgf.addConst (c := fun q => -sphereAvg (H q) 1 0)
      ((measurable_sphereAvg_left 1 0).comp hHm).neg
  have hXlaw : ν.map X = i11Law p := t18ta_wn_law p ν H hHlgf
  -- pathwise facts at the normalized full field
  have hval : ∀ M : LSCMetric (Space p.d), MetricBallsBoundedInput M.toExtMetric →
      Continuous M.toExtMetric.val := by
    intro M hM
    apply M.continuous_val_of_bounded_balls
    intro y
    refine (hM y 1 ENNReal.one_lt_top).subset fun z hz => ?_
    change M (y, z) ≤ 1
    exact (le_of_eq (M.toExtMetric.comm y z)).trans hz
  have hgood : ∀ᵐ q ∂ν, T18D1R4PairGood p D E R x (X q) := by
    have hwD := hDpre.weyl ν X hXlgf.isLGFPlusCont
    have hwE := hEpre.weyl ν X hXlgf.isLGFPlusCont
    have hbD := S13.ae_comp_of_map_eq hXlgf.measurable.aemeasurable hXlaw hBD
    have hbE := S13.ae_comp_of_map_eq hXlgf.measurable.aemeasurable hXlaw hBE
    have hcv := hXlgf.ae_exists_tendsto_sphereAvgSeq hd2 hR x
    filter_upwards [hwD, hwE, hbD, hbE, hcv] with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, hval _ h3, hval _ h4, h5⟩
  -- locality of both rules for the fine field on the footprint
  obtain ⟨FnD, -, hFnD⟩ := hDpre.locality ν (fun q => q.1) hfst U
  obtain ⟨FnE, -, hFnE⟩ := hEpre.locality ν (fun q => q.1) hfst U
  -- the fine event and a Borel version of it
  have hEvU := o1w_uMeasurable_midFineEv p hDpre.borel hEpre.borel c x R
    (b₂ * Real.exp (-(2 * (p.ξ.1 * δ)))) (ARev * Real.exp (2 * (p.ξ.1 * δ)))
  set Ev := o1wMidFineEv p D E c x R (b₂ * Real.exp (-(2 * (p.ξ.1 * δ))))
    (ARev * Real.exp (2 * (p.ξ.1 * δ))) with hEv
  let Ev' : Set (Distribution p.d × C(Space p.d, ℝ)) := (fun q => q.1) ⁻¹' Ev
  have hEv'n : NullMeasurableSet Ev' ν :=
    (hEvU.preimage measurable_fst).nullMeasurableSet ν
  let M' := toMeasurable ν Ev'
  have hM'm : MeasurableSet M' := measurableSet_toMeasurable _ _
  have hM'ae : M' =ᵐ[ν] Ev' := hEv'n.toMeasurable_ae_eq
  -- fibre constancy on a conull Borel set
  let G0 : Set (Distribution p.d × C(Space p.d, ℝ)) := {q |
    (∀ e : U × U, Assembly.internal (D q.1) U e.1 e.2 = FnD (restrictTo U q.1) e) ∧
    (∀ e : U × U, Assembly.internal (E q.1) U e.1 e.2 = FnE (restrictTo U q.1) e) ∧
    (q ∈ M' ↔ q ∈ Ev')}
  have hG0 : ∀ᵐ q ∂ν, q ∈ G0 := by
    filter_upwards [hFnD, hFnE, hM'ae] with q h1 h2 h3
    exact ⟨h1, h2, Iff.of_eq h3⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG0)
  have hSae : ∀ᵐ q ∂ν, q ∈ Nᶜ := by
    change ∀ᵐ q ∂ν, q ∉ N
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN0)
  have hSG : ∀ q ∈ Nᶜ, q ∈ G0 := by
    intro q hq
    by_contra hn
    exact hq (hN hn)
  have hconst : ∀ q ∈ Nᶜ, ∀ q' ∈ Nᶜ, restrictTo U q.1 = restrictTo U q'.1 →
      M'.indicator (fun _ => (1 : ℝ)) q = M'.indicator (fun _ => (1 : ℝ)) q' := by
    intro q hq q' hq' hr
    obtain ⟨hqD, hqE, hqM⟩ := hSG q hq
    obtain ⟨hq'D, hq'E, hq'M⟩ := hSG q' hq'
    have hiff : q ∈ M' ↔ q' ∈ M' := by
      rw [hqM, hq'M]
      exact o1w_midFineEv_congr p D E c U hcap hsph
        (fun e => (hqD e).trans ((congrArg (fun t => FnD t e) hr).trans (hq'D e).symm))
        (fun e => (hqE e).trans ((congrArg (fun t => FnE t e) hr).trans (hq'E e).symm)) hr _ _
    by_cases hm : q ∈ M'
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.1 hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (hiff.2 h))]
  have hrm : Measurable (fun q : Distribution p.d × C(Space p.d, ℝ) => restrictTo U q.1) :=
    (measurable_restrictTo U).comp measurable_fst
  have hfm : Measurable (M'.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hM'm
  obtain ⟨Y, hY, hYeq⟩ := S13.local_version_factor ν _ hrm _ hfm hNm.compl hSae hconst
  -- the good event on `Ω`
  let Good : Distribution p.d × C(Space p.d, ℝ) → Prop := fun q =>
    T18D1R4PairGood p D E R x (X q) ∧
      Y (restrictTo U q.1) = M'.indicator (fun _ => (1 : ℝ)) q ∧ (q ∈ M' ↔ q ∈ Ev')
  have hGoodν : ∀ᵐ q ∂ν, Good q := by
    filter_upwards [hgood, hYeq, hM'ae] with q h1 h2 h3
    exact ⟨h1, h2, Iff.of_eq h3⟩
  have hGoodP : ∀ᵐ ω ∂P, Good (Ψ ω) := ae_of_ae_map hΨ.aemeasurable hGoodν
  refine ⟨{ω | Y (restrictTo U (F ω)) = 1}, {ω | ¬ Good (Ψ ω)}, ?_, ?_, ?_, ?_⟩
  · exact (t18d1r4_measurable_restrictTo F U) (hY (measurableSet_singleton (1 : ℝ)))
  · rw [ae_iff.1 hGoodP]
    exact zero_le
  · rintro ω ⟨hSW, hosc⟩
    by_cases hgω : Good (Ψ ω)
    · left
      obtain ⟨hG1, hG2, hG3⟩ := hgω
      have hEvω : F ω ∈ Ev :=
        (o1w_mid_sandwich p D E c hρ' hcap hsph (F ω) (g ω) hG1 hosc b₂ ARev).1 hSW
      have hM : Ψ ω ∈ M' := hG3.2 hEvω
      change Y (restrictTo U (F ω)) = 1
      rw [hG2, indicator_of_mem hM]
    · right
      exact hgω
  · rintro ω ⟨hW, hosc⟩
    by_cases hgω : Good (Ψ ω)
    · left
      obtain ⟨hG1, hG2, hG3⟩ := hgω
      have hY1 : Y (restrictTo U (F ω)) = 1 := hW
      have hM : Ψ ω ∈ M' := by
        by_contra hm
        rw [hG2, indicator_of_notMem hm] at hY1
        exact zero_ne_one hY1
      have hEvω : F ω ∈ Ev := hG3.1 hM
      have hres := (o1w_mid_sandwich p D E c hρ' hcap hsph (F ω) (g ω) hG1 hosc b₂ ARev).2 hEvω
      rw [hcρ, hAρ] at hres
      exact hres
    · right
      exact hgω


/-! ## §5. The amplification (as `o1p_outer_trials`) -/

theorem o1w_mid_outer_trials (p : Parameters) {D E : Rule p} (hD : Canonical p D) (hE : Canonical p E)
    (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (b₂ : ℝ)
      (cen : Fin m → Space p.d → ℤ → Space p.d) (θb : ℝ), 0 < θb →
      ∃ σ₁ : ℤ, ∀ σ : ℤ, σ₁ ≤ σ → ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z : Space p.d,
        ∃ zc : Fin m → Fin n → Space p.d,
          (∀ i k, zc i k ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ))) ∧
          ∀ S : Set (Distribution p.d), NullMeasurableSet S (i11Law p) →
            i11Law p S ≤ i11Law p (S ∩ o1wMidTrialMarks p D E c ARev ρ b₂ zc j) +
              ENNReal.ofReal η := by
  -- no box: nothing to prove
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    refine ⟨1, one_pos, fun ρ _ _ b₂ cen θb _ => ⟨0, fun σ _ j _ z => ⟨fun i => i.elim0,
      fun i => i.elim0, fun S _ => ?_⟩⟩⟩
    have : o1wMidTrialMarks p D E c ARev ρ b₂ (fun i : Fin 0 => i.elim0 : Fin 0 → Fin 1 → Space p.d)
        j = univ := by simp [o1wMidTrialMarks]
    rw [this, inter_univ]
    exact le_self_add
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  have hd0 : 0 < p.d := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the number of trials per box
  obtain ⟨n, hn, htr⟩ := exists_trials (p := pRev / 2) (ζ := η / m) (by positivity)
    (by linarith) (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n, hn, fun ρ hρ0 hρ1 b₂ cen θb hθb => ?_⟩
  -- the per-trial failure budget of the oscillation and exceptional events
  set η' : ℝ := min (η / (8 * m * n)) (pRev / 4) with hη'def
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'1 : η' ≤ η / (8 * m * n) := min_le_left _ _
  have hη'2 : η' ≤ pRev / 4 := min_le_right _ _
  -- the fine transfer (D1-R4), the split and its ratio `L`
  obtain ⟨δ, hδ, hrest⟩ := o1w_mid_fineTransfer p hDpre hEpre hBD hBE c ARev pRev {b₂} hρ0 hρ1
    η' hη'
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝒢, Rk, F, g, hRk, hwhole, hrange, hindep, hosc⟩ := whiteNoiseSplit hd
  obtain ⟨L₀, hL₀, hoscL⟩ := hosc η' δ hη' hδ
  set L : ℝ := max L₀ 1 with hLdef
  have hL : L₀ ≤ L := le_max_left _ _
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the placement and the microscopic threshold
  have : Nonempty (Fin p.d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space p.d) zero_le_one
  set κ : ℝ := Real.sqrt p.d with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by exact_mod_cast hd0)
  set A : ℝ := (5 + Rk * L) * κ with hAdef
  have hA : 0 < A := by positivity
  obtain ⟨σ₁, hσ₁⟩ := pow_unbounded_of_one_lt (2 * A * n / θb) (by norm_num : (1 : ℝ) < 64)
  refine ⟨σ₁, fun σ hσ j hj z => ?_⟩
  have h64σ : 2 * A * n / θb ≤ (64 : ℝ) ^ σ := by
    refine hσ₁.le.trans ?_
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hσ
  -- scales at level `j`
  set s : ℝ := κ * (64 : ℝ) ^ j with hsdef
  set b : ℝ := L * s with hbdef
  set ρ' : ℝ := 5 * s + Rk * b with hρ'def
  have h64j : 0 < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hs : 0 < s := mul_pos hκ h64j
  have hb : 0 < b := mul_pos hLpos hs
  have hρ' : 0 ≤ ρ' := by positivity
  have hρ'A : ρ' = A * (64 : ℝ) ^ j := by simp only [hρ'def, hbdef, hsdef, hAdef]; ring
  obtain ⟨hFm, hgm, hFg⟩ := hwhole b hb
  set X : Ω₀ → Distribution p.d := fun ω => t18taNorm (F b ω + ofCont (g b ω)) with hXdef
  have hXm : AEMeasurable X P₀ := (t18ta_measurable_norm hFg.measurable).aemeasurable
  have hXlaw : P₀.map X = i11Law p := t18ta_wn_law p P₀ _ hFg
  -- the trial centres: `n` trials on a line in every box
  set zc : Fin m → Fin n → Space p.d :=
    fun i k => cen i z (j + σ) + (2 * ρ' * ((k : ℕ) : ℝ)) • e with hzcdef
  have hzc : ∀ i k, zc i k ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)) := by
    intro i k
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine ((t18ta_line_placement he hρ' (cen i z (j + σ))).1 k).trans ?_
    rw [hρ'A, zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0)]
    have : 2 * A * n ≤ θb * (64 : ℝ) ^ σ := by
      have := (div_le_iff₀ hθb).1 h64σ; linarith
    nlinarith
  refine ⟨zc, hzc, fun S hS => ?_⟩
  -- the fine and exceptional events at every trial
  have hex : ∀ (i : Fin m) (k : Fin n), ∃ Wf Bad : Set Ω₀,
      MeasurableSet[fieldSigmaOn (F b) (Metric.ball (zc i k) (5 * (κ * (64 : ℝ) ^ j)))] Wf ∧
      P₀ Bad ≤ ENNReal.ofReal η' ∧
      X ⁻¹' t18d1r4CappedSW p D E c ARev b₂ (zc i k) j ∩
          t18taOscGood (g b) (zc i k) (5 * (κ * (64 : ℝ) ^ j)) δ ⊆ Wf ∪ Bad ∧
      Wf ∩ t18taOscGood (g b) (zc i k) (5 * (κ * (64 : ℝ) ^ j)) δ ⊆
          X ⁻¹' o1wMidRW p D E c ARev ρ b₂ (zc i k) j ∪ Bad :=
    fun i k => hrest Ω₀ P₀ (F b) (g b) hFm hgm hFg b₂ (mem_singleton b₂) j hj (zc i k)
  choose Wf Bad hWf hBad hWfSW hWfRW using hex
  let O : Fin m → Fin n → Set Ω₀ := fun i k =>
    t18taOscGood (g b) (zc i k) (5 * s) δ ∩ (Bad i k)ᶜ
  have hOc : ∀ i k, P₀ (O i k)ᶜ ≤ ENNReal.ofReal (2 * η') := by
    intro i k
    have hosc' : P₀ (t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ ≤ ENNReal.ofReal η' := by
      rw [t18ta_oscGood_compl]
      exact hoscL L hL s hs (zc i k)
    calc P₀ (O i k)ᶜ
        = P₀ ((t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ ∪ Bad i k) := by
          simp only [O, Set.compl_inter, compl_compl]
      _ ≤ P₀ (t18taOscGood (g b) (zc i k) (5 * s) δ)ᶜ + P₀ (Bad i k) := measure_union_le _ _
      _ ≤ ENNReal.ofReal η' + ENNReal.ofReal η' := add_le_add hosc' (hBad i k)
      _ = ENNReal.ofReal (2 * η') := by
          rw [← ENNReal.ofReal_add hη'.le hη'.le]; ring_nf
  -- the fine witness has probability `≥ pRev / 2` at every trial
  have hfine : ∀ i k, ENNReal.ofReal (pRev / 2) ≤ P₀ (Wf i k) := by
    intro i k
    have hcap : ENNReal.ofReal pRev ≤ P₀ (X ⁻¹' t18d1r4CappedSW p D E c ARev b₂ (zc i k) j) := by
      show ENNReal.ofReal pRev ≤
        P₀ (X ⁻¹' s18CappedEvent p E D c (zc i k) ((64 : ℝ) ^ j) b₂ ARev)
      rw [← t18ta_map_apply hXm hXlaw
        (e24_nullMeasurable_cappedEvent p hEpre.borel hDpre.borel c (zc i k) _ b₂ ARev)]
      show ENNReal.ofReal pRev ≤
        i11Law p (s18CappedEvent p E D c (zc i k) ((64 : ℝ) ^ j) b₂ ARev)
      rw [s18_cappedEvent_eq_cappedProbability p hE hD c (zc i k) h64j b₂ ARev]
      exact hj
    refine fine_witness_prob P₀ _ (O i k) _ hp.le hcap ((hOc i k).trans
      (ENNReal.ofReal_le_ofReal (by linarith))) fun ω hωO => ?_
    rcases hWfSW i k ⟨hωO.1, hωO.2.1⟩ with h | h
    · exact h
    · exact absurd h hωO.2.2
  -- independence of the fine blocks within every box
  have hind : ∀ i, iIndepSet (Wf i) P₀ := fun i =>
    t18ta_iIndepSet_of_split 𝒢 Rk b (F b) (hrange b hb) (hindep b hb) (zc i) (ρ := 5 * s)
      (by positivity) (t18ta_line_placement he hρ' (cen i z (j + σ))).2 (Wf i) (hWf i)
  have hWfm : ∀ i k, MeasurableSet (Wf i k) := fun i k => t18ta_fieldSigmaOn_le hFm _ _ (hWf i k)
  -- amplification in every box (PR-SV-18's union over the boxes)
  have hcard : ((Finset.univ : Finset (Fin m)).card : ℝ) = m := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hamp := marks_in_all_boxes P₀ (Finset.univ : Finset (Fin m))
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) hn Wf O (fun i k => Wf i k ∩ O i k)
    (fun i => ⋃ k, Wf i k ∩ O i k) (fun i k => hWfm i k) (fun i _ => hind i)
    (p := pRev / 2) (ζ := η) (by positivity) (by linarith) hη (fun i _ k => hfine i k)
    (fun i _ k => (hOc i k).trans (ENNReal.ofReal_le_ofReal (by
      rw [hcard]
      have he1 : η / m / (4 * n) = η / (8 * m * n) * 2 := by field_simp; ring
      rw [he1]; linarith)))
    (fun _ _ _ => le_rfl) (fun i _ k => subset_iUnion (fun k => Wf i k ∩ O i k) k)
    (by rw [hcard]; exact htr.le)
  -- on the good event every box carries a mark
  set G : Set Ω₀ := ⋂ i, ⋃ k, Wf i k ∩ O i k with hGdef
  have hGc : Gᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin m)), (⋃ k, Wf i k ∩ O i k)ᶜ := by
    simp only [hGdef, compl_iInter, Finset.mem_univ, iUnion_true]
  have hGmarks : G ⊆ X ⁻¹' o1wMidTrialMarks p D E c ARev ρ b₂ zc j := by
    intro ω hω
    simp only [mem_preimage, o1wMidTrialMarks, mem_iInter, mem_iUnion]
    intro i
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hω i)
    obtain ⟨hkW, hkO⟩ := hk
    rcases hWfRW i k ⟨hkW, hkO.1⟩ with h | h
    · exact ⟨k, h⟩
    · exact absurd h hkO.2
  -- back to the field law
  calc i11Law p S = P₀ (X ⁻¹' S) := t18ta_map_apply hXm hXlaw hS
    _ ≤ P₀ (X ⁻¹' S ∩ G) + P₀ Gᶜ := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases hG : ω ∈ G
        · exact Or.inl ⟨hω, hG⟩
        · exact Or.inr hG
    _ ≤ i11Law p (S ∩ o1wMidTrialMarks p D E c ARev ρ b₂ zc j) + ENNReal.ofReal η := by
        refine add_le_add ?_ ?_
        · have hsub : X ⁻¹' S ∩ G ⊆
              X ⁻¹' (S ∩ o1wMidTrialMarks p D E c ARev ρ b₂ zc j) :=
            fun ω hω => ⟨hω.1, hGmarks hω.2⟩
          refine (measure_mono hsub).trans ?_
          rw [← hXlaw]
          exact Measure.le_map_apply hXm _
        · rw [hGc]
          exact hamp.trans (ENNReal.ofReal_le_ofReal (by linarith))

end PositiveQMetric

#print axioms PositiveQMetric.o1w_capped_midWitness
#print axioms PositiveQMetric.o1w_mid_sandwich
#print axioms PositiveQMetric.o1w_uMeasurable_midFineEv
#print axioms PositiveQMetric.o1w_mid_fineTransfer
#print axioms PositiveQMetric.o1w_mid_outer_trials
