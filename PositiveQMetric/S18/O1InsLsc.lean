import PositiveQMetric.S17.B2_22

/-!
# O1-Ins, part 1: lower semicontinuity and attainment for weighted length

The insertion clause of a wall certificate (`O1MeasIns`, `S18/O1MeasChart.lean`) asks for actual paths with
non-strict **weighted**-length bounds `∫ w ds_E ≤ η₀`. O1-Meas (`planning/reports/O1-Meas.md`) left it open for
lack of lower semicontinuity and attainment of weighted length. Both are in fact available in the proved library
and are assembled here in the ExtMetric vocabulary of `Metric/Length.lean`, `Metric/Weighted.lean`:

* **(1), uniform form** (`o1ins_weightedLength_lsc`): for a continuous weight `w`, the weighted length
  `E.weightedLen w γ 0 1` of a code `γ ∈ C(I, ℝ^d)` is jointly lower semicontinuous in
  `(E, γ) ∈ LSCMetric × C(I, ℝ^d)` (the metric in the lower-semicontinuous topology, the code uniformly). This is
  Lemma A.9 (`Appendix.lowerSemicontinuous_weightedLength`).
* **(1), speed-bounded form** (`o1ins_weightedLength_lsc_speed`): on codes `P : I → K` (`K` compact, the
  *product* topology on all maps, as in A.2) with `E`-speed at most `c`, the weighted length is jointly lower
  semicontinuous in (metric, code). For such codes it equals the ball-minimum lower sums `S17.speedWeightSum`
  (`S17.weightedLen_le_speedWeightSum`, `S17.speedWeightSum_le_weightedLen`), which are lower semicontinuous
  (`S17.lowerSemicontinuous_speedWeightSum`). This is the form the code relations of the insertion clause use: it
  needs no equicontinuity in the ambient metric, so the code family is compact for every metric at once.
* **(2) attainment** (`o1ins_attain`): among the `c`-speed codes in a compact `K` with given ends, some code
  minimizes the weighted length (Tychonoff compactness of `I → K` and (1)).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry HigherDimLQGMetric

namespace PositiveQMetric

/-! ## §1. Dictionary -/

/-- The weighted length of an extended metric is the `weightedLengthWith` of its distance function. -/
theorem o1ins_weightedLen_eq {α : Type*} (D : ExtMetric α) (w : α → ℝ) (P : ℝ → α) (a b : ℝ) :
    D.weightedLen w P a b = weightedLengthWith (fun x y => D (x, y)) w P a b := by
  rw [ExtMetric.weightedLen, ← weightedLengthWith_edist]
  rfl

/-! ## §2. (1), uniform form: Lemma A.9 on `LSCMetric × C(I, ℝ^d)` -/

section Uniform

variable {d : ℕ}

/-- **(1) Lower semicontinuity of weighted length, uniform form.** For a continuous weight `w`, the weighted
length `∫_γ w ds_E` of a code `γ ∈ C(I, ℝ^d)` (extended constantly off `[0, 1]`) is jointly lower semicontinuous
in the metric (lower-semicontinuous topology) and the code (uniform convergence). Lemma A.9. -/
theorem o1ins_weightedLength_lsc {w : Space d → ℝ} (hw : Continuous w) :
    LowerSemicontinuous (fun q : LSCMetric (Space d) × C(unitInterval, Space d) =>
      q.1.toExtMetric.weightedLen w (IccExtend zero_le_one q.2) 0 1) := by
  have hD : LowerSemicontinuous (fun zxy : (LSCMetric (Space d) × C(unitInterval, Space d)) ×
      (Space d × Space d) => zxy.1.1.toExtMetric (zxy.2.1, zxy.2.2)) :=
    S17.lowerSemicontinuous_lscMetric_eval.comp (continuous_fst.fst.prodMk continuous_snd)
  have hP : Continuous (fun zt : (LSCMetric (Space d) × C(unitInterval, Space d)) × ℝ =>
      IccExtend zero_le_one zt.1.2 zt.2) := by
    have e : (fun zt : (LSCMetric (Space d) × C(unitInterval, Space d)) × ℝ =>
        IccExtend zero_le_one zt.1.2 zt.2) =
        fun zt => zt.1.2 (projIcc 0 1 zero_le_one zt.2) := rfl
    rw [e]
    have hpr : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    exact continuous_eval.comp (continuous_fst.snd.prodMk (hpr.comp continuous_snd))
  have h := Appendix.lowerSemicontinuous_weightedLength
    (fun (z : LSCMetric (Space d) × C(unitInterval, Space d)) (x y : Space d) => z.1.toExtMetric (x, y))
    (fun _ => w) (fun z => IccExtend zero_le_one z.2) 0 1 hD hP (hw.comp hP)
  simp_rw [o1ins_weightedLen_eq]
  exact h

end Uniform

/-! ## §3. (1), speed-bounded form: codes in a compact set, product topology -/

section Speed

variable {S X : Type*} [TopologicalSpace S] [MetricSpace X]

/-- **Speed-bounded codes**: a metric parameter and a map of the unit interval into `K` with `D`-speed at
most `c` (`D (P s, P t) ≤ c |s - t|`). -/
def o1insSpeed (D : S → ExtMetric X) (K : Set X) (c : ℝ≥0) : Set (S × (unitInterval → K)) :=
  {q | ∀ s t, D q.1 ((q.2 s : X), (q.2 t : X)) ≤ c * edist s t}

/-- The speed condition is closed (joint lower semicontinuity of the metric evaluation). -/
theorem o1ins_isClosed_speed (D : S → ExtMetric X)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2)) (K : Set X) (c : ℝ≥0) :
    IsClosed (o1insSpeed D K c) := by
  have heq : o1insSpeed D K c = ⋂ s, ⋂ t, ((fun p : S × (X × X) => D p.1 p.2) ∘
      fun q : S × (unitInterval → K) => (q.1, ((q.2 s : X), (q.2 t : X)))) ⁻¹'
        Iic ((c : ℝ≥0∞) * edist s t) := by
    ext q
    simp only [o1insSpeed, mem_iInter, mem_preimage, mem_Iic, mem_ofPred_eq, Function.comp_apply]
  rw [heq]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    (hD.comp (show Continuous (fun q : S × (unitInterval → K) => (q.1, ((q.2 s : X), (q.2 t : X)))) by
      fun_prop)).isClosed_preimage _

/-- For a `c`-speed code in a compact `K` (one lower semicontinuous metric, continuous weight), the weighted
length equals the ball-minimum lower sums. -/
theorem o1ins_weightedLen_eq_speedWeightSum (D : ExtMetric X)
    (hD : LowerSemicontinuous (fun p : X × X => D p)) {w : X → ℝ} (hw : Continuous w) {K : Set X}
    (hK : IsCompact K) {c : ℝ≥0} {P : unitInterval → K}
    (hP : ∀ s t, D ((P s : X), (P t : X)) ≤ c * edist s t) :
    D.weightedLen w (S17.unitPath P) 0 1 =
      S17.speedWeightSum (fun x y => D (x, y)) w K c (S17.unitPath P) 0 1 :=
  le_antisymm (S17.weightedLen_le_speedWeightSum D hD hw hK hP)
    (S17.speedWeightSum_le_weightedLen D w hP)

/-- The ball-minimum lower sums of the speed-bounded code are jointly lower semicontinuous. -/
theorem o1ins_speedWeightSum_lsc (D : S → ExtMetric X)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2)) {w : X → ℝ} (hw : Continuous w)
    {K : Set X} (hK : IsCompact K) (c : ℝ≥0) :
    LowerSemicontinuous (fun q : S × (unitInterval → K) =>
      S17.speedWeightSum (fun x y => D q.1 (x, y)) w K c (S17.unitPath q.2) 0 1) :=
  S17.lowerSemicontinuous_speedWeightSum (fun s x y => D s (x, y)) hD hw hK c 0 1

/-- **(1) Lower semicontinuity of weighted length, speed-bounded form.** On speed-bounded codes in a compact `K`
(maps `I → K` with the product topology, jointly with a metric parameter), the weighted length `∫ w ds_D` is
lower semicontinuous, for any continuous weight `w` and any jointly lower semicontinuous family of metrics. -/
theorem o1ins_weightedLength_lsc_speed (D : S → ExtMetric X)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2)) {w : X → ℝ} (hw : Continuous w)
    {K : Set X} (hK : IsCompact K) (c : ℝ≥0) :
    LowerSemicontinuousOn (fun q : S × (unitInterval → K) => (D q.1).weightedLen w (S17.unitPath q.2) 0 1)
      (o1insSpeed D K c) := by
  have hg := o1ins_speedWeightSum_lsc D hD hw hK c
  have heq : ∀ q ∈ o1insSpeed D K c, (D q.1).weightedLen w (S17.unitPath q.2) 0 1 =
      S17.speedWeightSum (fun x y => D q.1 (x, y)) w K c (S17.unitPath q.2) 0 1 := fun q hq =>
    o1ins_weightedLen_eq_speedWeightSum (D q.1)
      (hD.comp (continuous_const.prodMk continuous_id)) hw hK hq
  intro q hq y hy
  have hy' : y < S17.speedWeightSum (fun x y => D q.1 (x, y)) w K c (S17.unitPath q.2) 0 1 := by
    rw [← heq q hq]; exact hy
  filter_upwards [nhdsWithin_le_nhds (hg q y hy'), self_mem_nhdsWithin] with q' h1 h2
  show y < (D q'.1).weightedLen w (S17.unitPath q'.2) 0 1
  rw [heq q' h2]
  exact h1

/-- **Closed form of (1)**: speed-bounded codes with weighted length at most `η` form a closed set. -/
theorem o1ins_isClosed_weightedSpeed (D : S → ExtMetric X)
    (hD : LowerSemicontinuous (fun p : S × (X × X) => D p.1 p.2)) {w : X → ℝ} (hw : Continuous w)
    {K : Set X} (hK : IsCompact K) (c : ℝ≥0) (η : ℝ≥0∞) :
    IsClosed {q : S × (unitInterval → K) | q ∈ o1insSpeed D K c ∧
      (D q.1).weightedLen w (S17.unitPath q.2) 0 1 ≤ η} := by
  have e : {q : S × (unitInterval → K) | q ∈ o1insSpeed D K c ∧
      (D q.1).weightedLen w (S17.unitPath q.2) 0 1 ≤ η} =
      o1insSpeed D K c ∩ (fun q : S × (unitInterval → K) =>
        S17.speedWeightSum (fun x y => D q.1 (x, y)) w K c (S17.unitPath q.2) 0 1) ⁻¹' Iic η := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨hq, hle⟩
      refine ⟨hq, ?_⟩
      rw [← o1ins_weightedLen_eq_speedWeightSum (D q.1)
        (hD.comp (continuous_const.prodMk continuous_id)) hw hK hq]
      exact hle
    · rintro ⟨hq, hle⟩
      refine ⟨hq, ?_⟩
      rw [o1ins_weightedLen_eq_speedWeightSum (D q.1)
        (hD.comp (continuous_const.prodMk continuous_id)) hw hK hq]
      exact hle
  rw [e]
  exact (o1ins_isClosed_speed D hD K c).inter
    ((o1ins_speedWeightSum_lsc D hD hw hK c).isClosed_preimage η)

end Speed

/-! ## §4. (2) Attainment -/

section Attain

variable {X : Type*} [MetricSpace X]

/-- **(2) Attainment of the minimal weighted length over a compact family of codes.** For a lower
semicontinuous metric `D`, a continuous weight `w`, a compact `K` and a speed bound `c`, if some `c`-speed code
`I → K` joins `x` to `y`, then one of them has minimal weighted length among all such codes. -/
theorem o1ins_attain (D : ExtMetric X) (hD : LowerSemicontinuous (fun p : X × X => D p)) {w : X → ℝ}
    (hw : Continuous w) {K : Set X} (hK : IsCompact K) (c : ℝ≥0) (x y : X)
    (hne : ∃ P : unitInterval → K, S17.SpeedFeasible (fun u v => D (u, v)) c x y P) :
    ∃ P : unitInterval → K, S17.SpeedFeasible (fun u v => D (u, v)) c x y P ∧
      ∀ Q : unitInterval → K, S17.SpeedFeasible (fun u v => D (u, v)) c x y Q →
        D.weightedLen w (S17.unitPath P) 0 1 ≤ D.weightedLen w (S17.unitPath Q) 0 1 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  set F : Set (unitInterval → K) := {P | S17.SpeedFeasible (fun u v => D (u, v)) c x y P} with hFdef
  have hD' : LowerSemicontinuous (fun p : Unit × (X × X) => (fun (_ : Unit) (u v : X) => D (u, v)) p.1
      p.2.1 p.2.2) := hD.comp continuous_snd
  have hFc : IsClosed F := by
    have h := (S17.isClosed_speedFeasible (fun (_ : Unit) (u v : X) => D (u, v)) hD' K c).preimage
      (show Continuous (fun P : unitInterval → K => ((((), (x, y)) : Unit × (X × X)), P)) by fun_prop)
    exact h
  have hg := (o1ins_speedWeightSum_lsc (fun (_ : Unit) => D) (hD.comp continuous_snd) hw hK c).comp
    (show Continuous (fun P : unitInterval → K => (((), P) : Unit × (unitInterval → K))) by fun_prop)
  obtain ⟨P, hPF, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hFc.isCompact
    (hg.lowerSemicontinuousOn F)
  refine ⟨P, hPF, fun Q hQF => ?_⟩
  rw [o1ins_weightedLen_eq_speedWeightSum D hD hw hK hPF.2.2,
    o1ins_weightedLen_eq_speedWeightSum D hD hw hK hQF.2.2]
  exact isMinOn_iff.mp hmin Q hQF

/-- **(2), infimum form**: the minimal code attains the infimum of the weighted length over the family. -/
theorem o1ins_attain_iInf (D : ExtMetric X) (hD : LowerSemicontinuous (fun p : X × X => D p)) {w : X → ℝ}
    (hw : Continuous w) {K : Set X} (hK : IsCompact K) (c : ℝ≥0) (x y : X)
    (hne : ∃ P : unitInterval → K, S17.SpeedFeasible (fun u v => D (u, v)) c x y P) :
    ∃ P : unitInterval → K, S17.SpeedFeasible (fun u v => D (u, v)) c x y P ∧
      D.weightedLen w (S17.unitPath P) 0 1 =
        ⨅ (Q : unitInterval → K) (_ : S17.SpeedFeasible (fun u v => D (u, v)) c x y Q),
          D.weightedLen w (S17.unitPath Q) 0 1 := by
  obtain ⟨P, hP, hmin⟩ := o1ins_attain D hD hw hK c x y hne
  exact ⟨P, hP, le_antisymm (le_iInf₂ fun Q hQ => hmin Q hQ) (iInf₂_le P hP)⟩

end Attain

end PositiveQMetric

#print axioms PositiveQMetric.o1ins_weightedLength_lsc
#print axioms PositiveQMetric.o1ins_weightedLength_lsc_speed
#print axioms PositiveQMetric.o1ins_isClosed_weightedSpeed
#print axioms PositiveQMetric.o1ins_attain
#print axioms PositiveQMetric.o1ins_attain_iInf
