import PositiveQMetric.S18.O1PlaceLim
import PositiveQMetric.S18.O17LocMeas
import PositiveQMetric.S18.O1MeasRoute
import PositiveQMetric.S18.O1MeasChart

/-!
# O1-AnnMeas, part 1: the code form of one annulus success event

`O1AnnSucc A x₀ ρ Anc s a C₀ H` (`S18/O1CertSSplit.lean`) quantifies over all crossing arms (actual curves
`P : ℝ → ℝ^d` on any parameter interval) and asks for actual paths in the open working set `o1Work x₀ ρ`. For a
lower semicontinuous metric `A` with a continuous coordinate map it is equivalent to a statement about **codes**
(`o1annmeas_succ_iff`):

* **arm codes** `O1AnnMeasArm A x₀ ρ P L`: a Euclidean-continuous unit-time curve `P : C(I, ℝ^d)` with range in
  the closed band `ρ ≤ |· − x₀|∞ ≤ 2ρ`, ends on the two levels (either orientation) and `A`-speed `≤ L`
  (A.9's `MetricSpeedBound`). A code is a crossing arm of length `≤ L` on `[0, 1]`
  (`o1annmeas_crosses_of_arm`, from `o1meas_curve_of_code`); a crossing arm of finite length `ℓ` has a code of
  speed `ℓ` with the same ends and its range inside the arm's image (`o1annmeas_arm_of_crosses`, from the length
  parametrization `o17loc_code_of_arm`);
* **routes in the open working set** are read off A.2's constrained speed infimum in the compact exhaustion
  `o1measExh (o1Work x₀ ρ) n` (`o1annmeas_route_iff`, from O1-Meas's `o1meas_route_open_iff`);
* **"some point of the arm reaches the anchor"** is the minimal constrained distance from the code to the constant
  code at the anchor, `o17locConn A K P (const q)`, which is attained (`o17loc_conn_attained`).

So: the crossing test is "every arm code has speed bound `≥ a·s`", the anchored core is a countable condition on
the anchor pairs, and the connector is "every arm code `(P, L)` has, for every anchor `q`, some `n` with
`o17locConn A (o1measExh W n) P (const q) ≤ C₀·L + H·s`". Every one of these is a Borel condition on
(metric, code, speed) (part 2, `S18/O1AnnMeas.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped _root_.ENNReal NNReal
open LQGMetric.MetricGeometry

section Code

variable {d : ℕ}

/-- The closed band of the annulus `(x₀, ρ)` (the range constraint of `O1Crosses`). -/
def o1annmeasBand (x₀ : Space d) (ρ : ℝ) : Set (Space d) :=
  {v | ρ ≤ cubicalRadius (v - x₀) ∧ cubicalRadius (v - x₀) ≤ 2 * ρ}

/-- **Arm codes** of the annulus `(x₀, ρ)` for the metric `A`: a Euclidean-continuous unit-time curve with range in
the closed band, ends on the two levels (either orientation), and `A`-speed at most `L`. -/
def O1AnnMeasArm (A : ExtMetric (Space d)) (x₀ : Space d) (ρ : ℝ) (P : C(unitInterval, Space d))
    (L : ℝ≥0) : Prop :=
  (∀ t, P t ∈ o1annmeasBand x₀ ρ) ∧
    ((cubicalRadius (P 0 - x₀) = ρ ∧ cubicalRadius (P 1 - x₀) = 2 * ρ) ∨
      (cubicalRadius (P 1 - x₀) = ρ ∧ cubicalRadius (P 0 - x₀) = 2 * ρ)) ∧
    Appendix.MetricSpeedBound (fun x y => A (x, y)) (IccExtend zero_le_one P) L 0 1

theorem o1annmeas_isOpen_work (x₀ : Space d) (ρ : ℝ) : IsOpen (o1Work x₀ ρ) :=
  (isOpen_lt continuous_const (t18o3_continuous_cr x₀)).inter
    (isOpen_lt (t18o3_continuous_cr x₀) continuous_const)

/-- **A code is a crossing arm** on `[0, 1]`, of length at most its speed bound. -/
theorem o1annmeas_crosses_of_arm {A : ExtMetric (Space d)} {x₀ : Space d} {ρ : ℝ}
    {P : C(unitInterval, Space d)} {L : ℝ≥0} (hP : O1AnnMeasArm A x₀ ρ P L) :
    O1Crosses A x₀ ρ (IccExtend zero_le_one P) 0 1 ∧ A.len (IccExtend zero_le_one P) 0 1 ≤ L := by
  obtain ⟨hband, hend, hspd⟩ := hP
  obtain ⟨hc, hl⟩ := o1meas_curve_of_code A P L hspd
  refine ⟨⟨hc, hl.trans_lt ENNReal.coe_lt_top, fun t ht => ?_, ?_⟩, hl⟩
  · rw [IccExtend_of_mem _ _ ht]
    exact hband _
  · rw [IccExtend_left, IccExtend_right]
    exact hend

/-- **A crossing arm of finite length has a code** of speed equal to its length, with the same ends and its range
inside the arm's image (continuous coordinate map). -/
theorem o1annmeas_arm_of_crosses {A : ExtMetric (Space d)} (hval : Continuous A.val) {x₀ : Space d}
    {ρ : ℝ} {P : ℝ → Space d} {a b : ℝ} (hP : O1Crosses A x₀ ρ P a b) :
    ∃ P' : C(unitInterval, Space d), O1AnnMeasArm A x₀ ρ P' (A.len P a b).toNNReal ∧
      (∀ t, ∃ τ ∈ Icc a b, P' t = P τ) ∧ ((A.len P a b).toNNReal : ℝ≥0∞) = A.len P a b := by
  obtain ⟨hc, hfin, hmaps, hend⟩ := hP
  obtain ⟨P', h0, h1, himg, hspd, hlen⟩ := o17loc_code_of_arm hval hc hfin
  refine ⟨P', ⟨fun t => ?_, ?_, hspd⟩, himg, hlen⟩
  · obtain ⟨τ, hτ, e⟩ := himg t
    rw [e]
    exact hmaps hτ
  · rw [h0, h1]
    exact hend

/-- Routes are monotone in the bound. -/
theorem o1annmeas_route_mono {A : ExtMetric (Space d)} {S : Set (Space d)} {x y : Space d}
    {b b' : ℝ≥0∞} (h : O1Route A S x y b) (hbb : b ≤ b') : O1Route A S x y b' := by
  obtain ⟨γ, hγS, hγL⟩ := h
  exact ⟨γ, hγS, hγL.trans hbb⟩

/-- **Routes in an open constraint** (continuous coordinate map, finite bound): read off the constrained speed
infimum in one member of the compact exhaustion. -/
theorem o1annmeas_route_iff (A : ExtMetric (Space d))
    (hA : LowerSemicontinuous (fun q : Space d × Space d => A q)) (hval : Continuous A.val)
    {S : Set (Space d)} (hS : IsOpen S) (x y : Space d) {b : ℝ≥0∞} (hb : b ≠ ∞) :
    O1Route A S x y b ↔ ∃ n : ℕ, o17locCSI A (o1measExh S n) x y ≤ b := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, b = ENNReal.ofReal r := ⟨b.toReal, (ENNReal.ofReal_toReal hb).symm⟩
  unfold O1Route
  rw [o1meas_val_route_iff]
  exact o1meas_route_open_iff A hA hval hS x y r

/-- **The code form of one annulus success event.** -/
theorem o1annmeas_succ_iff (A : ExtMetric (Space d))
    (hA : LowerSemicontinuous (fun q : Space d × Space d => A q)) (hval : Continuous A.val)
    (x₀ : Space d) (ρ : ℝ) (Anc : Set (Space d)) (s a C₀ H : ℝ) :
    O1AnnSucc A x₀ ρ Anc s a C₀ H ↔
      (∀ (P : C(unitInterval, Space d)) (L : ℝ≥0), O1AnnMeasArm A x₀ ρ P L →
          ENNReal.ofReal (a * s) ≤ L) ∧
        (∀ q ∈ Anc, ∀ q' ∈ Anc, ∃ n : ℕ,
          o17locCSI A (o1measExh (o1Work x₀ ρ) n) q q' ≤ ENNReal.ofReal (H * s)) ∧
        (∀ (P : C(unitInterval, Space d)) (L : ℝ≥0), O1AnnMeasArm A x₀ ρ P L → ∀ q ∈ Anc,
          ∃ n : ℕ, o17locConn A (o1measExh (o1Work x₀ ρ) n) P (ContinuousMap.const unitInterval q) ≤
            ENNReal.ofReal C₀ * L + ENNReal.ofReal (H * s)) := by
  have hW := o1annmeas_isOpen_work x₀ ρ
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun P L hP => ?_, fun q hq q' hq' => ?_, fun P L hP q hq => ?_⟩
    · obtain ⟨hcr, hlen⟩ := o1annmeas_crosses_of_arm hP
      exact (h1 _ _ _ hcr).trans hlen
    · exact (o1annmeas_route_iff A hA hval hW q q' ENNReal.ofReal_ne_top).1 (h2 q hq q' hq')
    · obtain ⟨hcr, hlen⟩ := o1annmeas_crosses_of_arm hP
      obtain ⟨t, ht, hroute⟩ := h3 _ _ _ hcr q hq
      have hb : ENNReal.ofReal C₀ * A.len (IccExtend zero_le_one P) 0 1 + ENNReal.ofReal (H * s) ≤
          ENNReal.ofReal C₀ * L + ENNReal.ofReal (H * s) := by
        gcongr
      have hroute' := o1annmeas_route_mono hroute hb
      have hfin : ENNReal.ofReal C₀ * (L : ℝ≥0∞) + ENNReal.ofReal (H * s) ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top,
          ENNReal.ofReal_ne_top⟩
      obtain ⟨n, hn⟩ := (o1annmeas_route_iff A hA hval hW _ q hfin).1 hroute'
      refine ⟨n, le_trans ?_ hn⟩
      rw [IccExtend_of_mem _ _ ht]
      exact iInf_le (fun uv : unitInterval × unitInterval =>
        o17locCSI A (o1measExh (o1Work x₀ ρ) n) (P uv.1) ((ContinuousMap.const unitInterval q) uv.2))
        (⟨t, ht⟩, 0)
  · rintro ⟨c1, c2, c3⟩
    refine ⟨fun P a' b' hcr => ?_, fun q hq q' hq' => ?_, fun P a' b' hcr q hq => ?_⟩
    · obtain ⟨P', hP', -, hlen⟩ := o1annmeas_arm_of_crosses hval hcr
      have h := c1 P' _ hP'
      rwa [hlen] at h
    · exact (o1annmeas_route_iff A hA hval hW q q' ENNReal.ofReal_ne_top).2 (c2 q hq q' hq')
    · obtain ⟨P', hP', himg, hlen⟩ := o1annmeas_arm_of_crosses hval hcr
      obtain ⟨n, hn⟩ := c3 P' _ hP' q hq
      rw [hlen] at hn
      obtain ⟨uv, huv⟩ := o17loc_conn_attained hA (o1meas_isCompact_exh (o1Work x₀ ρ) n) P'
        (ContinuousMap.const unitInterval q)
      rw [← huv] at hn
      obtain ⟨τ, hτ, e⟩ := himg uv.1
      have hfin : ENNReal.ofReal C₀ * A.len P a' b' + ENNReal.ofReal (H * s) ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcr.2.1.ne,
          ENNReal.ofReal_ne_top⟩
      refine ⟨τ, hτ, (o1annmeas_route_iff A hA hval hW _ q hfin).2 ⟨n, ?_⟩⟩
      rw [← e]
      exact hn

end Code

end PositiveQMetric

end

#print axioms PositiveQMetric.o1annmeas_crosses_of_arm
#print axioms PositiveQMetric.o1annmeas_arm_of_crosses
#print axioms PositiveQMetric.o1annmeas_route_iff
#print axioms PositiveQMetric.o1annmeas_succ_iff
