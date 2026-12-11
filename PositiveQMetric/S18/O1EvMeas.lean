import PositiveQMetric.S18.O1N47Cfg
import PositiveQMetric.S18.O1AnnMeas

/-!
# O1-EvMeas: Lemma 13.28's uniformity — the marks ∩ scale event is universally measurable

`O1N47EventMeasInputAll` (`S18/O1N47Cfg.lean`) asks that the marks ∩ scale event
`o1slackEvent p D E c ARev b₂ G σ β z j` be null-measurable for the field law. In Lean the marks are a
union over **every** trial centre `x` of a closed box (`o1pMarks`, `S18/O1PlacedAmp.lean`), and the scale event
is the corresponding intersection over every `x` of the box (`o1certsScaleEvent`, `S18/O1CertSScale.lean`). Both
quantify over a continuum of centres, and the constraint `K_x = cappedConstraint x 64^j` moves with `x`.

Route (no rule modification is needed):

1. **Translation** (`o1evmeas_csi_translate`): Appendix A.2's constrained speed infimum on `x + K₀` equals the
   infimum on `K₀` of the translated distance `(u, v) ↦ δ(u + x, v + x)` at `(a − x, b − x)`. This turns the moving
   constraint into the fixed compact `K₀ = cappedConstraint 0 64^j`, with `x` entering the *metric parameter*.
2. **Joint lower semicontinuity** (`o1evmeas_lsc_csiTrans`): A.2's `lowerSemicontinuous_constrainedSpeedInf` with
   parameter `(M, x) ∈ LSCMetric × ℝ^d` (A.4's lsc evaluation composed with the continuous translation). Hence
   `(h, x, a, b) ↦ csi_{K_x}(D h)(a, b)` is Borel for any Borel rule (`o1evmeas_measurable_csi`).
3. On `K_x` the constrained speed infimum **is** the internal distance for every metric (`e24_csi_eq_internal`, no
   continuity needed), and the raw unit `c(R) e^{ξ h_R(x)}` is jointly Borel in `(h, x)` (`measurable_sphereAvg`).
4. The union of the relaxed witnesses over a box is a projection along `(x, a, b)` of a Borel set (analytic,
   `o1evmeas_umeas_boxDistRW`); the scale condition over a box is the dual (co-analytic, `o1evmeas_umeas_boxScale`).
   Finite intersections over the boxes and the intersection marks ∩ scale stay universally measurable
   (`o1evmeas_umeas`), hence null-measurable for the field law (`o1evmeas_holds`).

Only `BorelRule D`, `BorelRule E` are used; no hypothesis on `c, ARev, b₂, β, σ`, the geometry, the level or the
centre.

The bridge `o1n47_annMeas_of_holds : O1N47AnnMeasInputAll p` is O1-AnnMeas's `o1annmeas_holds` (52b212c91).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. Translation of the constrained speed infimum -/

/-- **Translation of A.2's constrained speed infimum**: if `K'` is `K` translated by `x`, the infimum of `δ` on
`K'` between `a, b` is the infimum on `K` of the translated distance between `a − x, b − x`. -/
theorem o1evmeas_csi_translate {d : ℕ} (δ : Space d → Space d → ℝ≥0∞) {K K' : Set (Space d)}
    (x : Space d) (hK : ∀ y, y ∈ K' ↔ y - x ∈ K) (a b : Space d) :
    Appendix.constrainedSpeedInf δ K' a b =
      Appendix.constrainedSpeedInf (fun u v => δ (u + x) (v + x)) K (a - x) (b - x) := by
  unfold Appendix.constrainedSpeedInf
  apply le_antisymm
  · refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hP => ?_
    let P' : unitInterval → K' := fun s =>
      ⟨(P s : Space d) + x, (hK _).2 (by rw [add_sub_cancel_right]; exact (P s).2)⟩
    refine iInf_le_of_le c <| iInf_le_of_le P' <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ <|
      iInf_le_of_le ?_ le_rfl
    · show (P 0 : Space d) + x = a
      rw [h0, sub_add_cancel]
    · show (P 1 : Space d) + x = b
      rw [h1, sub_add_cancel]
    · intro s t
      exact hP s t
  · refine le_iInf fun c => le_iInf fun P => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hP => ?_
    let P' : unitInterval → K := fun s => ⟨(P s : Space d) - x, (hK _).1 (P s).2⟩
    refine iInf_le_of_le c <| iInf_le_of_le P' <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ <|
      iInf_le_of_le ?_ le_rfl
    · show (P 0 : Space d) - x = a - x
      rw [h0]
    · show (P 1 : Space d) - x = b - x
      rw [h1]
    · intro s t
      show δ ((P s : Space d) - x + x) ((P t : Space d) - x + x) ≤ _
      rw [sub_add_cancel, sub_add_cancel]
      exact hP s t

/-- The capped constraint at `x` is the one at `0` translated by `x`. -/
theorem o1evmeas_mem_capped_iff {d : ℕ} (x : Space d) (R : ℝ) (y : Space d) :
    y ∈ cappedConstraint x R ↔ y - x ∈ cappedConstraint (0 : Space d) R := by
  simp only [cappedConstraint, mem_ofPred_eq, sub_zero]

/-! ## §2. Joint lower semicontinuity and Borel measurability in (field, centre, points) -/

/-- **A.2 with the centre as a parameter**: the translated constrained speed infimum on a fixed compact `K` is
jointly lower semicontinuous in `((metric, centre), points)`. -/
theorem o1evmeas_lsc_csiTrans {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun q : (LSCMetric (Space d) × Space d) × (Space d × Space d) =>
      Appendix.constrainedSpeedInf (fun u v => q.1.1.toExtMetric (u + q.1.2, v + q.1.2)) K q.2.1 q.2.2) := by
  have hc : Continuous (fun q : (LSCMetric (Space d) × Space d) × (Space d × Space d) =>
      ((q.1.1, (q.2.1 + q.1.2, q.2.2 + q.1.2)) : LSCMetric (Space d) × (Space d × Space d))) :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_snd).add (continuous_snd.comp continuous_fst)))
  have hD : LowerSemicontinuous (fun q : (LSCMetric (Space d) × Space d) × (Space d × Space d) =>
      q.1.1.toExtMetric (q.2.1 + q.1.2, q.2.2 + q.1.2)) :=
    t18d1r4_eval_lsc.comp hc
  exact Appendix.lowerSemicontinuous_constrainedSpeedInf
    (fun (s : LSCMetric (Space d) × Space d) (u v : Space d) => s.1.toExtMetric (u + s.2, v + s.2)) hD hK

/-- The internal distance of `M h` in the capped constraint at a **moving** centre, as A.2's constrained speed
infimum, as a function of `(h, (x, (a, b)))`. -/
def o1evmeasCSI {p : Parameters} (M : Rule p) (R : ℝ)
    (q : Distribution p.d × (Space p.d × (Space p.d × Space p.d))) : ℝ≥0∞ :=
  Appendix.constrainedSpeedInf (fun u v => (M q.1).toExtMetric (u, v)) (cappedConstraint q.2.1 R)
    q.2.2.1 q.2.2.2

/-- **The moving-centre constrained distance is Borel** jointly in (field, centre, points), for a Borel rule. -/
theorem o1evmeas_measurable_csi {p : Parameters} {M : Rule p} (hM : BorelRule M) (R : ℝ) :
    Measurable (o1evmeasCSI M R) := by
  have heq : o1evmeasCSI M R = fun q =>
      Appendix.constrainedSpeedInf (fun u v => (M q.1).toExtMetric (u + q.2.1, v + q.2.1))
        (cappedConstraint (0 : Space p.d) R) (q.2.2.1 - q.2.1) (q.2.2.2 - q.2.1) := by
    funext q
    exact o1evmeas_csi_translate _ q.2.1 (o1evmeas_mem_capped_iff q.2.1 R) _ _
  rw [heq]
  have hm : Measurable (fun q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) =>
      (((M q.1, q.2.1), (q.2.2.1 - q.2.1, q.2.2.2 - q.2.1)) :
        (LSCMetric (Space p.d) × Space p.d) × (Space p.d × Space p.d))) :=
    (((s18_measurable_rule hM).comp measurable_fst).prodMk measurable_snd.fst).prodMk
      ((measurable_snd.snd.fst.sub measurable_snd.fst).prodMk
        (measurable_snd.snd.snd.sub measurable_snd.fst))
  have h := (o1evmeas_lsc_csiTrans (d := p.d) (isCompact_cappedConstraint (0 : Space p.d) R)).measurable.comp hm
  exact h

/-- On the constraint the moving-centre infimum is the internal distance (any metric). -/
theorem o1evmeasCSI_eq_internal {p : Parameters} (M : Rule p) (R : ℝ) (h : Distribution p.d)
    (x : Space p.d) (a b : cappedConstraint x R) :
    o1evmeasCSI M R (h, (x, ((a : Space p.d), (b : Space p.d)))) =
      (i11Metric M h).internal (cappedConstraint x R) (a, b) :=
  e24_csi_eq_internal (i11Metric M h) (cappedConstraint x R) a b

/-- **The raw unit is jointly Borel in (field, centre)** (`measurable_sphereAvg`). -/
theorem o1evmeas_rawUnit_measurable (p : Parameters) (c : ℝ → ℝ) (R : ℝ) :
    Measurable (fun q : Distribution p.d × Space p.d => i11RawUnit p c R q.2 q.1) := by
  have hs : Measurable (fun q : Distribution p.d × Space p.d => sphereAvg q.1 R q.2) := by
    have h := measurable_sphereAvg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
      Measurable (fun q : Distribution p.d × Space p.d => (q.1, (R, q.2))))
    exact h
  unfold i11RawUnit
  exact measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hs))

/-- The two cubical-radius coordinates of `(x, (a, b))` relative to the centre are Borel. -/
theorem o1evmeas_measurable_crA (p : Parameters) :
    Measurable (fun q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) =>
      cubicalRadius (q.2.2.1 - q.2.1)) :=
  continuous_cubicalRadius.measurable.comp (measurable_snd.snd.fst.sub measurable_snd.fst)

theorem o1evmeas_measurable_crB (p : Parameters) :
    Measurable (fun q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) =>
      cubicalRadius (q.2.2.2 - q.2.1)) :=
  continuous_cubicalRadius.measurable.comp (measurable_snd.snd.snd.sub measurable_snd.fst)

/-- The incidence `a ∈ K_x` (resp. `b ∈ K_x`) is Borel in `(x, a)`. -/
theorem o1evmeas_measurableSet_memA (p : Parameters) (R : ℝ) :
    MeasurableSet {q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) |
      q.2.2.1 ∈ cappedConstraint q.2.1 R} :=
  (measurableSet_le measurable_const (o1evmeas_measurable_crA p)).inter
    (measurableSet_le (o1evmeas_measurable_crA p) measurable_const)

theorem o1evmeas_measurableSet_memB (p : Parameters) (R : ℝ) :
    MeasurableSet {q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) |
      q.2.2.2 ∈ cappedConstraint q.2.1 R} :=
  (measurableSet_le measurable_const (o1evmeas_measurable_crB p)).inter
    (measurableSet_le (o1evmeas_measurable_crB p) measurable_const)

/-! ## §3. The marks over one box: analytic -/

/-- The Borel set whose projection is the union of the relaxed witnesses over one box. -/
def o1evmeasMarkSet (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) (C : Space p.d) (r : ℝ)
    (j : ℤ) : Set (Distribution p.d × (Space p.d × (Space p.d × Space p.d))) :=
  {q | q.2.1 ∈ Metric.closedBall C r} ∩ {q | q.2.2.1 ∈ cappedConstraint q.2.1 ((64 : ℝ) ^ j)} ∩
    {q | q.2.2.2 ∈ cappedConstraint q.2.1 ((64 : ℝ) ^ j)} ∩
    {q | cubicalRadius (q.2.2.1 - q.2.1) = (64 : ℝ) ^ j} ∩
    {q | cubicalRadius (q.2.2.2 - q.2.1) = 2 * (64 : ℝ) ^ j} ∩
    {q | o1evmeasCSI E ((64 : ℝ) ^ j) q ≤
      ENNReal.ofReal (ARev / ρ * i11RawUnit p c ((64 : ℝ) ^ j) q.2.1 q.1)} ∩
    {q | ENNReal.ofReal (ρ * b₂) * o1evmeasCSI E ((64 : ℝ) ^ j) q < o1evmeasCSI D ((64 : ℝ) ^ j) q}

theorem o1evmeas_measurableSet_markSet (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) (C : Space p.d) (r : ℝ) (j : ℤ) :
    MeasurableSet (o1evmeasMarkSet p D E c ARev ρ b₂ C r j) := by
  have hball : MeasurableSet {q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) |
      q.2.1 ∈ Metric.closedBall C r} :=
    measurable_snd.fst Metric.isClosed_closedBall.measurableSet
  have hunit : Measurable (fun q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) =>
      ENNReal.ofReal (ARev / ρ * i11RawUnit p c ((64 : ℝ) ^ j) q.2.1 q.1)) := by
    have h := (o1evmeas_rawUnit_measurable p c ((64 : ℝ) ^ j)).comp
      (measurable_fst.prodMk measurable_snd.fst :
        Measurable (fun q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) => (q.1, q.2.1)))
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul h)
  exact (((((hball.inter (o1evmeas_measurableSet_memA p _)).inter (o1evmeas_measurableSet_memB p _)).inter
    (measurableSet_eq_fun (o1evmeas_measurable_crA p) measurable_const)).inter
    (measurableSet_eq_fun (o1evmeas_measurable_crB p) measurable_const)).inter
    (measurableSet_le (o1evmeas_measurable_csi hE _) hunit)).inter
    (measurableSet_lt (measurable_const.mul (o1evmeas_measurable_csi hE _)) (o1evmeas_measurable_csi hD _))

/-- The union of the relaxed witnesses over a box is the projection of `o1evmeasMarkSet`. -/
theorem o1evmeas_boxDistRW_eq (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) (C : Space p.d)
    (r : ℝ) (j : ℤ) :
    (⋃ x ∈ Metric.closedBall C r, T18D1R4DistRW p D E c ARev ρ b₂ x j) =
      {h | ∃ q, (h, q) ∈ o1evmeasMarkSet p D E c ARev ρ b₂ C r j} := by
  ext h
  simp only [mem_iUnion, exists_prop, T18D1R4DistRW, T18D1R4DistWitness, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, a, b, ha, hb, hlen, hlt⟩
    refine ⟨(x, ((a : Space p.d), (b : Space p.d))), ⟨⟨⟨⟨⟨⟨hx, a.2⟩, b.2⟩, ha⟩, hb⟩, ?_⟩, ?_⟩⟩
    · show o1evmeasCSI E _ (h, (x, ((a : Space p.d), (b : Space p.d)))) ≤ _
      rw [o1evmeasCSI_eq_internal]
      exact hlen
    · show _ * o1evmeasCSI E _ (h, (x, ((a : Space p.d), (b : Space p.d)))) <
        o1evmeasCSI D _ (h, (x, ((a : Space p.d), (b : Space p.d))))
      rw [o1evmeasCSI_eq_internal, o1evmeasCSI_eq_internal]
      exact hlt
  · rintro ⟨⟨x, a, b⟩, ⟨⟨⟨⟨⟨⟨hx, ha⟩, hb⟩, hra⟩, hrb⟩, hlen⟩, hlt⟩⟩
    refine ⟨x, hx, ⟨a, ha⟩, ⟨b, hb⟩, hra, hrb, ?_, ?_⟩
    · have e := o1evmeasCSI_eq_internal E ((64 : ℝ) ^ j) h x ⟨a, ha⟩ ⟨b, hb⟩
      rw [← e]
      exact hlen
    · have eE := o1evmeasCSI_eq_internal E ((64 : ℝ) ^ j) h x ⟨a, ha⟩ ⟨b, hb⟩
      have eD := o1evmeasCSI_eq_internal D ((64 : ℝ) ^ j) h x ⟨a, ha⟩ ⟨b, hb⟩
      rw [← eE, ← eD]
      exact hlt

/-- **The marks over one box are universally measurable** (an analytic projection). -/
theorem o1evmeas_umeas_boxDistRW (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) (C : Space p.d) (r : ℝ) (j : ℤ) :
    LQGMetric.UMeasurableSet (⋃ x ∈ Metric.closedBall C r, T18D1R4DistRW p D E c ARev ρ b₂ x j) := by
  rw [o1evmeas_boxDistRW_eq]
  exact LQGMetric.UMeasurableSet.setOf_exists (o1evmeas_measurableSet_markSet p hD hE c ARev ρ b₂ C r j)

/-- **The marks event is universally measurable** (finitely many boxes). -/
theorem o1evmeas_umeas_marks (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    (c : ℝ → ℝ) (ARev ρ b₂ : ℝ) {m : ℕ} (cen : Fin m → Space p.d → ℤ → Space p.d) (θb : ℝ) (σ : ℤ)
    (z : Space p.d) (j : ℤ) :
    LQGMetric.UMeasurableSet (o1pMarks p D E c ARev ρ b₂ cen θb σ z j) :=
  LQGMetric.UMeasurableSet.iInter fun i =>
    o1evmeas_umeas_boxDistRW p hD hE c ARev ρ b₂ (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)) j

/-! ## §4. The scale condition over one box: co-analytic -/

/-- The Borel set whose co-projection is the scale condition over one box (unit `u h`). -/
def o1evmeasScaleSet (p : Parameters) (E : Rule p) (C : Space p.d) (r : ℝ) (j : ℤ)
    (u : Distribution p.d → ℝ≥0∞) : Set (Distribution p.d × (Space p.d × (Space p.d × Space p.d))) :=
  {q | q.2.1 ∈ Metric.closedBall C r ∧ q.2.2.1 ∈ cappedConstraint q.2.1 ((64 : ℝ) ^ j) ∧
      q.2.2.2 ∈ cappedConstraint q.2.1 ((64 : ℝ) ^ j) ∧
      cubicalRadius (q.2.2.1 - q.2.1) = (64 : ℝ) ^ j ∧
      cubicalRadius (q.2.2.2 - q.2.1) = 2 * (64 : ℝ) ^ j}ᶜ ∪
    {q | u q.1 ≤ o1evmeasCSI E ((64 : ℝ) ^ j) q}

theorem o1evmeas_measurableSet_scaleSet (p : Parameters) {E : Rule p} (hE : BorelRule E) (C : Space p.d)
    (r : ℝ) (j : ℤ) {u : Distribution p.d → ℝ≥0∞} (hu : Measurable u) :
    MeasurableSet (o1evmeasScaleSet p E C r j u) := by
  have hball : MeasurableSet {q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) |
      q.2.1 ∈ Metric.closedBall C r} :=
    measurable_snd.fst Metric.isClosed_closedBall.measurableSet
  have hpre : MeasurableSet {q : Distribution p.d × (Space p.d × (Space p.d × Space p.d)) |
      q.2.1 ∈ Metric.closedBall C r ∧ q.2.2.1 ∈ cappedConstraint q.2.1 ((64 : ℝ) ^ j) ∧
      q.2.2.2 ∈ cappedConstraint q.2.1 ((64 : ℝ) ^ j) ∧
      cubicalRadius (q.2.2.1 - q.2.1) = (64 : ℝ) ^ j ∧
      cubicalRadius (q.2.2.2 - q.2.1) = 2 * (64 : ℝ) ^ j} :=
    hball.inter ((o1evmeas_measurableSet_memA p _).inter ((o1evmeas_measurableSet_memB p _).inter
      ((measurableSet_eq_fun (o1evmeas_measurable_crA p) measurable_const).inter
        (measurableSet_eq_fun (o1evmeas_measurable_crB p) measurable_const))))
  exact hpre.compl.union (measurableSet_le (hu.comp measurable_fst) (o1evmeas_measurable_csi hE _))

/-- The scale condition over a box is the co-projection of `o1evmeasScaleSet`. -/
theorem o1evmeas_boxScale_eq (p : Parameters) (E : Rule p) (C : Space p.d) (r : ℝ) (j : ℤ)
    (u : Distribution p.d → ℝ≥0∞) :
    {h : Distribution p.d | ∀ x ∈ Metric.closedBall C r, ∀ a b : cappedConstraint x ((64 : ℝ) ^ j),
        cubicalRadius ((a : Space p.d) - x) = (64 : ℝ) ^ j →
        cubicalRadius ((b : Space p.d) - x) = 2 * (64 : ℝ) ^ j →
        u h ≤ (i11Metric E h).internal (cappedConstraint x ((64 : ℝ) ^ j)) (a, b)} =
      {h | ∀ q, (h, q) ∈ o1evmeasScaleSet p E C r j u} := by
  ext h
  simp only [mem_ofPred_eq]
  constructor
  · rintro H ⟨x, a, b⟩
    by_cases hq : x ∈ Metric.closedBall C r ∧ a ∈ cappedConstraint x ((64 : ℝ) ^ j) ∧
        b ∈ cappedConstraint x ((64 : ℝ) ^ j) ∧ cubicalRadius (a - x) = (64 : ℝ) ^ j ∧
        cubicalRadius (b - x) = 2 * (64 : ℝ) ^ j
    · right
      obtain ⟨hx, ha, hb, hra, hrb⟩ := hq
      show u h ≤ o1evmeasCSI E _ (h, (x, (((⟨a, ha⟩ : cappedConstraint x ((64 : ℝ) ^ j)) : Space p.d),
        ((⟨b, hb⟩ : cappedConstraint x ((64 : ℝ) ^ j)) : Space p.d))))
      rw [o1evmeasCSI_eq_internal]
      exact H x hx ⟨a, ha⟩ ⟨b, hb⟩ hra hrb
    · left
      exact hq
  · intro H x hx a b hra hrb
    rcases H (x, ((a : Space p.d), (b : Space p.d))) with hn | hle
    · exact absurd ⟨hx, a.2, b.2, hra, hrb⟩ hn
    · have e := o1evmeasCSI_eq_internal E ((64 : ℝ) ^ j) h x a b
      rw [← e]
      exact hle

/-- **The scale condition over one box is universally measurable** (co-analytic). -/
theorem o1evmeas_umeas_boxScale (p : Parameters) {E : Rule p} (hE : BorelRule E) (C : Space p.d) (r : ℝ)
    (j : ℤ) {u : Distribution p.d → ℝ≥0∞} (hu : Measurable u) :
    LQGMetric.UMeasurableSet
      {h : Distribution p.d | ∀ x ∈ Metric.closedBall C r, ∀ a b : cappedConstraint x ((64 : ℝ) ^ j),
        cubicalRadius ((a : Space p.d) - x) = (64 : ℝ) ^ j →
        cubicalRadius ((b : Space p.d) - x) = 2 * (64 : ℝ) ^ j →
        u h ≤ (i11Metric E h).internal (cappedConstraint x ((64 : ℝ) ^ j)) (a, b)} := by
  rw [o1evmeas_boxScale_eq]
  exact LQGMetric.UMeasurableSet.setOf_forall (o1evmeas_measurableSet_scaleSet p hE C r j hu)

/-- **The scale event is universally measurable** (finitely many boxes; the unit is at the fixed centre `w`). -/
theorem o1evmeas_umeas_scale (p : Parameters) {E : Rule p} (hE : BorelRule E) (c : ℝ → ℝ) {m : ℕ}
    (cen : Fin m → Space p.d → ℤ → Space p.d) (θb β : ℝ) (σ : ℤ) (w z : Space p.d) (j : ℤ) :
    LQGMetric.UMeasurableSet (o1certsScaleEvent p E c cen θb β σ w z j) := by
  have hu : Measurable (fun h : Distribution p.d =>
      ENNReal.ofReal (β * i11RawUnit p c ((64 : ℝ) ^ (j + σ)) w h)) := by
    have h := (o1evmeas_rawUnit_measurable p c ((64 : ℝ) ^ (j + σ))).comp
      (measurable_id.prodMk measurable_const :
        Measurable (fun h : Distribution p.d => (h, w)))
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul h)
  have heq : o1certsScaleEvent p E c cen θb β σ w z j =
      ⋂ i : Fin m, {h : Distribution p.d | ∀ x ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)),
        ∀ a b : cappedConstraint x ((64 : ℝ) ^ j),
        cubicalRadius ((a : Space p.d) - x) = (64 : ℝ) ^ j →
        cubicalRadius ((b : Space p.d) - x) = 2 * (64 : ℝ) ^ j →
        ENNReal.ofReal (β * i11RawUnit p c ((64 : ℝ) ^ (j + σ)) w h) ≤
          (i11Metric E h).internal (cappedConstraint x ((64 : ℝ) ^ j)) (a, b)} := by
    ext h
    simp only [o1certsScaleEvent, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact LQGMetric.UMeasurableSet.iInter fun i => o1evmeas_umeas_boxScale p hE _ _ j hu

/-! ## §5. Marks ∩ scale, and the named input -/

/-- **Marks ∩ scale is universally measurable** for Borel rules, at every geometry, `σ`, `β`, centre and level
(no sign or range condition is used). -/
theorem o1evmeas_umeas (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E) (c : ℝ → ℝ)
    (ARev b₂ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d) (j : ℤ) :
    LQGMetric.UMeasurableSet (o1slackEvent p D E c ARev b₂ G σ β z j) :=
  (o1evmeas_umeas_marks p hD hE c ARev G.ρ' b₂ (o1placedCen G.v G.u) G.θb σ z j).inter
    (o1evmeas_umeas_scale p hE c (o1placedCen G.v G.u) G.θb β σ (z + G.v (j + σ)) z j)

/-- **Marks ∩ scale is null-measurable for the field law**, for Borel rules. -/
theorem o1evmeas_nullMeasurable (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    (c : ℝ → ℝ) (ARev b₂ : ℝ) {K₀ : T18C7Consts} (G : O1SlackGeom p.d K₀) (σ : ℤ) (β : ℝ) (z : Space p.d)
    (j : ℤ) : NullMeasurableSet (o1slackEvent p D E c ARev b₂ G σ β z j) (i11Law p) :=
  o1evmeas_umeas p hD hE c ARev b₂ G σ β z j (i11Law p) inferInstance

/-- **O1-EvMeas: the named input `O1N47EventMeasInputAll` holds** (only `PreStrong.borel` of both rules is used). -/
theorem o1evmeas_holds (p : Parameters) : O1N47EventMeasInputAll p := by
  intro _ D E _ hDpre _ hEpre c _ ARev _ _ _ b₂ _ K₀ G σ _ β _ j _ z
  exact o1evmeas_nullMeasurable p hDpre.borel hEpre.borel c ARev b₂ G σ β z j

/-- **The bridge to O1-AnnMeas**: `O1N47AnnMeasInputAll` from `o1annmeas_holds` (52b212c91). -/
theorem o1n47_annMeas_of_holds (p : Parameters) : O1N47AnnMeasInputAll p :=
  fun hQ _ hE hEpre c _ a C₀ H _ _ _ => o1annmeas_holds p hQ hE hEpre c a C₀ H

/-- **`o1n47_holds` with the two measurability inputs discharged**: `O1BuildSlackInputAll` from O1-Meas's coded
certificates and the limit facts only. -/
theorem o1evmeas_buildSlack (p : Parameters) (HC : O1N47CodedInputAll p) (HL : O1N47LimitInputAll p) :
    O1BuildSlackInputAll p :=
  o1n47_holds p (o1n47_annMeas_of_holds p) HC (o1evmeas_holds p) HL

end PositiveQMetric

#print axioms PositiveQMetric.o1evmeas_csi_translate
#print axioms PositiveQMetric.o1evmeas_lsc_csiTrans
#print axioms PositiveQMetric.o1evmeas_measurable_csi
#print axioms PositiveQMetric.o1evmeas_rawUnit_measurable
#print axioms PositiveQMetric.o1evmeas_umeas_boxDistRW
#print axioms PositiveQMetric.o1evmeas_umeas_marks
#print axioms PositiveQMetric.o1evmeas_umeas_boxScale
#print axioms PositiveQMetric.o1evmeas_umeas_scale
#print axioms PositiveQMetric.o1evmeas_umeas
#print axioms PositiveQMetric.o1evmeas_nullMeasurable
#print axioms PositiveQMetric.o1evmeas_holds
#print axioms PositiveQMetric.o1n47_annMeas_of_holds
#print axioms PositiveQMetric.o1evmeas_buildSlack
