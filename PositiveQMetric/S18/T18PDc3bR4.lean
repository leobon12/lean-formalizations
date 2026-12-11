import PositiveQMetric.S18.T18PDc3b
import PositiveQMetric.S18.PathInsertCoresD

/-!
# D3b-Profiles, part 2: the proposed retype R4-a and its §C probes

`S18/T18PDc3b.lean` shows that T18-WL's field-independent eligible set `θ.El` cannot carry
Proposition 13.19(1)'s insertion to the actual collector contacts (probe "singular point" fires).
This file states the retype the report proposes, **R4-a**, and runs the plan's §C.2 probes on it,
so that a relaunch of D3b can start from a probed statement (finishing plan §D.2: "the retype must
pass the C.2 probes before the next launch"). It does not prove D3b.

**R4-a (metric-dependent eligibility, Definition 13.20).** The label data are T18-WL's data plus an
arm class: a constraint set `K` (inside the data buffer `B`, so the eligible set is local) and the
two ends `A0` (collector boundary piece) and `A1` (outer level). The eligible pairs at the field `s`
are the pairs of `θ.El` (now the deterministic part of Definition 13.20: (13.15)'s exterior and
(13.16)'s two Euclidean moduli, with the clock `ℓ`) whose incoming code and reversed outgoing code
are **arms at `s`**: ends in `A0`, `A1`, and (13.17) `D[K](P s, P t) ≤ ℓ |t − s|` for the recentred
metric (`T18PDc3bArm`). The working event `t18pdc3bEvent` is S17's local working event with that
eligible set (S17's event allows any eligible set of (field, code) pairs).

**Probes on R4-a.**
* *Singular / thick point* — does not fire. Every eligible endpoint is nonsingular at the very field
  where it is eligible (`t18pdc3bR4_eligible_nonsingular`), so no fixed point is forced: a singular
  point is never an eligible endpoint (`t18pdc3bR4_singular_not_eligible`), and the refutation of
  `S18/T18PDc3b.lean` has no analogue. With (13.16) in the deterministic part, an eligible arm has
  the polynomial bound `D[K](P 0, P t) ≤ H |P t − P 0|^β` along it (`t18pdc3bR4_arm_polynomial`),
  which excludes the thick points of Q34.
* *Degenerate instance* — `A0 = ∅` (or `A0 ∩ A1` covering the ends, or `θ.El = ∅`) empties the
  eligible set and voids the insertion clause (`t18pdc3bR4_eligible_empty_of_A0`); the contract must
  put the collector sphere inside `A0` (`T18PDc3bR4Ctr`).
* *Vacuity by trivial data* — the content survives: the event plus arms at the designated contacts
  gives the core's `hinsE`/`heligD` at the designated pairs in the core's own units and region
  (`t18pdc3bR4_designated`), with `aI = θ.a · e^{ξ h_r(z)}`. Its hypothesis `harms` is D3a's
  per-realization input (the common path's arms are in the class).
* *Locality* — the eligible sections agree for fields whose recentred metrics have the same
  internal metric on a region containing `K` (`t18pdc3bR4_eligible_congr`), which is what T18-WL's
  `t18wl_localWorkingEvent_congr` asks of an eligible set. Measurability of the eligible set (A.2's
  constrained coordinate with a clock-valued speed bound) is not done here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## The retype R4-a -/

/-- **R4-a label data**: T18-WL's data and the arm class of Definition 13.20 (constraint set `K`,
ends `A0`, `A1`). -/
structure T18PDc3bArmData (d : ℕ) where
  base : T18WLData d
  K : Set (Space d)
  A0 : Set (Space d)
  A1 : Set (Space d)

/-- The arm metric `D[K]` of the field recentred on `∂B(z, r)`: the unweighted internal distance
with curves confined to `K`. -/
def t18pdc3bArmMetric {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d) (K : Set (Space p.d))
    (g : Distribution p.d) : Space p.d → Space p.d → ℝ≥0∞ :=
  fun x y => (D (t18wlRec r z g)).toExtMetric.weightedDistOn (fun _ => 1) K (x, y)

/-- **An arm of the class** (Definition 13.20, (13.15) ends and (13.17) with the code's clock). -/
def T18PDc3bArm {d : ℕ} (δ : Space d → Space d → ℝ≥0∞) (A0 A1 : Set (Space d))
    (c : S17.ArmCode (Space d)) : Prop :=
  c.1 0 ∈ A0 ∧ c.1 1 ∈ A1 ∧
    Appendix.MetricSpeedBound δ (IccExtend zero_le_one c.1) c.2.toNNReal 0 1

/-- The reversed code (the outgoing arm read from its contact). -/
def t18pdc3bRev {d : ℕ} (c : S17.ArmCode (Space d)) : S17.ArmCode (Space d) :=
  (c.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩, c.2)

/-- **The metric-dependent eligible set of R4-a**: the deterministic pairs of `θ.El` whose
incoming code and reversed outgoing code are arms of the class at the field. -/
def t18pdc3bEligible {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) :
    Set (Distribution p.d × (S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d))) :=
  {sPQ | sPQ.2 ∈ θ.base.El ∧
    T18PDc3bArm (t18pdc3bArmMetric D r z θ.K sPQ.1) θ.A0 θ.A1 sPQ.2.1 ∧
    T18PDc3bArm (t18pdc3bArmMetric D r z θ.K sPQ.1) θ.A0 θ.A1 (t18pdc3bRev sPQ.2.2)}

/-- **R4-a's working event** at `(z, r)`: S17's local working event for the recentred metrics,
with the metric-dependent eligible set. -/
def t18pdc3bEvent {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) : Set (Distribution p.d) :=
  S17.localWorkingEvent (fun g => D (t18wlRec r z g)) (fun g => E (t18wlRec r z g))
    (⇑θ.base.w.toContinuousMap) θ.base.f θ.base.B θ.base.W θ.base.U θ.base.Bt θ.base.Ui θ.base.A
    θ.base.b θ.base.c1 θ.base.a θ.base.buffers θ.base.rInactive θ.base.rGeneral θ.base.other
    (t18pdc3bEligible D r z θ)

/-- R4-a's working event at the label `(z, j)` for a countable family. -/
def t18pdc3bWork (p : Parameters) (D E : Rule p) {ι : Type*}
    (Θ : Space p.d → ℤ → ι → T18PDc3bArmData p.d) : Distribution p.d → Space p.d → ℤ → Prop :=
  fun h z j => ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ j) z (Θ z j k)

/-- (13.16), the deterministic part of Definition 13.20: the Euclidean modulus and the inverse
modulus of a code with its clock. -/
def T18PDc3bModulus {d : ℕ} (H α β : ℝ) (c : S17.ArmCode (Space d)) : Prop :=
  ∀ s t : unitInterval, ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α ∧
    c.2 * |(t : ℝ) - s| ≤ H * ‖c.1 t - c.1 s‖ ^ β

/-- **The contract R4-a adds to the label** (on top of T18-WL's `Fits`): `K` inside the data
buffer (locality), disjoint ends, the collector sphere `{ρ(· − z) = ρc}` inside `A0`, a positive
insertion charge, and the deterministic part of `θ.El` inside the (13.16) class. -/
def T18PDc3bR4Ctr {d : ℕ} (θ : T18PDc3bArmData d) (z : Space d) (ρc H α β : ℝ) : Prop :=
  θ.K ⊆ θ.base.B ∧ Disjoint θ.A0 θ.A1 ∧ {u | cubicalRadius (u - z) = ρc} ⊆ θ.A0 ∧
    0 < θ.base.a ∧
    ∀ PQ ∈ θ.base.El, T18PDc3bModulus H α β PQ.1 ∧ T18PDc3bModulus H α β (t18pdc3bRev PQ.2)

/-! ## Generic facts -/

/-- A weight bounded below by `c > 0` on the region bounds the weighted internal distance below by
`c` times the distance. -/
theorem t18pdc3bR4_le_weightedDistOn {α : Type*} (D : ExtMetric α) (w : α → ℝ) (U : Set α)
    {c : ℝ} (hw : ∀ u ∈ U, c ≤ w u) (x y : α) :
    ENNReal.ofReal c * D (x, y) ≤ D.weightedDistOn w U (x, y) := by
  unfold ExtMetric.weightedDistOn
  refine le_weylDistOn fun P _ h0 h1 hS => ?_
  have hinf : ENNReal.ofReal c ≤ infAlong (w ∘ D.val) P 0 1 := by
    refine le_iInf₂ fun s hs => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨u, hu, hPu⟩ := hS hs
    simp only [Function.comp]
    rw [← hPu]
    exact hw u hu
  have hlen : D (x, y) ≤ curveLength P 0 1 := by
    have h := edist_le_curveLength P (zero_le_one : (0 : ℝ) ≤ 1)
    rw [h0, h1, ExtMetric.edist_pt] at h
    exact h
  have hsingle := le_partitionSup_single
    (g := fun u v => infAlong (w ∘ D.val) P u v * curveLength P u v) (zero_le_one : (0 : ℝ) ≤ 1)
  calc ENNReal.ofReal c * D (x, y) ≤ infAlong (w ∘ D.val) P 0 1 * curveLength P 0 1 :=
        mul_le_mul' hinf hlen
    _ ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P 0 1 := hsingle

/-- The arm metric dominates the recentred distance. -/
theorem t18pdc3bR4_dist_le_armMetric {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (K : Set (Space p.d)) (g : Distribution p.d) (x y : Space p.d) :
    (D (t18wlRec r z g)).toExtMetric (x, y) ≤ t18pdc3bArmMetric D r z K g x y := by
  have h := t18pdc3bR4_le_weightedDistOn (D (t18wlRec r z g)).toExtMetric (fun _ => (1 : ℝ)) K
    (fun _ _ => le_rfl) x y
  rw [ENNReal.ofReal_one, one_mul] at h
  exact h

/-- The two ends of an arm, through `IccExtend`. -/
theorem t18pdc3bR4_iccExtend_zero {d : ℕ} (P : C(unitInterval, Space d)) :
    IccExtend (zero_le_one' ℝ) P 0 = P 0 := by
  rw [IccExtend_of_mem _ _ (left_mem_Icc.2 zero_le_one)]
  rfl

theorem t18pdc3bR4_iccExtend_one {d : ℕ} (P : C(unitInterval, Space d)) :
    IccExtend (zero_le_one' ℝ) P 1 = P 1 := by
  rw [IccExtend_of_mem _ _ (right_mem_Icc.2 zero_le_one)]
  rfl

/-- **An arm has finite arm-metric length between its two ends.** -/
theorem t18pdc3bR4_arm_finite {d : ℕ} {δ : Space d → Space d → ℝ≥0∞} {A0 A1 : Set (Space d)}
    {c : S17.ArmCode (Space d)} (hc : T18PDc3bArm δ A0 A1 c) : δ (c.1 0) (c.1 1) < ⊤ := by
  obtain ⟨-, -, hsp⟩ := hc
  have h := hsp 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
  rw [t18pdc3bR4_iccExtend_zero, t18pdc3bR4_iccExtend_one] at h
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

/-! ## Probe "singular / thick point" on R4-a: it does not fire -/

/-- **Every eligible endpoint is nonsingular at the field where it is eligible** (incoming contact
`P 0`; the outgoing contact is the same statement for the reversed code). -/
theorem t18pdc3bR4_eligible_nonsingular {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) (hA : Disjoint θ.A0 θ.A1) {s : Distribution p.d}
    {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)}
    (hPQ : (s, PQ) ∈ t18pdc3bEligible D r z θ) :
    (D (t18wlRec r z s)).toExtMetric.Nonsingular (PQ.1.1 0) ∧
      (D (t18wlRec r z s)).toExtMetric.Nonsingular (PQ.2.1 1) := by
  obtain ⟨-, hin, hout⟩ := hPQ
  refine ⟨⟨PQ.1.1 1, fun he => hA.ne_of_mem hin.1 hin.2.1 he.symm, ?_⟩,
    ⟨(t18pdc3bRev PQ.2).1 1, fun he => hA.ne_of_mem hout.1 hout.2.1 ?_, ?_⟩⟩
  · exact lt_of_le_of_lt (t18pdc3bR4_dist_le_armMetric D r z θ.K s _ _) (t18pdc3bR4_arm_finite hin)
  · rw [he]
    show PQ.2.1 (unitInterval.symm 0) = PQ.2.1 1
    rw [unitInterval.symm_zero]
  · have h0 : (t18pdc3bRev PQ.2).1 0 = PQ.2.1 1 := by
      show PQ.2.1 (unitInterval.symm 0) = PQ.2.1 1
      rw [unitInterval.symm_zero]
    have hf := lt_of_le_of_lt (t18pdc3bR4_dist_le_armMetric D r z θ.K s _ _)
      (t18pdc3bR4_arm_finite hout)
    rw [h0] at hf
    exact hf

/-- **A singular point is never an eligible endpoint** (the El-route refutation of
`S18/T18PDc3b.lean`, `t18pdc3b_not_event_of_singular`, has no analogue: the insertion clause of
R4-a never falls on a point that is singular at the field in question). -/
theorem t18pdc3bR4_singular_not_eligible {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) (hA : Disjoint θ.A0 θ.A1) {s : Distribution p.d} {u : Space p.d}
    (hsing : ¬ (D (t18wlRec r z s)).toExtMetric.Nonsingular u)
    (PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d))
    (hPQ : (s, PQ) ∈ t18pdc3bEligible D r z θ) : PQ.1.1 0 ≠ u ∧ PQ.2.1 1 ≠ u := by
  obtain ⟨h1, h2⟩ := t18pdc3bR4_eligible_nonsingular D r z θ hA hPQ
  exact ⟨fun he => hsing (he ▸ h1), fun he => hsing (he ▸ h2)⟩

/-- **Thick points are excluded along eligible arms**: with (13.16) in the deterministic part,
the arm metric from the contact grows at most polynomially in the Euclidean distance along the arm
(an `α'`-thick point with `ξ(Q − α') < β` violates this). -/
theorem t18pdc3bR4_arm_polynomial {d : ℕ} {δ : Space d → Space d → ℝ≥0∞} {A0 A1 : Set (Space d)}
    {c : S17.ArmCode (Space d)} {H α β : ℝ} (hc : T18PDc3bArm δ A0 A1 c)
    (hmod : T18PDc3bModulus H α β c) (hℓ : 0 ≤ c.2) (t : unitInterval) :
    δ (c.1 0) (c.1 t) ≤ ENNReal.ofReal (H * ‖c.1 t - c.1 0‖ ^ β) := by
  obtain ⟨-, -, hsp⟩ := hc
  have h := hsp 0 (left_mem_Icc.2 zero_le_one) t t.2
  rw [t18pdc3bR4_iccExtend_zero, IccExtend_of_mem _ _ t.2] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm := (hmod 0 t).2
  simp only [Set.Icc.coe_zero, sub_zero] at hm
  rw [Real.coe_toNNReal _ hℓ, Real.dist_eq, zero_sub, abs_neg]
  have ht : |(t : ℝ)| = (t : ℝ) := abs_of_nonneg t.2.1
  rw [ht] at hm ⊢
  exact hm

/-! ## Probe "degenerate instance" on R4-a -/

/-- **`A0 = ∅` empties the eligible set** (insertion void); the contract `T18PDc3bR4Ctr` puts the
collector sphere inside `A0`. -/
theorem t18pdc3bR4_eligible_empty_of_A0 {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) (hA0 : θ.A0 = ∅) : t18pdc3bEligible D r z θ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun sPQ hs => ?_
  have h := hs.2.1.1
  rw [hA0] at h
  exact h

/-- A finite weighted internal distance has both endpoints in the region. -/
theorem t18pdc3bR4_mem_of_weightedDistOn_lt_top {α : Type*} (D : ExtMetric α) (w : α → ℝ)
    (U : Set α) {x y : α} (h : D.weightedDistOn w U (x, y) < ⊤) : x ∈ U ∧ y ∈ U := by
  simp only [ExtMetric.weightedDistOn, HigherDimLQGMetric.weylDistOn, iInf_lt_iff] at h
  obtain ⟨P, -, h0, h1, hS, -⟩ := h
  obtain ⟨u, hu, hPu⟩ := hS (left_mem_Icc.2 zero_le_one)
  obtain ⟨v, hv, hPv⟩ := hS (right_mem_Icc.2 zero_le_one)
  rw [h0] at hPu
  rw [h1] at hPv
  exact ⟨(show u = x from hPu) ▸ hu, (show v = y from hPv) ▸ hv⟩

/-- **Degenerate instance: eligible contacts outside the insertion region kill the event.** On
R4-a's event every eligible contact lies in `θ.Ui`; so the contract must put the collector sphere
(where the designated contacts lie) inside `θ.Ui`, hence, with T18-WL's `Fits`, inside the
Euclidean annulus `ann z (a 64^j) (b 64^j)` (a cubical sphere of radius `ρc` needs
`a 64^j < ρc` and `√d ρc < b 64^j`). -/
theorem t18pdc3bR4_eligible_mem_Ui {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {h : Distribution p.d} (hh : h ∈ t18pdc3bEvent D E r z θ)
    {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)}
    (hPQ : (h, PQ) ∈ t18pdc3bEligible D r z θ) :
    PQ.1.1 0 ∈ θ.base.Ui ∧ PQ.2.1 1 ∈ θ.base.Ui := by
  have hev : (D (t18wlRec r z h)).toExtMetric.weightedDistOn (⇑θ.base.w.toContinuousMap)
      θ.base.Ui (PQ.1.1 0, PQ.2.1 1) < ENNReal.ofReal (θ.base.a / 2) := hh.2.2 PQ hPQ
  exact t18pdc3bR4_mem_of_weightedDistOn_lt_top _ _ _ (hev.trans ENNReal.ofReal_lt_top)

/-! ## Locality of the eligible set -/

/-- **The eligible sections agree for congruent fields** (T18-WL's
`t18wl_localWorkingEvent_congr` asks exactly this of an eligible set): if the recentred metrics of
`s`, `s'` have the same internal metric on `V ⊇ K` and continuous identity maps, then
`(s, q)` and `(s', q)` are eligible together. -/
theorem t18pdc3bR4_eligible_congr {p : Parameters} (D : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {V : Set (Space p.d)} (hKV : θ.K ⊆ V) {s s' : Distribution p.d}
    (hD : E24SameInternal (D (t18wlRec r z s)).toExtMetric (D (t18wlRec r z s')).toExtMetric V)
    (hv : Continuous (D (t18wlRec r z s)).toExtMetric.val)
    (hv' : Continuous (D (t18wlRec r z s')).toExtMetric.val)
    (q : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)) :
    (s, q) ∈ t18pdc3bEligible D r z θ ↔ (s', q) ∈ t18pdc3bEligible D r z θ := by
  have hm : t18pdc3bArmMetric D r z θ.K s = t18pdc3bArmMetric D r z θ.K s' := by
    funext x y
    exact t18wl_weightedDistOn_eq hKV hD hv hv' continuous_const (fun _ => one_pos) (x, y)
  simp only [t18pdc3bEligible, mem_ofPred_eq, hm]

/-! ## Vacuity by trivial data: the content survives (Proposition 13.19(1) per label) -/

/-- **R4-a's insertion clause in the core's units and region.** From the event at `h`, a code pair
of `θ.El` whose arms are in the class at `h`, the recentred metric equal to `c₀ · D h`, the
insertion region inside `S` and the weight `e^{−ξ f}` on it: the core's insertion bound at the
pair's contacts, with `aI = θ.a / c₀` (`= θ.a · e^{ξ h_r(z)}` for `c₀ = e^{−ξ h_r(z)}`). -/
theorem t18pdc3bR4_insertion {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {h : Distribution p.d} (hh : h ∈ t18pdc3bEvent D E r z θ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsc : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale c₀ hc₀)
    {ξ : ℝ} {f : Space p.d → ℝ} {S : Set (Space p.d)} (hUiS : θ.base.Ui ⊆ S)
    (hw : ∀ x ∈ θ.base.Ui, θ.base.w.toContinuousMap x = Real.exp (-ξ * f x))
    {PQ : S17.ArmCode (Space p.d) × S17.ArmCode (Space p.d)}
    (hPQ : (h, PQ) ∈ t18pdc3bEligible D r z θ) :
    (D h).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * f x)) S (PQ.1.1 0, PQ.2.1 1) <
      ENNReal.ofReal (θ.base.a / c₀ / 2) := by
  have hev : (D (t18wlRec r z h)).toExtMetric.weightedDistOn (⇑θ.base.w.toContinuousMap)
      θ.base.Ui (PQ.1.1 0, PQ.2.1 1) < ENNReal.ofReal (θ.base.a / 2) := hh.2.2 PQ hPQ
  rw [hsc, ExtMetric.weightedDistOn_scale] at hev
  set W := (D h).toExtMetric.weightedDistOn (⇑θ.base.w.toContinuousMap) θ.base.Ui
    (PQ.1.1 0, PQ.2.1 1) with hW
  have hWlt : W < ENNReal.ofReal (θ.base.a / c₀ / 2) := by
    by_contra hge
    rw [not_lt] at hge
    have h1 : ENNReal.ofReal c₀ * ENNReal.ofReal (θ.base.a / c₀ / 2) ≤ ENNReal.ofReal c₀ * W :=
      by gcongr
    rw [← ENNReal.ofReal_mul hc₀.le] at h1
    have h2 : c₀ * (θ.base.a / c₀ / 2) = θ.base.a / 2 := by field_simp
    rw [h2] at h1
    exact lt_irrefl _ (lt_of_le_of_lt h1 hev)
  calc (D h).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * f x)) S (PQ.1.1 0, PQ.2.1 1)
      ≤ (D h).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * f x)) θ.base.Ui
          (PQ.1.1 0, PQ.2.1 1) := ExtMetric.weightedDistOn_anti _ _ hUiS _
    _ = W := by
        rw [hW]
        exact ExtMetric.weightedDistOn_congr_weight _ _ (fun x hx => (hw x hx).symm) _
    _ < ENNReal.ofReal (θ.base.a / c₀ / 2) := hWlt

/-- **Proposition 13.19(1) per label on R4-a, at the designated pairs of a path** (the shape of the
core's `heligD` composed with `hinsE`, `S18SurvivorLabelCoreRWSPd`): at every entrance time `τ`
after a gap, the entrance contact and the last visit of `Γ` satisfy the insertion bound, provided
the event holds and the two contacts carry arms of the class at `h` (`harms`, D3a's
per-realization input). -/
theorem t18pdc3bR4_designated {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {h : Distribution p.d} (hh : h ∈ t18pdc3bEvent D E r z θ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsc : (D (t18wlRec r z h)).toExtMetric = (D h).toExtMetric.scale c₀ hc₀)
    {ξ : ℝ} {f : Space p.d → ℝ} {S : Set (Space p.d)} (hUiS : θ.base.Ui ⊆ S)
    (hw : ∀ x ∈ θ.base.Ui, θ.base.w.toContinuousMap x = Real.exp (-ξ * f x))
    (P : ℝ → Space p.d) (L : ℝ) (Γ : Set (Space p.d))
    (harms : ∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
      ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ ∧
        PQ.2.1 1 = P (s18pdLastVisit P L Γ)) :
    ∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
      (D h).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * f x)) S
        (P τ, P (s18pdLastVisit P L Γ)) < ENNReal.ofReal (θ.base.a / c₀ / 2) := by
  intro τ hτ hΓ σ hσ0 hστ hgap
  obtain ⟨PQ, hPQ, h0, h1⟩ := harms τ hτ hΓ σ hσ0 hστ hgap
  have := t18pdc3bR4_insertion D E r z θ hh hc₀ hsc hUiS hw hPQ
  rwa [h0, h1] at this

/-- The same, with the scaling identity supplied almost surely by `t18wl_rec_eq_scale_ae` (the
unit `aI = θ.a · e^{ξ h_r(z)}`). -/
theorem t18pdc3bR4_designated_ae (p : Parameters) (D E : Rule p) (hD : PreStrong p D) :
    ∀ᵐ h ∂i11Law p, ∀ (r : ℝ) (z : Space p.d) (θ : T18PDc3bArmData p.d),
      h ∈ t18pdc3bEvent D E r z θ → ∀ (ξ : ℝ) (f : Space p.d → ℝ) (S : Set (Space p.d)),
      θ.base.Ui ⊆ S → (∀ x ∈ θ.base.Ui, θ.base.w.toContinuousMap x = Real.exp (-ξ * f x)) →
      ∀ (P : ℝ → Space p.d) (L : ℝ) (Γ : Set (Space p.d)),
      (∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
        ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ ∧
          PQ.2.1 1 = P (s18pdLastVisit P L Γ)) →
      ∀ τ ∈ Ioo 0 L, P τ ∈ Γ → ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, P s ∉ Γ) →
        (D h).toExtMetric.weightedDistOn (fun x => Real.exp (-ξ * f x)) S
          (P τ, P (s18pdLastVisit P L Γ)) <
          ENNReal.ofReal (θ.base.a * Real.exp (p.ξ.1 * sphereAvg h r z) / 2) := by
  filter_upwards [t18wl_rec_eq_scale_ae p D hD] with h hsc r z θ hh ξ f S hUiS hw P L Γ harms
  intro τ hτ hΓ σ hσ0 hστ hgap
  have h1 := t18pdc3bR4_designated D E r z θ hh (Real.exp_pos _) (hsc r z) hUiS hw P L Γ harms
    τ hτ hΓ σ hσ0 hστ hgap
  have he : θ.base.a / Real.exp (p.ξ.1 * -sphereAvg h r z) =
      θ.base.a * Real.exp (p.ξ.1 * sphereAvg h r z) := by
    rw [mul_neg, Real.exp_neg, div_inv_eq_mul]
  rwa [he] at h1

end PositiveQMetric

#print axioms PositiveQMetric.t18pdc3bR4_le_weightedDistOn
#print axioms PositiveQMetric.t18pdc3bR4_dist_le_armMetric
#print axioms PositiveQMetric.t18pdc3bR4_iccExtend_zero
#print axioms PositiveQMetric.t18pdc3bR4_iccExtend_one
#print axioms PositiveQMetric.t18pdc3bR4_arm_finite
#print axioms PositiveQMetric.t18pdc3bR4_eligible_nonsingular
#print axioms PositiveQMetric.t18pdc3bR4_singular_not_eligible
#print axioms PositiveQMetric.t18pdc3bR4_arm_polynomial
#print axioms PositiveQMetric.t18pdc3bR4_eligible_empty_of_A0
#print axioms PositiveQMetric.t18pdc3bR4_mem_of_weightedDistOn_lt_top
#print axioms PositiveQMetric.t18pdc3bR4_eligible_mem_Ui
#print axioms PositiveQMetric.t18pdc3bR4_eligible_congr
#print axioms PositiveQMetric.t18pdc3bR4_insertion
#print axioms PositiveQMetric.t18pdc3bR4_designated
#print axioms PositiveQMetric.t18pdc3bR4_designated_ae
