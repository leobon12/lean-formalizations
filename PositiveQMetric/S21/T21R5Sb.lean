import PositiveQMetric.S21.T21R5c
import PositiveQMetric.Prelim.E24CappedMeasurable

/-!
# T4b (finishing plan, field 3): null-measurability of the output events `hEv` of `T21R5cFieldInputs`

Target: the clause
`∀ ε e b Z, NullMeasurableSet ((X ε e b).eventN C c₁ b₀ (2⁻¹ ^ b.1) κ cR qR Hr Z) ((normLGFLaw p.d).map id)`
of `T21R5cFieldInputs` (`S21/T21R5c.lean`), SV-21.17's measurability of the output events (paper
p. 97, text 5108–5124; Lemma A.8, text 5412–5465), for the canonical rule and a strong competitor.
The clause does not involve the working field `Work`, so everything here holds for an arbitrary
`Work` (it does not wait on T3).

**Structure of the event.** `eventN = N ∪ (Mono ∩ E1 ∩ E2 ∩ E3)` (`t21r5sb_eventN_eq`), where `Mono`
(the label set is monochromatic) does not depend on the field, `E1` is (13.38), `E2` is the gain
`D_{h-f_Z}[K](K₁,K₂) ≤ D_h[K](K₁,K₂) - g|Z|qS`, and `E3` (`t21r5sbPathEvent`) is the selector-free
path clause: *every* minimizing unit-speed original path of the discounted competitor visits every
support, has `≥ κ|Z|` active labels, and admits SV-19.19's restoration for *every* fresh hybrid.

**Proved here (no input beyond strength of the two rules and compact `V_i`, `U_i`).**
* `E1`, `E2` are Borel sets of fields (`t21r5sb_measurableSet_E1`, `t21r5sb_measurableSet_E2`): the
  three set distances are Borel functions of A.4 metric codes. A compactly constrained internal
  distance is jointly lower semicontinuous in the code and the endpoints (Lemma A.2,
  `Appendix.lowerSemicontinuous_constrainedSpeedInf`), so the endpoint sets are closed in
  (code, unit, point), and the set distance's strict sublevels are countable unions of
  projections of closed sets along the compact factor `V₁ × V₂` (`t21r5sb_measurable_sdEnd`).
  The code map `G ↦ (epi D_G, epi E_G, epi D_{G-f_Z}, S(G))` is measurable by `BorelRule`
  (Definition 1.1(i)), `measurable_addFun_left` and `s21Unit_measurable`.
* The exceptional set gives no escape: on a null `N`, `N ∪ event` is null-measurable iff the event
  is (`t21r5sb_eventN_nullMeasurable_iff`); off the parameter range `N` may be `univ`
  (`t21r5sb_eventN_of_N_univ`), and the range is the only place the bundle constrains `N`.
* **CONDITIONAL main theorem** `t21r5sb_hEv`: the clause `hEv`, for every `ε e b Z`, from the
  pinned data in range and **one named hypothesis**: the path clause `E3` is null-measurable in
  range (`hpath`). `t21r5sb_pathEvent_empty`: `E3 = univ` at `Z = ∅` (degenerate instance: trivially
  true, not contradictory).

**Why `E3` is not covered by Lemma A.8 as typed.** `E3` reads
`∀ O (minimizing) → … ∧ (∀ hy (fresh hybrid) → ∃ a b γ, connector)`, and the active clause is
`∃ a t, internal weighted distance < …`, an analytic condition. A.8 makes projections of Borel sets
(Σ¹₁) and their complements (Π¹₁) measurable in every completion, and countable Boolean
combinations of them (`t21r5sbUM_*`). `E3` has the shape `∀ (Borel → Σ¹₁ ∧ ∀∃)`, i.e. Π¹₂, whose
complement is a projection of a co-analytic set; such sets are not provably universally measurable
in ZFC. A proof must first lower the complexity: either a.s. regularity of the metrics (continuity,
Euclidean modulus on compacts) plus compactness of the connector and path families (Arzelà–Ascoli),
making the inner existentials closed/Fσ, or a retype of the output event to code-level tests (as
INDEP-1 did with `Bridges.StrongTest`). See `planning/reports/T4b-OutputMeas.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S19 LQGMetric.MetricGeometry

attribute [local instance] epigraphBorel

namespace T21R5Sb

/-! ### Universal measurability (Lemma A.8's σ-algebra) -/

/-- A set is universally measurable if it is null-measurable for every finite measure. -/
def UM {S : Type*} [MeasurableSpace S] (A : Set S) : Prop :=
  ∀ ν : Measure S, IsFiniteMeasure ν → NullMeasurableSet A ν

theorem UM.of_measurableSet {S : Type*} [MeasurableSpace S] {A : Set S} (hA : MeasurableSet A) :
    UM A := fun _ _ => hA.nullMeasurableSet

theorem UM.compl {S : Type*} [MeasurableSpace S] {A : Set S} (hA : UM A) : UM Aᶜ :=
  fun ν hν => (hA ν hν).compl

theorem UM.inter {S : Type*} [MeasurableSpace S] {A B : Set S} (hA : UM A) (hB : UM B) :
    UM (A ∩ B) := fun ν hν => (hA ν hν).inter (hB ν hν)

theorem UM.union {S : Type*} [MeasurableSpace S] {A B : Set S} (hA : UM A) (hB : UM B) :
    UM (A ∪ B) := fun ν hν => (hA ν hν).union (hB ν hν)

theorem UM.iUnion {S : Type*} [MeasurableSpace S] {ι : Sort*} [Countable ι] {A : ι → Set S}
    (hA : ∀ i, UM (A i)) : UM (⋃ i, A i) := fun ν hν => NullMeasurableSet.iUnion fun i => hA i ν hν

theorem UM.iInter {S : Type*} [MeasurableSpace S] {ι : Sort*} [Countable ι] {A : ι → Set S}
    (hA : ∀ i, UM (A i)) : UM (⋂ i, A i) := fun ν hν => NullMeasurableSet.iInter fun i => hA i ν hν

/-- **Lemma A.8**: analytic sets of a Polish space are universally measurable. -/
theorem UM.of_analyticSet {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] {A : Set S} (hA : AnalyticSet A) : UM A := by
  intro ν hν
  have hA2 : AnalyticSet ((fun x : S => (x, x)) '' A) :=
    hA.image_of_continuous (continuous_id.prodMk continuous_id)
  have h := (Appendix.lemmaA8_analytic_projection (S := S) (T := S) hA2 ν hν).1
  have heq : Prod.fst '' ((fun x : S => (x, x)) '' A) = A := by
    ext x
    simp
  rwa [heq] at h

/-- The bridge: the preimage of a universally measurable set under a measurable map is
null-measurable for every finite law. -/
theorem UM.preimage {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {A : Set S} (hA : UM A)
    (μ : Measure Ω) [IsFiniteMeasure μ] {Φ : Ω → S} (hΦ : Measurable Φ) :
    NullMeasurableSet (Φ ⁻¹' A) μ :=
  (hA (μ.map Φ) inferInstance).preimage (hΦ.quasiMeasurePreserving μ)

/-! ### A.4 metric codes: internal distances, endpoint sets and set distances -/

variable {d : ℕ}

/-- A.4 metric codes on `Space d`. -/
abbrev EF (d : ℕ) := Appendix.EpigraphFun (Space d × Space d)

/-- The compactly constrained internal distance of a code (Lemma A.2's speed formula). -/
def csiC (c : EF d) (K : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  Appendix.constrainedSpeedInf (fun u v => c (u, v)) K x y

/-- The endpoint set of a code: `{x ∈ V : c(x, q; U) ≤ r}`. -/
def epC (c : EF d) (V U : Set (Space d)) (q : Space d) (r : ℝ) : Set (Space d) :=
  {x | x ∈ V ∧ csiC c U x q ≤ ENNReal.ofReal r}

/-- The constrained set-to-set distance of a code. -/
def sdC (c : EF d) (K A B : Set (Space d)) : ℝ≥0∞ :=
  ⨅ x ∈ A, ⨅ y ∈ B, csiC c K x y

/-- The code-level set distance between the two endpoint sets of a second code, at accuracy
`η·S`: the function of `(code of D, code of E, S)` behind (13.38) and the gain. -/
def sdEnd (K V₁ V₂ U₁ U₂ : Set (Space d)) (q₁ q₂ : Space d) (η : ℝ) (w : EF d × EF d × ℝ) :
    ℝ≥0∞ :=
  sdC w.1 K (epC w.2.1 V₁ U₁ q₁ (η * w.2.2)) (epC w.2.1 V₂ U₂ q₂ (η * w.2.2))

/-- Lemma A.2 for an extended metric (as `Bridges.csi_eq_internalEDist`). -/
theorem csi_eq_internalEDist' {α : Type*} (M : ExtMetric α) (K : Set α) (x y : α) :
    Appendix.constrainedSpeedInf (fun u v => M (u, v)) K x y =
      internalEDist (M.pt '' K) (M.pt x) (M.pt y) := by
  rw [← Appendix.constrainedSpeedInf_eq_internalEDist (M.pt '' K)]
  have hK : M.pt '' K = K := Set.image_id K
  rw [hK]
  rfl

theorem internal_eq_csiC {p : Parameters} (D : MetricValue p) (K : Set (Space p.d))
    (x y : Space p.d) :
    internalEDist (D.toExtMetric.pt '' K) (D.toExtMetric.pt x) (D.toExtMetric.pt y) =
      csiC (epi D) K x y := by
  rw [← csi_eq_internalEDist']
  rfl

theorem endpointSet_eq_epC {p : Parameters} (D : MetricValue p) (V U : Set (Space p.d))
    (q : Space p.d) (r : ℝ) : s21EndpointSet D.toExtMetric V U q r = epC (epi D) V U q r := by
  ext x
  simp only [s21EndpointSet, epC, mem_ofPred_eq, internal_eq_csiC]

theorem setDist_eq_sdC {p : Parameters} (D : MetricValue p) (K A B : Set (Space p.d)) :
    s21SetDist D.toExtMetric K A B = sdC (epi D) K A B := by
  simp only [s21SetDist, sdC, internal_eq_csiC]

/-- Joint lower semicontinuity of the compactly constrained internal distance of a code in the
code and both endpoints (Lemmas A.2, A.4). -/
theorem lsc_csiC {K : Set (Space d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun w : EF d × (Space d × Space d) => csiC w.1 K w.2.1 w.2.2) := by
  have hD : LowerSemicontinuous
      (fun w : EF d × (Space d × Space d) => w.1 (w.2.1, w.2.2)) :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval
  exact Appendix.lowerSemicontinuous_constrainedSpeedInf (fun (c : EF d) u v => c (u, v)) hD hK

/-- `{c(x, y; K) ≤ r}` is closed along continuous families of codes, points and thresholds. -/
theorem isClosed_csiC_le {P : Type*} [TopologicalSpace P] {K : Set (Space d)} (hK : IsCompact K)
    (c : P → EF d) (x y : P → Space d) (r : P → ℝ≥0∞) (hc : Continuous c) (hx : Continuous x)
    (hy : Continuous y) (hr : Continuous r) : IsClosed {z | csiC (c z) K (x z) (y z) ≤ r z} := by
  have h0 := (lsc_csiC (d := d) hK).comp (hc.prodMk (hx.prodMk hy))
  exact e24_isClosed_lsc_le h0 hr

/-- **The code-level set distance between endpoint sets is Borel** (compact constraint, compact
endpoint regions and buffers). -/
theorem t21r5sb_measurable_sdEnd {K V₁ V₂ U₁ U₂ : Set (Space d)} (hK : IsCompact K)
    (hV₁ : IsCompact V₁) (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (q₁ q₂ : Space d) (η : ℝ) : Measurable (sdEnd K V₁ V₂ U₁ U₂ q₁ q₂ η) := by
  have : CompactSpace V₁ := isCompact_iff_compactSpace.mp hV₁
  have : CompactSpace V₂ := isCompact_iff_compactSpace.mp hV₂
  -- the closed sets of (codes, unit) × (x, y) with `x, y` in the endpoint sets and `c(x,y;K) ≤ r`
  let Cl : ℝ≥0∞ → Set ((EF d × EF d × ℝ) × (V₁ × V₂)) := fun r =>
    {z | csiC z.1.2.1 U₁ (z.2.1 : Space d) q₁ ≤ ENNReal.ofReal (η * z.1.2.2) ∧
      csiC z.1.2.1 U₂ (z.2.2 : Space d) q₂ ≤ ENNReal.ofReal (η * z.1.2.2) ∧
      csiC z.1.1 K (z.2.1 : Space d) (z.2.2 : Space d) ≤ r}
  have hcl : ∀ r, IsClosed (Cl r) := by
    intro r
    have hE : Continuous (fun z : (EF d × EF d × ℝ) × (V₁ × V₂) => z.1.2.1) := by fun_prop
    have hD : Continuous (fun z : (EF d × EF d × ℝ) × (V₁ × V₂) => z.1.1) := by fun_prop
    have hx : Continuous (fun z : (EF d × EF d × ℝ) × (V₁ × V₂) => (z.2.1 : Space d)) := by
      fun_prop
    have hy : Continuous (fun z : (EF d × EF d × ℝ) × (V₁ × V₂) => (z.2.2 : Space d)) := by
      fun_prop
    have hunit : Continuous (fun z : (EF d × EF d × ℝ) × (V₁ × V₂) =>
        ENNReal.ofReal (η * z.1.2.2)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (by fun_prop))
    have h1 := isClosed_csiC_le hU₁ _ _ (fun _ => q₁) _ hE hx continuous_const hunit
    have h2 := isClosed_csiC_le hU₂ _ _ (fun _ => q₂) _ hE hy continuous_const hunit
    have h3 := isClosed_csiC_le hK _ _ _ (fun _ => r) hD hx hy continuous_const
    exact h1.inter (h2.inter h3)
  have hproj : ∀ r, IsClosed (Prod.fst '' Cl r) := fun r => isClosedMap_fst_of_compactSpace _ (hcl r)
  refine measurable_of_Iio fun t => ?_
  have heq : sdEnd K V₁ V₂ U₁ U₂ q₁ q₂ η ⁻¹' Iio t =
      ⋃ q : ℚ, {_w : EF d × EF d × ℝ | ENNReal.ofReal q < t} ∩ Prod.fst '' Cl (ENNReal.ofReal q) := by
    ext w
    simp only [mem_preimage, mem_Iio, sdEnd, sdC, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
      mem_image]
    constructor
    · intro h
      obtain ⟨x, h⟩ := iInf_lt_iff.mp h
      obtain ⟨hx, h⟩ := iInf_lt_iff.mp h
      obtain ⟨y, h⟩ := iInf_lt_iff.mp h
      obtain ⟨hy, h⟩ := iInf_lt_iff.mp h
      obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
      exact ⟨q, hq2, ⟨w, ⟨x, hx.1⟩, ⟨y, hy.1⟩⟩, ⟨hx.2, hy.2, hq1.le⟩, rfl⟩
    · rintro ⟨q, hq, ⟨w', ⟨x, y⟩⟩, ⟨hx, hy, hxy⟩, rfl⟩
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hxy hq)
      exact (iInf₂_le (x : Space d) ⟨x.2, hx⟩).trans (iInf₂_le (y : Space d) ⟨y.2, hy⟩)
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    (MeasurableSet.const _).inter (hproj (ENNReal.ofReal q)).measurableSet

/-! ### The output event, clause by clause -/

/-- (13.38) on the data of one field. -/
def t21r5sbE1 (X : T21R5cFieldData d) (C : ℝ) : Set (DistRd d) :=
  {G | ENNReal.ofReal (C * (s21SetDist (X.Dm G) X.K (X.K₁f G) (X.K₂f G)).toReal - X.δ * X.Sf G) ≤
    s21SetDist (X.Em G) X.K (X.K₁f G) (X.K₂f G)}

/-- The gain `D_{G-f_Z}[K](K₁,K₂) ≤ D_G[K](K₁,K₂) − g|Z|qS` on the data of one field. -/
def t21r5sbE2 (X : T21R5cFieldData d) (q : ℝ) (Z : Finset (Space d)) : Set (DistRd d) :=
  {G | (s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G)).toReal ≤
    (s21SetDist (X.Dm G) X.K (X.K₁f G) (X.K₂f G)).toReal - X.gain * Z.card * q * X.Sf G}

/-- **The selector-free path clause** of the output event (the third conjunct of
`S21BOutputPred`): every minimizing unit-speed original path of `D_{G-f_Z}` in `K` between the
endpoint sets visits every support, has at least `κ|Z|` active labels, and admits SV-19.19's
restoration in `E_G` for every fresh hybrid. -/
def t21r5sbPathEvent (X : T21R5cFieldData d) (c₁ b₀ q κ cR qR Hr : ℝ) (Z : Finset (Space d)) :
    Set (DistRd d) :=
  {G | ∀ O : OriginalPath (X.Dz Z G),
    O.duration = (s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G)).toReal →
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f G →
    O.curve O.duration ∈ X.K₂f G →
    (∀ i ∈ Z, ∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ∧
    κ * Z.card ≤ (s21BActiveSet (X.Em G) X.ξ c₁ (b₀ * q * X.Sf G) X.f X.R Z O.curve
      O.duration).card ∧
    (∀ j ∈ Z, S21BRestorationAvail O (X.Em G) cR qR Hr (X.sf j G) (X.R j) (s21BSupp X.f j))}

/-- **The output event, clause by clause.** -/
theorem t21r5sb_event_eq (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space d)) :
    X.event C c₁ b₀ q κ cR qR Hr Z = {_G | ∃ c, ∀ x ∈ Z, X.col x = c} ∩
      (t21r5sbE1 X C ∩ (t21r5sbE2 X q Z ∩ t21r5sbPathEvent X c₁ b₀ q κ cR qR Hr Z)) := by
  ext G
  simp only [T21R5cFieldData.event, s21BOutputEvent, S21BOutputPred, mem_ofPred_eq, mem_inter_iff,
    t21r5sbE1, t21r5sbE2, t21r5sbPathEvent]

theorem t21r5sb_eventN_eq (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space d)) :
    X.eventN C c₁ b₀ q κ cR qR Hr Z = X.N ∪ ({_G | ∃ c, ∀ x ∈ Z, X.col x = c} ∩
      (t21r5sbE1 X C ∩ (t21r5sbE2 X q Z ∩ t21r5sbPathEvent X c₁ b₀ q κ cR qR Hr Z))) := by
  rw [T21R5cFieldData.eventN, t21r5sb_event_eq]

/-! ### Probes (finishing plan §C.2) -/

/-- *Vacuity by trivial data*: the exceptional set gives no escape. On a null `N`, the step
part's event `N ∪ event` is null-measurable iff the output event itself is. -/
theorem t21r5sb_eventN_nullMeasurable_iff (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space d)) (μ : Measure (DistRd d)) (hN : μ X.N = 0) :
    NullMeasurableSet (X.eventN C c₁ b₀ q κ cR qR Hr Z) μ ↔
      NullMeasurableSet (X.event C c₁ b₀ q κ cR qR Hr Z) μ := by
  have hNm : NullMeasurableSet X.N μ := NullMeasurableSet.of_null hN
  constructor
  · intro h
    have h1 : NullMeasurableSet (X.eventN C c₁ b₀ q κ cR qR Hr Z \ X.N) μ := h.diff hNm
    have h2 : NullMeasurableSet (X.event C c₁ b₀ q κ cR qR Hr Z ∩ X.N) μ :=
      NullMeasurableSet.of_null (measure_mono_null inter_subset_right hN)
    have heq : X.event C c₁ b₀ q κ cR qR Hr Z =
        (X.eventN C c₁ b₀ q κ cR qR Hr Z \ X.N) ∪ (X.event C c₁ b₀ q κ cR qR Hr Z ∩ X.N) := by
      ext G
      simp only [T21R5cFieldData.eventN, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [heq]
    exact h1.union h2
  · intro h
    exact hNm.union h

/-- *Degenerate instance* (off the parameter range): with `N = univ` the step part's event is
`univ`. The bundle constrains `N` only in range, so off the range `hEv` costs nothing. -/
theorem t21r5sb_eventN_of_N_univ (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space d)) (hN : X.N = univ) : X.eventN C c₁ b₀ q κ cR qR Hr Z = univ := by
  rw [T21R5cFieldData.eventN, hN, univ_union]

/-- *Degenerate instance*: a label set that is not monochromatic has an empty output event. -/
theorem t21r5sb_event_of_not_mono (X : T21R5cFieldData d) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space d)) (hZ : ¬ ∃ c, ∀ x ∈ Z, X.col x = c) :
    X.event C c₁ b₀ q κ cR qR Hr Z = ∅ := by
  rw [t21r5sb_event_eq]
  ext G
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h
  exact absurd h hZ

/-- *Degenerate instance*: at `Z = ∅` the path clause holds at every field (the named
hypothesis of `t21r5sb_hEv` is trivially true there, not contradictory). -/
theorem t21r5sb_pathEvent_empty (X : T21R5cFieldData d) (c₁ b₀ q κ cR qR Hr : ℝ) :
    t21r5sbPathEvent X c₁ b₀ q κ cR qR Hr ∅ = univ := by
  ext G
  simp only [t21r5sbPathEvent, mem_ofPred_eq, mem_univ, iff_true, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, Finset.card_empty, Nat.cast_zero, mul_zero, true_and]
  intro O _ _ _ _
  exact ⟨Nat.cast_nonneg _, trivial⟩

/-! ### `E1`, `E2` are Borel for data tied to the rules -/

section Rules

variable {p : Parameters}

/-- The three metric codes and the macro unit of one field. -/
theorem t21r5sb_measurable_codes (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) (F : C(Space p.d, ℝ)) :
    Measurable (fun G : DistRd p.d => (epi (Dcomp G), epi (Ecan G), s21Unit p 1 0 G)) ∧
    Measurable (fun G : DistRd p.d => (epi (Ecan G), epi (Ecan G), s21Unit p 1 0 G)) ∧
    Measurable (fun G : DistRd p.d =>
      (epi (Dcomp (addFun G (-F))), epi (Ecan G), s21Unit p 1 0 G)) := by
  have hD : Measurable (fun G : DistRd p.d => epi (Dcomp G)) := hDs.2.1.borel
  have hE : Measurable (fun G : DistRd p.d => epi (Ecan G)) := hEs.2.1.borel
  have hS : Measurable (s21Unit p 1 0) := s21Unit_measurable p 1 0
  have hDF : Measurable (fun G : DistRd p.d => epi (Dcomp (addFun G (-F)))) :=
    hD.comp (measurable_addFun_left (-F))
  exact ⟨hD.prodMk (hE.prodMk hS), hE.prodMk (hE.prodMk hS), hDF.prodMk (hE.prodMk hS)⟩

/-- **The data of the output event tied to the rules** (the clauses of `T21R5cFieldInputs` that
fix the competitor, the canonical metric, the discounted competitors, the constraint, the endpoint
sets and the macro unit). -/
def T21R5SbTied (p : Parameters) (Ecan Dcomp : Rule p) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d) : Prop :=
  (∀ G, X.Dm G = (Dcomp G).toExtMetric) ∧
  (∀ G, X.Em G = (Ecan G).toExtMetric) ∧
  X.K = cappedConstraint (0 : Space p.d) 1 ∧
  (∀ G, X.K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
    (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 G)) ∧
  (∀ G, X.K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
    (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 G)) ∧
  (∀ G, X.Sf G = s21Unit p 1 0 G) ∧
  (∀ Z G, X.Dz Z G = (Dcomp (addFun G (-X.Fz Z))).toExtMetric)

/-- The three set distances of tied data are Borel functions of the field. -/
theorem t21r5sb_measurable_setDists (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d)
    (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X) (Z : Finset (Space p.d)) :
    Measurable (fun G => s21SetDist (X.Dm G) X.K (X.K₁f G) (X.K₂f G)) ∧
    Measurable (fun G => s21SetDist (X.Em G) X.K (X.K₁f G) (X.K₂f G)) ∧
    Measurable (fun G => s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G)) := by
  obtain ⟨hDm, hEm, hK, hK₁, hK₂, -, hDz⟩ := hX
  have hKc : IsCompact (cappedConstraint (0 : Space p.d) 1) := e24_isCompact_cappedConstraint 0 1
  have hsd := t21r5sb_measurable_sdEnd hKc hV₁ hV₂ hU₁ hU₂ (HigherDimLFPP.ratPt e.1)
    (HigherDimLFPP.ratPt e.2) η
  obtain ⟨h1, h2, h3⟩ := t21r5sb_measurable_codes Ecan Dcomp hEs hDs (X.Fz Z)
  have key : ∀ (A : DistRd p.d → MetricValue p) (G : DistRd p.d),
      s21SetDist (A G).toExtMetric (cappedConstraint (0 : Space p.d) 1)
        (s21EndpointSet (Ecan G).toExtMetric V₁ U₁ (HigherDimLFPP.ratPt e.1) (η * s21Unit p 1 0 G))
        (s21EndpointSet (Ecan G).toExtMetric V₂ U₂ (HigherDimLFPP.ratPt e.2) (η * s21Unit p 1 0 G)) =
      sdEnd (cappedConstraint (0 : Space p.d) 1) V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt e.1)
        (HigherDimLFPP.ratPt e.2) η (epi (A G), epi (Ecan G), s21Unit p 1 0 G) := by
    intro A G
    rw [setDist_eq_sdC, endpointSet_eq_epC, endpointSet_eq_epC]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun G => s21SetDist (X.Dm G) X.K (X.K₁f G) (X.K₂f G)) =
        (sdEnd (cappedConstraint (0 : Space p.d) 1) V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt e.1)
          (HigherDimLFPP.ratPt e.2) η) ∘
          (fun G : DistRd p.d => (epi (Dcomp G), epi (Ecan G), s21Unit p 1 0 G)) := by
      funext G
      rw [Function.comp_apply, hDm, hK, hK₁, hK₂, key Dcomp G]
    rw [hfun]
    exact hsd.comp h1
  · have hfun : (fun G => s21SetDist (X.Em G) X.K (X.K₁f G) (X.K₂f G)) =
        (sdEnd (cappedConstraint (0 : Space p.d) 1) V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt e.1)
          (HigherDimLFPP.ratPt e.2) η) ∘
          (fun G : DistRd p.d => (epi (Ecan G), epi (Ecan G), s21Unit p 1 0 G)) := by
      funext G
      rw [Function.comp_apply, hEm, hK, hK₁, hK₂, key Ecan G]
    rw [hfun]
    exact hsd.comp h2
  · have hfun : (fun G => s21SetDist (X.Dz Z G) X.K (X.K₁f G) (X.K₂f G)) =
        (sdEnd (cappedConstraint (0 : Space p.d) 1) V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt e.1)
          (HigherDimLFPP.ratPt e.2) η) ∘
          (fun G : DistRd p.d => (epi (Dcomp (addFun G (-X.Fz Z))), epi (Ecan G),
            s21Unit p 1 0 G)) := by
      funext G
      rw [Function.comp_apply, hDz, hK, hK₁, hK₂, key (fun G => Dcomp (addFun G (-X.Fz Z))) G]
    rw [hfun]
    exact hsd.comp h3

/-- **(13.38) is a Borel set of fields** for tied data. -/
theorem t21r5sb_measurableSet_E1 (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d)
    (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X) (C : ℝ) :
    MeasurableSet (t21r5sbE1 X C) := by
  obtain ⟨hD, hE, -⟩ := t21r5sb_measurable_setDists Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e η X hX ∅
  have hS : Measurable X.Sf := by
    have : X.Sf = s21Unit p 1 0 := funext hX.2.2.2.2.2.1
    rw [this]
    exact s21Unit_measurable p 1 0
  exact measurableSet_le (ENNReal.measurable_ofReal.comp
    ((measurable_const.mul hD.ennreal_toReal).sub (measurable_const.mul hS))) hE

/-- **The gain clause is a Borel set of fields** for tied data. -/
theorem t21r5sb_measurableSet_E2 (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d)
    (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X) (q : ℝ) (Z : Finset (Space p.d)) :
    MeasurableSet (t21r5sbE2 X q Z) := by
  obtain ⟨hD, -, hDz⟩ := t21r5sb_measurable_setDists Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e η X hX Z
  have hS : Measurable X.Sf := by
    have : X.Sf = s21Unit p 1 0 := funext hX.2.2.2.2.2.1
    rw [this]
    exact s21Unit_measurable p 1 0
  exact measurableSet_le hDz.ennreal_toReal
    (hD.ennreal_toReal.sub (measurable_const.mul hS))

/-- **The output event of tied data is null-measurable as soon as its path clause is**
(needed only for monochromatic `Z`; otherwise the event is empty). -/
theorem t21r5sb_eventN_nullMeasurable (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (η : ℝ) (X : T21R5cFieldData p.d)
    (hX : T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e η X) (C c₁ b₀ q κ cR qR Hr : ℝ)
    (Z : Finset (Space p.d)) (μ : Measure (DistRd p.d)) (hN : μ X.N = 0)
    (hpath : (∃ c, ∀ x ∈ Z, X.col x = c) →
      NullMeasurableSet (t21r5sbPathEvent X c₁ b₀ q κ cR qR Hr Z) μ) :
    NullMeasurableSet (X.eventN C c₁ b₀ q κ cR qR Hr Z) μ := by
  by_cases hm : ∃ c, ∀ x ∈ Z, X.col x = c
  · rw [t21r5sb_eventN_eq]
    refine (NullMeasurableSet.of_null hN).union ?_
    refine NullMeasurableSet.inter (MeasurableSet.const _).nullMeasurableSet ?_
    refine (t21r5sb_measurableSet_E1 Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e η X hX C
      ).nullMeasurableSet.inter ?_
    exact (t21r5sb_measurableSet_E2 Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e η X hX q Z
      ).nullMeasurableSet.inter (hpath hm)
  · rw [T21R5cFieldData.eventN, t21r5sb_event_of_not_mono X C c₁ b₀ q κ cR qR Hr Z hm,
      union_empty]
    exact NullMeasurableSet.of_null hN

/-- The parameter range of `T21R5cFieldInputs`' step clauses. -/
def T21R5SbRange (p : Parameters) (C κ lam εS : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (ε : ℝ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : ℕ × ℤ) : Prop :=
  ε ∈ Ioo 0 εS ∧ e ∈ W₁ ε ×ˢ W₂ ε ∧
    b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
      (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε

/-- **T4b, CONDITIONAL: the clause `hEv` of `T21R5cFieldInputs`** for a strong canonical rule and
a strong competitor, any `Work`, compact endpoint regions and buffers, data tied to the rules in
range (the bundle's own clauses), a null exceptional set in range (the bundle's own clause), the
exceptional set `univ` off the range (free: the bundle does not constrain `N` there,
`t21r5sb_eventN_of_N_univ`), and **one named hypothesis `hpath`**: the selector-free path clause
`t21r5sbPathEvent` (SV-21.13's "every minimizing path … every fresh hybrid") is null-measurable in
range. (13.38) and the gain are proved Borel. -/
theorem t21r5sb_hEv (p : Parameters) (Ecan Dcomp : Rule p) (hEs : Strong p Ecan)
    (hDs : Strong p Dcomp) {C κ lam bexp εS c₁ b₀ cR qR Hr gain : ℝ}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) {V₁ V₂ U₁ U₂ : Set (Space p.d)} (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (htied : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b →
      T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e (ε ^ bexp / 16) (X ε e b))
    (hN : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b → normLGFLaw p.d (X ε e b).N = 0)
    (hNout : ∀ ε e b, ¬ T21R5SbRange p C κ lam εS W₁ W₂ ε e b → (X ε e b).N = univ)
    (hpath : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b → ∀ Z,
      (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
      NullMeasurableSet (t21r5sbPathEvent (X ε e b) c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
        (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z) (normLGFLaw p.d)) :
    ∀ ε e b Z, NullMeasurableSet ((X ε e b).eventN C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z) ((normLGFLaw p.d).map id) := by
  intro ε e b Z
  rw [Measure.map_id]
  by_cases hr : T21R5SbRange p C κ lam εS W₁ W₂ ε e b
  · exact t21r5sb_eventN_nullMeasurable Ecan Dcomp hEs hDs hV₁ hV₂ hU₁ hU₂ e (ε ^ bexp / 16)
      (X ε e b) (htied ε e b hr) C c₁ b₀ _ _ cR qR Hr Z _ (hN ε e b hr) (hpath ε e b hr Z)
  · rw [t21r5sb_eventN_of_N_univ _ _ _ _ _ _ _ _ _ _ (hNout ε e b hr)]
    exact MeasurableSet.univ.nullMeasurableSet

/-- The tied clauses of `T21R5SbTied` are exactly clauses of `T21R5cFieldInputs`' range part
(so the assembler of T4 feeds them from `hrange` without new work). -/
theorem t21r5sb_tied_of_range_clauses (p : Parameters) (Ecan Dcomp : Rule p)
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) {bexp ε : ℝ}
    (X : T21R5cFieldData p.d)
    (hDm : ∀ G, X.Dm G = (Dcomp G).toExtMetric) (hEm : ∀ G, X.Em G = (Ecan G).toExtMetric)
    (hK : X.K = cappedConstraint (0 : Space p.d) 1)
    (hK₁ : ∀ G, X.K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
      (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G))
    (hK₂ : ∀ G, X.K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
      (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G))
    (hSf : ∀ G, X.Sf G = s21Unit p 1 0 G)
    (hDz : ∀ Z G, X.Dz Z G = (Dcomp (addFun G (-X.Fz Z))).toExtMetric) :
    T21R5SbTied p Ecan Dcomp V₁ V₂ U₁ U₂ e (ε ^ bexp / 16) X :=
  ⟨hDm, hEm, hK, hK₁, hK₂, hSf, hDz⟩

open Classical in
/-- **`T21R5cFieldInputs` with `hEv` replaced by T4b's named hypothesis**: verbatim the bundle
`T21R5cFieldInputs` (`S21/T21R5c.lean`), except that the null-measurability of the output events
for every `ε e b Z` is replaced by the null-measurability of the selector-free path clause
`t21r5sbPathEvent` in range, for monochromatic `Z`. `t21r5sb_fieldInputs_of_P` gives the bundle. -/
def T21R5cFieldInputsP (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (m : ℕ) (c₁ b₀ cR qR Hr AV gain ε₀ : ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ AV ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    -- the error exponent beats the bins: `δ/q ≤ 2 εS^(bexp - B₀)` (`t21r5c_error_le`)
    0 ≤ 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ∧
    2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ≤ bexp ∧ εS ≤ 1 ∧
    2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) ≤ min 1 (C * gain / 4) ∧
    -- T4b: in place of `hEv`, the selector-free path clause in range, monochromatic `Z` only
    (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      ∀ Z : Finset (Space p.d), (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
        NullMeasurableSet (t21r5sbPathEvent (X ε e b) c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
          (C * gain / (4 * (1 + (1 - qR) * Hr))) cR qR Hr Z) (normLGFLaw p.d)) ∧
    -- the profiles: continuous and uniformly Cameron–Martin bounded; the shifts are their sums
    (∃ M₁, 0 ≤ M₁ ∧ ∀ ε e b i, Continuous ((X ε e b).f i) ∧ IsCMBounded ((X ε e b).f i) M₁) ∧
    (∀ ε e b Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      -- the data at every field are the rules' endpoint problem
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (∀ G, (X ε e b).Em G = (Ecan G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).δ = ε ^ bexp ∧
      (X ε e b).gain = gain ∧
      (∀ Z G, (X ε e b).Dz Z G = (Dcomp (addFun G (-(X ε e b).Fz Z))).toExtMetric) ∧
      -- the deterministic hypotheses of the shifted count
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      -- the colours are the grid residues mod `m+1`; each region is near its label
      (X ε e b).col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) ∧
      (∀ i ∈ s21BinUniverse p.d b, ∀ y ∈ (X ε e b).R i, ∀ l,
        |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2) ∧
      -- the rules' exponent
      (X ε e b).ξ = p.ξ.1 ∧
      -- SV-21.14 (beyond what the rules supply) and the visited count, almost surely
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftRest (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
          cR qR Hr AV (s21BinUniverse p.d b) h) ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres
      (∃ rad : Space p.d → ℝ, (∀ j ∈ s21BinUniverse p.d b, 0 < rad j) ∧
        (∀ j G, (X ε e b).sf j G =
          min (s21Unit p (rad j) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + rad j • u) ∂(unitSphereProb p.d) = 0) ∧
      -- SV-21.10–.13's lower-count inputs on the full bin data, except (13.38)
      (∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5cBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm (Jf ε) V₁ V₂ U₁ U₂ e b V → id g ∉ (X ε e b).N →
        ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest (X ε e b) ((2 : ℝ)⁻¹ ^ b.1) cR qR Hr ε₀ c₁ b₀ g I)


/-- **T4b's hypothesis swap**: `T21R5cFieldInputsP` gives `T21R5cFieldInputs` for a strong
canonical rule and a strong competitor with compact endpoint regions and buffers (as in
`T21R5InputR3`). The exceptional set is replaced by `univ` off the parameter range (the bundle
constrains it only in range), and `hEv` is `t21r5sb_hEv`. -/
theorem t21r5sb_fieldInputs_of_P (p : Parameters) (Ecan Dcomp : Rule p)
    {C AH κ lam bexp ℓ₀ ρm εS : ℝ} (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ))
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Jf : ℝ → Set ℤ) (hEs : Strong p Ecan) (hDs : Strong p Dcomp) (hV₁ : IsCompact V₁)
    (hV₂ : IsCompact V₂) (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (h : T21R5cFieldInputsP p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS) :
    T21R5cFieldInputs p Ecan Dcomp C AH κ lam bexp ℓ₀ ρm W₁ W₂ V₁ V₂ U₁ U₂ Work Jf εS := by
  classical
  obtain ⟨X, m, c₁, b₀, cR, qR, Hr, AV, gain, ε₀, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀,
    hgain, hA, hAV, hε₀0, hε₀, hB0, hBb, hεS1, hεSb, hpath, ⟨M₁, hM₁, hprof⟩, hFz, hrange⟩ := h
  obtain ⟨X', hX'⟩ : ∃ X' : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d,
      X' = fun ε e b => if T21R5SbRange p C κ lam εS W₁ W₂ ε e b then X ε e b
        else { X ε e b with N := univ } := ⟨_, rfl⟩
  have hin : ∀ ε e b, T21R5SbRange p C κ lam εS W₁ W₂ ε e b → X' ε e b = X ε e b := by
    intro ε e b hr
    rw [hX']
    exact ite_eq_left_iff.mpr fun h => absurd hr h
  have hout : ∀ ε e b, ¬ T21R5SbRange p C κ lam εS W₁ W₂ ε e b → (X' ε e b).N = univ := by
    intro ε e b hr
    rw [hX']
    simp only [hr, ite_false]
  have hfX : ∀ ε e b, (X' ε e b).f = (X ε e b).f := by
    intro ε e b
    by_cases hr : T21R5SbRange p C κ lam εS W₁ W₂ ε e b
    · rw [hin ε e b hr]
    · rw [hX']
      simp only [hr, ite_false]
  have hFzX : ∀ ε e b, (X' ε e b).Fz = (X ε e b).Fz := by
    intro ε e b
    by_cases hr : T21R5SbRange p C κ lam εS W₁ W₂ ε e b
    · rw [hin ε e b hr]
    · rw [hX']
      simp only [hr, ite_false]
  refine ⟨X', m, c₁, b₀, cR, qR, Hr, AV, gain, ε₀, hC, hc₁, hc₁C, hc, hcC, hqR, hHr, hb₀,
    hgain, hA, hAV, hε₀0, hε₀, hB0, hBb, hεS1, hεSb, ?_, ⟨M₁, hM₁, ?_⟩, ?_, ?_⟩
  · refine t21r5sb_hEv p Ecan Dcomp hEs hDs (bexp := bexp) W₁ W₂ hV₁ hV₂ hU₁ hU₂ X' ?_ ?_ hout ?_
    · intro ε e b hr
      obtain ⟨hε, he, hb⟩ := hr
      rw [hin ε e b ⟨hε, he, hb⟩]
      obtain ⟨hDm, hEm, hK, hK₁, hK₂, hSf, -, -, hDz, -⟩ := hrange ε hε e he b hb
      exact t21r5sb_tied_of_range_clauses p Ecan Dcomp e (X ε e b) hDm hEm hK hK₁ hK₂ hSf hDz
    · intro ε e b hr
      obtain ⟨hε, he, hb⟩ := hr
      rw [hin ε e b ⟨hε, he, hb⟩]
      exact (hrange ε hε e he b hb).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro ε e b hr Z hZ
      obtain ⟨hε, he, hb⟩ := hr
      rw [hin ε e b ⟨hε, he, hb⟩] at hZ ⊢
      exact hpath ε hε e he b hb Z hZ
  · intro ε e b i
    rw [hfX]
    exact hprof ε e b i
  · intro ε e b Z x
    rw [hFzX, hfX]
    exact hFz ε e b Z x
  · intro ε hε e he b hb
    rw [hin ε e b ⟨hε, he, hb⟩]
    exact hrange ε hε e he b hb

end Rules

end T21R5Sb

end PositiveQMetric
