import PositiveQMetric.S18.PathInsertFieldDC4
import PositiveQMetric.S18.T18NullMeasC4
import PositiveQMetric.S18.T18WorkR5
import PositiveQMetric.S18.T18LedgerC4

/-!
# R8-F4Final: field 4's final record `S18PairPredecessorDataRPdC5` (QAUDIT-9 §I, ruling Q50)

* **Event 4** (§I5, completed by D4-LedgerC4's findings 1–2): `i11FullOutputEvent4 =
  i11FullOutputEvent3 ∩ i11SpanEvent`. Along the unit-speed geodesic of the discounted field `g − F`
  (`s18CommonUnitPath`, the path event 2 uses, on `[0, s18CommonLength]`), for every label `i ∈ Z`:
  two visits of `closure (W i)` are at most `Λ' · u_{r_i}(z_i)(g)` apart (span); no visit of another
  label's window lies between two visits of `closure (W i)` (non-interleaving); and
  `u_{r_i}(z_i)(g) ≤ 2q · u_R(0)(g)` (unit bin). On the capped constraint `i11SpanEvent` is
  D4-LedgerC4's `t18LedgerSpanEvent` by `rfl` (`i11SpanEvent_capped`).
* **The C5 record** (§I1 with the repairs of the orchestrator's addenda): `S18PairPredecessorDataRPdC4`
  with
  1. `hsuppR` Euclidean (`tsupport (f i) ⊆ Metric.ball (zR i) (radR i)`);
  2. `ρc Hm αm βm hΘ` replaced by the label constants `K : T18C5Consts` and the contract
     `hΘ : ∀ i, T18C5Ctr p.ξ.1 c K (Θ i) (zR i) (radR i) (f i) (U i) c₁` (`T18WorkR5.lean`; with
     D4-LedgerC4's repairs `b_f < 1/2`, `W ⊆ B`, `other` ⊇ the exterior of the `wm`-ball, `f ≤ 0` on the
     buffers);
  3. `haDK : aD ≤ K.a'`;
  4. D4-LedgerC4's grid clauses: `hsep` (the bin universe is `wm`-separated), `hvanR` (every bump
     vanishes on `∂B(0, R)`), `hptS` (the menu points lie in the open shell, for Corollary 12.12);
  5. `hlabLCV` over event 4 with `K.Λ'` and the windows `(Θ i).base.W`;
  6. (R8 repair 1) `hlabCR`'s fifth conjunct: event 4's span event at the survivor's outputs
     (`∀ Z ⊆ L.S0, ω ∈ i11SpanEvent …`), O11's conclusion — without it the survivor's outputs are not
     in event 4 and the field theorem cannot be proved from the record.
  `Ex` stays a free choice field (its binding instantiation is `t18ExR5`, with the chain event in
  O9-F4's density form); `Work` likewise (`t18WorkR5`).
* The consumers re-run for event 4: `s18RecordEvent5` (+ `hA` from the crossing measurability
  `s18ShiftedCrossingNullMeas_holds` and the named span-event measurability, `hinv` proved),
  the survivor clause, the ledger clause, the scene record, the predecessors and
  **`s18_asm5PairPredecessorField_of_pathMenusPdC5`**.
* Bridges to the C4 results and probes.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

section
open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

/-! ## Event 4: the span event (span, non-interleaving and unit-bin clauses) -/

/-- The length of the unit-speed reparametrization of the base path `s18BasePath Sel F g` (QAUDIT-9
§I5's `s18UnitLen`): `D_{g−F}[K](x, y)`. -/
def s18UnitLen {p : Parameters} (D : Rule p) (K : Set (Space p.d)) (x y : K) (F : C(Space p.d, ℝ))
    (g : Distribution p.d) : ℝ :=
  s18CommonLength D K x y (addFun g (-F))

/-- The unit-speed reparametrization of the base path `s18BasePath Sel F g = Sel (pin (g − F))`
under `D (g − F)` (QAUDIT-9 §I5's `s18UnitPath`); it is the common path `s18CommonUnitPath` of the
discounted field. -/
def s18UnitPath {p : Parameters} (D : Rule p) (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (K : Set (Space p.d)) (x y : K) (F : C(Space p.d, ℝ)) (g : Distribution p.d) : ℝ → Space p.d :=
  s18CommonUnitPath D Sel K x y (addFun g (-F))

/-- **The span event of event 4** (QAUDIT-9 §I5, completed by D4-LedgerC4 findings 1–2, orchestrator
addendum (i)): for every label `i ∈ Z`, along the unit-speed geodesic `s18UnitPath` of the discounted
field `g − F` on `[0, s18UnitLen]`,
* **(span)** two visits of `closure (W i)` are at most `Λ' · u_{r_i}(z_i)(g)` apart (§I5);
* **(non-interleaving)** no visit of another label's `closure (W i')` lies between two visits of
  `closure (W i)` (D4-LedgerC4 finding 2: separation does not give it);
* **(unit bin)** `u_{r_i}(z_i)(g) ≤ 2q · u_R(0)(g)` (D4-LedgerC4 finding 1: the ledger's restoration
  budget).
On the capped constraint it is `t18LedgerSpanEvent` (`T18LedgerC4.lean`) by `rfl`
(`i11SpanEvent_capped`). -/
def i11SpanEvent (p : Parameters) (D : Rule p) (Sel : Distribution p.d → C(unitInterval, Space p.d))
    {Lab : Type} (Z : Finset Lab) (F : C(Space p.d, ℝ)) (K : Set (Space p.d)) (x y : K)
    (c : ℝ → ℝ) (R : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (Λ' q : ℝ)
    (W : Lab → Set (Space p.d)) : Set (Distribution p.d) :=
  {g | ∀ i ∈ Z,
    (∀ τ₁ ∈ Icc 0 (s18CommonLength D K x y (addFun g (-F))),
      ∀ τ₂ ∈ Icc 0 (s18CommonLength D K x y (addFun g (-F))),
      τ₁ ≤ τ₂ →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₁ ∈ closure (W i) →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₂ ∈ closure (W i) →
      τ₂ - τ₁ ≤ Λ' * i11RawUnit p c (radR i) (zR i) g) ∧
    (∀ i' ∈ Z, i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ,
      τ₁ ∈ Icc 0 (s18CommonLength D K x y (addFun g (-F))) →
      τ₃ ∈ Icc 0 (s18CommonLength D K x y (addFun g (-F))) →
      τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₁ ∈ closure (W i) →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₂ ∈ closure (W i') →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₃ ∈ closure (W i) → False) ∧
    i11RawUnit p c (radR i) (zR i) g ≤ 2 * q * i11RawUnit p c R 0 g}

/-- On the capped constraint, the span event is D4-LedgerC4's `t18LedgerSpanEvent`. -/
theorem i11SpanEvent_capped (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} (Z : Finset Lab)
    (F : C(Space p.d, ℝ)) (R : ℝ) (x y : cappedConstraint (0 : Space p.d) R) (c : ℝ → ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Λ' q : ℝ) (W : Lab → Set (Space p.d)) :
    i11SpanEvent p D Sel Z F (cappedConstraint (0 : Space p.d) R) x y c R zR radR Λ' q W =
      t18LedgerSpanEvent p D Sel R x y W zR radR c Λ' q Z F := rfl

/-- **Event 4** (QAUDIT-9 §I5 with D4-LedgerC4's clauses): event 3 and the span event. -/
def i11FullOutputEvent4 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (Z : Finset Lab) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ)
    (AUpη : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q : ℝ)
    (Cert : Lab → Set (Distribution p.d)) (Λ' : ℝ) (W : Lab → Set (Space p.d)) :
    Set (Distribution p.d) :=
  i11FullOutputEvent3 p D E Sel f U Z F K x y c R θ b c1 n C δ AUpη zR radR aD q Cert ∩
    i11SpanEvent p D Sel Z F K x y c R zR radR Λ' q W

/-- Bridge: event 4 lies in event 3. -/
theorem i11FullOutputEvent4_subset3 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (Z : Finset Lab) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ)
    (AUpη : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q : ℝ)
    (Cert : Lab → Set (Distribution p.d)) (Λ' : ℝ) (W : Lab → Set (Space p.d)) :
    i11FullOutputEvent4 p D E Sel f U Z F K x y c R θ b c1 n C δ AUpη zR radR aD q Cert Λ' W ⊆
      i11FullOutputEvent3 p D E Sel f U Z F K x y c R θ b c1 n C δ AUpη zR radR aD q Cert :=
  fun _ hg => hg.1

/-- Event 4 lies in event 2. -/
theorem i11FullOutputEvent4_subset2 (p : Parameters) (D E : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} [DecidableEq Lab]
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (Z : Finset Lab) (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) (C δ : ℝ)
    (AUpη : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q : ℝ)
    (Cert : Lab → Set (Distribution p.d)) (Λ' : ℝ) (W : Lab → Set (Space p.d)) :
    i11FullOutputEvent4 p D E Sel f U Z F K x y c R θ b c1 n C δ AUpη zR radR aD q Cert Λ' W ⊆
      i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ :=
  fun _ hg => hg.1.1.1.1

/-- **The ledger reads `hspanB` off event 4** (QAUDIT-9 §I5, ledger side): at an output
`g = ω + F` in the span event, its span clause is the ledger's `hspanB` at the base field `ω` (the
path is `Sel (pin ω)` at unit speed under `D ω`), for `τ₁, τ₂` in either order, with
`Λw i := Λ' · u_{r_i}(z_i)(ω + F)`. -/
theorem t18c5_hspanB_of_event4 (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} (Z : Finset Lab)
    (F : C(Space p.d, ℝ)) (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Λ' q : ℝ) (W : Lab → Set (Space p.d))
    (ω : Distribution p.d)
    (hg : addFun ω F ∈ i11SpanEvent p D Sel Z F K x y c R zR radR Λ' q W)
    (hΛ : ∀ i ∈ Z, 0 ≤ Λ' * i11RawUnit p c (radR i) (zR i) (addFun ω F)) :
    ∀ i ∈ Z, ∀ τ₁ ∈ Icc 0 (s18CommonLength D K x y ω), ∀ τ₂ ∈ Icc 0 (s18CommonLength D K x y ω),
      s18CommonUnitPath D Sel K x y ω τ₁ ∈ closure (W i) →
      s18CommonUnitPath D Sel K x y ω τ₂ ∈ closure (W i) →
      τ₂ - τ₁ ≤ Λ' * i11RawUnit p c (radR i) (zR i) (addFun ω F) := by
  intro i hi τ₁ h₁ τ₂ h₂ hv₁ hv₂
  have e : addFun (addFun ω F) (-F) = ω := addFun_neg ω F
  rcases le_total τ₁ τ₂ with h12 | h21
  · refine (hg i hi).1 τ₁ ?_ τ₂ ?_ h12 ?_ ?_ <;> simp only [e] <;> assumption
  · linarith [hΛ i hi]

/-- **Invariance of the span event under constants** (deterministic): if adding `c'` to the
output keeps the pin of the discounted field, scales its metric by `e^{ξc'}`, every label unit and
the macro unit by `e^{ξc'}`, the span event is unchanged (times, bounds and units scale by the same
factor). -/
theorem i11SpanEvent_addConst_iff (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} (Z : Finset Lab)
    (F : C(Space p.d, ℝ)) (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Λ' q : ℝ) (W : Lab → Set (Space p.d))
    (g : Distribution p.d) (c' : ℝ)
    (hpin : s18Pin (addFun (addConst g c') (-F)) = s18Pin (addFun g (-F)))
    (hD : (D (addFun (addConst g c') (-F))).toExtMetric =
      (D (addFun g (-F))).toExtMetric.scale (Real.exp (p.ξ.1 * c')) (Real.exp_pos _))
    (hu : ∀ i ∈ Z, i11RawUnit p c (radR i) (zR i) (addConst g c') =
      Real.exp (p.ξ.1 * c') * i11RawUnit p c (radR i) (zR i) g)
    (hu0 : Z.Nonempty → i11RawUnit p c R 0 (addConst g c') =
      Real.exp (p.ξ.1 * c') * i11RawUnit p c R 0 g) :
    addConst g c' ∈ i11SpanEvent p D Sel Z F K x y c R zR radR Λ' q W ↔
      g ∈ i11SpanEvent p D Sel Z F K x y c R zR radR Λ' q W := by
  simp only [i11SpanEvent, Set.mem_ofPred_eq]
  set e := Real.exp (p.ξ.1 * c') with he_def
  have he : 0 < e := Real.exp_pos _
  set L1 := s18CommonLength D K x y (addFun (addConst g c') (-F)) with hL1
  set L0 := s18CommonLength D K x y (addFun g (-F)) with hL0
  have hL : L1 = e * L0 := by
    rw [hL1, hL0]
    unfold s18CommonLength
    rw [hD, ExtMetric.internal_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal he.le]
  set P1 := s18CommonUnitPath D Sel K x y (addFun (addConst g c') (-F)) with hP1
  set P0 := s18CommonUnitPath D Sel K x y (addFun g (-F)) with hP0
  have hP : ∀ τ, P1 τ = P0 (τ / e) := by
    intro τ
    have hL' := hL
    rw [hL1, hL0] at hL'
    rw [hP1, hP0]
    unfold s18CommonUnitPath
    rw [hpin, hL', ← div_div]
  have hPe : ∀ τ, P1 (e * τ) = P0 τ := by
    intro τ; rw [hP, mul_div_cancel_left₀ _ he.ne']
  have hm : ∀ τ ∈ Icc 0 L0, e * τ ∈ Icc 0 L1 :=
    fun τ hτ => ⟨mul_nonneg he.le hτ.1, by rw [hL]; exact mul_le_mul_of_nonneg_left hτ.2 he.le⟩
  have hm' : ∀ τ ∈ Icc 0 L1, τ / e ∈ Icc 0 L0 :=
    fun τ hτ => ⟨div_nonneg hτ.1 he.le, by rw [div_le_iff₀ he, mul_comm, ← hL]; exact hτ.2⟩
  constructor
  · intro H i hi
    obtain ⟨H1, H2, H3⟩ := H i hi
    refine ⟨?_, ?_, ?_⟩
    · intro τ₁ h₁ τ₂ h₂ h12 hv₁ hv₂
      have := H1 (e * τ₁) (hm τ₁ h₁) (e * τ₂) (hm τ₂ h₂)
        (mul_le_mul_of_nonneg_left h12 he.le) (by rw [hPe]; exact hv₁) (by rw [hPe]; exact hv₂)
      rw [hu i hi] at this
      have h' : e * (τ₂ - τ₁) ≤ e * (Λ' * i11RawUnit p c (radR i) (zR i) g) := by linarith
      exact le_of_mul_le_mul_left h' he
    · intro i' hi' hii' τ₁ τ₂ τ₃ h₁ h₃ h12 h23 hv₁ hv₂ hv₃
      exact H2 i' hi' hii' (e * τ₁) (e * τ₂) (e * τ₃) (hm τ₁ h₁) (hm τ₃ h₃)
        (mul_le_mul_of_nonneg_left h12 he.le) (mul_le_mul_of_nonneg_left h23 he.le)
        (by rw [hPe]; exact hv₁) (by rw [hPe]; exact hv₂) (by rw [hPe]; exact hv₃)
    · rw [hu i hi, hu0 ⟨i, hi⟩] at H3
      have h' : e * i11RawUnit p c (radR i) (zR i) g ≤ e * (2 * q * i11RawUnit p c R 0 g) := by
        linarith
      exact le_of_mul_le_mul_left h' he
  · intro H i hi
    obtain ⟨H1, H2, H3⟩ := H i hi
    refine ⟨?_, ?_, ?_⟩
    · intro τ₁ h₁ τ₂ h₂ h12 hv₁ hv₂
      have := H1 (τ₁ / e) (hm' τ₁ h₁) (τ₂ / e) (hm' τ₂ h₂)
        (div_le_div_of_nonneg_right h12 he.le) (by rw [← hP]; exact hv₁) (by rw [← hP]; exact hv₂)
      rw [hu i hi]
      have h' : τ₂ - τ₁ = e * (τ₂ / e - τ₁ / e) := by field_simp
      rw [h']
      calc e * (τ₂ / e - τ₁ / e) ≤ e * (Λ' * i11RawUnit p c (radR i) (zR i) g) :=
            mul_le_mul_of_nonneg_left this he.le
        _ = Λ' * (e * i11RawUnit p c (radR i) (zR i) g) := by ring
    · intro i' hi' hii' τ₁ τ₂ τ₃ h₁ h₃ h12 h23 hv₁ hv₂ hv₃
      exact H2 i' hi' hii' (τ₁ / e) (τ₂ / e) (τ₃ / e) (hm' τ₁ h₁) (hm' τ₃ h₃)
        (div_le_div_of_nonneg_right h12 he.le) (div_le_div_of_nonneg_right h23 he.le)
        (by rw [← hP]; exact hv₁) (by rw [← hP]; exact hv₂) (by rw [← hP]; exact hv₃)
    · rw [hu i hi, hu0 ⟨i, hi⟩]
      calc e * i11RawUnit p c (radR i) (zR i) g ≤ e * (2 * q * i11RawUnit p c R 0 g) :=
            mul_le_mul_of_nonneg_left H3 he.le
        _ = 2 * q * (e * i11RawUnit p c R 0 g) := by ring

/-- A Euclidean support bound gives the cubical one (`ρ ≤ ‖·‖`). -/
theorem t18c5_cubical_of_ball {d : ℕ} {f : Space d → ℝ} {z : Space d} {r : ℝ}
    (h : tsupport f ⊆ Metric.ball z r) : tsupport f ⊆ {w | cubicalRadius (w - z) < r} := by
  intro w hw
  have h1 := h hw
  rw [Metric.mem_ball, dist_eq_norm] at h1
  exact lt_of_le_of_lt (cubicalRadius_le_norm _) h1

/-! ## The named hypothesis of the C5 field theorem: measurability of the span event -/

/-- **The one named hypothesis of the C5 field theorem** (QAUDIT-9 §I10 O16, first theorem, for the
completed span event): the span event is null-measurable for a canonical `PreStrong` rule and a
null-measurable selector, on the capped constraint (route: `Sel` null-measurable; each clause is a
condition on the pair (path, length) that is closed/Borel for the uniform topology — visit spans and
visit orders of closed sets are upper semicontinuous; the internal length Borel by
`s18_measurable_internal_rule`; the units continuous in the sphere averages). -/
def S18SpanClauseNullMeas (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D → PreStrong p D →
    ∀ (Sel : Distribution p.d → C(unitInterval, Space p.d)),
    (letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable Sel μ) →
    ∀ {Lab : Type} (Z : Finset Lab) (F : C(Space p.d, ℝ)) (R : ℝ)
      (x y : cappedConstraint (0 : Space p.d) R) (c : ℝ → ℝ) (zR : Lab → Space p.d)
      (radR : Lab → ℝ) (Λ' q : ℝ) (W : Lab → Set (Space p.d)),
      NullMeasurableSet (i11SpanEvent p D Sel Z F (cappedConstraint (0 : Space p.d) R) x y c R zR
        radR Λ' q W) (i11Law p)


/-! ## The record's output events: event 4 with the record's parameters -/

open Classical in
/-- **The record's output events, final form**: `i11FullOutputEvent4` at radius `R > 0` for the
menu pair `e` (as `s18RecordEvent4`), with the span constant `Λ'` and the windows `(Θ i).base.W`;
empty otherwise. -/
noncomputable def s18RecordEvent5 (p : Parameters) (D E : Rule p)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab : Type} [DecidableEq Lab] {nc J : ℕ}
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ κ C B₀ AUp : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (ε R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : ℕ × Fin nc × Fin J × ℕ) (m : ℕ)
    (Z : Finset Lab) : Set (Distribution p.d) :=
  if h : 0 < R ∧ pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R ∧
      pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R then
    i11FullOutputEvent4 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R)
      ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
      (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ'
      (fun i => (Θ i).base.W)
  else ∅

open Classical in
/-- **`hA` of the record's events 4**: event 3 (`s18Record4_hA` with the crossing measurability
`s18ShiftedCrossingNullMeas_holds`) and the span clause (the named hypothesis). -/
theorem s18Record5_hA (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    (hspanM : S18SpanClauseNullMeas p) (hDc : Canonical p D) (hDpre : PreStrong p D)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (hSelm : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ R e, ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable (Sel R e) μ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab : Type} [DecidableEq Lab] {nc J : ℕ}
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ κ C B₀ AUp : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p)) (Λ' : ℝ) :
    ∀ ε R e b m Z, NullMeasurableSet
      (s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ' ε R e b m Z)
      ((i11Law p).map id) := by
  intro ε R e b m Z
  have h4 := s18Record4_hA p hD hE (s18ShiftedCrossingNullMeas_holds p) hDc hDpre Sel hSelm pt₁ pt₂
    f hf U hUo hUb F c θb bA c₁ κ C B₀ AUp zR radR aD Θ hCertM ε R e b m Z
  unfold s18RecordEvent4 at h4
  unfold s18RecordEvent5
  by_cases h : 0 < R ∧ pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R ∧
      pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R
  · rw [dite_eq_left_of_eq_true (eq_true h)] at h4 ⊢
    rw [Measure.map_id] at h4 ⊢
    exact h4.inter (hspanM D hDc hDpre (Sel R e) (hSelm R e) Z (F ε R e b m Z) R ⟨_, h.2.1⟩
      ⟨_, h.2.2⟩ c zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W))
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact nullMeasurableSet_empty

open Classical in
/-- **`hinv` of the record's events 4**: event 3 by `s18Record4_hinv`; the span clause by
`i11SpanEvent_addConst_iff` (the pin of the discounted field forgets the constant, its metric and
every label unit scale by `e^{ξc}`). -/
theorem s18Record5_hinv (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab : Type} [DecidableEq Lab] {nc J : ℕ}
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b) (c₁ κ C B₀ AUp : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ) :
    ∀ ε R e b m Z, ∀ᵐ ω ∂i11Law p, ∀ c' : ℝ,
      addConst (addFun (id ω) (F ε R e b m Z)) c' ∈
          s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ' ε R e b m Z ↔
        addFun (id ω) (F ε R e b m Z) ∈
          s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ' ε R e b m Z := by
  intro ε R e b m Z
  have h4 := s18Record4_hinv p hDpre hEpre Sel pt₁ pt₂ f U F c θb bA hθb c₁ κ C B₀ AUp zR radR
    hradR aD Θ ε R e b m Z
  have hd1 : 1 ≤ p.d := by have := i11_two_le_dim p; omega
  have hh := i11_isNormalizedLGF_id p
  have hsph : ∀ᵐ h ∂i11Law p, ∃ a, Tendsto (sphereAvgSeq h 1 0) atTop (𝓝 a) :=
    hh.1.ae_exists_tendsto_sphereAvgSeq (i11_two_le_dim p) one_pos 0
  have hscale0 := s18b2_preStrong_addConst_scale hDpre hh (0 : C(Space p.d, ℝ))
  set Fz := F ε R e b m Z with hFz
  have havg : ∀ i ∈ Z, ∀ᵐ ω ∂i11Law p, ∀ c' : ℝ,
      sphereAvg (addConst (addFun (id ω) Fz) c') (radR i) (zR i) =
        sphereAvg (addFun (id ω) Fz) (radR i) (zR i) + c' := by
    intro i _
    filter_upwards [s18b2_ae_unit_addConst (i11_two_le_dim p) hh Fz (J := Unit) p.ξ.1
      (fun _ => 1) (fun _ => radR i) (fun _ => zR i) (fun _ => hradR i)] with ω hω c'
    have h1 := hω c' ()
    simp only [one_mul] at h1
    rw [← Real.exp_add] at h1
    have h2 := Real.exp_injective h1
    have hξ : p.ξ.1 ≠ 0 := p.ξ.2.ne'
    have h3 : p.ξ.1 * sphereAvg (addConst (addFun (id ω) Fz) c') (radR i) (zR i) =
        p.ξ.1 * (sphereAvg (addFun (id ω) Fz) (radR i) (zR i) + c') := by
      rw [h2]; ring
    exact mul_left_cancel₀ hξ h3
  have havR : ∀ᵐ ω ∂i11Law p, ∀ c' : ℝ, 0 < R →
      sphereAvg (addConst (addFun (id ω) Fz) c') R 0 = sphereAvg (addFun (id ω) Fz) R 0 + c' := by
    by_cases hR : 0 < R
    · filter_upwards [s18b2_ae_unit_addConst (i11_two_le_dim p) hh Fz (J := Unit) p.ξ.1
        (fun _ => 1) (fun _ => R) (fun _ => (0 : Space p.d)) (fun _ => hR)] with ω hω c' _
      have h1 := hω c' ()
      simp only [one_mul] at h1
      rw [← Real.exp_add] at h1
      have h2 := Real.exp_injective h1
      have hξ : p.ξ.1 ≠ 0 := p.ξ.2.ne'
      have h3 : p.ξ.1 * sphereAvg (addConst (addFun (id ω) Fz) c') R 0 =
          p.ξ.1 * (sphereAvg (addFun (id ω) Fz) R 0 + c') := by
        rw [h2]; ring
      exact mul_left_cancel₀ hξ h3
    · exact Filter.Eventually.of_forall fun _ _ h => absurd h hR
  filter_upwards [h4, hsph, hscale0, (Filter.eventually_all_finset Z).mpr havg, havR] with
    ω h4ω hs h0 hav havR' c'
  obtain ⟨a, ha⟩ := hs
  unfold s18RecordEvent4 at h4ω
  unfold s18RecordEvent5
  by_cases h : 0 < R ∧ pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R ∧
      pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R
  · rw [dite_eq_left_of_eq_true (eq_true h)] at h4ω ⊢
    simp only [i11FullOutputEvent4, mem_inter_iff]
    rw [h4ω c']
    refine and_congr Iff.rfl ?_
    have hbase : addFun (addConst (addFun (id ω) Fz) c') (-Fz) = addConst (id ω) c' := by
      rw [addFun_addConst, addFun_neg]
    have hbase0 : addFun (addFun (id ω) Fz) (-Fz) = id ω := addFun_neg _ _
    refine i11SpanEvent_addConst_iff p D (Sel R e) Z Fz _ _ _ c R zR radR Λ' _ _
      (addFun (id ω) Fz) c' ?_ ?_ ?_ ?_
    · rw [hbase, hbase0]
      exact s18_pin_addConst hd1 (id ω) ha c'
    · rw [hbase, hbase0]
      have := h0 c'
      rwa [addFun_zero] at this
    · intro i hi
      simp only [i11RawUnit]
      rw [hav i hi c', mul_add, Real.exp_add]
      ring
    · intro _
      simp only [i11RawUnit]
      rw [havR' c' h.1, mul_add, Real.exp_add]
      ring
  · simp only [dite_eq_right_of_eq_false (eq_false h), Set.mem_empty_iff_false]



/-! ## The record -/

open Classical in
/-- **R8-F4Final (QAUDIT-9 §I1, ruling Q50): field 4's per-pair record, final form (C5).**
`S18PairPredecessorDataRPdC4` with: `hsuppR` Euclidean; the label constants `K : T18C5Consts` and the
contract `hΘ : T18C5Ctr …` in place of `ρc Hm αm βm hΘ`; `haDK : aD ≤ K.a'`; D4-LedgerC4's grid
clauses `hsep`, `hvanR`, `hptS`; `hlabLCV` over the counted outputs of event 4
(`i11FullOutputEvent4 … K.Λ' (fun i => (Θ i).base.W)`); and (R8 repair 1) `hlabCR`'s fifth conjunct,
event 4's span event at the survivor's outputs. -/
inductive S18PairPredecessorDataRPdC5 (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (AUp pUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ b₂ : ℝ) : Prop where
  | intro
      (C : ℝ)
      (hCdef : C = i11Upper p D E)
      (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
      (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
      (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
      (B₀ : ℝ)
      (hB₀ : 0 ≤ B₀)
      (Lab : Type)
      [decLab : DecidableEq Lab]
      (nc : ℕ)
      (J : ℕ)
      (θ₀ : ℝ)
      (H : ℝ)
      (hθ₀ : 0 ≤ θ₀)
      (hH : 1 ≤ H)
      (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
      (f : Lab → Space p.d → ℝ)
      (hf : ∀ i, Continuous (f i))
      (U : Lab → Set (Space p.d))
      (hUo : ∀ j, IsOpen (U j))
      (hUb : ∀ j, Bornology.IsBounded (U j))
      (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab → C(Space p.d, ℝ))
      (M : ℝ)
      (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
      (σ : ℤ)
      (r : ℕ)
      (k : ℕ)
      (hk : 1 ≤ k)
      (θ : ℝ)
      (v₀ : ℝ)
      (α : ℝ)
      (κ : ℝ)
      (hθ : θ < 3 / 4)
      (hv₀ : 0 < v₀)
      (hv₀1 : v₀ ≤ 1)
      (hα0 : 0 < α)
      (hα1 : α < 1)
      (hκ : 0 ≤ κ)
      (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
      (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
      (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
      (θb : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (bA : ℕ × Fin nc × Fin J × ℕ → ℝ)
      (hθb : ∀ b, 0 ≤ θb b)
      (c₁ : ℝ)
      (bl : ℝ)
      (Arest : ℝ)
      (H₀ : ℝ)
      (hc₁ : 0 ≤ c₁)
      (hCc : c₁ < C)
      (hbl : 0 < bl)
      (hArest : 0 ≤ Arest)
      (εMax₀ : ℝ)
      (hεMax₀ : 0 < εMax₀)
      (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
      (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
      (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
      -- R-D4(0): additive record data
      (zR : Lab → Space p.d)
      (radR : Lab → ℝ)
      (hradR : ∀ i, 0 < radR i)
      -- every label's bump lives inside the inner hole of its own middle shell
      (hsuppR : ∀ i, tsupport (f i) ⊆ Metric.ball (zR i) (radR i))
      -- §I1/§I2: the label constants and the strengthened contract (replaces `ρc Hm αm βm hΘ`)
      (K : T18C5Consts)
      (Θ : Lab → T18PDc3bArmData p.d)
      (hΘ : ∀ i, T18C5Ctr p.ξ.1 c K (Θ i) (zR i) (radR i) (f i) (U i) c₁)
      -- unchanged: the certificates are null-measurable
      (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
      (aD : ℝ)
      (haD : 0 < aD)
      -- §I1: the crossing charge is at most the insertion charge the contract certifies
      (haDK : aD ≤ K.a')
      -- D4-LedgerC4 repairs (orchestrator addendum 04:22): (v) the bin universe is `wm`-separated
      (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
        K.wm * (radR i + radR j) < cubicalRadius (zR i - zR j))
      -- (ii) every bump of the bin universe vanishes on the macro sphere `∂B(0, R)`
      (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
        f i ((0 : Space p.d) + R • u) = 0)
      -- (vi) the menu points lie in the open shell `R/4 < ρ < 4R` (for Corollary 12.12's `hfinae`)
      (hptS : ∀ R, 0 < R → ∀ q,
        (R / 4 < cubicalRadius (pt₁ R q - 0) ∧ cubicalRadius (pt₁ R q - 0) < 4 * R) ∧
        (R / 4 < cubicalRadius (pt₂ R q - 0) ∧ cubicalRadius (pt₂ R q - 0) < 4 * R))
      (Work : Distribution p.d → Space p.d → ℤ → Prop)
      (G : Set ℤ)
      (Lcap : ℝ)
      (ρ : ℝ)
      (Ex : ℝ → ℝ → Set (Distribution p.d))
      (hbadW : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) ≤ pUp / 48)
      (hEx : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48)
      (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R → ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂ (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R, ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R → ω ∈ s18GoodSet p D E C → ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) → ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤ (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R) (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) + ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) → ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)), L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          -- R-D4(2): the four additive conjuncts
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z ⊆ L.S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR K.Λ' (assemblyQ b) (fun i => (Θ i).base.W)))
      -- R-D4(1): the ledger clause over the counted outputs' labels, event 3
      (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
        S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
        let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
          i11FullOutputEvent4 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
            ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) K.Λ' (fun i => (Θ i).base.W))
        Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
          ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
          (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
          (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
      : S18PairPredecessorDataRPdC5 p D E c AUp pUp ARev pRev pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ b₂


/-! ## The survivor side: outputs in event 4 -/

open Classical in
/-- **R8-F4Final: the record's survivor clause with outputs in event 4.** As
`s18_hlab_of_coreRWPdC` + `s18_hsurvL_of_labelDataVisPd` (core → windows → label data → scene for
event 2), and every output of the scene lies in event 4 at the survivor field: the cap is the
near-maximal event's own `hDle`; the crossing of each label of `Z` is the core's `hlow` moved to the
discounted field by lemma L1 (`F_Z` vanishes on the label's shell by `hsuppR`, the first conjunct and
the color separation), with charge `aD·q·u ≤ a·q·S ≤ m i` (third conjunct, `hmLB`, `hSu`); the
certificate is the second conjunct. -/
theorem s18_hsurvL_of_coreRWSPdC5 (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {C : ℝ} (hC : 0 < C) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    (AUp : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (hsuppR : ∀ i, tsupport (f i) ⊆ Metric.ball (zR i) (radR i))
    (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z ⊆ L.S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W))) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ (fun _ _ => s18GoodSet p D E C) ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVisE (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ'
              ε R e b Z.card Z)) := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood
  obtain ⟨⟨hgD, hgE⟩, hcomp⟩ := hgood
  obtain ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ := hω
  have he : (q₁, q₂) ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)) :=
    Finset.mem_product.mpr ⟨hq₁, hq₂⟩
  obtain ⟨b, hb, L, hL0, hunit, hzr, hcert, haDa, -, hspan⟩ := hlabCR Sel hSel ε hε R hR hdens ω
    ⟨q₁, hq₁, q₂, hq₂, h₁, h₂, hDle, hnm⟩ hbad ⟨⟨hgD, hgE⟩, hcomp⟩ (q₁, q₂) he hDle hnm
  have hxR := hpt₁ R hR q₁
  have hyR := hpt₂ R hR q₂
  have hDfin : (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
      (⟨pt₁ R q₁, hxR⟩, ⟨pt₂ R q₂, hyR⟩) < ⊤ :=
    hDle.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨Lc, hSc⟩ := (L.toRW hcomp).core hf hgD hgE hcomp (hxy ε hε R hR _ he)
    (fun g hg => hSel R (q₁, q₂) hxR hyR g hg) hDfin
  have hu0 : 0 ≤ i11RawUnit p c R 0 ω := mul_nonneg (hc R) (Real.exp_pos _).le
  have hδS : 0 ≤ ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω :=
    mul_nonneg (Real.rpow_nonneg hε.1.le _) hu0
  obtain ⟨L', hS0⟩ := Lc.data hf hgD hDfin hC.le hδS hnm
  have hS : L'.S0 = L.S0 := hS0.trans hSc
  obtain ⟨sc⟩ := L'.scene (hxy ε hε R hR _ he) (fun g hg => hSel R (q₁, q₂) hxR hyR g hg) hC.le
  have hmono : ∀ Z ⊆ L'.S0,
      ω ∈ i11FullOutputEvent2 p D E (Sel R (q₁, q₂)) f U Z (F ε R (q₁, q₂) b Z.card Z)
        (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R q₁, hxR⟩ ⟨pt₂ R q₂, hyR⟩ c R (θb b) (bA b) c₁
        ⌈κ * (Z.card : ℝ)⌉₊ C (ε ^ (B₀ + 1)) →
      ω ∈ s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ'
        ε R (q₁, q₂) b Z.card Z := by
    intro Z hZ hout
    have hZ' : Z ⊆ L.S0 := hS ▸ hZ
    unfold s18RecordEvent5
    simp only [hR, hxR, hyR, and_self, ↓reduceDIte]
    refine ⟨⟨⟨⟨hout, hDle⟩, ?_⟩, fun i hi => hcert i (hZ' hi)⟩, hspan Z hZ'⟩
    intro i hi
    obtain ⟨hz, hr⟩ := hzr i (hZ' hi)
    have hvan := s18_profileSum_vanish_shell f L.S0 Z hZ' L.z L.rad L.hrad L.hgm L.hgw L.hsuppf
      L.hcolor hi (by rw [hz, hr]; exact t18c5_cubical_of_ball (hsuppR i)) (F ε R (q₁, q₂) b Z.card Z)
      (fun w => L.hFof Z w)
    have hcr := s18_middleShellLowerCrossing_shift p D hgD (F ε R (q₁, q₂) b Z.card Z)
      (L.hrad i (hZ' hi)) hvan (L.hlow i (hZ' hi))
    rw [hz, hr] at hcr
    intro x y hx hy
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcr x y hx hy)
    have hm := L.hmLB i (hZ' hi)
    rw [L.hSu] at hm
    calc aD * assemblyQ b * i11RawUnit p c R 0 ω ≤ L.a * assemblyQ b * i11RawUnit p c R 0 ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haDa L.hq.le) hu0
      _ ≤ L.m i := hm
  exact ⟨(q₁, q₂), he, b, hb, L'.S0, hS ▸ hL0, hS ▸ hunit, ⟨sc.mono_out hmono⟩⟩


/-! ## The ledger side: inputs over the labels of the counted outputs of event 4 -/

open Classical in
/-- **The `hgeomScene` field for the output events 4**, at one index, from inputs whose label set is
`fam.biUnion id` (`i11_ledgerScene2_ae` with `hsub` the identity of `biUnion` up to the decidability
instance). -/
theorem i11_ledgerScene4_ae (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    {Cl : ℝ} (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) Cl) (hCl : 0 < Cl)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < Cl) {Arest : ℝ} (hArest : 0 ≤ Arest)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {K : Set (Space p.d)}
    (hK : IsCompact K) (x y : K) (hxy : (x : Space p.d) ≠ y)
    (hSelRel : ∀ g, (∃ P, (g, P) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K
        (s18ConstrainedSpeed D K x y)) →
      (g, Sel g) ∈ S18ConstrainedGeodesicRel D (x : Space p.d) y K (s18ConstrainedSpeed D K x y))
    {Lab : Type} [DecidableEq Lab] (U : Lab → Set (Space p.d)) (f : Lab → Space p.d → ℝ)
    (labels : Finset Lab) (Fof : Finset Lab → C(Space p.d, ℝ)) (c : ℝ → ℝ) (R θ bA C' δ' AUpη : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD q' : ℝ) (Cert : Lab → Set (Distribution p.d)) (Λ' : ℝ)
    (W : Lab → Set (Space p.d))
    {q δ bl H₀ κ : ℝ} {k m : ℕ} (hmk : m ≤ k)
    (hin : ∀ᵐ h ∂i11Law p, Nonempty (I11LedgerInputs p D E Sel K x y h U f
      (((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent4 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert Λ' W).biUnion id)
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent4 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert Λ' W)
      (fun g => i11RawUnit p c R 0 g) bA ⌈κ * (m : ℝ)⌉₊ q δ Cl c₁ Arest bl H₀)) :
    ∀ᵐ h ∂i11Law p, Nonempty (S18LedgerSceneSw (i11Metric D h) (i11Metric E h) K
      ((labels.powersetCard m).filter fun Z =>
        addFun (id h) (Fof Z) ∈ i11FullOutputEvent4 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
          ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert Λ' W)
      q δ k m κ Cl c₁ bl Arest H₀) := by
  filter_upwards [hin, i11_pin_metric_ae p hDpre, hup.2] with h hI hpin hcomp
  obtain ⟨I⟩ := hI
  set fam := (labels.powersetCard m).filter fun Z =>
    addFun (id h) (Fof Z) ∈ i11FullOutputEvent4 p D E Sel f U Z (Fof Z) K x y c R θ bA c₁
      ⌈κ * (m : ℝ)⌉₊ C' δ' AUpη zR radR aD q' Cert Λ' W with hfam
  have hsub : ∀ (inst : DecidableEq Lab) (i : Lab), i ∈ @Finset.biUnion (Finset Lab) Lab inst fam id →
      i ∈ fam.biUnion id := by
    intro inst i hi
    obtain ⟨Z, hZ, hiZ⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨Z, hZ, hiZ⟩
  have hmem : ∀ Z ∈ fam, addFun h (Fof Z) ∈ i11FullOutputEvent p D E Sel f U Z (Fof Z) K x y c
      R θ bA c₁ ⌈κ * (m : ℝ)⌉₊ := fun Z hZ => (Finset.mem_filter.mp hZ).2.1.1.1.1.1
  exact i11_ledgerSceneSw_of_outputEvents p D E Sel hK x y hxy hSelRel h (Real.exp_pos _) hpin
    I.hfin U f Fof (fun g => i11RawUnit p c R 0 g) bA ⌈κ * (m : ℝ)⌉₊ fam
    (fun j hj => I.hUK j (hsub _ j hj))
    (fun j hj j' hj' hjj' => I.hUdisj j (hsub _ j hj) j' (hsub _ j' hj') hjj')
    (fun Z hZ => (hmem Z hZ).2) (fun Z hZ => (hmem Z hZ).1.1)
    I.z I.rad I.m I.Γ (fun i hi => I.hrad i (hsub _ i hi)) (fun i hi => I.hΓ i (hsub _ i hi))
    (fun i hi => I.hshell i (hsub _ i hi)) (fun i hi => I.hposf i (hsub _ i hi))
    (fun i hi => I.hfar i (hsub _ i hi)) (fun i hi => I.hlow i (hsub _ i hi))
    (fun i hi j hj hij => I.hΓdisj i (hsub _ i hi) j (hsub _ j hj) hij)
    I.hq I.hS hCl hc₁ hCc hArest I.hcharge (fun i hi => I.hm i (hsub _ i hi)) I.hM0 I.hcap I.hH₀
    hcomp
    (fun Z hZ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).2.le.trans hmk)
    le_rfl I.hbS I.hhyb

open Classical in
/-- **The ledger field of the record with R-D4** from the a.s. ledger inputs over the counted
outputs' labels (`i11_ledgerScene4_ae`). -/
theorem s18Record5_hgeom (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D) (c : ℝ → ℝ)
    {C : ℝ} (hC : 0 < C) (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hSel : S18RecordSelector p D pt₁ pt₂ Sel)
    {Lab : Type} [DecidableEq Lab] {nc J : ℕ} (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) {c₁ bl Arest H₀ κ B₀ : ℝ} {k : ℕ} (hc₁ : 0 ≤ c₁)
    (hCc : c₁ < C) (hArest : 0 ≤ Arest)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (AUp : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (ε R : ℝ) (hR : 0 < R) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ))
    (hxR : pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R)
    (hyR : pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R) (hxy : pt₁ R e.1 ≠ pt₂ R e.2)
    (b : ℕ × Fin nc × Fin J × ℕ) (m : ℕ) (hmk : m ≤ k)
    (hin : ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ ω U f
        ((((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent4 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
            (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W)).biUnion id)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent4 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
            (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀)) :
    ∀ᵐ ω ∂i11Law p, Nonempty (S18LedgerSceneSw (i11Metric D ω) (i11Metric E ω)
      (cappedConstraint (0 : Space p.d) R)
      (((grid ε R e b).powersetCard m).filter (fun Z =>
        addFun (id ω) (F ε R e b m Z) ∈
          s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ' ε R e b m Z))
      (assemblyQ b) (ε ^ (B₀ + 1)) k m κ C c₁ bl Arest H₀) := by
  have hL := i11_ledgerScene4_ae p hDpre hup hC hc₁ hCc hArest (Sel R e)
    (isCompact_cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ hxy
    (fun g hg => hSel R e hxR hyR g hg) U f (grid ε R e b) (F ε R e b m) c R (θb b) (bA b) C
    (ε ^ (B₀ + 1)) (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ'
    (fun i => (Θ i).base.W) (q := assemblyQ b) (δ := ε ^ (B₀ + 1)) (bl := bl) (H₀ := H₀) (κ := κ)
    (k := k) (m := m) hmk hin
  filter_upwards [hL] with ω hω
  have hfam : ((grid ε R e b).powersetCard m).filter (fun Z =>
        addFun (id ω) (F ε R e b m Z) ∈
          s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ' ε R e b m Z) =
      ((grid ε R e b).powersetCard m).filter (fun Z =>
        addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent4 p D E (Sel R e) f U Z
          (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hxR⟩ ⟨_, hyR⟩ c R (θb b)
          (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W)) := by
    refine Finset.filter_congr fun Z _ => ?_
    unfold s18RecordEvent5
    simp only [hR, hxR, hyR, and_self, ↓reduceDIte]
  rw [hfam]
  exact hω

open Classical in
/-- **R8-F4Final: the record's ledger clause gives the ledger inputs** over the counted outputs'
labels (`s18_hlabL_of_coreWVg` with `labels := fam.biUnion id` and event 4; the cores' `hfamEv` is
read off event 4 ⊆ event 2). -/
theorem s18_hgeomL_of_coreWVg5 (p : Parameters) {D E : Rule p}
    (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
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
    (AUp : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent4 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c)) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        ((((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent4 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W)).biUnion id)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent4 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀) := by
  intro Sel hSel ε hε R hR hdens e he b hb m hm
  filter_upwards [hlabLCV Sel hSel ε hε R hR hdens e he b hb m hm, hgDae,
    hgEae, hup.2] with ω hL hgD hgE hcomp
  obtain ⟨L₀⟩ := hL
  have hev : ∀ Z ∈ ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
      i11FullOutputEvent4 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
        ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
        (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W)),
      addFun ω (F ε R e b m Z) ∈ i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z)
        (cappedConstraint 0 R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b)
        (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1)) :=
    fun Z hZ => (Finset.mem_filter.mp hZ).2.1.1.1.1
  obtain ⟨L⟩ := L₀.toCoreV hgD (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg) hev
  obtain ⟨Ld⟩ := L.data hgD hgE (hcomp ·) (hxy ε hε R hR e he)
    (fun g hg => hSel R e (hpt₁ R hR e.1) (hpt₂ R hR e.2) g hg) hC.le hc₁ hArest
    (Real.rpow_nonneg hε.1.le _) (hθb b) (hc R) hev
  exact Ld.inputs



/-! ## The scene record, the predecessors and the field theorem -/

open Classical in
/-- **R8-F4Final: one complete `S18SceneDataSwAVisGE` for canonical pairs with the output events
`i11FullOutputEvent4`** (§I5): `A := s18RecordEvent5`, `hA` from the span-clause hypothesis and
`hCertM`, `hinv` from `s18Record5_hinv`, the ledger scenes from inputs over the labels
`fam.biUnion id` of the counted outputs. -/
theorem s18_sceneRecordAVisGE_canonical5 (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {C AUp pUp : ℝ} (hC : 0 < C) (_hpUp : 0 < pUp)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (hspanM : S18SpanClauseNullMeas p)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (Good : ℝ → ℝ → Set (Distribution p.d))
    (hGood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂i11Law p, ω ∈ Good ε R)
    (hsurvL : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ Good ε R →
        ∃ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε, ∃ S0 : Finset Lab, S0 ⊆ grid ε R e b ∧
          v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
          Nonempty (S18SurvivorSceneAVisE (i11Metric D ω) (i11Metric E ω)
            (cappedConstraint (0 : Space p.d) R) S0 k r (assemblyQ b)
            (fun Z => ω ∈ s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ' ε R e b
              Z.card Z)))
    (hgeomL : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ ω ∂i11Law p, Nonempty (I11LedgerInputs p D E (Sel R e)
        (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩ ⟨_, hpt₂ R hR e.2⟩ ω U f
        ((((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent4 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W)).biUnion id)
        (((grid ε R e b).powersetCard m).filter fun Z =>
          addFun (id ω) (F ε R e b m Z) ∈ i11FullOutputEvent4 p D E (Sel R e) f U Z
            (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R) ⟨_, hpt₁ R hR e.1⟩
            ⟨_, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
            (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
        (fun g => i11RawUnit p c R 0 g) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b) (ε ^ (B₀ + 1)) C c₁
        Arest bl H₀)) :
    ∃ X : S18SceneDataSwAVisGE (i11Law p) id (i11Metric D) (i11Metric E)
      (fun R h => i11RawUnit p c R 0 h) C AUp pUp, X.Gprof = Gprof ∧ X.σ = σ := by
  obtain ⟨Sel, hSel, hSelm⟩ := exists_s18RecordSelector p hD.1 pt₁ pt₂
  have h8C : 0 < 8 * C := by positivity
  have hηε : ∀ ε ∈ Ioo 0 εMax₀, s18RecEta B₀ C ε = ε ^ (B₀ + 1) / (8 * C) := fun ε hε =>
    max_eq_left (div_pos (Real.rpow_pos_of_pos hε.1 _) h8C).le
  have hW : ∀ (Wm : ℝ → Finset (Fin p.d → ℚ)),
      (∀ δ ∈ Ioo 0 δ₀, ((Wm δ).card : ℝ) ≤ Cm * δ ^ (-K₀)) →
      ∀ δ ∈ Ioo 0 (8 * C * δ₀), ((s18RecW Wm C δ).card : ℝ) ≤ Cm * (8 * C) ^ K₀ * δ ^ (-K₀) := by
    intro Wm hWm δ hδ
    have hδ' : δ / (8 * C) ∈ Ioo 0 δ₀ :=
      ⟨div_pos hδ.1 h8C, by rw [div_lt_iff₀ h8C]; linarith [hδ.2]⟩
    have e : (δ / (8 * C)) ^ (-K₀) = (8 * C) ^ K₀ * δ ^ (-K₀) := by
      rw [Real.div_rpow hδ.1.le h8C.le, Real.rpow_neg h8C.le, div_inv_eq_mul, mul_comm]
    calc ((s18RecW Wm C δ).card : ℝ) ≤ Cm * (δ / (8 * C)) ^ (-K₀) := hWm _ hδ'
      _ = Cm * (8 * C) ^ K₀ * δ ^ (-K₀) := by rw [e]; ring
  have hδacc : ∀ ε ∈ Ioo 0 εMax₀, 0 < ε ^ (B₀ + 1) ∧ ε ^ (B₀ + 1) ≤ C * AUp ∧
      4 * C * s18RecEta B₀ C ε ≤ ε ^ (B₀ + 1) / 2 := by
    intro ε hε
    refine ⟨Real.rpow_pos_of_pos hε.1 _, (hεsmall ε hε).2, ?_⟩
    rw [hηε ε hε]
    apply le_of_eq
    field_simp
    ring
  exact ⟨{
    G₁ := Fin p.d → ℚ
    G₂ := Fin p.d → ℚ
    Lab := Lab
    W₁ := s18RecW Wm₁ C
    W₂ := s18RecW Wm₂ C
    pt₁ := pt₁
    pt₂ := pt₂
    U₁ := U₁
    U₂ := U₂
    hU₁ := hU₁
    hU₂ := hU₂
    Cm := Cm * (8 * C) ^ K₀
    K₀ := K₀
    δ₀ := 8 * C * δ₀
    B₀ := B₀
    hCm := mul_nonneg hCm (Real.rpow_nonneg h8C.le _)
    hδ₀ := mul_pos h8C hδ₀
    hB₀ := hB₀
    hW₁ := hW Wm₁ hWm₁
    hW₂ := hW Wm₂ hWm₂
    δacc := fun ε => ε ^ (B₀ + 1)
    η := s18RecEta B₀ C
    hη := fun ε => le_max_right _ _
    εMax₀ := εMax₀
    hεMax₀ := hεMax₀
    hδacc := hδacc
    κF := Fin 5
    Fk := Finset.univ
    badk := s18RecBadG p D E c C AUp B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good
    ζ := s18RecZeta pUp
    hbadk := s18RecBadG_le p c hC hup pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ hacc₁ hacc₂
      (fun ε hε => (hεsmall ε hε).1) badL hbadL Good hGood
    hζ := s18RecZeta_sum pUp
    hgood := fun ε _ R _ ω hω => by
      obtain ⟨h0, h1, h2, -, -⟩ := s18RecBadG_good p c pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good ε R ω hω
      exact ⟨h0, h1, h2⟩
    nc := nc
    J := J
    θ₀ := θ₀
    hθ₀ := hθ₀
    grid := grid
    H := H
    hH := hH
    hgrid := hgrid
    A := s18RecordEvent5 p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ AUp zR radR aD Θ Λ'
    hA := s18Record5_hA p hD.1 hE.1 hspanM hD hDpre Sel hSelm pt₁ pt₂ f hf U hUo hUb F c θb bA c₁ κ C B₀ AUp
      zR radR aD Θ hCertM Λ'
    F := F
    M := M
    hF := hF
    hinv := s18Record5_hinv p hDpre hEpre Sel pt₁ pt₂ f U F c θb bA hθb c₁ κ C B₀ AUp zR radR hradR
      aD Θ Λ'
    Gprof := Gprof
    σ := σ
    r := r
    k := k
    hk := hk
    θ := θ
    v₀ := v₀
    α := α
    κ := κ
    hθ := hθ
    hv₀ := hv₀
    hv₀1 := hv₀1
    hα0 := hα0
    hα1 := hα1
    hκ := hκ
    hγ := hγ
    hdecay := hdecay
    hrk := hrk
    hsurvScene := fun ε hε R hR hdens ω hω hωU => by
      obtain ⟨-, -, -, h3, h4⟩ := s18RecBadG_good p c pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good ε R ω hωU
      exact hsurvL Sel hSel ε hε R hR hdens ω hω h3 h4
    H₀ := H₀
    Cl := C
    c₁ := c₁
    bl := bl
    Arest := Arest
    hCc := hCc
    hbl := hbl
    hgeomScene := fun ε hε R hR hdens e he b hb m hm =>
      s18Record5_hgeom p hDpre c hC hup Sel pt₁ pt₂ hSel f U F θb bA hc₁ hCc hArest grid AUp zR radR aD Θ Λ' ε R hR e
        (hpt₁ R hR e.1) (hpt₂ R hR e.2) (hxy ε hε R hR e he) b m (Finset.mem_Icc.mp hm).2
        (hgeomL Sel hSel ε hε R hR hdens e he b hb m hm) }, rfl, rfl⟩

open Classical in
/-- **R8-F4Final: IF-11's predecessors at one threshold `b₂`** from the record's two clauses with
R-D4 (`hlabCR` with the four conjuncts, `hlabLCV` over the counted outputs' labels in event 4). -/
theorem i11_suppressionPredecessors_of_coresFLSgPdC5 (p : Parameters)
    {D E : Rule p} (hgDae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p D)
    (hgEae : ∀ᵐ h ∂i11Law p, h ∈ s18GoodField p E)
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (hc : ∀ r, 0 ≤ c r) {C AUp pUp ARev pRev : ℝ} (hCdef : C = i11Upper p D E)
    (hAUp : 0 < AUp) (hpUp : 0 < pUp)
    -- Corollary 13.9 for `(D, E)`
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hlow : LowerConst (i11Law p) (i11Metric D) (i11Metric E) c₀)
    (hup₀ : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C₀)
    (hnd : ¬ ∀ᵐ h ∂i11Law p, ∀ x y, i11Metric D h (x, y) = 0 ∨ i11Metric D h (x, y) = ⊤)
    -- SV-18.3: menus at the two collars, at every mesh `δ < δ₀`
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (U₁ U₂ : ℝ → Set (Space p.d)) (hU₁ : ∀ R, U₁ R ⊆ cappedConstraint (0 : Space p.d) R)
    (hU₂ : ∀ R, U₂ R ⊆ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) {Cm K₀ δ₀ B₀ : ℝ} (hCm : 0 ≤ Cm) (hδ₀ : 0 < δ₀)
    (hB₀ : 0 ≤ B₀)
    (hWm₁ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₁ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hWm₂ : ∀ δ ∈ Ioo 0 δ₀, ((Wm₂ δ).card : ℝ) ≤ Cm * δ ^ (-K₀))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → S08GeodesicContact (i11Metric D ω) R (AUp * i11RawUnit p c R 0 ω) x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    -- the label universe: bins, grids, profiles, activity regions
    (Lab : Type) [DecidableEq Lab] (nc J : ℕ) {θ₀ H : ℝ} (hθ₀ : 0 ≤ θ₀) (hH : 1 ≤ H)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d))
    (hUo : ∀ j, IsOpen (U j)) (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) {M : ℝ} (hF : ∀ ε R e b m Z, IsCMBounded (F ε R e b m Z) M)
    -- counting constants (SV-18.22, `exists_assembly_constants`)
    (Gprof : Set ℤ) (σ : ℤ) (r k : ℕ) (hk : 1 ≤ k) {θ v₀ α κ : ℝ} (hθ : θ < 3 / 4)
    (hv₀ : 0 < v₀) (hv₀1 : v₀ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 ≤ κ)
    (hγ : 0 ≤ α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : 0 < (α * κ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) - 2 * K₀ * (B₀ + 1))
    (hrk : ∀ m ∈ Finset.Icc r k, ⌈κ * (m : ℝ)⌉₊ ≤ m)
    -- event and ledger constants
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (hθb : ∀ b, 0 ≤ θb b)
    {c₁ bl Arest H₀ : ℝ} (hc₁ : 0 ≤ c₁) (hCc : c₁ < C) (hbl : 0 < bl) (hArest : 0 ≤ Arest)
    -- smallness of `ε`
    {εMax₀ : ℝ} (hεMax₀ : 0 < εMax₀)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀ ∧ ε ^ (B₀ + 1) ≤ C * AUp)
    (hgrid : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ((grid ε R e b).card : ℝ) ≤ H * ε ^ (-2 * (p.d : ℝ)))
    (hxy : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)), pt₁ R e.1 ≠ pt₂ R e.2)
    -- §I's data and the one named hypothesis
    (hspanM : S18SpanClauseNullMeas p)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (hradR : ∀ i, 0 < radR i) (aD : ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hCertM : ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p))
    (hsuppR : ∀ i, tsupport (f i) ⊆ Metric.ball (zR i) (radR i))
    -- the label system: its failure event, the survivor side's a.s. set, and its two clauses
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (hlabCR : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          -- R8 repair 1: the span clause of event 4 at the survivor's outputs (O11's conclusion)
          ∧ (∀ Z ⊆ L.S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W)))
    (hlabLCV : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent4 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) Λ' (fun i => (Θ i).base.W))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c))
    (b₂ : ℝ)
    (htransport : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
        (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, j + σ ∈ Gprof) :
    ∃ ι β L : Type, S18SuppressionPredecessors ι β L (i11Law p) id
      (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h)
      (i11Upper p D E) AUp pUp ARev pRev b₂ := by
  subst hCdef
  obtain ⟨hcpos, hcC, hae, -, -⟩ := exists_optimal_comparison_constants hc₀ hlow hup₀ hnd
  have hCpos : 0 < i11Upper p D E := lt_of_lt_of_le hcpos hcC
  have hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) (i11Upper p D E) :=
    ⟨hcpos.le.trans hcC, hae.mono fun ω h x y => (h x y).2⟩
  have hAUp' := hAUp
  obtain ⟨X, hG, hσ⟩ := s18_sceneRecordAVisGE_canonical5 p hD hDpre hE hEpre c hCpos hpUp hup pt₁ pt₂
    hpt₁ hpt₂ U₁ U₂ hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁ hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U
    hUo hUb F hF Gprof σ r k hk hθ hv₀ hv₀1 hα0 hα1 hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest
    hεMax₀ hεsmall hgrid hxy hspanM zR radR hradR aD Θ Λ' hCertM badL hbadL
    (fun _ _ => s18GoodSet p D E (i11Upper p D E))
    (fun _ _ _ _ => s18GoodSet_ae_of_good p hgDae hgEae hup)
    (s18_hsurvL_of_coreRWSPdC5 p c hc hCpos pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f hf U F Gprof r
      k θ v₀ κ θb bA c₁ εMax₀ badL hxy AUp zR radR hsuppR aD Θ Λ' hlabCR)
    (s18_hgeomL_of_coreWVg5 p hgDae hgEae c hc hCpos hup pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ B₀ nc J θ₀ grid f U
      F Gprof r k θ κ θb bA hθb hc₁ hArest εMax₀ hxy AUp zR radR aD Θ Λ' hlabLCV)
  exact ⟨X.G₁ × X.G₂, ℕ × Fin X.nc × Fin X.J × ℕ, Finset X.Lab,
    X.predecessors (i11_two_le_dim p) (i11_isNormalizedLGF_id p) measurable_id
      (fun R h => mul_nonneg (hc R) (Real.exp_pos _).le) hCpos hAUp'
      (by rw [hG, hσ]; exact htransport)⟩

open Classical in
/-- **R8-F4Final: the field `pairPredecessors` from the C5 record** — the binders of
`s18_asm5PairPredecessorField_of_pathMenusPdC4` with `hdata` producing `S18PairPredecessorDataRPdC5`,
the crossing measurability discharged (`s18ShiftedCrossingNullMeas_holds`), and the one named
hypothesis `hspanM : S18SpanClauseNullMeas p` (null-measurability of event 4's span clause). -/
theorem s18_asm5PairPredecessorField_of_pathMenusPdC5 (p : Parameters)
    (hspanM : S18SpanClauseNullMeas p)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRPdC5 p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S01.ASM5PairPredecessorField p := by
  intro D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  obtain ⟨c₀, C₀, hc₀, hlow, hup₀, hnd⟩ := hcor D E hD hDpre hE hEpre
  obtain ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, X⟩ :=
    hdata D E hD hDpre hE hEpre c hc hprof p₀ A₀ hp₀ hA₀
  have hAUp : 0 < AUp := hA₀.trans_le h1
  obtain ⟨nrm₁, nrm₂, Bn, hBn, hBn₁, hBn₂, hin₁, hin₂⟩ :=
    hmenu D E hD hDpre hE hEpre c hc hprof AUp hAUp
  obtain ⟨Wm₁, Wm₂, Cm, K₀, δ₀, hM⟩ :=
    s18_recordMenus_of_geoMesh p D c AUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) nrm₁ nrm₂ hBn
      hBn₁ hBn₂ hin₁ hin₂ h2
  refine ⟨AUp, pUp, ARev, pRev, h1, h2, h3, h4, h5, h6, ?_⟩
  intro b₂ hb1 hb2 hb3
  obtain ⟨C, hCdef, hpt₁, hpt₂, hU₁, hU₂, B₀, hB₀, Lab, nc, J, θ₀, H, hθ₀, hH, grid, f, hf, U, hUo, hUb, F, M, hF, σ, r, k, hk, θ, v₀, α, κ, hθ, hv₀, hv₀1, hα0, hα1, hκ, hγ, hdecay, hrk, θb, bA, hθb, c₁, bl, Arest, H₀, hc₁, hCc, hbl, hArest, εMax₀, hεMax₀, hεsmall, hgrid, hxy, zR, radR, hradR, hsuppR, K, Θ, hΘ, hCertM, aD, haD, haDK, -, -, -,
    Work, G, Lcap, ρ, Ex, hbadW, hEx, hlabCR, hlabLCV⟩ :=
    X Wm₁ Wm₂ Cm K₀ δ₀ hM b₂ hb1 hb2 hb3
  obtain ⟨hCm, hδ₀, hWm₁, hWm₂, hacc₁, hacc₂⟩ := hM
  have hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real
      (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 := by
    intro ε hε R hR
    have h1 := hbadW ε hε R hR
    have h2 := hEx ε hε R hR
    calc (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R)
        ≤ (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) +
            (i11Law p).real (Ex ε R) := measureReal_union_le _ _
      _ ≤ pUp / 24 := by linarith
  exact
    i11_suppressionPredecessors_of_coresFLSgPdC5 p (s18GoodField_ae_of_balls p hB hD hDpre)
      (s18GoodField_ae_of_balls p hB hE hEpre) hD hDpre hE hEpre c hc hCdef hAUp h2 hc₀ hlow
      hup₀ hnd (pt₁ D c) (pt₂ D c) hpt₁ hpt₂ (U₁ D c) (U₂ D c) hU₁ hU₂ Wm₁ Wm₂ hCm hδ₀ hB₀ hWm₁
      hWm₂ hacc₁ hacc₂ Lab nc J hθ₀ hH grid f hf U hUo hUb F hF (t18pdaProfLevels p D E c ARev pRev σ) σ r k hk hθ hv₀ hv₀1 hα0 hα1
      hκ hγ hdecay hrk θb bA hθb hc₁ hCc hbl hArest hεMax₀ hεsmall hgrid hxy
      hspanM zR radR hradR aD Θ K.Λ' hCertM hsuppR
      (fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) hbadL
      hlabCR hlabLCV b₂ (t18pda_htransport p D E c ARev pRev σ b₂ hb1 hb2 hb3)



/-! ## Bridges from the C4 results -/

open Classical in
/-- Bridge (L3-Span finding A): a locally good shell count dominates the `univ`-buffer one, so the
C4 shell failure event lies in the C5 one (`t18sdShellGood_pdc3a`). -/
theorem t18ExShell_subset_shellL (p : Parameters) (D : Rule p) (C b r₀ lam : ℝ) (n₁ n₂ N₁ N₂ : ℕ)
    (R : ℝ) : t18ExShell p D C b r₀ n₁ n₂ N₁ N₂ R ⊆ t18ExShellL p D C b r₀ lam n₁ n₂ N₁ N₂ R := by
  intro h hh hL
  apply hh
  intro w hw1 hw2
  obtain ⟨h1, h2⟩ := hL w hw1 hw2
  have hmono : ∀ N : ℕ, ((Finset.range N).filter (fun k =>
      t18sdShellGood (D h).toExtMetric (cappedConstraint 0 R) C b r₀ lam w k)).card ≤
      ((Finset.range N).filter (fun k =>
      t18pdc3aShellGood (D h).toExtMetric (cappedConstraint 0 R) C b r₀ w k)).card := by
    intro N
    refine Finset.card_le_card fun k hk => ?_
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, t18sdShellGood_pdc3a hk.2⟩
  exact ⟨h1.trans (hmono N₁), h2.trans (hmono N₂)⟩

/-- Bridge: the C4 common event `t18ExR4` lies in the C5 common event `t18ExR5` (same constants),
so every C4 result proved for `ω ∉ badL ∪ t18ExR4 …` holds for `ω ∉ badL ∪ t18ExR5 …`. -/
theorem t18ExR4_subset_t18ExR5 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (ℓ C b r₀ lam : ℝ)
    (n₁ n₂ N₁ N₂ : ℕ) (εc Ychain : ℝ) (N : ℕ) (B₀ ε R : ℝ) :
    t18ExR4 p D c ℓ C b r₀ n₁ n₂ N₁ N₂ B₀ ε R ⊆
      t18ExR5 p D c ℓ C b r₀ lam n₁ n₂ N₁ N₂ εc Ychain N B₀ ε R := by
  intro h hh
  rcases hh with (hm | hs) | hlo
  · exact Or.inl (Or.inl (Or.inl hm))
  · exact Or.inl (Or.inl (Or.inr (t18ExShell_subset_shellL p D C b r₀ lam n₁ n₂ N₁ N₂ R hs)))
  · exact Or.inr hlo

open Classical in
/-- **Bridge for `hlabCR`** (F4-Link's C4 clause → the C5 clause): the C4 form with its four
conjuncts (proved by F4-Link in D3c's instantiation, `t18pdc3c_hlabCR_of_buildC4`), together with the
span clause at the survivor's outputs for every core it returns (O11), gives the C5 form. -/
theorem s18_hlabCR5_of_hlabCR4 (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) {C : ℝ}
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (B₀ : ℝ) {Lab : Type} [DecidableEq Lab] (nc J : ℕ)
    (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab)
    (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ))
    (Gprof : Set ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ : ℝ)
    (εMax₀ : ℝ) (badL : ℝ → ℝ → Set (Distribution p.d)) (AUp : ℝ) (zR : Lab → Space p.d)
    (radR : Lab → ℝ) (aD : ℝ) (Θ : Lab → T18PDc3bArmData p.d) (Λ' : ℝ)
    (hlabCR4 : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep)
    (hspan : ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, ∀ ω, ω ∉ badL ε R →
      ∀ e b (L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1))),
        L.S0 ⊆ grid ε R e b → (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i) →
        (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i) →
        ∀ Z ⊆ L.S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
          (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
          ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W)) :
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R, S18ScaleDensityAt θ Gprof ε R →
      ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
          (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
          (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
        ω ∉ badL ε R → ω ∈ s18GoodSet p D E C →
        ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
        (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
        ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
          (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
            (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
            ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
        ∃ b ∈ assemblyBins nc J B₀ θ₀ ε,
        ∃ L : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f (Sel R e)
            ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
            (fun Z => F ε R e b Z.card Z) c (θb b) U (bA b) c₁ κ C (ε ^ (B₀ + 1)),
          L.S0 ⊆ grid ε R e b ∧ v₀ / (Real.log ε⁻¹) ^ 2 ≤ (L.S0.card : ℝ) * assemblyQ b
          ∧ (∀ i ∈ L.S0, L.z i = zR i ∧ L.rad i = radR i)
          ∧ (∀ i ∈ L.S0, ω ∈ t18Cert D E zR radR Θ i)
          ∧ aD ≤ L.a
          ∧ (2 + L.gm) * L.radM ≤ L.Hsep
          ∧ (∀ Z ⊆ L.S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
              (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
              ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R zR radR Λ' (assemblyQ b) (fun i => (Θ i).base.W)) := by
  intro Sel hSel ε hε R hR hdens ω hω hbad hgood e he hcap hnm
  obtain ⟨b, hb, L, h1, h2, h3, h4, h5, h6⟩ :=
    hlabCR4 Sel hSel ε hε R hR hdens ω hω hbad hgood e he hcap hnm
  exact ⟨b, hb, L, h1, h2, h3, h4, h5, h6, hspan Sel hSel ε hε R hR ω hbad e b L h1 h3 h4⟩

/-! ## §C probes on the C5 record and event 4 (R8-F4Final) -/

/-- Probe (dropped datum, unit at `g` versus `g − F` and `ω`): a Euclidean `hsuppR` makes every
profile vanish on the recentring sphere `Metric.sphere (zR i) (radR i)` of its own label, which is
what `sphereAvg_addFun_eq_of_vanish` needs (the cubical form of C4 does not give this: the
Euclidean sphere of radius `r` meets the cubical ball of radius `r`). -/
theorem t18c5_profile_vanish_sphere {d : ℕ} {f : Space d → ℝ} {z : Space d} {r : ℝ}
    (h : tsupport f ⊆ Metric.ball z r) : ∀ w ∈ Metric.sphere z r, f w = 0 := by
  intro w hw
  by_contra hne
  have h1 := h (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [Metric.mem_ball] at h1
  rw [Metric.mem_sphere] at hw
  linarith

/-- Probe (degenerate instance): the span event speaks about the labels of `Z` only; for `Z = ∅`
it is everything. -/
theorem i11SpanEvent_empty (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Λ' q : ℝ) (W : Lab → Set (Space p.d)) :
    i11SpanEvent p D Sel (∅ : Finset Lab) F K x y c R zR radR Λ' q W = univ := by
  ext g
  simp only [i11SpanEvent, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, mem_ofPred_eq,
    mem_univ]

/-- Probe (degenerate instance, non-interleaving): for a single label the non-interleaving clause is
vacuous, so on singletons the span event is the span and unit-bin clauses. -/
theorem i11SpanEvent_singleton_nonint (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} (F : C(Space p.d, ℝ))
    (K : Set (Space p.d)) (x y : K) (W : Lab → Set (Space p.d)) (i : Lab) (g : Distribution p.d) :
    ∀ i' ∈ ({i} : Finset Lab), i ≠ i' → ∀ τ₁ τ₂ τ₃ : ℝ,
      τ₁ ∈ Icc 0 (s18CommonLength D K x y (addFun g (-F))) →
      τ₃ ∈ Icc 0 (s18CommonLength D K x y (addFun g (-F))) →
      τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₁ ∈ closure (W i) →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₂ ∈ closure (W i') →
      s18CommonUnitPath D Sel K x y (addFun g (-F)) τ₃ ∈ closure (W i) → False := by
  intro i' hi' hne
  exact absurd (Finset.mem_singleton.mp hi').symm hne

/-- Probe (singular point / degenerate unit): when the label unit vanishes (`c (radR i) = 0`, allowed
by `I11RescalingProfile` only at degenerate radii) the span clause forces the path to visit
`closure (W i)` at most at one time, and the unit-bin clause holds trivially; when the macro unit
vanishes while the label unit is positive, the unit-bin clause fails, so the span event is empty for
`Z ∋ i` (a clause that is never vacuous-true by accident). -/
theorem i11SpanEvent_unitBin_fails (p : Parameters) (D : Rule p)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {Lab : Type} (Z : Finset Lab)
    (F : C(Space p.d, ℝ)) (K : Set (Space p.d)) (x y : K) (c : ℝ → ℝ) (R : ℝ)
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Λ' q : ℝ) (W : Lab → Set (Space p.d))
    (g : Distribution p.d) (i : Lab) (hi : i ∈ Z) (h0 : i11RawUnit p c R 0 g = 0)
    (hpos : 0 < i11RawUnit p c (radR i) (zR i) g) :
    g ∉ i11SpanEvent p D Sel Z F K x y c R zR radR Λ' q W := by
  intro hg
  have := (hg i hi).2.2
  rw [h0, mul_zero] at this
  linarith

/-- Probe (redundancy, addendum (vi)): the record's open-shell clause `hptS` implies `hpt₁/hpt₂`
(the menu points lie in the capped constraint). -/
theorem t18c5_ptS_capped {d : ℕ} {R : ℝ} {x : Space d}
    (h : R / 4 < cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) < 4 * R) :
    x ∈ cappedConstraint (0 : Space d) R :=
  ⟨h.1.le, h.2.le⟩

/-- Probe (degenerate instance, addendum (iii)): the repaired label constants (`b_f < 1/2`) are
satisfiable. -/
def t18c5Consts_example : T18C5Consts where
  a_f := 1 / 16
  b_f := 3 / 8
  ρc := 1 / 8
  Hm := 1
  αm := 1
  βm := 1
  ℓm := 1
  ℓp := 1
  a' := 1
  b' := 1
  A' := 2
  rI := 1
  rG := 1
  Λ' := 1
  wm := 2
  h_af := by norm_num
  h_band := by norm_num
  h_mod := by norm_num
  h_clk := by norm_num
  h_thr := by norm_num
  h_span := by norm_num
  h_wm := le_rfl

/-- Probe (addendum (iv), consistency with `Admissible`): the exterior of the label's `wm`-ball,
which the contract's `hother` puts inside every other working region, is open (as `Admissible.hother`
requires of `other`), so `other n j :=` the exterior is an admissible choice. -/
theorem t18c5_exterior_isOpen {d : ℕ} (z : Space d) (s : ℝ) :
    IsOpen {w : Space d | s < cubicalRadius (w - z)} :=
  isOpen_lt continuous_const (continuous_cubicalRadius.comp (continuous_id.sub continuous_const))

/-- Probe (addendum (ii), satisfiable): a label whose Euclidean ball misses the macro sphere
`∂B(0, R)` (`r_i ≤ |R − ‖z_i‖|`) satisfies the record's `hvanR` under the Euclidean `hsuppR`; the
grid may drop the labels whose ball meets the sphere. -/
theorem t18c5_hvanR_of_far {d : ℕ} {f : Space d → ℝ} {z : Space d} {r R : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport f ⊆ Metric.ball z r) (hfar : r ≤ |R - ‖z‖|) :
    ∀ u : Space d, ‖u‖ = 1 → f ((0 : Space d) + R • u) = 0 := by
  intro u hu
  by_contra hne
  have h1 := hsupp (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [Metric.mem_ball, dist_eq_norm, zero_add] at h1
  have h2 : |R - ‖z‖| ≤ ‖R • u - z‖ := by
    have h3 : ‖R • u‖ = R := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hR]
    have := abs_norm_sub_norm_le (R • u) z
    rwa [h3] at this
  linarith

/-- Probe (vacuity by trivial data): the windows of the span clause are the certificates' working
regions `(Θ i).base.W`; under the C5 contract they contain the support of the label's profile, so a
label with a nonzero profile has a nonempty window (`W := ∅` is not available). -/
theorem t18c5_window_nonempty {d : ℕ} {ξ : ℝ} {c : ℝ → ℝ} {K : T18C5Consts}
    {θ : T18PDc3bArmData d} {z : Space d} {r : ℝ} {fL : Space d → ℝ} {UL : Set (Space d)}
    {c₁ : ℝ} (hctr : T18C5Ctr ξ c K θ z r fL UL c₁) {w : Space d} (hw : fL w ≠ 0) :
    θ.base.W.Nonempty :=
  ⟨w, (hctr.hsupp (subset_tsupport _ (Function.mem_support.mpr hw))).1⟩

/-- Probe (quantifier order / dropped datum, ledger side): with a nonnegative bound the ledger's
`hspanB` at the base field is exactly event 4's clause at the output (`t18c5_hspanB_of_event4`), and
`hAΛ` with `W₀ := 1`, `Λw i := Λ' u`, `A i := A' u` is `2 Λ' ≤ A'` for `u ≥ 0`, `Λ' ≥ 0`. -/
theorem t18c5_hAΛ (K : T18C5Consts) {u : ℝ} (hu : 0 ≤ u) (hΛ : 0 ≤ K.Λ') :
    1 * (K.Λ' * u) ≤ K.A' * u := by
  have := K.h_span
  nlinarith

end

end PositiveQMetric

end

#print axioms PositiveQMetric.s18UnitLen
#print axioms PositiveQMetric.s18UnitPath
#print axioms PositiveQMetric.i11SpanEvent
#print axioms PositiveQMetric.i11SpanEvent_capped
#print axioms PositiveQMetric.i11FullOutputEvent4
#print axioms PositiveQMetric.i11FullOutputEvent4_subset3
#print axioms PositiveQMetric.i11FullOutputEvent4_subset2
#print axioms PositiveQMetric.t18c5_hspanB_of_event4
#print axioms PositiveQMetric.i11SpanEvent_addConst_iff
#print axioms PositiveQMetric.t18c5_cubical_of_ball
#print axioms PositiveQMetric.S18SpanClauseNullMeas
#print axioms PositiveQMetric.s18RecordEvent5
#print axioms PositiveQMetric.s18Record5_hA
#print axioms PositiveQMetric.s18Record5_hinv
#print axioms PositiveQMetric.S18PairPredecessorDataRPdC5
#print axioms PositiveQMetric.s18_hsurvL_of_coreRWSPdC5
#print axioms PositiveQMetric.i11_ledgerScene4_ae
#print axioms PositiveQMetric.s18Record5_hgeom
#print axioms PositiveQMetric.s18_hgeomL_of_coreWVg5
#print axioms PositiveQMetric.s18_sceneRecordAVisGE_canonical5
#print axioms PositiveQMetric.i11_suppressionPredecessors_of_coresFLSgPdC5
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_pathMenusPdC5
#print axioms PositiveQMetric.t18ExShell_subset_shellL
#print axioms PositiveQMetric.t18ExR4_subset_t18ExR5
#print axioms PositiveQMetric.s18_hlabCR5_of_hlabCR4
#print axioms PositiveQMetric.t18c5_profile_vanish_sphere
#print axioms PositiveQMetric.i11SpanEvent_empty
#print axioms PositiveQMetric.i11SpanEvent_singleton_nonint
#print axioms PositiveQMetric.i11SpanEvent_unitBin_fails
#print axioms PositiveQMetric.t18c5_ptS_capped
#print axioms PositiveQMetric.t18c5_window_nonempty
#print axioms PositiveQMetric.t18c5Consts_example
#print axioms PositiveQMetric.t18c5_exterior_isOpen
#print axioms PositiveQMetric.t18c5_hvanR_of_far
#print axioms PositiveQMetric.t18c5_hAΛ
