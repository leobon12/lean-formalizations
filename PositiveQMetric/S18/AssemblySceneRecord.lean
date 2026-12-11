import PositiveQMetric.S18.AssemblyNesting
import PositiveQMetric.S18.AssemblyCanonicalScenesSw

/-!
# One complete scene-data record (`S18SceneDataSw`) for canonical pairs

`s18_sceneRecord_canonical` builds the whole record `S18SceneDataSw` that
`s18_prop_13_31_canonical_of_scenes_sw` and `i11_suppressionPredecessors_of_scenes_sw` consume, for
canonical `PreStrong` rules under the pinned law. Every field is constructed here except the
per-realization data of the two scenes, which enter through two clauses stated for **every**
selector of constrained geodesics:

* **menus** (SV-18.3): two menu families `Wm₁, Wm₂` at mesh `δ` with `|Wm δ| ≤ Cm δ^{-K₀}` and access
  cost `δ·s` outside probability `≤ pUp/24` (what `exists_uniform_contact_menus` gives from §10's
  `S18UniformCoreAttachmentInput`). The record uses them at mesh `ε^{B₀+1}/(8C)`
  (`s18RecW`, `s18RecEta`). Then the near-maximal accuracy is `δacc = ε^{B₀+1}`, the same
  `δ = ε^{B₀+1}` as the ledger's lower bound. With the mesh `ε^{B₀+1}` the accuracy would have to be
  `≥ 8C ε^{B₀+1}` and could not serve the ledger (see the report's FLAW note).
* **failure events** (five, budgets `0, pUp/24, pUp/24, pUp/24, 0`, sum `pUp/8`):
  - the comparison `E ≤ C D` (a.s. by the upper constant, Corollary 13.9);
  - the two menu access events;
  - the label system's failure event `badL` (Lemma 2.9 cover, 13.13/13.14, working events);
  - the complement of the survivor side's a.s. set `Good`, which holds the pinned scalings, Weyl
    identities and metric continuity used pointwise.
* **output events**: `s18RecordEvent`, i.e. `i11FullOutputEvent2` at the constrained geodesics of
  one A.8 selector per `(R, e)` (`s18_exists_constrained_selector`). Their `hA` comes from
  `i11_fullOutputEvent2_hA` and their `hinv` from `i11_fullOutputEvent2_hinv`.
* **ledger scenes**: from `i11_ledgerScene2_ae` and the a.s. ledger inputs `I11LedgerInputs`.
* **survivor scenes**: from the survivor clause.
* constants, bins, grids, profiles: as given.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- The capped constraint is compact. -/
theorem isCompact_cappedConstraint {d : ℕ} (z : Space d) (r : ℝ) :
    IsCompact (cappedConstraint z r) := by
  have hc : Continuous fun x : Space d => cubicalRadius (x - z) := by
    unfold cubicalRadius
    fun_prop
  have hcl : IsClosed (cappedConstraint z r) :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_iff_subset_closedBall z).mpr ⟨Real.sqrt d * (4 * r), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc ‖x - z‖ ≤ Real.sqrt d * cubicalRadius (x - z) := norm_le_sqrt_mul_cubicalRadius _
    _ ≤ Real.sqrt d * (4 * r) := mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg _)

/-- The record's menus at mesh `δ`: the menu family at mesh `δ/(8C)`. -/
def s18RecW {d : ℕ} (Wm : ℝ → Finset (Fin d → ℚ)) (C δ : ℝ) : Finset (Fin d → ℚ) :=
  Wm (δ / (8 * C))

/-- The record's access-cost coefficient `ε^{B₀+1}/(8C)` (made nonnegative for all `ε`). -/
def s18RecEta (B₀ C ε : ℝ) : ℝ := max (ε ^ (B₀ + 1) / (8 * C)) 0

/-- **Selector property** of the record: for every radius and menu pair with endpoints in the
constraint, `Sel R e` chooses a constrained constant-speed geodesic whenever one exists. -/
def S18RecordSelector (p : Parameters) (D : Rule p) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d)) :
    Prop :=
  ∀ (R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ))
    (hx : pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R)
    (hy : pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R) (g : Distribution p.d),
    (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel D (pt₁ R e.1) (pt₂ R e.2)
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) ⟨_, hx⟩ ⟨_, hy⟩)) →
      (g, Sel R e g) ∈ S18ConstrainedGeodesicRel D (pt₁ R e.1) (pt₂ R e.2)
        (cappedConstraint (0 : Space p.d) R)
        (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) ⟨_, hx⟩ ⟨_, hy⟩)

open Classical in
/-- **The record's output events**: `i11FullOutputEvent2` at radius `R > 0` for the menu pair
`e`, the summed profile `F ε R e b m Z`, drop threshold `θ b`, activity threshold `bA b`,
activity count `⌈κ m⌉` and near-maximal accuracy `ε^{B₀+1}`; empty otherwise. -/
noncomputable def s18RecordEvent (p : Parameters) (D E : Rule p)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab B : Type*} (f : Lab → Space p.d → ℝ)
    (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → B → ℕ → Finset Lab → C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : B → ℝ) (c₁ κ C B₀ : ℝ) (ε R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ))
    (b : B) (m : ℕ) (Z : Finset Lab) : Set (Distribution p.d) :=
  if h : 0 < R ∧ pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R ∧
      pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R then
    i11FullOutputEvent2 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint (0 : Space p.d) R)
      ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ c R (θb b) (bA b) c₁ ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
  else ∅

/-- An A.8 selector with the record's selector property, null-measurable for every finite law. -/
theorem exists_s18RecordSelector (p : Parameters) {D : Rule p} (hD : BorelRule D)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) :
    letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
    ∃ Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d),
      S18RecordSelector p D pt₁ pt₂ Sel ∧
      ∀ R e, ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable (Sel R e) μ := by
  letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
  classical
  have hex : ∀ (R : ℝ) (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)),
      ∃ S : Distribution p.d → C(unitInterval, Space p.d),
        (∀ (hx : pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R)
          (hy : pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R) (g : Distribution p.d),
          (∃ P', (g, P') ∈ S18ConstrainedGeodesicRel D (pt₁ R e.1) (pt₂ R e.2)
              (cappedConstraint (0 : Space p.d) R)
              (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) ⟨_, hx⟩ ⟨_, hy⟩)) →
            (g, S g) ∈ S18ConstrainedGeodesicRel D (pt₁ R e.1) (pt₂ R e.2)
              (cappedConstraint (0 : Space p.d) R)
              (s18ConstrainedSpeed D (cappedConstraint (0 : Space p.d) R) ⟨_, hx⟩ ⟨_, hy⟩)) ∧
        ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable S μ := by
    intro R e
    by_cases h : pt₁ R e.1 ∈ cappedConstraint (0 : Space p.d) R ∧
      pt₂ R e.2 ∈ cappedConstraint (0 : Space p.d) R
    · obtain ⟨S, hS, hSm⟩ := s18_exists_constrained_selector hD
        (isCompact_cappedConstraint (0 : Space p.d) R) ⟨_, h.1⟩ ⟨_, h.2⟩
      exact ⟨S, fun _ _ g hg => hS g hg, hSm⟩
    · refine ⟨fun _ => ContinuousMap.const _ 0, fun hx hy => absurd ⟨hx, hy⟩ h, ?_⟩
      intro μ _
      exact measurable_const.nullMeasurable
  choose Sel hSel hSelm using hex
  exact ⟨Sel, fun R e hx hy g hg => hSel R e hx hy g hg, hSelm⟩

/-- The record's five failure events: the comparison `E ≤ C D`, the two menu access events,
the label system's failure event `badL`, and the complement of the a.s. set `Good`. -/
def s18RecBad (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (C B₀ : ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (badL : ℝ → ℝ → Set (Distribution p.d))
    (Good : ℝ → ℝ → Set (Distribution p.d)) : Fin 5 → ℝ → ℝ → Set (Distribution p.d) :=
  ![fun _ _ => {ω | ¬ ∀ x y, i11Metric E ω (x, y) ≤ ENNReal.ofReal C * i11Metric D ω (x, y)},
    fun ε R => {ω | ¬ ∀ x, cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)},
    fun ε R => {ω | ¬ ∀ x, cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)},
    badL, fun ε R => (Good ε R)ᶜ]

/-- The record's failure budgets. -/
def s18RecZeta (pUp : ℝ) : Fin 5 → ℝ := ![0, pUp / 24, pUp / 24, pUp / 24, 0]

theorem s18RecZeta_sum (pUp : ℝ) :
    ∑ i ∈ (Finset.univ : Finset (Fin 5)), s18RecZeta pUp i ≤ pUp / 8 := by
  simp only [s18RecZeta, Fin.sum_univ_five]
  simp
  linarith

/-- **The failure budgets of the record.** -/
theorem s18RecBad_le (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) {C pUp B₀ δ₀ εMax₀ : ℝ}
    (hC : 0 < C) (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ))
    (hacc₁ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ Wm₁ δ, ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hacc₂ : ∀ δ ∈ Ioo 0 δ₀, ∀ R : ℝ, 0 < R → (i11Law p).real {ω | ¬ ∀ x,
      cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x →
        ∃ q ∈ Wm₂ δ, ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (δ * i11RawUnit p c R 0 ω)} ≤ pUp / 24)
    (hεsmall : ∀ ε ∈ Ioo 0 εMax₀, ε ^ (B₀ + 1) / (8 * C) < δ₀)
    (badL : ℝ → ℝ → Set (Distribution p.d))
    (hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
    (Good : ℝ → ℝ → Set (Distribution p.d))
    (hGood : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → ∀ᵐ ω ∂i11Law p, ω ∈ Good ε R) :
    ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (s18RecBad p D E c C B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good i ε R) ≤
        s18RecZeta pUp i := by
  have h8C : 0 < 8 * C := by positivity
  intro i _ ε hε R hR
  have hδ : ε ^ (B₀ + 1) / (8 * C) ∈ Ioo 0 δ₀ :=
    ⟨div_pos (Real.rpow_pos_of_pos hε.1 _) h8C, hεsmall ε hε⟩
  have hη : s18RecEta B₀ C ε = ε ^ (B₀ + 1) / (8 * C) := max_eq_left hδ.1.le
  fin_cases i
  · have h0 : (i11Law p) {ω | ¬ ∀ x y, i11Metric E ω (x, y) ≤
        ENNReal.ofReal C * i11Metric D ω (x, y)} = 0 := ae_iff.mp hup.2
    show (i11Law p).real {ω | ¬ ∀ x y, i11Metric E ω (x, y) ≤
        ENNReal.ofReal C * i11Metric D ω (x, y)} ≤ 0
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  · show (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = R →
        (i11Metric D ω).Nonsingular x →
        ∃ q ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
          (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)} ≤ pUp / 24
    rw [hη]
    exact hacc₁ _ hδ R hR
  · show (i11Law p).real {ω | ¬ ∀ x, cubicalRadius (x - 0) = 2 * R →
        (i11Metric D ω).Nonsingular x →
        ∃ q ∈ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
          (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
            ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)} ≤ pUp / 24
    rw [hη]
    exact hacc₂ _ hδ R hR
  · show (i11Law p).real (badL ε R) ≤ pUp / 24
    exact hbadL ε hε R hR
  · have h0 : (i11Law p) (Good ε R)ᶜ = 0 := ae_iff.mp (hGood ε hε R hR)
    show (i11Law p).real (Good ε R)ᶜ ≤ 0
    rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- **The record's good event**: outside the failure events, the comparison and both menu access
clauses hold. -/
theorem s18RecBad_good (p : Parameters) {D E : Rule p} (c : ℝ → ℝ) {C B₀ : ℝ}
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d))
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (badL : ℝ → ℝ → Set (Distribution p.d))
    (Good : ℝ → ℝ → Set (Distribution p.d)) (ε R : ℝ) (ω : Distribution p.d)
    (hω : ω ∉ ⋃ i ∈ (Finset.univ : Finset (Fin 5)),
      s18RecBad p D E c C B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good i ε R) :
    (∀ x y, i11Metric E ω (x, y) ≤ ENNReal.ofReal C * i11Metric D ω (x, y)) ∧
    (∀ x, cubicalRadius (x - 0) = R → (i11Metric D ω).Nonsingular x →
      ∃ q ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₁ R) (hq : pt₁ R q ∈ U₁ R),
        (i11Metric D ω).internal (U₁ R) (⟨x, hx⟩, ⟨pt₁ R q, hq⟩) ≤
          ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)) ∧
    (∀ x, cubicalRadius (x - 0) = 2 * R → (i11Metric D ω).Nonsingular x →
      ∃ q ∈ s18RecW Wm₂ C (ε ^ (B₀ + 1)), ∃ (hx : x ∈ U₂ R) (hq : pt₂ R q ∈ U₂ R),
        (i11Metric D ω).internal (U₂ R) (⟨x, hx⟩, ⟨pt₂ R q, hq⟩) ≤
          ENNReal.ofReal (s18RecEta B₀ C ε * i11RawUnit p c R 0 ω)) ∧
    ω ∉ badL ε R ∧ ω ∈ Good ε R := by
  have hn : ∀ i : Fin 5,
      ω ∉ s18RecBad p D E c C B₀ pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ badL Good i ε R :=
    fun i h => hω (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, h⟩)
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h4 := hn 4
  simp only [s18RecBad, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons, mem_setOf_eq, not_not, mem_compl_iff] at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **`hA` of the record.** -/
theorem s18Record_hA (p : Parameters) {D E : Rule p} (hD : BorelRule D) (hE : BorelRule E)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (hSelm : letI : MeasurableSpace C(unitInterval, Space p.d) := borel _
      ∀ R e, ∀ μ : Measure (Distribution p.d), IsFiniteMeasure μ → NullMeasurable (Sel R e) μ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab B : Type*} (f : Lab → Space p.d → ℝ)
    (hf : ∀ i, Continuous (f i)) (U : Lab → Set (Space p.d)) (hUo : ∀ j, IsOpen (U j))
    (hUb : ∀ j, Bornology.IsBounded (U j))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → B → ℕ → Finset Lab → C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : B → ℝ) (c₁ κ C B₀ : ℝ) :
    ∀ ε R e b m Z, NullMeasurableSet
      (s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ ε R e b m Z) ((i11Law p).map id) := by
  intro ε R e b m Z
  unfold s18RecordEvent
  split_ifs with h
  · exact i11_fullOutputEvent2_hA p hD hE (Sel R e) (hSelm R e) f hf U hUo hUb Z _
      (isCompact_cappedConstraint _ _) _ _ c R (θb b) (bA b) c₁ _ C _
  · exact nullMeasurableSet_empty

/-- **`hinv` of the record.** -/
theorem s18Record_hinv (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E)
    (Sel : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → Distribution p.d → C(unitInterval, Space p.d))
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) {Lab B : Type*} (f : Lab → Space p.d → ℝ)
    (U : Lab → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → B → ℕ → Finset Lab → C(Space p.d, ℝ))
    (c : ℝ → ℝ) (θb bA : B → ℝ) (hθb : ∀ b, 0 ≤ θb b) (c₁ κ C B₀ : ℝ) :
    ∀ ε R e b m Z, ∀ᵐ ω ∂i11Law p, ∀ c' : ℝ,
      addConst (addFun (id ω) (F ε R e b m Z)) c' ∈
          s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ ε R e b m Z ↔
        addFun (id ω) (F ε R e b m Z) ∈
          s18RecordEvent p D E Sel pt₁ pt₂ f U F c θb bA c₁ κ C B₀ ε R e b m Z := by
  intro ε R e b m Z
  unfold s18RecordEvent
  split_ifs with h
  · exact i11_fullOutputEvent2_hinv p hDpre hEpre (Sel R e) f U Z (F ε R e b m Z) _ _ _ c h.1
      (hθb b) (bA b) c₁ _ C _
  · exact Filter.Eventually.of_forall fun _ _ => by simp only [Set.mem_empty_iff_false]

end PositiveQMetric

#print axioms PositiveQMetric.isCompact_cappedConstraint
#print axioms PositiveQMetric.exists_s18RecordSelector
#print axioms PositiveQMetric.s18RecZeta_sum
#print axioms PositiveQMetric.s18RecBad_le
#print axioms PositiveQMetric.s18RecBad_good
#print axioms PositiveQMetric.s18Record_hA
#print axioms PositiveQMetric.s18Record_hinv
