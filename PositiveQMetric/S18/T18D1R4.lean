import PositiveQMetric.S18.T18D1R4Meas
import PositiveQMetric.S18.T18TA2

/-!
# D1-R4: Lemma 13.28 at the trial radius for R4-a's working event

Target (packet D1-R4): `T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (t18pdc3bWork p D E Θ) σ` for
canonical `D, E`, every `q₀ > 0`, every large `σ`, with `Θ` the paper's label data of
Definition 13.20 / Lemma 13.23 (`T18D1R4Target` with the contract `T18D1R4Ctr`).

What this file proves (the measurability and locality of R4-a's event are in
`S18/T18D1R4Meas.lean`):

* **Conjunct interface.** Marginal bounds of conjuncts add (`t18d1r4_goodLevels_and`,
  `t18d1r4_goodLevels_iInter`, `t18d1r4_trialRadiusMarks_and`); with
  `T18D1R4Local` (locality on the label's annulus, `S18/T18D1R4Meas.lean`) an added conjunct of
  the working event costs one locality proof and one marginal bound.
* **§C probes on the target.** With `Θ` free up to T18-WL's `Fits` the target holds through a
  degenerate datum (`t18d1r4_target_fitsOnly`); the contract excludes it (`t18d1r4_ctr_not_triv`).
  On R4-a's event the trial-witness input of T18-TA is equivalent to its conclusion
  (`t18d1r4_input_iff`), so naming it is vacuous; Lemma 13.30's covering clause is met by the
  capped event itself (`t18d1r4_lemma1330On_capped`), so it has no content either.
* **Finding (placement).** T18-TA admits trial centres in the ball `B(z, θ 64^{j+σ})`; the first
  trial centre is `z` itself, and every point of `B(z, a 64^J)` lies outside every region of a
  label datum that fits `(z, J)` (`t18d1r4_hole`). Repair without retyping T18-TA: run the
  amplification for the shifted labels `z ↦ z + v J` (`t18d1r4ShiftWork`); the marginal bound is
  invariant (`t18d1r4_goodLevels_shift`) and the admission ball then lies in the label's annulus
  (`t18d1r4_admission_ann`).
* **Assembly (CONDITIONAL).** From the one named hypothesis `T18D1R4FineRestore` — simultaneous
  Weyl scaling with locality from the capped event to a concrete relaxed path witness
  (`T18D1R4RelaxedWitness`), and Proposition 13.19's restoration from that witness to the
  shifted R4-a event — the target's marginal bound holds
  (`t18d1r4_trialRadiusMarks_of_fineRestore`, `t18d1r4_target_of_fineRestore`). The capped event
  implies the relaxed witness (`t18d1r4_capped_subset_relaxed`), so the hypothesis is not
  satisfied by trivial witnesses.
* **Superseded by `S18/T18D1R4Fine.lean`**: the fine transfer is proved there (for the distance
  form of the relaxed witness, `t18d1r4_fineTransfer`), and the one named hypothesis becomes the
  restoration alone (`T18D1R4RestoreOn`, `t18d1r4_target_of_restore`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## 1. Marginal bounds of conjuncts add -/

/-- **Two conjuncts**: the failure of `W₁ ∧ W₂` is at most the sum of the two failures. -/
theorem t18d1r4_goodLevels_and (p : Parameters)
    {W₁ W₂ : Distribution p.d → Space p.d → ℤ → Prop} {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    {j : ℤ} (h₁ : j ∈ t18pdbGoodLevels p q₁ W₁) (h₂ : j ∈ t18pdbGoodLevels p q₂ W₂) :
    j ∈ t18pdbGoodLevels p (q₁ + q₂) (fun h z j => W₁ h z j ∧ W₂ h z j) := by
  intro z
  have hsub : {h | ¬ (W₁ h z j ∧ W₂ h z j)} ⊆ {h | ¬ W₁ h z j} ∪ {h | ¬ W₂ h z j} := by
    intro h hh
    by_cases h1 : W₁ h z j
    · exact Or.inr fun h2 => hh ⟨h1, h2⟩
    · exact Or.inl h1
  calc i11Law p {h | ¬ (W₁ h z j ∧ W₂ h z j)}
      ≤ i11Law p {h | ¬ W₁ h z j} + i11Law p {h | ¬ W₂ h z j} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal q₁ + ENNReal.ofReal q₂ := add_le_add (h₁ z) (h₂ z)
    _ = ENNReal.ofReal (q₁ + q₂) := (ENNReal.ofReal_add hq₁ hq₂).symm

/-- **Finitely many conjuncts**: failures add. -/
theorem t18d1r4_goodLevels_iInter (p : Parameters) {ι : Type*} [Fintype ι]
    {W : ι → Distribution p.d → Space p.d → ℤ → Prop} (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) {j : ℤ}
    (h : ∀ i, j ∈ t18pdbGoodLevels p (q i) (W i)) :
    j ∈ t18pdbGoodLevels p (∑ i, q i) (fun g z j => ∀ i, W i g z j) := by
  intro z
  have hsub : {g | ¬ ∀ i, W i g z j} ⊆ ⋃ i, {g | ¬ W i g z j} := by
    intro g hg
    simp only [not_forall] at hg
    obtain ⟨i, hi⟩ := hg
    exact mem_iUnion.2 ⟨i, hi⟩
  calc i11Law p {g | ¬ ∀ i, W i g z j} ≤ ∑ i, i11Law p {g | ¬ W i g z j} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ i, ENNReal.ofReal (q i) := Finset.sum_le_sum fun i _ => h i z
    _ = ENNReal.ofReal (∑ i, q i) := (ENNReal.ofReal_sum_of_nonneg fun i _ => hq i).symm

/-- **Lemma 13.28 at the trial radius for a conjunction**, from the bounds of the conjuncts. -/
theorem t18d1r4_trialRadiusMarks_and (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev : ℝ) {W₁ W₂ : Distribution p.d → Space p.d → ℤ → Prop} {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (σ : ℤ)
    (h₁ : T18PDaTrialRadiusMarks p D E c ARev pRev q₁ W₁ σ)
    (h₂ : T18PDaTrialRadiusMarks p D E c ARev pRev q₂ W₂ σ) :
    T18PDaTrialRadiusMarks p D E c ARev pRev (q₁ + q₂) (fun h z j => W₁ h z j ∧ W₂ h z j) σ :=
  fun b₂ hb j hj => t18d1r4_goodLevels_and p hq₁ hq₂ (h₁ b₂ hb j hj) (h₂ b₂ hb j hj)

/-! ## 2. The paper's label data (the contract) and the target -/

/-- The deterministic part of Definition 13.20's incoming-arm codes, for the incoming code and
the reversed outgoing code: (13.16) with constants `H, α, β`, clocks in `[ℓm, ℓp]`, images in the
closed exterior `F`. -/
def t18d1r4CodeClass {d : ℕ} (H α β ℓm ℓp : ℝ) (F : Set (Space d)) :
    Set (S17.ArmCode (Space d) × S17.ArmCode (Space d)) :=
  {PQ | T18PDc3bModulus H α β PQ.1 ∧ T18PDc3bModulus H α β (t18pdc3bRev PQ.2) ∧
    PQ.1.2 ∈ Icc ℓm ℓp ∧ PQ.2.2 ∈ Icc ℓm ℓp ∧ range PQ.1.1 ⊆ F ∧ range PQ.2.1 ⊆ F}

/-- **The contract on one R4-a label datum at `(z, J)`** (D3b-Profiles, "What D3b needs after
R4", items 1–3, and R4-a's own contract):
* T18-WL's `Fits` (open regions, compact closure inside `ann z (a 64^J) (b 64^J)`);
* a compact arm constraint and Borel ends (`T18D1R4ArmAdm`, needed for measurability);
* R4-a's contract `T18PDc3bR4Ctr` (`K ⊆ B`, disjoint ends, collector sphere `⊆ A0`, `0 < a`);
* the deterministic pairs are exactly Definition 13.20's code class (no degenerate `El`);
* a positive clock range;
* the weight is the profile weight `e^{−ξ f}` on the insertion region, and the insertion region
  lies in the record's ball `S` (`s18CBall z (wm·rad)`). -/
structure T18D1R4Ctr {d : ℕ} (θ : T18PDc3bArmData d) (a b : ℝ) (z : Space d) (J : ℤ)
    (ρc H α β ℓm ℓp ξ : ℝ) (F S : Set (Space d)) : Prop where
  fits : θ.base.Fits a b z J
  adm : T18D1R4ArmAdm θ
  r4 : T18PDc3bR4Ctr θ z ρc H α β
  hEl : θ.base.El = t18d1r4CodeClass H α β ℓm ℓp F
  hℓ : 0 < ℓm ∧ ℓm ≤ ℓp
  hw : ∀ x ∈ θ.base.Ui, θ.base.w.toContinuousMap x = Real.exp (-ξ * θ.base.f x)
  hUi : θ.base.Ui ⊆ S

/-- **The target of D1-R4** for a contract `Ctr` on label data: for every failure probability
`q₀ > 0` and every large shift `σ` there is a finite family of label data satisfying `Ctr` whose
R4-a working events satisfy Lemma 13.28 at the trial radius. -/
def T18D1R4Target (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (Ctr : T18PDc3bArmData p.d → Space p.d → ℤ → Prop) : Prop :=
  ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
    ∃ (N : ℕ) (Θ : Space p.d → ℤ → Fin N → T18PDc3bArmData p.d),
      (∀ z J k, Ctr (Θ z J k) z J) ∧
        T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (t18pdc3bWork p D E Θ) σ

/-! ## 3. §C probes on the target -/

/-- R4-a's degenerate datum: T18-WL's degenerate datum with empty arm class. -/
def t18d1r4TrivData (d : ℕ) : T18PDc3bArmData d := ⟨t18ta2TrivData d, ∅, ∅, ∅⟩

/-- Its working event is everything. -/
theorem t18d1r4_event_triv {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d) :
    t18pdc3bEvent D E r z (t18d1r4TrivData p.d) = univ := by
  refine Set.eq_univ_of_forall fun s => ⟨fun P hP => ?_, fun n c hc => ?_, fun q hq => ?_⟩
  · exact absurd (Set.mem_univ _) hP.1.2.2.1
  · exact absurd (Set.mem_univ _) hc.2.2.1.1.2.2.1
  · exact absurd hq.1 (Set.notMem_empty _)

/-- **Probe "vacuity by trivial data" fires without the contract**: if the label data are only
asked to fit (`Fits`, compact constraint, Borel ends), the target holds for every pair, through
the degenerate datum. -/
theorem t18d1r4_target_fitsOnly (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev a b : ℝ) :
    T18D1R4Target p D E c ARev pRev (fun θ z J => θ.base.Fits a b z J ∧ T18D1R4ArmAdm θ) := by
  intro q₀ hq₀
  refine ⟨0, fun σ _ => ⟨1, fun _ _ _ => t18d1r4TrivData p.d, fun z J _ =>
    ⟨t18ta2_trivData_fits p.d a b z J, ⟨isCompact_empty, MeasurableSet.empty,
      MeasurableSet.empty⟩⟩, ?_⟩⟩
  intro b₂ _ j _ z
  have he : {h | ¬ t18pdc3bWork p D E (fun _ _ (_ : Fin 1) => t18d1r4TrivData p.d) h z (j + σ)} =
      ∅ := by
    ext h
    simp only [t18pdc3bWork, t18d1r4_event_triv, mem_univ, exists_const, not_true_eq_false,
      setOf_false, mem_empty_iff_false]
  rw [he, measure_empty]
  exact zero_le'

/-- **The contract excludes the degenerate datum** (its insertion charge is `0`). -/
theorem t18d1r4_ctr_not_triv {d : ℕ} (a b : ℝ) (z : Space d) (J : ℤ)
    (ρc H α β ℓm ℓp ξ : ℝ) (F S : Set (Space d)) :
    ¬ T18D1R4Ctr (t18d1r4TrivData d) a b z J ρc H α β ℓm ℓp ξ F S := by
  intro h
  have := h.r4.2.2.2.1
  simp [t18d1r4TrivData, t18ta2TrivData] at this

/-- The contract implies the measurability data. -/
theorem T18D1R4Ctr.admissible {d : ℕ} {θ : T18PDc3bArmData d} {a b : ℝ} {z : Space d} {J : ℤ}
    {ρc H α β ℓm ℓp ξ : ℝ} {F S : Set (Space d)}
    (h : T18D1R4Ctr θ a b z J ρc H α β ℓm ℓp ξ F S) : θ.base.Admissible :=
  h.fits.1

/-- **Probe "vacuity" on the T18-TA route for R4-a's event**: for a family of R4-a data whose
events are null-measurable (fitting data), the trial-witness input of T18-TA is equivalent to
its own conclusion (D1-T18TA2's `t18ta2_input_iff`, instantiated with this file's
measurability). So the input cannot be the named hypothesis of a non-vacuous reduction. -/
theorem t18d1r4_input_iff (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (T : Set ℝ) {ι : ℤ → Type*}
    [∀ σ, Countable (ι σ)] (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k)) :
    T18TATrialWitnessInputOn p D E c ARev pRev T (fun σ => t18pdc3bWork p D E (Θ σ)) ↔
      T18TA2UniformMarginal p D E c ARev pRev T (fun σ => t18pdc3bWork p D E (Θ σ)) := by
  obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre hBE
  exact t18ta2_input_iff p hD hE c hp hp1 T _ fun σ z J => t18d1r4_nullMeasurable_work p D E
    hDpre.borel hEpre.borel (fun h => GD h ∧ GE h) (hGD.and hGE) (fun h hh => hvD h hh.1)
    (fun h hh => hvE h hh.2) (Θ σ) (hΘ σ) (hΘa σ) z J

/-- The reverse capped event at a trial centre `x` (radius `64^j`, threshold `b₂`, cap `ARev`):
Lemma 13.29's output at the capped good levels. -/
def t18d1r4CappedSW (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev : ℝ) :
    ℝ → Space p.d → ℤ → Set (Distribution p.d) :=
  fun b₂ x j => s18CappedEvent p E D c x ((64 : ℝ) ^ j) b₂ ARev

/-- **Lemma 13.30's covering clause is met by the capped event itself** (no failure events), for
Borel rules: the capped event is null-measurable (E-24's `e24_nullMeasurable_cappedEvent`). So
`T18TALemma1330On` carries no content in T18-TA's decomposition; Lemma 13.30's localization is
needed only to make the witness stable under the fine transfer (it belongs to
`T18TAFineTransferOn`). -/
theorem t18d1r4_lemma1330On_capped (p : Parameters) {D E : Rule p} (hD : BorelRule D)
    (hE : BorelRule E) (c : ℝ → ℝ) (ARev pRev : ℝ) (T : Set ℝ) :
    T18TALemma1330On p D E c ARev pRev T (t18d1r4CappedSW p D E c ARev) (fun _ _ _ => ∅)
      (fun _ _ _ => ∅) := by
  intro b₂ _ j _ x
  refine ⟨e24_nullMeasurable_cappedEvent p hE hD c x _ b₂ ARev, by simp, by simp, ?_⟩
  intro h hh
  exact Or.inl (Or.inl hh)

/-! ## 4. Finding: T18-TA's trial centres lie in the hole of the label's annulus; the shift -/

/-- **The hole.** For a datum that fits the label `(z, J)` (T18-WL's `Fits`), every point within
`a 64^J` of the centre lies outside the closure of all its metric-carrying regions. T18-TA's
first trial centre is the target centre `z` itself (`t18ta_goodLevels`, placement
`z + 2ρ' i e`, `i = 0`), and its restoration clause admits every trial centre in
`B(z, θ 64^{j+σ})`; for `θ ≤ a` all of them are in the hole. -/
theorem t18d1r4_hole {d : ℕ} {θ : T18WLData d} {a b : ℝ} {z : Space d} {J : ℤ}
    (hθ : θ.Fits a b z J) {x : Space d} (hx : ‖x - z‖ ≤ a * (64 : ℝ) ^ J) :
    x ∉ closure (θ.B ∪ θ.Bt ∪ θ.Ui) := by
  intro hmem
  have h := (hθ.2 hmem).1
  linarith

/-- **The marginal bound is invariant under a level-dependent shift of the label centres.** -/
theorem t18d1r4_goodLevels_shift (p : Parameters) (q₀ : ℝ)
    (W : Distribution p.d → Space p.d → ℤ → Prop) (v : ℤ → Space p.d) (j : ℤ) :
    j ∈ t18pdbGoodLevels p q₀ (fun h z J => W h (z + v J) J) ↔ j ∈ t18pdbGoodLevels p q₀ W := by
  constructor
  · intro h z
    have := h (z - v j)
    simpa only [sub_add_cancel] using this
  · intro h z
    exact h (z + v j)

/-- **The admission ball lies in the shifted label's annulus**: if `‖v J‖ = r₀ 64^J` with
`a + θ < r₀` and `r₀ + θ < b`, every trial centre admitted by T18-TA's restoration clause
(`‖x − z‖ ≤ θ 64^J`) lies in `ann (z + v J) (a 64^J) (b 64^J)`. -/
theorem t18d1r4_admission_ann {d : ℕ} {a b θ r₀ : ℝ} (hlo : a + θ < r₀) (hhi : r₀ + θ < b)
    {J : ℤ} {v z x : Space d} (hv : ‖v‖ = r₀ * (64 : ℝ) ^ J)
    (hx : ‖x - z‖ ≤ θ * (64 : ℝ) ^ J) :
    x ∈ ann (z + v) (a * (64 : ℝ) ^ J) (b * (64 : ℝ) ^ J) := by
  have hR : 0 < (64 : ℝ) ^ J := zpow_pos (by norm_num) J
  have e : x - (z + v) = (x - z) - v := by abel
  have h1 : ‖v‖ - ‖x - z‖ ≤ ‖x - (z + v)‖ := by
    rw [e]
    exact (norm_sub_norm_le v (x - z)).trans_eq (norm_sub_rev _ _)
  have h2 : ‖x - (z + v)‖ ≤ ‖x - z‖ + ‖v‖ := by
    rw [e]; exact norm_sub_le _ _
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **The shifted working event** used for the amplification: the label `(z + v J, J)`'s R4-a
event, viewed at `(z, J)`. -/
def t18d1r4ShiftWork (p : Parameters) (D E : Rule p) {N : ℤ → ℕ}
    (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d) (v : ℤ → Space p.d) :
    ℤ → Distribution p.d → Space p.d → ℤ → Prop :=
  fun σ h z J => t18pdc3bWork p D E (Θ σ) h (z + v J) J

/-! ## 5. The concrete relaxed witness and the named hypothesis -/

/-- **A low-ratio path witness** of `(A, B)` at `(x, R)` (the path form of Lemma 13.29's capped
witness, without geodesicity): a Euclidean-continuous path in the closed capped annulus crossing
the middle shell from cubical radius `R` to `2R`, of `A`-length at most `AH s`, whose `A`-length
times `c` is below the `B`-internal distance of its ends in the annulus. Unlike the geodesic
witness, this event is stable under a bounded change of weight (Weyl scaling): only lengths and
internal distances enter. -/
def T18D1R4PathWitness {d : ℕ} (A B : ExtMetric (Space d)) (x : Space d) (R c s AH : ℝ) : Prop :=
  ∃ (P : ℝ → cappedConstraint x R) (u v : ℝ), u < v ∧
    ContinuousOn (fun t => (P t : Space d)) (Icc u v) ∧
    cubicalRadius ((P u : Space d) - x) = R ∧ cubicalRadius ((P v : Space d) - x) = 2 * R ∧
    A.len (fun t => (P t : Space d)) u v ≤ ENNReal.ofReal (AH * s) ∧
    ENNReal.ofReal c * A.len (fun t => (P t : Space d)) u v <
      B.internal (cappedConstraint x R) (P u, P v)

/-- **The relaxed witness of T18-TA's decomposition**: the reverse path witness at a trial
centre `x` (radius `64^j`), with threshold relaxed to `ρ b₂` and cap to `ARev / ρ` by a fixed
reserve `ρ ∈ (0, 1)`, in the raw unit `s_{64^j}(x)`. -/
def T18D1R4RelaxedWitness (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev ρ : ℝ) :
    ℝ → Space p.d → ℤ → Set (Distribution p.d) :=
  fun b₂ x j => {h | T18D1R4PathWitness (i11Metric E h) (i11Metric D h) x ((64 : ℝ) ^ j)
    (ρ * b₂) (i11RawUnit p c ((64 : ℝ) ^ j) x h) (ARev / ρ)}

/-- **A capped witness is a relaxed path witness** (any reserve `ρ ∈ (0, 1]`): its parent's
middle-shell crossing, of length `≤ b − a ≤ AH s`. -/
theorem t18d1r4_capped_pathWitness {d : ℕ} {A B : ExtMetric (Space d)} {x : Space d}
    {R c s AH ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (h : CappedWitness A B x R c s AH) :
    T18D1R4PathWitness A B x R (ρ * c) s (AH / ρ) := by
  obtain ⟨a, b, P, u, v, hab, -, hunit, hcont, hlen, -, -, hau, huv, hvb, hu, hv, -, hlt⟩ := h
  have hlenuv : A.len (fun t => (P t : Space d)) u v = ENNReal.ofReal (v - u) :=
    e24_unitSpeed_len A hunit hau huv.le hvb
  have hAs : 0 ≤ AH * s := le_trans (by linarith) hlen
  refine ⟨P, u, v, huv, hcont.mono (Icc_subset_Icc hau hvb), hu, hv, ?_, ?_⟩
  · rw [hlenuv]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : v - u ≤ AH * s := by linarith
    have h2 : AH * s ≤ AH / ρ * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      nlinarith
    linarith
  · have hcoef : ENNReal.ofReal (ρ * c) ≤ ENNReal.ofReal c := by
      rcases le_total 0 c with hc | hc
      · exact ENNReal.ofReal_le_ofReal (by nlinarith)
      · rw [ENNReal.ofReal_of_nonpos (by nlinarith : ρ * c ≤ 0)]
        exact zero_le'
    exact lt_of_le_of_lt (by gcongr) hlt

/-- **The capped event is inside the relaxed witness** (so the relaxed witness is not a trivial
event in the decomposition: it contains Lemma 13.29's output). -/
theorem t18d1r4_capped_subset_relaxed (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (b₂ : ℝ) (x : Space p.d) (j : ℤ) :
    t18d1r4CappedSW p D E c ARev b₂ x j ⊆ T18D1R4RelaxedWitness p D E c ARev ρ b₂ x j :=
  fun _ hh => t18d1r4_capped_pathWitness hρ hρ1 hh

/-- **The one named hypothesis of D1-R4** (Lemma 13.28's two remaining steps on concrete events,
for a family `Θ σ` of R4-a label data at the shifted labels `z ↦ z + v J`, a reserve `ρ`, and the
record's whole range of reverse thresholds):
* `T18TAFineTransferOn` from the reverse capped event to the relaxed path witness (simultaneous
  Weyl scaling with locality on the split field: "a strict full-field witness yields a relaxed
  fine-field witness except on the small coarse-oscillation event");
* `T18TARestorationOn` from the relaxed path witness to the shifted R4-a working event
  (Proposition 13.19 with strict reserves, Lemmas 13.21–13.27 and the finite prefix: "every
  prescribed interior box therefore contains a protected mark with the desired high
  probability").
Both events are fixed here, so neither clause can be met by trivial witnesses (contrast
`t18d1r4_input_iff`). -/
def T18D1R4FineRestoreOn (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ : ℝ)
    (T : Set ℝ) {N : ℤ → ℕ} (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d)
    (v : ℤ → Space p.d) : Prop :=
  ∃ κ θ : ℝ, 0 < κ ∧ 0 < θ ∧
    T18TAFineTransferOn p D E c ARev pRev T κ
      (t18d1r4CappedSW p D E c ARev) (T18D1R4RelaxedWitness p D E c ARev ρ) ∧
    T18TARestorationOn p D E c ARev pRev T θ
      (T18D1R4RelaxedWitness p D E c ARev ρ) (t18d1r4ShiftWork p D E Θ v)

/-- The named hypothesis over the record's whole range of reverse thresholds. -/
def T18D1R4FineRestore (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ : ℝ)
    {N : ℤ → ℕ} (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d)
    (v : ℤ → Space p.d) : Prop :=
  T18D1R4FineRestoreOn p D E c ARev pRev ρ {b₂ | T18PDaRange p D E b₂} Θ v

/-! ## 6. Assembly -/

/-- **D1-R4 on any set `T` of reverse thresholds, CONDITIONAL on `T18D1R4FineRestoreOn`** (for
`T = {b₂}` this is the per-threshold form the `b₂`-indexed record needs, T18-PDa's F1). -/
theorem t18d1r4_goodLevels_of_fineRestoreOn (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (T : Set ℝ) {N : ℤ → ℕ}
    (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4FineRestoreOn p D E c ARev pRev ρ T Θ v) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ b₂ ∈ T,
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
        j + σ ∈ t18pdbGoodLevels p q₀ (t18pdc3bWork p D E (Θ σ)) := by
  intro q₀ hq₀
  obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre hBE
  have hWork : ∀ σ z J, NullMeasurableSet {h | t18d1r4ShiftWork p D E Θ v σ h z J}
      (i11Law p) := fun σ z J =>
    t18d1r4_nullMeasurable_work p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
      (hGD.and hGE) (fun h hh => hvD h hh.1) (fun h hh => hvE h hh.2) (Θ σ) (hΘ σ) (hΘa σ)
      (z + v J) J
  obtain ⟨κ, θ, hκ, hθ, hFT, hRest⟩ := H
  have hIn : T18TATrialWitnessInputOn p D E c ARev pRev T (t18d1r4ShiftWork p D E Θ v) :=
    ⟨κ, θ, t18d1r4CappedSW p D E c ARev, fun _ _ _ => ∅, fun _ _ _ => ∅,
      T18D1R4RelaxedWitness p D E c ARev ρ, hκ, hθ,
      t18d1r4_lemma1330On_capped p hDpre.borel hEpre.borel c ARev pRev _, hFT, hRest⟩
  obtain ⟨σ₀, hσ₀⟩ := t18ta_goodLevels p hD hE c hp hp1 hq₀ T _ hWork hIn
  refine ⟨σ₀, fun σ hσ b₂ hb j hj => ?_⟩
  exact (t18d1r4_goodLevels_shift p q₀ (t18pdc3bWork p D E (Θ σ)) v (j + σ)).1
    (hσ₀ σ hσ b₂ hb j hj)

/-- **D1-R4, CONDITIONAL on `T18D1R4FineRestore`.** For canonical `PreStrong` rules with a.s.
bounded balls, `0 < pRev ≤ 1`, a family of R4-a label data with T18-WL's admissibility and a
compact arm constraint, a shift `v`, and the named hypothesis: for every `q₀ > 0` and every large
`σ`, Lemma 13.28 at the trial radius holds for R4-a's working event of `Θ σ`. -/
theorem t18d1r4_trialRadiusMarks_of_fineRestore (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) {N : ℤ → ℕ}
    (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4FineRestore p D E c ARev pRev ρ Θ v) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (t18pdc3bWork p D E (Θ σ)) σ := by
  intro q₀ hq₀
  obtain ⟨σ₀, h⟩ := t18d1r4_goodLevels_of_fineRestoreOn p hD hE hDpre hEpre hBD hBE c hp hp1 _
    Θ v hΘ hΘa H q₀ hq₀
  exact ⟨σ₀, fun σ hσ b₂ hb j hj => h σ hσ b₂ hb j hj⟩

/-- **The target `T18D1R4Target`, CONDITIONAL on `T18D1R4FineRestore`**, for any contract `Ctr`
met by the family (e.g. `T18D1R4Ctr` with the record's parameters). -/
theorem t18d1r4_target_of_fineRestore (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (Ctr : T18PDc3bArmData p.d → Space p.d → ℤ → Prop)
    (hCtr : ∀ θ z J, Ctr θ z J → θ.base.Admissible ∧ T18D1R4ArmAdm θ) {N : ℤ → ℕ}
    (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z J k, Ctr (Θ σ z J k) z J)
    (H : T18D1R4FineRestore p D E c ARev pRev ρ Θ v) :
    T18D1R4Target p D E c ARev pRev Ctr := by
  intro q₀ hq₀
  obtain ⟨σ₀, h⟩ := t18d1r4_trialRadiusMarks_of_fineRestore p hD hE hDpre hEpre hBD hBE c hp hp1
    Θ v (fun σ z J k => (hCtr _ _ _ (hΘ σ z J k)).1) (fun σ z J k => (hCtr _ _ _ (hΘ σ z J k)).2)
    H q₀ hq₀
  exact ⟨σ₀, fun σ hσ => ⟨N σ, Θ σ, hΘ σ, h σ hσ⟩⟩

/-- The paper's contract `T18D1R4Ctr` gives the measurability data. -/
theorem t18d1r4_ctr_adm {d : ℕ} (a b : ℝ) (ρc H α β ℓm ℓp ξ : ℝ) (F S : Space d → ℤ → Set (Space d))
    (θ : T18PDc3bArmData d) (z : Space d) (J : ℤ)
    (h : T18D1R4Ctr θ a b z J ρc H α β ℓm ℓp ξ (F z J) (S z J)) :
    θ.base.Admissible ∧ T18D1R4ArmAdm θ :=
  ⟨h.fits.1, h.adm⟩

/-- **Marginal clause in the predecessor record's form** (`T18PDbMarginalBound` at the minimal
profile levels, via `t18pda_marginalBound_iff`), CONDITIONAL on `T18D1R4FineRestore`. -/
theorem t18d1r4_marginalBound_of_fineRestore (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (hDpre : PreStrong p D) (hEpre : PreStrong p E)
    (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) {N : ℤ → ℕ}
    (Θ : (σ : ℤ) → Space p.d → ℤ → Fin (N σ) → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4FineRestore p D E c ARev pRev ρ Θ v) :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDbMarginalBound p q₀ (t18pdc3bWork p D E (Θ σ)) (t18pdaProfLevels p D E c ARev pRev σ) := by
  intro q₀ hq₀
  obtain ⟨σ₀, h⟩ := t18d1r4_trialRadiusMarks_of_fineRestore p hD hE hDpre hEpre hBD hBE c hp hp1
    Θ v hΘ hΘa H q₀ hq₀
  exact ⟨σ₀, fun σ hσ => (t18pda_marginalBound_iff p D E c ARev pRev q₀ _ σ).2 (h σ hσ)⟩

end PositiveQMetric
#print axioms PositiveQMetric.t18d1r4_goodLevels_and
#print axioms PositiveQMetric.t18d1r4_goodLevels_iInter
#print axioms PositiveQMetric.t18d1r4_trialRadiusMarks_and
#print axioms PositiveQMetric.t18d1r4_event_triv
#print axioms PositiveQMetric.t18d1r4_target_fitsOnly
#print axioms PositiveQMetric.t18d1r4_ctr_not_triv
#print axioms PositiveQMetric.T18D1R4Ctr.admissible
#print axioms PositiveQMetric.t18d1r4_input_iff
#print axioms PositiveQMetric.t18d1r4_lemma1330On_capped
#print axioms PositiveQMetric.t18d1r4_hole
#print axioms PositiveQMetric.t18d1r4_goodLevels_shift
#print axioms PositiveQMetric.t18d1r4_admission_ann
#print axioms PositiveQMetric.t18d1r4_capped_pathWitness
#print axioms PositiveQMetric.t18d1r4_capped_subset_relaxed
#print axioms PositiveQMetric.t18d1r4_goodLevels_of_fineRestoreOn
#print axioms PositiveQMetric.t18d1r4_trialRadiusMarks_of_fineRestore
#print axioms PositiveQMetric.t18d1r4_target_of_fineRestore
#print axioms PositiveQMetric.t18d1r4_ctr_adm
#print axioms PositiveQMetric.t18d1r4_marginalBound_of_fineRestore
