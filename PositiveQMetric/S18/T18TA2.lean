import PositiveQMetric.S18.T18TA
import PositiveQMetric.S18.T18WL

/-!
# D1-T18TA2: the finishing plan's §C probes on `T18TATrialWitnessInputOn`

Target (finishing plan, task D1): `T18TATrialWitnessInputOn p D E c ARev pRev T Work`
(`S18/T18TA.lean:318`) for every canonical pair at `T` = the record's threshold range, with
`T18TALemma1330On` from Lemma 13.30, `T18TAFineTransferOn` from Weyl scaling and locality, and
`T18TARestorationOn` from Proposition 13.19. The plan's §C asks the probes to be run first. One fires.

**Probe "vacuity by trivial data" fires.** The working event `Work` is a free parameter of the
target, and `SW, B₁, B₂, RW` are existential choices:
* `t18ta2_lemma1330On_trivial`: Lemma 13.30's clause holds for `SW = univ`, `B₁ = B₂ = ∅`;
* `t18ta2_fineTransferOn_trivial`: the fine-transfer clause holds for `RW = univ` and every `SW`;
* `t18ta2_restorationOn_univ_iff`: with `RW = univ` the restoration clause *is* the marginal bound
  for every failure level (`T18TA2UniformMarginal`);
* `t18ta2_input_iff`: for canonical `D, E`, `0 < pRev ≤ 1` and null-measurable `Work`, the input is
  equivalent to `T18TA2UniformMarginal` — its own conclusion (`t18ta_goodLevels`) at every `q₀`.
So the three named parts carry no separate content: Lemma 13.28 at the trial radius sits entirely
in the choice of `Work`. The target is trivially true for `Work ≡ True` (`t18ta_input_true`) and,
when some capped good level exists, false for `Work ≡ False` (`t18ta2_input_false_iff`).
Even the S17/T18-WL shape of the working event does not pin `Work`: a degenerate profile datum that
fits every label has the working event `univ` (`t18ta2_trivData_fits`, `t18ta2_t18wlEvent_trivData`,
`t18ta2_t18wlWork_trivial`). The datum that matters is the profile family part (c) consumes, so the
real statement is Lemma 13.28's existence of a finite family with Proposition 13.19's contract (see
the report D1-T18TA2).

**Probe "quantifier order" (on `T` = the whole range).** The record `S18PairPredecessorDataRP` is
per threshold `b₂` (T18-PDa's F1 repair). Its marginal clause is the per-threshold form below
(`t18ta2ProfLevelsAt`, `t18ta2_marginalBoundAt_iff`, `t18ta2_marginalBoundAt`, from the input at
`{b₂}` only), not `t18ta_marginalBound` (the input over the whole range, one `σ₀` for all `b₂`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-! ## The input is its own conclusion -/

/-- **The uniform marginal bound** (Lemma 13.28 at the trial radius for every failure level): for
every `q₀ > 0`, beyond some microscopic shift `σ₀`, every shifted capped good level of every
`b₂ ∈ T` is a good level of `Work σ` at failure `q₀`. -/
def T18TA2UniformMarginal (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (T : Set ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop) : Prop :=
  ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∀ b₂ ∈ T,
    ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, j + σ ∈ t18pdbGoodLevels p q₀ (Work σ)

/-- **Probe: Lemma 13.30's clause is met by trivial data** (strict witness `univ`, no failures),
for every pair, threshold set and level. -/
theorem t18ta2_lemma1330On_trivial (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (T : Set ℝ) :
    T18TALemma1330On p D E c ARev pRev T (fun _ _ _ => univ) (fun _ _ _ => ∅) (fun _ _ _ => ∅) :=
  fun _ _ _ _ _ => ⟨nullMeasurableSet_univ, by simp, by simp, fun _ _ => Or.inl (Or.inl trivial)⟩

/-- **Probe: the fine-transfer clause is met by trivial data** (relaxed witness `univ`, fine event
`univ`, no exceptional event), for every strict witness `SW` and footprint factor `κ`. -/
theorem t18ta2_fineTransferOn_trivial (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev : ℝ) (T : Set ℝ) (κ : ℝ) (SW : ℝ → Space p.d → ℤ → Set (Distribution p.d)) :
    T18TAFineTransferOn p D E c ARev pRev T κ SW (fun _ _ _ => univ) :=
  fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨univ, ∅, MeasurableSet.univ, by simp, fun _ _ => Or.inl trivial,
      fun _ _ => Or.inl trivial⟩⟩

/-- **Probe: with relaxed witness `univ`, the restoration clause is the uniform marginal bound.** -/
theorem t18ta2_restorationOn_univ_iff (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev : ℝ) (T : Set ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop) :
    T18TARestorationOn p D E c ARev pRev T θ (fun _ _ _ => univ) Work ↔
      T18TA2UniformMarginal p D E c ARev pRev T Work := by
  constructor
  · intro H q₀ hq₀
    obtain ⟨σR, hσR⟩ := H q₀ hq₀
    refine ⟨σR, fun σ hσ b₂ hb₂ j hj z => ?_⟩
    have hz : ‖z - z‖ ≤ θ * (64 : ℝ) ^ (j + σ) := by
      rw [sub_self, norm_zero]
      exact mul_nonneg hθ (zpow_nonneg (by norm_num) _)
    have h := hσR σ hσ b₂ hb₂ j hj z z hz
    rwa [Set.univ_inter] at h
  · intro H η hη
    obtain ⟨σ₀, hσ₀⟩ := H η hη
    refine ⟨σ₀, fun σ hσ b₂ hb₂ j hj z x _ => ?_⟩
    rw [Set.univ_inter]
    exact hσ₀ σ hσ b₂ hb₂ j hj z

/-- **The uniform marginal bound gives the input** (no hypothesis): footprint and admission factors
`1`, strict and relaxed witnesses `univ`, no failures. -/
theorem t18ta2_input_of_uniform (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (T : Set ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (H : T18TA2UniformMarginal p D E c ARev pRev T Work) :
    T18TATrialWitnessInputOn p D E c ARev pRev T Work :=
  ⟨1, 1, fun _ _ _ => univ, fun _ _ _ => ∅, fun _ _ _ => ∅, fun _ _ _ => univ, one_pos, one_pos,
    t18ta2_lemma1330On_trivial p D E c ARev pRev T,
    t18ta2_fineTransferOn_trivial p D E c ARev pRev T 1 _,
    (t18ta2_restorationOn_univ_iff p D E c ARev pRev T zero_le_one Work).2 H⟩

/-- **The input gives the uniform marginal bound** (T18-TA's `t18ta_goodLevels` at every `q₀`). -/
theorem t18ta2_uniform_of_input (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (T : Set ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    (H : T18TATrialWitnessInputOn p D E c ARev pRev T Work) :
    T18TA2UniformMarginal p D E c ARev pRev T Work :=
  fun _ hq₀ => t18ta_goodLevels p hD hE c hp hp1 hq₀ T Work hWork H

/-- **The trial-witness input is equivalent to its own conclusion at every failure level.** So
`T18TALemma1330On`, `T18TAFineTransferOn` and `T18TARestorationOn` carry no content beyond the
marginal bound for the chosen working event `Work`. -/
theorem t18ta2_input_iff (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (T : Set ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p)) :
    T18TATrialWitnessInputOn p D E c ARev pRev T Work ↔
      T18TA2UniformMarginal p D E c ARev pRev T Work :=
  ⟨t18ta2_uniform_of_input p hD hE c hp hp1 T Work hWork,
    t18ta2_input_of_uniform p D E c ARev pRev T Work⟩

/-- **Degenerate instance `Work ≡ False`:** the input holds iff no threshold of `T` has a capped
good level. So the target is not a statement "for every working event"; with the trivial event it
is `t18ta_input_true`. -/
theorem t18ta2_input_false_iff (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (T : Set ℝ) :
    T18TATrialWitnessInputOn p D E c ARev pRev T (fun _ _ _ _ => False) ↔
      ∀ b₂ ∈ T, t18pdaCapLevels p D E c ARev pRev b₂ = ∅ := by
  have hnull : ∀ (σ : ℤ) (z : Space p.d) (J : ℤ),
      NullMeasurableSet {h : Distribution p.d | (fun _ _ _ _ => False) σ h z J} (i11Law p) := by
    intro σ z J
    simp only [Set.ofPred_false]
    exact nullMeasurableSet_empty
  rw [t18ta2_input_iff p hD hE c hp hp1 T _ hnull]
  constructor
  · intro H b₂ hb₂
    obtain ⟨σ₀, hσ₀⟩ := H (1 / 2) (by norm_num)
    refine Set.eq_empty_iff_forall_notMem.2 fun j hj => ?_
    have h := hσ₀ σ₀ le_rfl b₂ hb₂ j hj 0
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at h
    have h12 : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
    exact absurd h (not_le.2 h12)
  · intro H q₀ _
    refine ⟨0, fun σ _ b₂ hb₂ j hj => ?_⟩
    rw [H b₂ hb₂] at hj
    exact absurd hj (Set.notMem_empty j)

/-! ## The working-event shape of S17 / T18-WL does not pin `Work` -/

/-- A degenerate profile datum: no regions, no eligible pairs, every point an exit (`W = univ`), so
no path is admissible. -/
def t18ta2TrivData (d : ℕ) : T18WLData d where
  w := ⟨ContinuousMap.const _ 1, fun _ => one_pos⟩
  f := fun _ => 0
  B := ∅
  W := univ
  U := ∅
  Bt := ∅
  Ui := ∅
  A := 0
  b := 0
  c1 := 0
  a := 0
  buffers := fun _ => ∅
  rInactive := 0
  rGeneral := 0
  other := fun _ _ => ∅
  El := ∅

/-- The degenerate datum fits every label `(z, j)` (T18-WL's `Fits`). -/
theorem t18ta2_trivData_fits (d : ℕ) (a b : ℝ) (z : Space d) (j : ℤ) :
    (t18ta2TrivData d).Fits a b z j := by
  refine ⟨⟨continuous_const, isOpen_empty, isOpen_univ, isOpen_empty, subset_rfl, isOpen_empty,
    isOpen_empty, fun _ => isOpen_empty, fun _ => subset_rfl, fun _ => subset_rfl,
    fun _ _ => isOpen_empty, MeasurableSet.empty, ?_⟩, ?_⟩
  · simp [t18ta2TrivData]
  · simp [t18ta2TrivData]

/-- **The degenerate datum's working event is everything.** -/
theorem t18ta2_t18wlEvent_trivData {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d) :
    t18wlEvent D E r z (t18ta2TrivData p.d) = univ := by
  refine Set.eq_univ_of_forall fun s => ⟨fun P hP => ?_, fun n c hc => ?_, fun q hq => ?_⟩
  · exact absurd (Set.mem_univ _) hP.1.2.2.1
  · exact absurd (Set.mem_univ _) hc.2.2.1.1.2.2.1
  · exact absurd hq (Set.notMem_empty _)

/-- **The S17/T18-WL working event with the degenerate family is `True`**, and the family fits
every label; so `T18TATrialWitnessInputOn` holds for it (`t18ta_input_true`). -/
theorem t18ta2_t18wlWork_trivial (p : Parameters) (D E : Rule p) :
    t18wlWork p D E (fun _ _ (_ : Unit) => t18ta2TrivData p.d) = fun _ _ _ => True := by
  funext h z j
  simp only [t18wlWork, t18ta2_t18wlEvent_trivData, Set.mem_univ, exists_const]

/-! ## The per-threshold marginal clause (the record `S18PairPredecessorDataRP` is indexed by `b₂`) -/

/-- The minimal profile levels of the per-threshold record: the capped good levels of `b₂`,
shifted by `σ`. -/
def t18ta2ProfLevelsAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ) (σ : ℤ) :
    Set ℤ :=
  {J | J - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂}

/-- The per-threshold record's transport clause holds at its minimal profile levels. -/
theorem t18ta2_htransportAt (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ : ℝ)
    (σ : ℤ) :
    ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂,
      j + σ ∈ t18ta2ProfLevelsAt p D E c ARev pRev b₂ σ := by
  intro j hj
  show j + σ - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂
  simpa using hj

/-- **The per-threshold marginal clause** is Lemma 13.28 at the trial radius at the one threshold. -/
theorem t18ta2_marginalBoundAt_iff (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev b₂ q₀ : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (σ : ℤ) :
    T18PDbMarginalBound p q₀ Work (t18ta2ProfLevelsAt p D E c ARev pRev b₂ σ) ↔
      ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, j + σ ∈ t18pdbGoodLevels p q₀ Work := by
  constructor
  · intro H j hj
    exact H (show j + σ - σ ∈ t18pdaCapLevels p D E c ARev pRev b₂ by simpa using hj)
  · intro H J hJ
    have := H (J - σ) hJ
    simpa using this

/-- **The per-threshold marginal clause from the input at the one threshold `{b₂}`.** -/
theorem t18ta2_marginalBoundAt (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev q₀ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1)
    (hq₀ : 0 < q₀) (b₂ : ℝ) (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ z J, NullMeasurableSet {h | Work σ h z J} (i11Law p))
    (H : T18TATrialWitnessInputOn p D E c ARev pRev {b₂} Work) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDbMarginalBound p q₀ (Work σ) (t18ta2ProfLevelsAt p D E c ARev pRev b₂ σ) := by
  obtain ⟨σ₀, h⟩ := t18ta_goodLevelsAt p hD hE c hp hp1 hq₀ b₂ Work hWork H
  exact ⟨σ₀, fun σ hσ => (t18ta2_marginalBoundAt_iff p D E c ARev pRev b₂ q₀ (Work σ) σ).2
    (h σ hσ)⟩

/-! ## Proposed retype of D1 (Lemma 13.28's conclusion, in the paper's order) -/

/-- **Proposed retype of D1: Lemma 13.28 at the trial radius, at one threshold `b₂`**, in the
paper's order of choices (text 4136–4140, 4160–4170: failure `q₀` → trials → `L` → microscopic
ratio `σ` → finite prefix of signed profiles): beyond some shift `σ₀`, for every `σ ≥ σ₀` there is
a finite family `Θ` of profile data at every label, each datum fitting its label (T18-WL's `Fits`,
so its working event is local) and satisfying the contract `Ctr` that part (c) consumes
(Proposition 13.19's signed contract with the prefix's uniform constants; to be fixed by R2/D3b),
whose working event `t18wlWork` fails with probability `≤ q₀` at every shifted capped good level.
`t18ta2_lemma1328At_true` shows that all of its content sits in `Ctr`. -/
def T18TA2Lemma1328At (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev b₂ q₀ a b : ℝ)
    (Ctr : T18WLData p.d → Space p.d → ℤ → Prop) : Prop :=
  ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∃ (N : ℕ) (Θ : Space p.d → ℤ → Fin N → T18WLData p.d),
    (∀ z j k, (Θ z j k).Fits a b z j ∧ Ctr (Θ z j k) z j) ∧
    ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      j + σ ∈ t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)

/-- **Probe on the retype: without a contract it is trivial** (the degenerate datum at every
label). So `Ctr` must exclude `t18ta2TrivData` — e.g. ask a nonempty eligible set and the prefix's
positive insertion gain — before the retype is a target. -/
theorem t18ta2_lemma1328At_true (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev b₂ q₀ a b : ℝ) :
    T18TA2Lemma1328At p D E c ARev pRev b₂ q₀ a b fun _ _ _ => True := by
  refine ⟨0, fun σ _ => ⟨1, fun _ _ _ => t18ta2TrivData p.d,
    fun z j _ => ⟨t18ta2_trivData_fits p.d a b z j, trivial⟩, fun j _ z => ?_⟩⟩
  have he : {h : Distribution p.d |
      ¬ t18wlWork p D E (fun _ _ (_ : Fin 1) => t18ta2TrivData p.d) h z (j + σ)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun h hh => hh ⟨0, ?_⟩
    rw [t18ta2_t18wlEvent_trivData]
    exact Set.mem_univ _
  rw [he, measure_empty]
  exact zero_le

/-- **The retype feeds the per-threshold record's marginal clause** with the T18-WL working event
(whose locality, hence part (b)'s Lemma 2.9 input, is `t18wl_workingLocality` for countable index
types such as `Fin N`). -/
theorem t18ta2_marginalBoundAt_of_lemma1328At (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (ARev pRev b₂ q₀ a b : ℝ) (Ctr : T18WLData p.d → Space p.d → ℤ → Prop)
    (H : T18TA2Lemma1328At p D E c ARev pRev b₂ q₀ a b Ctr) :
    ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ → ∃ (N : ℕ) (Θ : Space p.d → ℤ → Fin N → T18WLData p.d),
      (∀ z j k, (Θ z j k).Fits a b z j ∧ Ctr (Θ z j k) z j) ∧
      T18PDbMarginalBound p q₀ (t18wlWork p D E Θ) (t18ta2ProfLevelsAt p D E c ARev pRev b₂ σ) := by
  obtain ⟨σ₀, hσ₀⟩ := H
  refine ⟨σ₀, fun σ hσ => ?_⟩
  obtain ⟨N, Θ, hΘ, hgood⟩ := hσ₀ σ hσ
  exact ⟨N, Θ, hΘ, (t18ta2_marginalBoundAt_iff p D E c ARev pRev b₂ q₀ _ σ).2 hgood⟩

end PositiveQMetric

#print axioms PositiveQMetric.t18ta2_lemma1330On_trivial
#print axioms PositiveQMetric.t18ta2_fineTransferOn_trivial
#print axioms PositiveQMetric.t18ta2_restorationOn_univ_iff
#print axioms PositiveQMetric.t18ta2_input_of_uniform
#print axioms PositiveQMetric.t18ta2_uniform_of_input
#print axioms PositiveQMetric.t18ta2_input_iff
#print axioms PositiveQMetric.t18ta2_input_false_iff
#print axioms PositiveQMetric.t18ta2_trivData_fits
#print axioms PositiveQMetric.t18ta2_t18wlEvent_trivData
#print axioms PositiveQMetric.t18ta2_t18wlWork_trivial
#print axioms PositiveQMetric.t18ta2_htransportAt
#print axioms PositiveQMetric.t18ta2_marginalBoundAt_iff
#print axioms PositiveQMetric.t18ta2_marginalBoundAt
#print axioms PositiveQMetric.t18ta2_lemma1328At_true
#print axioms PositiveQMetric.t18ta2_marginalBoundAt_of_lemma1328At
