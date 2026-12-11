import PositiveQMetric.S18.T18D1R4Fine

/-!
# D1-Restore: Proposition 13.19's restoration for FIXED label data — FALSE as typed

Target (packet D1-Restore): `T18D1R4Restore p D E c ARev pRev ρ Θ v` (`S18/T18D1R4Fine.lean:658`) for
label data `Θ` constrained only by the paper's contract (`T18D1R4Ctr`, or QAUDIT-9's R-W contract:
`T18PDc3bR4Ctr`, `Fits`, `El := t18ElR4`). It says: for every `η > 0` and every large shift `σ`,
a relaxed distance witness at a trial centre gives the shifted R4-a working event of `Θ σ` outside
probability `η`.

**Verdict: FALSE as typed** (whenever it is not vacuous, i.e. as soon as one threshold of the
record's range has one reverse capped good level).

1. **A positive profile value at an admissible endpoint empties the working event**
   (`t18d1r4r_localWorkingEvent_eq_empty`, `t18d1r4r_event_eq_empty`). If `f u > 0` at a point
   `u ∉ B ∪ W`, the constant code at `u` is locally admissible (no part of it lies in `B`), and no
   strict restoration of it exists for any budget: the coverage clause at time `0` asks
   `f (P 0) ≤ 0`, because every deleted interval starts at a positive time
   (`t18d1r4r_not_strictRestoration`). The paper's profile is supported in `V ∩ U` with
   `V ⋐ W` (Prop. 13.19, text 3614), so endpoints outside `W` carry `f = 0`; the contract
   `T18D1R4Ctr` does not record this.
2. **Every contract datum has a spoiled twin** (`t18d1r4rSpoil`): replace `W` by `∅` and add to `f`
   the bump `k · max 0 (‖x‖ − R)`, which vanishes on the closed ball containing
   `closure (B ∪ Bt ∪ Ui)`. All of `Fits`, `T18D1R4ArmAdm`, `T18PDc3bR4Ctr`, `El`, `K`, `A0`, `A1`,
   `w`, the budgets and `f` on the metric-carrying regions are unchanged, so `T18D1R4Ctr` (and the
   R-W contract) still holds (`t18d1r4rSpoil_ctr`), and its working event is empty
   (`t18d1r4rSpoilAt_event_eq_empty`).
3. **An empty working event refutes restoration** at a capped good level
   (`t18d1r4r_not_restorationOn_of_false`): at `x = z = 0` the relaxed event contains the capped
   event (`t18d1r4_capped_subset_distRW`), of probability `≥ pRev`.
4. **Assembly.** `t18d1r4_restore_holds_false`: for every contract family `Θ₀` there is a contract
   family (its spoiled twin) for which `T18D1R4Restore` fails; `t18d1r4_restore_forall_false`:
   the universal statement over the contract is false; the contract is inhabited for every closed
   `F`, `0 < β`, `0 < ℓm ≤ ℓp` (`t18d1r4r_nearTriv_ctr`), so `t18d1r4_restore_forall_false'` needs
   only the nonvacuity hypothesis. R-W (`t18WorkR4`): its first clause is R4-a's event one level up,
   so the refutation applies to it as well (`t18d1r4r_not_restorationOn_of_imp_empty`).
5. **Second §C finding (the existential reading is vacuous under `T18D1R4Ctr`).** The datum
   `t18d1r4rNearTriv` (no regions, `A1 = ∅`, `a = 1`, positive budgets) satisfies `T18D1R4Ctr`, and
   its working event is everything (`t18d1r4r_nearTriv_event`): no arm ends in `A1 = ∅`. So
   `T18D1R4Restore` holds for it (`t18d1r4r_restore_nearTriv`) and D1-R4's existential target
   `T18D1R4Target` holds for every pair (`t18d1r4r_target_nearTriv`). `t18d1r4_ctr_not_triv`
   excluded only `a = 0`.
6. **Patching the contract does not rescue the universal reading.** With the paper's support
   clause `tsupport f ⊆ W` and positive finite budgets added, `t18d1r4rBadTriv` (profile positive
   near the centre, `W := ball y 1`, no buffers) still has an empty working event
   (`t18d1r4r_badTriv_event`: a code visiting `{f > 0}` outside `B` has no safe deletion endpoint),
   so `t18d1r4_restore_forall_false_supp` refutes the strengthened universal statement too.

The paper's Lemma 13.28 is existential ("there is a deterministic finite family of signed profiles
satisfying Proposition 13.19 with at least the prescribed success probability"); its profiles are
built from the witness (the protected star around the protected mark). The universal reading is
not the paper's statement. See `planning/reports/D1-Restore.md`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## 1. A positive profile value at an admissible endpoint empties the working event -/

/-- **No strict restoration of a code that starts in `{f > 0}`**, for any budget: deleted
intervals start at positive times, so the coverage clause at time `0` asks `f (P 0) ≤ 0`. -/
theorem t18d1r4r_not_strictRestoration {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (f : X → ℝ) (buffers : ℕ → Set X) (r : ℝ≥0∞) (P : C(unitInterval, X))
    (h0 : 0 < f (P 0)) : ¬ S17.StrictRestoration E f buffers r P := by
  rintro ⟨n, s, t, labels, htimes, hcov, -, -⟩
  have h := hcov 0 fun i hi => by
    have hs := (htimes.1 i).1
    have h' : s i < ((0 : unitInterval) : ℝ) := hi.1
    rw [Set.Icc.coe_zero] at h'
    linarith
  linarith

/-- A constant code outside `B` is locally rectifiable in `B` (vacuously). -/
theorem t18d1r4r_const_localRectifiable {X : Type*} (M : ExtMetric X) {B : Set X} {u : X}
    (huB : u ∉ B) : S17.LocalRectifiableIn M B (fun _ : ℝ => u) := by
  intro a' b' _ hab _ hmaps
  exact absurd (hmaps ⟨le_rfl, hab⟩) huB

/-- A constant code outside `B` has zero local budget. -/
theorem t18d1r4r_const_localBudget {X : Type*} (M : ExtMetric X) (w : X → ℝ) {B : Set X}
    (W : Set X) {u : X} (huB : u ∉ B) (A : ℝ) :
    S17.LocalBudget M w B W (fun _ : ℝ => u) ≤ ENNReal.ofReal A := by
  refine iSup₂_le fun l hl => ?_
  cases l with
  | nil => simp
  | cons q l =>
    obtain ⟨-, hq12, -, hmaps⟩ := hl.2 q List.mem_cons_self
    have hq : ((q.1 : ℚ) : ℝ) ≤ ((q.2 : ℚ) : ℝ) := by exact_mod_cast hq12
    exact absurd (hmaps ⟨le_rfl, hq⟩).1 huB

/-- **S17's local working event is empty** as soon as the profile is positive at a point outside
the data buffer `B` and the working region `W`: the constant code there is locally admissible and
has no strict general restoration. -/
theorem t18d1r4r_localWorkingEvent_eq_empty {S X : Type*} [MeasurableSpace S] [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D E : S → LSCMetric X) (w f : X → ℝ) (B W U Bt Ui : Set X) (A b c1 a : ℝ)
    (buffers : ℕ → Set X) (rInactive rGeneral : ℝ≥0∞) (other : (n : ℕ) → Fin n → Set X)
    (eligible : Set (S × (S17.ArmCode X × S17.ArmCode X))) {u : X} (hu : 0 < f u)
    (huB : u ∉ B) (huW : u ∉ W) :
    S17.localWorkingEvent D E w f B W U Bt Ui A b c1 a buffers rInactive rGeneral other
      eligible = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  have hadm : (s, ContinuousMap.const unitInterval u) ∈ S17.localAdmissibleCodes D E w B W A :=
    ⟨⟨t18d1r4r_const_localRectifiable _ huB, t18d1r4r_const_localBudget _ w W huB A, huW, huW⟩,
      t18d1r4r_const_localRectifiable _ huB⟩
  exact t18d1r4r_not_strictRestoration _ f buffers rGeneral _ hu (hs.1 _ hadm).2

/-- **R4-a's working event is empty** when the profile is positive at a point outside `B ∪ W`. -/
theorem t18d1r4r_event_eq_empty {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {u : Space p.d} (hu : 0 < θ.base.f u) (huB : u ∉ θ.base.B)
    (huW : u ∉ θ.base.W) : t18pdc3bEvent D E r z θ = ∅ :=
  t18d1r4r_localWorkingEvent_eq_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu huB huW

/-- The same for T18-WL's working event (field-independent eligibility). -/
theorem t18d1r4r_wlEvent_eq_empty {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18WLData p.d) {u : Space p.d} (hu : 0 < θ.f u) (huB : u ∉ θ.B) (huW : u ∉ θ.W) :
    t18wlEvent D E r z θ = ∅ :=
  t18d1r4r_localWorkingEvent_eq_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu huB huW

/-! ## 2. The spoiled twin of a contract datum -/

/-- The spoiling bump `k · max 0 (‖x‖ − R)`: zero on `closedBall 0 R`. -/
def t18d1r4rBump {d : ℕ} (R k : ℝ) (x : Space d) : ℝ := k * max 0 (‖x‖ - R)

theorem t18d1r4rBump_continuous {d : ℕ} (R k : ℝ) : Continuous (t18d1r4rBump (d := d) R k) :=
  continuous_const.mul (continuous_const.max (continuous_norm.sub continuous_const))

theorem t18d1r4rBump_eq_zero {d : ℕ} {R : ℝ} (k : ℝ) {x : Space d} (hx : ‖x‖ ≤ R) :
    t18d1r4rBump R k x = 0 := by
  unfold t18d1r4rBump
  rw [max_eq_left (by linarith), mul_zero]

/-- **The spoiled twin** of an R4-a datum: no working region, and the profile raised by the bump
`k · max 0 (‖x‖ − R)` (unchanged on `closedBall 0 R`). Every other field is unchanged. -/
def t18d1r4rSpoil {d : ℕ} (θ : T18PDc3bArmData d) (R k : ℝ) : T18PDc3bArmData d :=
  { θ with base := { θ.base with W := ∅, f := fun x => θ.base.f x + t18d1r4rBump R k x } }

/-- The spoiled profile agrees with the original one on `closedBall 0 R`. -/
theorem t18d1r4rSpoil_f_eq {d : ℕ} (θ : T18PDc3bArmData d) {R : ℝ} (k : ℝ) {x : Space d}
    (hx : ‖x‖ ≤ R) : (t18d1r4rSpoil θ R k).base.f x = θ.base.f x := by
  show θ.base.f x + t18d1r4rBump R k x = θ.base.f x
  rw [t18d1r4rBump_eq_zero k hx, add_zero]

theorem t18d1r4rSpoil_admissible {d : ℕ} {θ : T18PDc3bArmData d} (hθ : θ.base.Admissible)
    (R k : ℝ) : (t18d1r4rSpoil θ R k).base.Admissible :=
  ⟨hθ.hf.add (t18d1r4rBump_continuous R k), hθ.hB, isOpen_empty, hθ.hU, hθ.hUB, hθ.hBt, hθ.hUi,
    hθ.hbuf, hθ.hbufB, hθ.hbufBt, hθ.hother, hθ.hEl, hθ.hcpt⟩

theorem t18d1r4rSpoil_fits {d : ℕ} {θ : T18PDc3bArmData d} {a b : ℝ} {z : Space d} {J : ℤ}
    (hθ : θ.base.Fits a b z J) (R k : ℝ) : (t18d1r4rSpoil θ R k).base.Fits a b z J :=
  ⟨t18d1r4rSpoil_admissible hθ.1 R k, hθ.2⟩

theorem t18d1r4rSpoil_armAdm {d : ℕ} {θ : T18PDc3bArmData d} (hθ : T18D1R4ArmAdm θ) (R k : ℝ) :
    T18D1R4ArmAdm (t18d1r4rSpoil θ R k) :=
  ⟨hθ.hK, hθ.hA0, hθ.hA1⟩

/-- R4-a's own contract (and hence QAUDIT-9's R-W contract, whose other clauses are `Fits` and
`El`) is unchanged by spoiling. -/
theorem t18d1r4rSpoil_r4Ctr {d : ℕ} {θ : T18PDc3bArmData d} {z : Space d} {ρc H α β : ℝ}
    (hθ : T18PDc3bR4Ctr θ z ρc H α β) (R k : ℝ) :
    T18PDc3bR4Ctr (t18d1r4rSpoil θ R k) z ρc H α β := hθ

theorem t18d1r4rSpoil_El {d : ℕ} (θ : T18PDc3bArmData d) (R k : ℝ) :
    (t18d1r4rSpoil θ R k).base.El = θ.base.El := rfl

/-- **The spoiled twin still satisfies the paper's contract `T18D1R4Ctr`**, as soon as the closed
ball `closedBall 0 R` contains the metric-carrying regions. -/
theorem t18d1r4rSpoil_ctr {d : ℕ} {θ : T18PDc3bArmData d} {a b : ℝ} {z : Space d} {J : ℤ}
    {ρc H α β ℓm ℓp ξ : ℝ} {F S : Set (Space d)}
    (hθ : T18D1R4Ctr θ a b z J ρc H α β ℓm ℓp ξ F S) {R : ℝ}
    (hR : closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) ⊆ Metric.closedBall 0 R) (k : ℝ) :
    T18D1R4Ctr (t18d1r4rSpoil θ R k) a b z J ρc H α β ℓm ℓp ξ F S where
  fits := t18d1r4rSpoil_fits hθ.fits R k
  adm := t18d1r4rSpoil_armAdm hθ.adm R k
  r4 := t18d1r4rSpoil_r4Ctr hθ.r4 R k
  hEl := hθ.hEl
  hℓ := hθ.hℓ
  hw := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by
      have := hR (subset_closure (Or.inr hx))
      simpa using this
    rw [t18d1r4rSpoil_f_eq θ k hxR]
    exact hθ.hw x hx
  hUi := hθ.hUi

/-- A point of norm `R + 1`. -/
theorem t18d1r4r_exists_norm {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : Space d, ‖u‖ = R + 1 := by
  refine ⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (R + 1), ?_⟩
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- The spoiled twin at a point `u` of norm `R + 1`: bump factor `|f u| + 1`. -/
def t18d1r4rSpoilAt {d : ℕ} (θ : T18PDc3bArmData d) (R : ℝ) (u : Space d) : T18PDc3bArmData d :=
  t18d1r4rSpoil θ R (|θ.base.f u| + 1)

/-- **The spoiled twin's working event is empty.** -/
theorem t18d1r4rSpoilAt_event_eq_empty {p : Parameters} (D E : Rule p) (r : ℝ) (z : Space p.d)
    (θ : T18PDc3bArmData p.d) {R : ℝ}
    (hR : closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) ⊆ Metric.closedBall 0 R) {u : Space p.d}
    (hu : ‖u‖ = R + 1) : t18pdc3bEvent D E r z (t18d1r4rSpoilAt θ R u) = ∅ := by
  refine t18d1r4r_event_eq_empty D E r z _ (u := u) ?_ ?_ (Set.notMem_empty u)
  · show 0 < θ.base.f u + t18d1r4rBump R (|θ.base.f u| + 1) u
    unfold t18d1r4rBump
    rw [hu, show R + 1 - R = 1 by ring, max_eq_right zero_le_one, mul_one]
    have := neg_abs_le (θ.base.f u)
    linarith
  · intro huB
    have := hR (subset_closure (Or.inl (Or.inl huB)))
    rw [Metric.mem_closedBall, dist_zero_right, hu] at this
    linarith

/-- **Every contract datum has a spoiled twin**: a datum satisfying the same contract
`T18D1R4Ctr`, equal to it except for `W := ∅` and the profile off a ball containing
`closure (B ∪ Bt ∪ Ui)`, whose working event is empty at every `(z, r)`. -/
theorem t18d1r4r_exists_spoil {p : Parameters} (D E : Rule p) {θ : T18PDc3bArmData p.d}
    {a b : ℝ} {z : Space p.d} {J : ℤ} {ρc H α β ℓm ℓp ξ : ℝ} {F S : Set (Space p.d)}
    (hθ : T18D1R4Ctr θ a b z J ρc H α β ℓm ℓp ξ F S) :
    ∃ R k : ℝ, T18D1R4Ctr (t18d1r4rSpoil θ R k) a b z J ρc H α β ℓm ℓp ξ F S ∧
      (∀ x : Space p.d, ‖x‖ ≤ R → (t18d1r4rSpoil θ R k).base.f x = θ.base.f x) ∧
      ∀ (r : ℝ) (z' : Space p.d), t18pdc3bEvent D E r z' (t18d1r4rSpoil θ R k) = ∅ := by
  obtain ⟨R₀, hR₀⟩ := hθ.fits.1.hcpt.isBounded.subset_closedBall (0 : Space p.d)
  set R := max R₀ 0
  have hR : closure (θ.base.B ∪ θ.base.Bt ∪ θ.base.Ui) ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hd : 0 < p.d := by have := p.dimension; omega
  obtain ⟨u, hu⟩ := t18d1r4r_exists_norm hd (le_max_right R₀ 0)
  exact ⟨R, |θ.base.f u| + 1, t18d1r4rSpoil_ctr hθ hR _, fun x hx => t18d1r4rSpoil_f_eq θ _ hx,
    fun r z' => t18d1r4rSpoilAt_event_eq_empty D E r z' θ hR hu⟩

/-! ## 3. An empty working event refutes restoration at a capped good level -/

/-- **Restoration fails for a working predicate that is false at the origin**, as soon as one
threshold `b₂ ∈ T` has one capped good level `j`, for any relaxed event containing the capped event
at the origin (e.g. `T18D1R4DistRW` with `0 < ρ ≤ 1`, `t18d1r4_capped_subset_distRW`). Take
`x = z = 0` and `η = pRev/2`. -/
theorem t18d1r4r_not_restorationOn_of_false (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev : ℝ} (hp : 0 < pRev) (T : Set ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (RW : ℝ → Space p.d → ℤ → Set (Distribution p.d))
    (hRW : ∀ b₂ j, t18d1r4CappedSW p D E c ARev b₂ 0 j ⊆ RW b₂ 0 j)
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop) (hWork : ∀ σ h J, ¬ Work σ h 0 J)
    {b₂ : ℝ} (hb : b₂ ∈ T) {j : ℤ} (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ¬ T18TARestorationOn p D E c ARev pRev T θ RW Work := by
  intro H
  obtain ⟨σR, hσR⟩ := H (pRev / 2) (half_pos hp)
  have h1 := hσR σR le_rfl b₂ hb j hj 0 0 (by
    rw [sub_zero, norm_zero]
    exact mul_nonneg hθ (zpow_pos (by norm_num) _).le)
  have hset : RW b₂ 0 j ∩ {h | ¬ Work σR h 0 (j + σR)} = RW b₂ 0 j :=
    Set.inter_eq_left.2 fun h _ => hWork σR h (j + σR)
  rw [hset] at h1
  have hcap : ENNReal.ofReal pRev ≤ i11Law p (t18d1r4CappedSW p D E c ARev b₂ 0 j) := hj
  have h2 := (hcap.trans (measure_mono (hRW b₂ j))).trans h1
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
  linarith

/-- **`T18D1R4RestoreOn` fails for label data whose working events are all empty**, at every set
of thresholds `T` containing one threshold with one capped good level (reserve `0 < ρ ≤ 1`). -/
theorem t18d1r4r_not_restoreOn_of_empty (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (T : Set ℝ) {ι : ℤ → Type}
    (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hempty : ∀ σ y J k, t18pdc3bEvent D E ((64 : ℝ) ^ J) y (Θ σ y J k) = ∅)
    {b₂ : ℝ} (hb : b₂ ∈ T) {j : ℤ} (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ¬ T18D1R4RestoreOn p D E c ARev pRev ρ T Θ v := by
  rintro ⟨θ, hθ, H⟩
  refine t18d1r4r_not_restorationOn_of_false p D E c hp T hθ.le _
    (fun b₂ j => t18d1r4_capped_subset_distRW p D E c hρ0 hρ1 b₂ 0 j) _ ?_ hb hj H
  rintro σ h J ⟨k, hk⟩
  rw [hempty] at hk
  exact hk

/-- **For label data with empty working events, `T18D1R4Restore` holds iff it is vacuous**: no
threshold of the record's range has a capped good level. -/
theorem t18d1r4r_restore_iff_vacuous_of_empty (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {ι : ℤ → Type}
    (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hempty : ∀ σ y J k, t18pdc3bEvent D E ((64 : ℝ) ^ J) y (Θ σ y J k) = ∅) :
    T18D1R4Restore p D E c ARev pRev ρ Θ v ↔
      ∀ b₂, T18PDaRange p D E b₂ → t18pdaCapLevels p D E c ARev pRev b₂ = ∅ := by
  constructor
  · intro H b₂ hb
    refine Set.eq_empty_of_forall_notMem fun j hj => ?_
    exact t18d1r4r_not_restoreOn_of_empty p D E c hp hρ0 hρ1 _ Θ v hempty hb hj H
  · intro H
    refine ⟨1, one_pos, fun η _ => ⟨0, fun σ _ b₂ hb j hj => ?_⟩⟩
    rw [H b₂ hb] at hj
    exact absurd hj (Set.notMem_empty j)

/-- **The same for any working predicate that implies R4-a's event of `Θ σ` at some level** — in
particular QAUDIT-9's R-W event: `Work σ h z J := t18WorkR4 p D E c aH H α β (Θ σ) h (z + v J) J`,
whose first clause is `t18pdc3bWork p D E (Θ σ) h (z + v J) (J + 1)` (`S18/T18WorkR4.lean`,
`t18WorkR4_iff`; not imported here). -/
theorem t18d1r4r_not_restorationOn_of_imp_empty (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (T : Set ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) {ι : ℤ → Type} (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d)
    (hempty : ∀ σ y J k, t18pdc3bEvent D E ((64 : ℝ) ^ J) y (Θ σ y J k) = ∅)
    (Work : ℤ → Distribution p.d → Space p.d → ℤ → Prop)
    (hWork : ∀ σ h z J, Work σ h z J → ∃ (y : Space p.d) (J' : ℤ),
      t18pdc3bWork p D E (Θ σ) h y J')
    {b₂ : ℝ} (hb : b₂ ∈ T) {j : ℤ} (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ¬ T18TARestorationOn p D E c ARev pRev T θ (T18D1R4DistRW p D E c ARev ρ) Work := by
  refine t18d1r4r_not_restorationOn_of_false p D E c hp T hθ _
    (fun b₂ j => t18d1r4_capped_subset_distRW p D E c hρ0 hρ1 b₂ 0 j) Work ?_ hb hj
  intro σ h J hW
  obtain ⟨y, J', k, hk⟩ := hWork σ h 0 J hW
  rw [hempty] at hk
  exact hk

/-! ## 4. The target is false for contract data -/

/-- **D1-Restore's target is FALSE as typed (contract form).** For every family `Θ₀` satisfying
the paper's contract `T18D1R4Ctr` at every label, its spoiled twin (`t18d1r4rSpoil`, pointwise) is
a family satisfying the same contract, equal to `Θ₀` except for `W := ∅` and the profile off a
ball containing the metric-carrying regions, for which `T18D1R4Restore` fails as soon as one
threshold of the record's range has one capped good level (reserve `0 < ρ ≤ 1`, `pRev > 0`). No
hypothesis on the rules is needed. -/
theorem t18d1r4_restore_holds_false (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {ι : ℤ → Type}
    (Θ₀ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    {a b ρc H α β ℓm ℓp ξ : ℝ} {F S : Set (Space p.d)}
    (hΘ₀ : ∀ σ y J k, T18D1R4Ctr (Θ₀ σ y J k) a b y J ρc H α β ℓm ℓp ξ F S)
    {b₂ : ℝ} (hb : T18PDaRange p D E b₂) {j : ℤ}
    (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ∃ (R K : (σ : ℤ) → Space p.d → ℤ → ι σ → ℝ),
      (∀ σ y J k, T18D1R4Ctr (t18d1r4rSpoil (Θ₀ σ y J k) (R σ y J k) (K σ y J k)) a b y J ρc H α β
        ℓm ℓp ξ F S) ∧
      (∀ σ y J k, ∀ x : Space p.d, ‖x‖ ≤ R σ y J k →
        (t18d1r4rSpoil (Θ₀ σ y J k) (R σ y J k) (K σ y J k)).base.f x = (Θ₀ σ y J k).base.f x) ∧
      ¬ T18D1R4Restore p D E c ARev pRev ρ
        (fun σ y J k => t18d1r4rSpoil (Θ₀ σ y J k) (R σ y J k) (K σ y J k)) v := by
  choose R K hctr hf hev using fun σ y J k => t18d1r4r_exists_spoil D E (hΘ₀ σ y J k)
  exact ⟨R, K, hctr, hf, t18d1r4r_not_restoreOn_of_empty p D E c hp hρ0 hρ1 _ _ v
    (fun σ y J k => hev σ y J k _ y) hb hj⟩

/-- **The universal statement over the contract is false**: if one family satisfies the contract
and one threshold of the record's range has one capped good level, not every contract family
satisfies `T18D1R4Restore`. -/
theorem t18d1r4_restore_forall_false (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {ι : ℤ → Type}
    (v : ℤ → Space p.d) {a b ρc H α β ℓm ℓp ξ : ℝ} {F S : Set (Space p.d)}
    (hinh : ∃ Θ₀ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d,
      ∀ σ y J k, T18D1R4Ctr (Θ₀ σ y J k) a b y J ρc H α β ℓm ℓp ξ F S)
    {b₂ : ℝ} (hb : T18PDaRange p D E b₂) {j : ℤ}
    (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ¬ ∀ Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d,
      (∀ σ y J k, T18D1R4Ctr (Θ σ y J k) a b y J ρc H α β ℓm ℓp ξ F S) →
        T18D1R4Restore p D E c ARev pRev ρ Θ v := by
  intro hall
  obtain ⟨Θ₀, hΘ₀⟩ := hinh
  obtain ⟨R, K, hctr, -, hnot⟩ :=
    t18d1r4_restore_holds_false p D E c hp hρ0 hρ1 Θ₀ v hΘ₀ hb hj
  exact hnot (hall _ hctr)

/-! ## 5. The contract is inhabited, and its near-degenerate datum makes the existential reading
vacuous -/

/-- (13.16) for one code is a closed condition (`0 < β`). (Same statement as R6-F4Record's
`t18_isClosed_modulus` in the uncommitted `S18/T18WorkR4.lean`, which is not imported here.) -/
theorem t18d1r4r_isClosed_modulus {d : ℕ} (H α β : ℝ) (hβ : 0 < β) :
    IsClosed {c : S17.ArmCode (Space d) | T18PDc3bModulus H α β c} := by
  have : {c : S17.ArmCode (Space d) | T18PDc3bModulus H α β c} =
      ⋂ s : unitInterval, ⋂ t : unitInterval,
        ({c : S17.ArmCode (Space d) | ‖c.1 t - c.1 s‖ ≤ H * |(t : ℝ) - s| ^ α} ∩
          {c : S17.ArmCode (Space d) | c.2 * |(t : ℝ) - s| ≤ H * ‖c.1 t - c.1 s‖ ^ β}) := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, T18PDc3bModulus]
  rw [this]
  have hc : ∀ s t : unitInterval, Continuous fun c : S17.ArmCode (Space d) => ‖c.1 t - c.1 s‖ :=
    fun s t => (((continuous_eval_const t).comp continuous_fst).sub
      ((continuous_eval_const s).comp continuous_fst)).norm
  refine isClosed_iInter fun s => isClosed_iInter fun t => IsClosed.inter ?_ ?_
  · exact isClosed_le (hc s t) continuous_const
  · exact isClosed_le (continuous_snd.mul continuous_const)
      (continuous_const.mul ((hc s t).rpow_const fun _ => Or.inr hβ.le))

theorem t18d1r4r_continuous_rev {d : ℕ} :
    Continuous (t18pdc3bRev : S17.ArmCode (Space d) → S17.ArmCode (Space d)) := by
  unfold t18pdc3bRev
  exact ((ContinuousMap.continuous_precomp ⟨unitInterval.symm, unitInterval.continuous_symm⟩).comp
    continuous_fst).prodMk continuous_snd

theorem t18d1r4r_isClosed_range_subset {d : ℕ} {F : Set (Space d)} (hF : IsClosed F) :
    IsClosed {c : S17.ArmCode (Space d) | range c.1 ⊆ F} := by
  have : {c : S17.ArmCode (Space d) | range c.1 ⊆ F} =
      ⋂ t : unitInterval, {c : S17.ArmCode (Space d) | c.1 t ∈ F} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, range_subset_iff]
  rw [this]
  exact isClosed_iInter fun t => hF.preimage ((continuous_eval_const t).comp continuous_fst)

/-- **Definition 13.20's code class is closed** for a closed exterior `F` and `0 < β`. -/
theorem t18d1r4r_isClosed_codeClass {d : ℕ} (H α β ℓm ℓp : ℝ) (hβ : 0 < β) {F : Set (Space d)}
    (hF : IsClosed F) : IsClosed (t18d1r4CodeClass H α β ℓm ℓp F) := by
  have hm := t18d1r4r_isClosed_modulus (d := d) H α β hβ
  have hr := t18d1r4r_isClosed_range_subset hF
  exact (hm.preimage continuous_fst).inter ((hm.preimage (t18d1r4r_continuous_rev.comp
    continuous_snd)).inter ((isClosed_Icc.preimage (continuous_snd.comp continuous_fst)).inter
      ((isClosed_Icc.preimage (continuous_snd.comp continuous_snd)).inter
        ((hr.preimage continuous_fst).inter (hr.preimage continuous_snd)))))

/-- **The near-degenerate contract datum** at the centre `y`: no regions, no working region, zero
profile, unit weight, positive charge `a = 1`, positive budgets `1`, the code class as `El`, empty
`K`, `A0 :=` the collector sphere, `A1 := ∅`. -/
def t18d1r4rNearTriv {d : ℕ} (y : Space d) (ρc H α β ℓm ℓp : ℝ) (F : Set (Space d)) :
    T18PDc3bArmData d where
  base :=
    { w := ⟨ContinuousMap.const _ 1, fun _ => one_pos⟩
      f := fun _ => 0
      B := ∅
      W := ∅
      U := ∅
      Bt := ∅
      Ui := ∅
      A := 1
      b := 1
      c1 := 1
      a := 1
      buffers := fun _ => ∅
      rInactive := 1
      rGeneral := 1
      other := fun _ _ => ∅
      El := t18d1r4CodeClass H α β ℓm ℓp F }
  K := ∅
  A0 := {u | cubicalRadius (u - y) = ρc}
  A1 := ∅

/-- **`T18D1R4Ctr` is inhabited** (closed `F`, `0 < β`, `0 < ℓm ≤ ℓp`), at every label. -/
theorem t18d1r4r_nearTriv_ctr {d : ℕ} (a b : ℝ) (y : Space d) (J : ℤ) (ρc H α β ℓm ℓp ξ : ℝ)
    {F : Set (Space d)} (S : Set (Space d)) (hF : IsClosed F) (hβ : 0 < β)
    (hℓ : 0 < ℓm ∧ ℓm ≤ ℓp) :
    T18D1R4Ctr (t18d1r4rNearTriv y ρc H α β ℓm ℓp F) a b y J ρc H α β ℓm ℓp ξ F S where
  fits := by
    refine ⟨⟨continuous_const, isOpen_empty, isOpen_empty, isOpen_empty, subset_rfl, isOpen_empty,
      isOpen_empty, fun _ => isOpen_empty, fun _ => subset_rfl, fun _ => subset_rfl,
      fun _ _ => isOpen_empty, (t18d1r4r_isClosed_codeClass H α β ℓm ℓp hβ hF).measurableSet,
      ?_⟩, ?_⟩
    · simp [t18d1r4rNearTriv]
    · simp [t18d1r4rNearTriv]
  adm := by
    refine ⟨isCompact_empty, ?_, MeasurableSet.empty⟩
    exact (isClosed_eq ((continuous_cubicalRadius).comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  r4 := by
    refine ⟨subset_rfl, disjoint_empty _, subset_rfl, one_pos, fun PQ hPQ => ⟨hPQ.1, hPQ.2.1⟩⟩
  hEl := rfl
  hℓ := hℓ
  hw := fun _ hx => absurd hx (Set.notMem_empty _)
  hUi := Set.empty_subset _

/-- **The near-degenerate datum's working event is everything**: no arm ends in `A1 = ∅`, no code
meets `B = ∅`, and the empty deletion list restores every code at the positive budget `1`. -/
theorem t18d1r4r_nearTriv_event {p : Parameters} (D E : Rule p) (r : ℝ) (z y : Space p.d)
    (ρc H α β ℓm ℓp : ℝ) (F : Set (Space p.d)) :
    t18pdc3bEvent D E r z (t18d1r4rNearTriv y ρc H α β ℓm ℓp F) = univ := by
  have hrest : ∀ (M : ExtMetric (Space p.d)) (P : C(unitInterval, Space p.d)),
      S17.StrictRestoration M (fun _ => (0 : ℝ)) (fun _ => (∅ : Set (Space p.d))) 1 P := by
    intro M P
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => le_rfl, fun i => i.elim0, ?_⟩
    simp
  refine Set.eq_univ_of_forall fun s => ⟨fun P _ => ⟨Or.inr (hrest _ P), hrest _ P⟩,
    fun n c _ => ⟨Or.inr (hrest _ _), hrest _ _⟩, fun q hq => ?_⟩
  exact absurd hq.2.1.2.1 (Set.notMem_empty _)

/-- **§C probe (vacuity by near-degenerate data) for the existential reading**: the contract
datum `t18d1r4rNearTriv` satisfies `T18D1R4Restore` for every pair, reserve and shift. -/
theorem t18d1r4r_restore_nearTriv (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ : ℝ)
    (ρc H α β ℓm ℓp : ℝ) (F : Set (Space p.d)) (v : ℤ → Space p.d) :
    T18D1R4Restore p D E c ARev pRev ρ (ι := fun _ => Unit)
      (fun _ y _ _ => t18d1r4rNearTriv y ρc H α β ℓm ℓp F) v := by
  refine ⟨1, one_pos, fun η _ => ⟨0, fun σ _ b₂ _ j _ z x _ => ?_⟩⟩
  have : T18D1R4DistRW p D E c ARev ρ b₂ x j ∩
      {h | ¬ t18d1r4ShiftWorkG p D E (ι := fun _ => Unit)
        (fun _ y _ _ => t18d1r4rNearTriv y ρc H α β ℓm ℓp F) v σ h z (j + σ)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun h hh => hh.2 ⟨(), ?_⟩
    rw [t18d1r4r_nearTriv_event]
    exact Set.mem_univ _
  rw [this, measure_empty]
  exact zero_le

/-- **§C probe for D1-R4's existential target**: `T18D1R4Target` with the contract `T18D1R4Ctr`
holds for every pair of rules (closed `F`, `0 < β`, `0 < ℓm ≤ ℓp`), through the near-degenerate
datum. `t18d1r4_ctr_not_triv` excludes only the datum with `a = 0`. -/
theorem t18d1r4r_target_nearTriv (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev : ℝ)
    (a b ρc H α β ℓm ℓp ξ : ℝ) {F : Set (Space p.d)} (S : Set (Space p.d)) (hF : IsClosed F)
    (hβ : 0 < β) (hℓ : 0 < ℓm ∧ ℓm ≤ ℓp) :
    T18D1R4Target p D E c ARev pRev
      (fun θ y J => T18D1R4Ctr θ a b y J ρc H α β ℓm ℓp ξ F S) := by
  intro q₀ _
  refine ⟨0, fun σ _ => ⟨1, fun y _ _ => t18d1r4rNearTriv y ρc H α β ℓm ℓp F,
    fun y J _ => t18d1r4r_nearTriv_ctr a b y J ρc H α β ℓm ℓp ξ S hF hβ hℓ, ?_⟩⟩
  intro b₂ _ j _ z
  have he : {h | ¬ t18pdc3bWork p D E (fun y _ (_ : Fin 1) => t18d1r4rNearTriv y ρc H α β ℓm ℓp F)
      h z (j + σ)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun h hh => hh ⟨0, ?_⟩
    rw [t18d1r4r_nearTriv_event]
    exact Set.mem_univ _
  rw [he, measure_empty]
  exact zero_le

/-- **D1-Restore's target is FALSE as typed, needing only nonvacuity**: for a closed exterior `F`,
`0 < β` and `0 < ℓm ≤ ℓp`, if one threshold of the record's range has one capped good level, then
not every family satisfying `T18D1R4Ctr` satisfies `T18D1R4Restore` (any index type). -/
theorem t18d1r4_restore_forall_false' (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {ι : ℤ → Type}
    (v : ℤ → Space p.d) (a b ρc H α β ℓm ℓp ξ : ℝ) {F : Set (Space p.d)} (S : Set (Space p.d))
    (hF : IsClosed F) (hβ : 0 < β) (hℓ : 0 < ℓm ∧ ℓm ≤ ℓp)
    {b₂ : ℝ} (hb : T18PDaRange p D E b₂) {j : ℤ}
    (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ¬ ∀ Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d,
      (∀ σ y J k, T18D1R4Ctr (Θ σ y J k) a b y J ρc H α β ℓm ℓp ξ F S) →
        T18D1R4Restore p D E c ARev pRev ρ Θ v :=
  t18d1r4_restore_forall_false p D E c hp hρ0 hρ1 v
    ⟨fun _ y _ _ => t18d1r4rNearTriv y ρc H α β ℓm ℓp F,
      fun _ y J _ => t18d1r4r_nearTriv_ctr a b y J ρc H α β ℓm ℓp ξ S hF hβ hℓ⟩ hb hj

/-! ## 6. Adding the paper's support clause `tsupport f ⊆ W` and positive budgets does not help

The paper's profile is supported in `V ∩ U` with `V ⋐ W` (text 3614). Adding `tsupport f ⊆ W`
and positive finite budgets to the contract removes the constant-code counterexample of §1, but
not the next one: a code that visits `{f > 0}` outside the data buffer `B` (where no
rectifiability is asked) cannot be restored when no buffer carries a safe deletion endpoint. -/

/-- **No strict restoration of a code visiting `{f > 0}` when every buffer is empty**: a nonempty
deletion list needs endpoints in `restorationSafe f ∅ = ∅`; the empty list needs coverage. -/
theorem t18d1r4r_not_strictRestoration_of_buffers {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (f : X → ℝ) {buffers : ℕ → Set X} (hbuf : ∀ k, buffers k = ∅) (r : ℝ≥0∞)
    (P : C(unitInterval, X)) {u : unitInterval} (hu : 0 < f (P u)) :
    ¬ S17.StrictRestoration E f buffers r P := by
  rintro ⟨n, s, t, labels, -, hcov, hsafe, -⟩
  cases n with
  | zero =>
    have := hcov u fun i => i.elim0
    linarith
  | succ n =>
    have h := (hsafe 0).1
    rw [hbuf] at h
    simp [S17.restorationSafe] at h

/-- **A datum meeting `T18D1R4Ctr`, `tsupport f ⊆ W` and positive finite budgets, with an empty
working event**: no regions, `W := ball y 1`, the profile `max 0 (1/2 − ‖x − y‖)`, no buffers,
charge and budgets `1`, `A0 :=` the collector sphere, `A1 := ∅`. -/
def t18d1r4rBadTriv {d : ℕ} (y : Space d) (ρc H α β ℓm ℓp : ℝ) (F : Set (Space d)) :
    T18PDc3bArmData d where
  base :=
    { w := ⟨ContinuousMap.const _ 1, fun _ => one_pos⟩
      f := fun x => max 0 (1 / 2 - ‖x - y‖)
      B := ∅
      W := Metric.ball y 1
      U := ∅
      Bt := ∅
      Ui := ∅
      A := 1
      b := 1
      c1 := 1
      a := 1
      buffers := fun _ => ∅
      rInactive := 1
      rGeneral := 1
      other := fun _ _ => ∅
      El := t18d1r4CodeClass H α β ℓm ℓp F }
  K := ∅
  A0 := {u | cubicalRadius (u - y) = ρc}
  A1 := ∅

theorem t18d1r4r_badTriv_ctr {d : ℕ} (a b : ℝ) (y : Space d) (J : ℤ) (ρc H α β ℓm ℓp ξ : ℝ)
    {F : Set (Space d)} (S : Set (Space d)) (hF : IsClosed F) (hβ : 0 < β)
    (hℓ : 0 < ℓm ∧ ℓm ≤ ℓp) :
    T18D1R4Ctr (t18d1r4rBadTriv y ρc H α β ℓm ℓp F) a b y J ρc H α β ℓm ℓp ξ F S where
  fits := by
    refine ⟨⟨?_, isOpen_empty, Metric.isOpen_ball, isOpen_empty, subset_rfl, isOpen_empty,
      isOpen_empty, fun _ => isOpen_empty, fun _ => subset_rfl, fun _ => subset_rfl,
      fun _ _ => isOpen_empty, (t18d1r4r_isClosed_codeClass H α β ℓm ℓp hβ hF).measurableSet,
      ?_⟩, ?_⟩
    · exact continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
    · simp [t18d1r4rBadTriv]
    · simp [t18d1r4rBadTriv]
  adm := by
    refine ⟨isCompact_empty, ?_, MeasurableSet.empty⟩
    exact (isClosed_eq ((continuous_cubicalRadius).comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  r4 := ⟨subset_rfl, disjoint_empty _, subset_rfl, one_pos, fun PQ hPQ => ⟨hPQ.1, hPQ.2.1⟩⟩
  hEl := rfl
  hℓ := hℓ
  hw := fun _ hx => absurd hx (Set.notMem_empty _)
  hUi := Set.empty_subset _

/-- Its profile is supported in its working region, and its budgets are positive and finite. -/
theorem t18d1r4r_badTriv_supp_budgets {d : ℕ} (y : Space d) (ρc H α β ℓm ℓp : ℝ)
    (F : Set (Space d)) :
    tsupport (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.f ⊆
        (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.W ∧
      0 < (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.rInactive ∧
      (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.rInactive < ⊤ ∧
      0 < (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.rGeneral ∧
      (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.rGeneral < ⊤ ∧
      0 < (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.a ∧
      0 < (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.b ∧
      0 < (t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.A := by
  refine ⟨?_, by simp [t18d1r4rBadTriv], by simp [t18d1r4rBadTriv], by simp [t18d1r4rBadTriv],
    by simp [t18d1r4rBadTriv], by simp [t18d1r4rBadTriv], by simp [t18d1r4rBadTriv],
    by simp [t18d1r4rBadTriv]⟩
  refine (closure_minimal ?_ Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  exact hx (max_eq_left (by linarith))

/-- **Its working event is empty**: the code `t ↦ y + |1 − 2t| • e` (`‖e‖ = 1`) starts and ends on
`∂B(y, 1)`, outside `W`, never meets `B = ∅`, and visits `y` where the profile is `1/2`. -/
theorem t18d1r4r_badTriv_event {p : Parameters} (D E : Rule p) (r : ℝ) (z y : Space p.d)
    (ρc H α β ℓm ℓp : ℝ) (F : Set (Space p.d)) :
    t18pdc3bEvent D E r z (t18d1r4rBadTriv y ρc H α β ℓm ℓp F) = ∅ := by
  have hd : 0 < p.d := by have := p.dimension; omega
  set e : Space p.d := EuclideanSpace.single (⟨0, hd⟩ : Fin p.d) 1 with he
  have hen : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  let P : C(unitInterval, Space p.d) :=
    ⟨fun t => y + |1 - 2 * (t : ℝ)| • e, by fun_prop⟩
  have hP : ∀ t, IccExtend (zero_le_one' ℝ) ⇑P t = y + |1 - 2 * (projIcc 0 1 zero_le_one t : ℝ)| • e :=
    fun t => rfl
  have hend : ∀ t : ℝ, |1 - 2 * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)| = 1 →
      IccExtend (zero_le_one' ℝ) ⇑P t ∉ Metric.ball y 1 := by
    intro t ht
    rw [hP, ht, one_smul, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hen]
    exact lt_irrefl 1
  have hrect : ∀ M : ExtMetric (Space p.d),
      S17.LocalRectifiableIn M ∅ (IccExtend (zero_le_one' ℝ) ⇑P) := by
    intro M a' b' _ hab _ hmaps
    exact absurd (hmaps ⟨le_rfl, hab⟩) (Set.notMem_empty _)
  have hbud : ∀ M : ExtMetric (Space p.d),
      S17.LocalBudget M (fun _ => (1 : ℝ)) ∅ (Metric.ball y 1) (IccExtend (zero_le_one' ℝ) ⇑P) ≤
        ENNReal.ofReal 1 := by
    intro M
    refine iSup₂_le fun l hl => ?_
    cases l with
    | nil => simp
    | cons q l =>
      obtain ⟨-, hq12, -, hmaps⟩ := hl.2 q List.mem_cons_self
      have hq : ((q.1 : ℚ) : ℝ) ≤ ((q.2 : ℚ) : ℝ) := by exact_mod_cast hq12
      exact absurd (hmaps ⟨le_rfl, hq⟩).1 (Set.notMem_empty _)
  have h0 : |1 - 2 * (projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ)| = 1 := by
    rw [projIcc_left]; norm_num
  have h1 : |1 - 2 * (projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ)| = 1 := by
    rw [projIcc_right]; norm_num
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  have hadm : (s, P) ∈ S17.localAdmissibleCodes (fun g => D (t18wlRec r z g))
      (fun g => E (t18wlRec r z g)) (⇑(t18d1r4rBadTriv y ρc H α β ℓm ℓp F).base.w.toContinuousMap)
      ∅ (Metric.ball y 1) 1 :=
    ⟨⟨hrect _, hbud _, hend 0 h0, hend 1 h1⟩, hrect _⟩
  have hhalf : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  refine t18d1r4r_not_strictRestoration_of_buffers _ _ (fun _ => rfl) _ P (u := ⟨1 / 2, hhalf⟩)
    ?_ (hs.1 P hadm).2
  show 0 < max 0 (1 / 2 - ‖(y + |1 - 2 * (1 / 2 : ℝ)| • e) - y‖)
  norm_num

/-- **The universal statement stays false after adding the paper's support clause and positive
finite budgets to the contract** (closed `F`, `0 < β`, `0 < ℓm ≤ ℓp`; one capped good level of
one threshold of the record's range). -/
theorem t18d1r4_restore_forall_false_supp (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {ι : ℤ → Type}
    (v : ℤ → Space p.d) (a b ρc H α β ℓm ℓp ξ : ℝ) {F : Set (Space p.d)} (S : Set (Space p.d))
    (hF : IsClosed F) (hβ : 0 < β) (hℓ : 0 < ℓm ∧ ℓm ≤ ℓp)
    {b₂ : ℝ} (hb : T18PDaRange p D E b₂) {j : ℤ}
    (hj : j ∈ t18pdaCapLevels p D E c ARev pRev b₂) :
    ¬ ∀ Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d,
      (∀ σ y J k, T18D1R4Ctr (Θ σ y J k) a b y J ρc H α β ℓm ℓp ξ F S ∧
        tsupport (Θ σ y J k).base.f ⊆ (Θ σ y J k).base.W ∧
        0 < (Θ σ y J k).base.rInactive ∧ (Θ σ y J k).base.rInactive < ⊤ ∧
        0 < (Θ σ y J k).base.rGeneral ∧ (Θ σ y J k).base.rGeneral < ⊤) →
        T18D1R4Restore p D E c ARev pRev ρ Θ v := by
  intro hall
  refine t18d1r4r_not_restoreOn_of_empty p D E c hp hρ0 hρ1 _
    (fun _ y _ (_ : ι _) => t18d1r4rBadTriv y ρc H α β ℓm ℓp F) v
    (fun σ y J k => t18d1r4r_badTriv_event D E _ y y ρc H α β ℓm ℓp F) hb hj (hall _ ?_)
  intro σ y J k
  obtain ⟨hs, h1, h2, h3, h4, -⟩ := t18d1r4r_badTriv_supp_budgets y ρc H α β ℓm ℓp F
  exact ⟨t18d1r4r_badTriv_ctr a b y J ρc H α β ℓm ℓp ξ S hF hβ hℓ, hs, h1, h2, h3, h4⟩

end PositiveQMetric

#print axioms PositiveQMetric.t18d1r4r_not_strictRestoration
#print axioms PositiveQMetric.t18d1r4r_localWorkingEvent_eq_empty
#print axioms PositiveQMetric.t18d1r4r_event_eq_empty
#print axioms PositiveQMetric.t18d1r4r_wlEvent_eq_empty
#print axioms PositiveQMetric.t18d1r4rSpoil_ctr
#print axioms PositiveQMetric.t18d1r4rSpoilAt_event_eq_empty
#print axioms PositiveQMetric.t18d1r4r_exists_spoil
#print axioms PositiveQMetric.t18d1r4r_not_restorationOn_of_false
#print axioms PositiveQMetric.t18d1r4r_not_restoreOn_of_empty
#print axioms PositiveQMetric.t18d1r4r_restore_iff_vacuous_of_empty
#print axioms PositiveQMetric.t18d1r4r_not_restorationOn_of_imp_empty
#print axioms PositiveQMetric.t18d1r4_restore_holds_false
#print axioms PositiveQMetric.t18d1r4_restore_forall_false
#print axioms PositiveQMetric.t18d1r4r_isClosed_codeClass
#print axioms PositiveQMetric.t18d1r4r_nearTriv_ctr
#print axioms PositiveQMetric.t18d1r4r_nearTriv_event
#print axioms PositiveQMetric.t18d1r4r_restore_nearTriv
#print axioms PositiveQMetric.t18d1r4r_target_nearTriv
#print axioms PositiveQMetric.t18d1r4_restore_forall_false'
#print axioms PositiveQMetric.t18d1r4r_not_strictRestoration_of_buffers
#print axioms PositiveQMetric.t18d1r4r_badTriv_ctr
#print axioms PositiveQMetric.t18d1r4r_badTriv_supp_budgets
#print axioms PositiveQMetric.t18d1r4r_badTriv_event
#print axioms PositiveQMetric.t18d1r4_restore_forall_false_supp
