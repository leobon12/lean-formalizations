import PositiveQMetric.S18.T18O1Place
import PositiveQMetric.S18.T18PDbClose

/-!
# O1-L1328, part 2: Lemma 13.28 in the existential form of QAUDIT-9 §I4

**Target** (obligation O1, `t18_lemma1328`, §I4 verbatim with §I2's contract written locally as
`T18O1C5Ctr`): there are label constants `K`, profiles `fL`, activity regions `UL` and a family of
R4-a label data `Θ σ z J k` such that every datum satisfies the C5 contract at `(z, 64^J)`, every
profile is supported in the Euclidean ball `B(z, 64^J)`, and the family restores the relaxed reverse
witness at every trial centre (`T18D1R4Restore … Θ v`).

**Proved here** (`t18o1_lemma1328`), CONDITIONAL on one named hypothesis
`T18O1PlacedRestorationInput`: Lemma 13.28 at one prescribed failure probability `η` for a family of
**unit templates placed at the labels** (§I2's design), with the trial centres **inside the label's
band** (the paper's "prescribed interior boxes"), at a strict reserve `ρ'` and on a set `T'` of
protected-mark thresholds below the record's range, both chosen by the prover (the paper's
"thresholds strictly between c∗ and C, with reserves", 4389–4390). This is Proposition 13.19 run with
strict reserves on the protected mark, Lemmas 13.21–13.27 and the finite prefix: the paper's content
of the lemma, no weaker.

The steps proved here:
1. **Contract and support by construction** (`S18/T18O1Place.lean`): placed templates satisfy
   `T18O1C5Ctr` (`t18o1_place_ctr`) and the support clause (`t18o1_place_supp`).
2. **No diagonal in `σ` is needed** (`t18o1_restore_union`): the label index is countable, so the
   families of all failure probabilities `η_n = 1/(n+1)` are merged into one family indexed by
   `Nat.pair n k`; its working event contains each family's working event. (SIMPLER than the paper's
   finite family plus diagonal choice: a countable family is allowed by `T18D1R4Restore`.)
3. **Restoration does not depend on the shift, the reserve or the threshold set**
   (`t18o1_restore_change`): restoration with one shift `v'`, reserve `ρ'` and lower threshold set
   `T'` gives, through D1-R4's amplification on `T'` (`t18d1r4_goodLevels_of_restoreOn`: T18-TA, the
   proved fine transfer, Lemma 13.30's capped clause), the marginal bound at the capped good levels of
   `T'`, hence of every threshold of the range (`t18o1_marks_of_restoreOn`); the marginal bound gives
   restoration with **any** shift `v` and reserve `ρ` by monotonicity (`t18o1_restore_of_marks`). So
   `T18D1R4Restore` is equivalent to the marginal bound (`t18o1_restore_iff_marks`).

**Finding (IMPRECISE in §I4).** With §I4's `hv : cubicalRadius (v J) = 64^J` and §I2's band
`b_f < 1`, every trial centre admitted by T18-TA's restoration clause with admission factor
`θ < 1 − b_f` lies **outside** the band of every contract datum at the shifted label
(`t18o1_target_trial_outside_band`), so the witness cannot be used by the label's working event
(D1-R4's F3 needs `a + θ < r₀ < b − θ`). This is harmless for the statement, by step 3, but the
paper's route needs the trial centre inside the band: the named hypothesis uses an inner shift `v'`
with `a_f + θa < r₀ < b_f − θa`, and its trial centres lie strictly inside the band
(`t18o1_trial_in_band`). Similarly §I4's reserve `ρ` is universally quantified; for
`ρ · b₂ ≤ C(D,E)⁻¹` the relaxed witness carries no strict discrepancy, so the hypothesis takes its own
reserve `ρ'` (again harmless by step 3).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## The named hypothesis -/

/-- **The one named hypothesis of O1: Lemma 13.28 at one failure probability for placed unit
templates, with the trial centres inside the label's band.** There are label constants `K`, an
admission factor `θa > 0`, an inner shift `v'` (`cubicalRadius (v' J) = r₀ 64^J` with
`a_f + θa < r₀ < b_f − θa`), a strict reserve `ρ' ∈ (0, 1)` and a set `T'` of protected-mark
thresholds below every threshold of the record's range (`∀ b₂ ∈ range, ∃ b₂' ∈ T', b₂' ≤ b₂`; e.g.
`T' = {C(E,D)/2}` when that bottom is in the range, `t18o1_coinitial_bottom`, or `T' = range`) such
that for every failure probability `η > 0` there are unit templates `T σ k` (one countable family per
microscopic shift `σ`) satisfying the unit contract and a threshold `σR` with: for every `σ ≥ σR`,
`b₂ ∈ T'`, reverse capped good level `j` of `b₂`, centre `z` and trial centre `x` with
`‖x − z‖ ≤ θa 64^{j+σ}`, a relaxed reverse witness at `x` (radius `64^j`, reserve `ρ'`) without the
working event of any template placed at the label `(z + v'(j+σ), 64^{j+σ})` has probability `≤ η`.

Paper content (4091–4168, used in Prop. 13.31 at 4389–4392 "protected-mark ratio thresholds strictly
between c∗ and C, with reserves"): Proposition 13.19 with strict reserves on the protected mark found
in the interior trial box (the protected-star construction, the wall certificate of Definition 13.24,
the order of choices (13.18)–(13.21)), Lemmas 13.21–13.27 (compact arm classes, persistence, port
access, finite sufficiency, the countable profile family and measurable working events, the
finite-prefix principle), uniformly over the relatively compact family of laws. -/
def T18O1PlacedRestorationInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (c₁ ARev pRev : ℝ) : Prop :=
  ∃ (K : T18O1C5Consts) (θa r₀ ρ' : ℝ) (v' : ℤ → Space p.d) (T' : Set ℝ),
    0 < θa ∧ K.a_f + θa < r₀ ∧ r₀ + θa < K.b_f ∧
    (∀ J, cubicalRadius (v' J) = r₀ * (64 : ℝ) ^ J) ∧ 0 < ρ' ∧ ρ' < 1 ∧
    (∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∃ b₂' ∈ T', b₂' ≤ b₂) ∧
    ∀ η : ℝ, 0 < η → ∃ (T : ℤ → ℕ → T18O1Template p.d) (σR : ℤ),
      (∀ σ k, T18O1TemplateOK K (T σ k)) ∧
      ∀ σ : ℤ, σR ≤ σ → ∀ b₂ ∈ T', ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂, ∀ z x : Space p.d,
          ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
          i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
            {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v' (j + σ))
              (t18o1Place p.ξ.1 c c₁ K (T σ k) (z + v' (j + σ)) ((64 : ℝ) ^ (j + σ)))}) ≤
            ENNReal.ofReal η

/-- When the bottom `C(E,D)/2` of the record's range belongs to the range (`C(D,E)·C(E,D) > 2`),
the single threshold `{C(E,D)/2}` lies below every threshold of the range. -/
theorem t18o1_coinitial_bottom (p : Parameters) (D E : Rule p) :
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∃ b₂' ∈ ({i11Upper p E D / 2} : Set ℝ), b₂' ≤ b₂ :=
  fun _ hb => ⟨_, rfl, hb.2.1⟩

/-- The whole range lies below itself. -/
theorem t18o1_coinitial_range (p : Parameters) (D E : Rule p) :
    ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∃ b₂' ∈ {b | T18PDaRange p D E b}, b₂' ≤ b₂ :=
  fun b₂ hb => ⟨b₂, hb, le_rfl⟩

/-! ## Geometry of the trial centres -/

theorem t18o1_cr_neg {d : ℕ} (v : Space d) : cubicalRadius (-v) = cubicalRadius v := by
  have := t18o1_cr_smul (-1) v
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

/-- **In the hypothesis's geometry the trial centres lie strictly inside the band** of the label
`(z + v', r)`: `a_f r < ρ(x − (z + v')) < b_f r`. -/
theorem t18o1_trial_in_band {d : ℕ} {a_f b_f θa r₀ r : ℝ} (hr : 0 < r) (hlo : a_f + θa < r₀)
    (hhi : r₀ + θa < b_f) {z x v' : Space d} (hv' : cubicalRadius v' = r₀ * r)
    (hx : ‖x - z‖ ≤ θa * r) :
    a_f * r < cubicalRadius (x - (z + v')) ∧ cubicalRadius (x - (z + v')) < b_f * r := by
  have hxz : cubicalRadius (x - z) ≤ θa * r := (cubicalRadius_le_norm _).trans hx
  have h1 : cubicalRadius v' ≤ cubicalRadius (x - (z + v')) + cubicalRadius (x - z) := by
    have := cubicalRadius_sub_le (z + v') x z
    rwa [add_sub_cancel_left, cubicalRadius_sub_comm (z + v') x] at this
  have h2 : cubicalRadius (x - (z + v')) ≤ cubicalRadius (x - z) + cubicalRadius v' := by
    have := cubicalRadius_sub_le x z (z + v')
    rwa [show z - (z + v') = -v' by abel, t18o1_cr_neg] at this
  constructor <;> nlinarith

/-- **In §I4's geometry the trial centres lie outside the band** (finding IMPRECISE): with
`cubicalRadius (v J) = 64^J` and admission factor `θ < 1 − b_f`, an admitted trial centre is not in
the closure of the metric-carrying regions of any C5 datum at the shifted label `(z + v J, 64^J)`;
by locality the label's working event cannot use the witness. -/
theorem t18o1_target_trial_outside_band {d : ℕ} (ξ : ℝ) (c : ℝ → ℝ) (K : T18O1C5Consts)
    (θ₁ : T18PDc3bArmData d) {fL : Space d → ℝ} {UL : Set (Space d)} {c₁ θ : ℝ} {J : ℤ}
    {z x v : Space d} (hv : cubicalRadius v = (64 : ℝ) ^ J) (hθ : θ < 1 - K.b_f)
    (hctr : T18O1C5Ctr ξ c K θ₁ (z + v) ((64 : ℝ) ^ J) fL UL c₁)
    (hx : ‖x - z‖ ≤ θ * (64 : ℝ) ^ J) :
    x ∉ closure (θ₁.base.B ∪ θ₁.base.Bt ∪ θ₁.base.Ui) := by
  intro hmem
  have hr : 0 < (64 : ℝ) ^ J := zpow_pos (by norm_num) J
  have hb := (hctr.band hmem).2
  have hxz : cubicalRadius (x - z) ≤ θ * (64 : ℝ) ^ J := (cubicalRadius_le_norm _).trans hx
  have h1 : cubicalRadius v ≤ cubicalRadius (x - (z + v)) + cubicalRadius (x - z) := by
    have := cubicalRadius_sub_le (z + v) x z
    rwa [add_sub_cancel_left, cubicalRadius_sub_comm (z + v) x] at this
  nlinarith

/-! ## Restoration and the marginal bound -/

/-- **The marginal bound gives restoration with any shift** (monotonicity: the relaxed event is
dropped). -/
theorem t18o1_restore_of_marks (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ARev pRev ρ : ℝ)
    {ι : ℤ → Type} (Θ : (σ : ℤ) → Space p.d → ℤ → ι σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hM : ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (t18pdc3bWork p D E (Θ σ)) σ) :
    T18D1R4Restore p D E c ARev pRev ρ Θ v := by
  refine ⟨1, one_pos, fun η hη => ?_⟩
  obtain ⟨σ₀, hσ₀⟩ := hM η hη
  refine ⟨σ₀, fun σ hσ b₂ hb j hj z x _ => ?_⟩
  have hgood := hσ₀ σ hσ b₂ hb j hj (z + v (j + σ))
  refine le_trans (measure_mono fun h hh => ?_) hgood
  exact hh.2

/-- **Restoration is equivalent to the marginal bound** at the shifted capped good levels (for any
shift `v`): `⇒` is D1-R4's amplification, `⇐` is `t18o1_restore_of_marks`. -/
theorem t18o1_restore_iff_marks (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d) (v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k)) :
    T18D1R4Restore p D E c ARev pRev ρ Θ v ↔
      ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
        T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (t18pdc3bWork p D E (Θ σ)) σ := by
  have hBB := t18pdbc_boundedBalls p hQ
  constructor
  · intro H
    exact t18d1r4_trialRadiusMarks_of_restore p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c hp hp1
      hρ0 hρ1 (ι := fun _ => ℕ) Θ v hΘ hΘa H
  · exact t18o1_restore_of_marks p D E c ARev pRev ρ Θ v

/-- **Restoration on a lower threshold set gives the marginal bound on the whole range**: restoration
with any reserve `ρ' ∈ (0,1)`, any shift `v'` and any threshold set `T'` lying below every threshold of
the range gives, through D1-R4's amplification on `T'` (`t18d1r4_goodLevels_of_restoreOn`), the
marginal bound at the levels of `T'`, hence at the levels of every threshold of the range (the
capped good levels decrease in the threshold, `t18pda_cappedGoodLevels_antitone`). -/
theorem t18o1_marks_of_restoreOn (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {ARev pRev ρ' : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ') (hρ1 : ρ' < 1)
    (T' : Set ℝ) (hT' : ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∃ b₂' ∈ T', b₂' ≤ b₂)
    (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d) (v' : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4RestoreOn p D E c ARev pRev ρ' T' Θ v') :
    ∀ q₀ : ℝ, 0 < q₀ → ∃ σ₀ : ℤ, ∀ σ : ℤ, σ₀ ≤ σ →
      T18PDaTrialRadiusMarks p D E c ARev pRev q₀ (t18pdc3bWork p D E (Θ σ)) σ := by
  have hBB := t18pdbc_boundedBalls p hQ
  intro q₀ hq₀
  obtain ⟨σ₀, hσ₀⟩ := t18d1r4_goodLevels_of_restoreOn p hD hE hDpre hEpre (hBB D hD) (hBB E hE) c
    hp hp1 hρ0 hρ1 T' (ι := fun _ => ℕ) Θ v' hΘ hΘa H q₀ hq₀
  refine ⟨σ₀, fun σ hσ b₂ hb j hj => ?_⟩
  obtain ⟨b₂', hb₂', hle⟩ := hT' b₂ hb
  exact hσ₀ σ hσ b₂' hb₂' j
    (t18pda_cappedGoodLevels_antitone (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev hle hj)

/-- **Restoration does not depend on the placement shift, the reserve or the threshold set**:
restoration on a lower threshold set `T'` with reserve `ρ'` and shift `v'` gives restoration on the
whole range with any reserve `ρ` and any shift `v`. -/
theorem t18o1_restore_change (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {ARev pRev ρ' : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ') (hρ1 : ρ' < 1)
    (T' : Set ℝ) (hT' : ∀ b₂ : ℝ, T18PDaRange p D E b₂ → ∃ b₂' ∈ T', b₂' ≤ b₂)
    (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d) (v' : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4RestoreOn p D E c ARev pRev ρ' T' Θ v') (ρ : ℝ) (v : ℤ → Space p.d) :
    T18D1R4Restore p D E c ARev pRev ρ Θ v :=
  t18o1_restore_of_marks p D E c ARev pRev ρ Θ v
    (t18o1_marks_of_restoreOn p hQ hD hDpre hE hEpre c hp hp1 hρ0 hρ1 T' hT' Θ v' hΘ hΘa H)

/-- **Restoration does not depend on the placement shift** (the special case `T' = range`,
`ρ' = ρ`). -/
theorem t18o1_restore_shift (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) {ARev pRev ρ : ℝ} (hp : 0 < pRev) (hp1 : pRev ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d) (v' v : ℤ → Space p.d)
    (hΘ : ∀ σ z j k, (Θ σ z j k).base.Admissible) (hΘa : ∀ σ z j k, T18D1R4ArmAdm (Θ σ z j k))
    (H : T18D1R4Restore p D E c ARev pRev ρ Θ v') :
    T18D1R4Restore p D E c ARev pRev ρ Θ v :=
  t18o1_restore_change p hQ hD hDpre hE hEpre c hp hp1 hρ0 hρ1 _ (t18o1_coinitial_range p D E) Θ v'
    hΘ hΘa H ρ v

/-! ## The union of the families of all failure probabilities -/

/-- The merged template family: index `m` codes the failure level `n = (unpair m).1` and the
template `k = (unpair m).2` of that level. -/
def t18o1Merge {d : ℕ} (T : ℕ → ℤ → ℕ → T18O1Template d) (σ : ℤ) (m : ℕ) : T18O1Template d :=
  T (Nat.unpair m).1 σ (Nat.unpair m).2

/-- **One family for every failure probability** (no diagonal in `σ`): if each level `n` has a
template family `T n` restoring at failure `1/(n+1)` beyond `σR n` (thresholds `T'`, reserve `ρ'`,
inner shift `v'`, admission factor `θa`), the merged family restores at every `η > 0`. -/
theorem t18o1_restore_union (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ ARev pRev ρ' : ℝ)
    (T' : Set ℝ) (K : T18O1C5Consts) (θa : ℝ) (hθa : 0 < θa) (v' : ℤ → Space p.d)
    (T : ℕ → ℤ → ℕ → T18O1Template p.d) (σR : ℕ → ℤ)
    (hT : ∀ n : ℕ, ∀ σ : ℤ, σR n ≤ σ → ∀ b₂ ∈ T', ∀ j ∈ t18pdaCapLevels p D E c ARev pRev b₂,
      ∀ z x : Space p.d, ‖x - z‖ ≤ θa * (64 : ℝ) ^ (j + σ) →
          i11Law p (T18D1R4DistRW p D E c ARev ρ' b₂ x j ∩
            {h | ¬ ∃ k, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v' (j + σ))
              (t18o1Place p.ξ.1 c c₁ K (T n σ k) (z + v' (j + σ)) ((64 : ℝ) ^ (j + σ)))}) ≤
            ENNReal.ofReal (1 / ((n : ℝ) + 1))) :
    T18D1R4RestoreOn p D E c ARev pRev ρ' T' (ι := fun _ => ℕ)
      (fun σ z J m => t18o1Place p.ξ.1 c c₁ K (t18o1Merge T σ m) z ((64 : ℝ) ^ J)) v' := by
  refine ⟨θa, hθa, fun η hη => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨σR n, fun σ hσ b₂ hb j hj z x hx => ?_⟩
  refine le_trans (measure_mono ?_)
    ((hT n σ hσ b₂ hb j hj z x hx).trans (ENNReal.ofReal_le_ofReal hn.le))
  rintro h ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rintro ⟨k, hk⟩
  apply h2
  show ∃ m, h ∈ t18pdc3bEvent D E ((64 : ℝ) ^ (j + σ)) (z + v' (j + σ))
    (t18o1Place p.ξ.1 c c₁ K (t18o1Merge T σ m) (z + v' (j + σ)) ((64 : ℝ) ^ (j + σ)))
  refine ⟨Nat.pair n k, ?_⟩
  simpa only [t18o1Merge, Nat.unpair_pair] using hk

/-! ## Lemma 13.28 (O1), CONDITIONAL on the named hypothesis -/

/-- **Lemma 13.28, final form (QAUDIT-9 §I4, obligation O1)**, CONDITIONAL on
`T18O1PlacedRestorationInput`. The statement is §I4's verbatim, with §I2's contract as the local copy
`T18O1C5Ctr` (identified with R8-F4Final's `T18C5Ctr` in `S18/T18O1Bridge.lean`). The family is
the merged family of placed templates; restoration with §I4's reserve `ρ`, shift `v` and the whole
range comes from the hypothesis's reserve `ρ'`, inner shift `v'` and lower thresholds `T'` by
`t18o1_restore_change`. (`hc` and `hv` are not used.) -/
theorem t18o1_lemma1328 (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (c : ℝ → ℝ) (_hc : I11RescalingProfile p E c) (c₁ : ℝ)
    (ARev pRev : ℝ) (hpRev : 0 < pRev ∧ pRev ≤ 1) (ρ : ℝ) (_hρ : 0 < ρ ∧ ρ < 1)
    (v : ℤ → Space p.d) (_hv : ∀ J, cubicalRadius (v J) = (64 : ℝ) ^ J)
    (H : T18O1PlacedRestorationInput p D E c c₁ ARev pRev) :
    ∃ (K : T18O1C5Consts) (fL : ℤ → Space p.d → ℤ → ℕ → Space p.d → ℝ)
      (UL : ℤ → Space p.d → ℤ → ℕ → Set (Space p.d))
      (Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d),
      (∀ σ z J k, T18O1C5Ctr p.ξ.1 c K (Θ σ z J k) z ((64 : ℝ) ^ J) (fL σ z J k) (UL σ z J k) c₁) ∧
      (∀ σ z J k, tsupport (fL σ z J k) ⊆ Metric.ball z ((64 : ℝ) ^ J)) ∧
      T18D1R4Restore p D E c ARev pRev ρ Θ v := by
  obtain ⟨K, θa, r₀, ρ', v', T', hθa, -, -, -, hρ0, hρ1, hT', hH⟩ := H
  choose T σR hTok hT using fun n : ℕ => hH (1 / ((n : ℝ) + 1)) (by positivity)
  set Θ : (σ : ℤ) → Space p.d → ℤ → (fun _ => ℕ) σ → T18PDc3bArmData p.d :=
    fun σ z J m => t18o1Place p.ξ.1 c c₁ K (t18o1Merge T σ m) z ((64 : ℝ) ^ J) with hΘdef
  have hr : ∀ J : ℤ, 0 < (64 : ℝ) ^ J := fun J => zpow_pos (by norm_num) J
  have hok : ∀ σ m, T18O1TemplateOK K (t18o1Merge T σ m) := fun σ m => hTok _ _ _
  have hctr : ∀ σ z J m, T18O1C5Ctr p.ξ.1 c K (Θ σ z J m) z ((64 : ℝ) ^ J) (Θ σ z J m).base.f
      (Θ σ z J m).base.U c₁ := fun σ z J m =>
    t18o1_place_ctr p.ξ.1 c c₁ K _ (hok σ m) z (hr J)
  refine ⟨K, fun σ z J m => (Θ σ z J m).base.f, fun σ z J m => (Θ σ z J m).base.U, Θ,
    hctr, fun σ z J m => t18o1_place_supp p.ξ.1 c c₁ K _ (hok σ m) z (hr J), ?_⟩
  have hU := t18o1_restore_union p D E c c₁ ARev pRev ρ' T' K θa hθa v' T σR hT
  exact t18o1_restore_change p hQ hD hDpre hE hEpre c hpRev.1 hpRev.2 hρ0 hρ1 T' hT' Θ v'
    (fun σ z J m => (hctr σ z J m).adm) (fun σ z J m => (hctr σ z J m).armAdm) hU ρ v

end PositiveQMetric

#print axioms PositiveQMetric.t18o1_trial_in_band
#print axioms PositiveQMetric.t18o1_target_trial_outside_band
#print axioms PositiveQMetric.t18o1_restore_of_marks
#print axioms PositiveQMetric.t18o1_restore_iff_marks
#print axioms PositiveQMetric.t18o1_coinitial_bottom
#print axioms PositiveQMetric.t18o1_marks_of_restoreOn
#print axioms PositiveQMetric.t18o1_restore_change
#print axioms PositiveQMetric.t18o1_restore_shift
#print axioms PositiveQMetric.t18o1_restore_union
#print axioms PositiveQMetric.t18o1_lemma1328
