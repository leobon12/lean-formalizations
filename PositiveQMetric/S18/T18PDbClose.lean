import PositiveQMetric.S18.T18WL
import PositiveQMetric.S18.T18PDbPlug
import PositiveQMetric.S09.R7FieldOneT12Three

/-!
# D2 T18-PDb-CLOSE: the two hypotheses of `t18pdb_hbadL` for canonical pairs

Finishing plan (`planning/FINISHING-PLAN.md`, task D2, field 4). `t18pdb_hbadL`
(`S18/T18PDbField.lean`) proves the record field `hbadL` for SV-18.15's working-cover failure
`badL := t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ` from two hypotheses:
* `hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G` (Lemma 2.9, dense form);
* `hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp`
  (Lemma 13.14, capped form).

Here both are discharged for every canonical `PreStrong` pair `(D, E)` and every nonnegative
rescaling profile `c` of `E` (the quantifiers of `ASM5PairPredecessorField`), with
* `Work := t18wlWork p D E Θ` — SV-18's working events of the pair for any countable profile
  family `Θ` fitting the annuli `ann z (a 64^j) (b 64^j)`, `0 < a < 1 < b` (T18-WL);
* `G := t18pdbGoodLevels p q₀ Work` — Lemma 2.9's good levels, `q₀ = q₀(d, a, b)` fixed before the
  pair and the family;
* every span constant `AUp ≥ AH₀(D, E, c)` (so the record's `∃ AUp ≥ A₀` can be met).

Ingredients (all committed):
* the A-form transfer bundle from `0 < Q p` alone: `S01.s09_xferS11InputsA_holds` with
  `S11.s10f_stdCappedInput_of_pinnedCore`, `S01.s09_pinnedCore_holds`, `s09_uniformEstimates_holds`
  (round 7, 236f4ffb1); bounded metric balls for canonical rules by
  `Interfaces.I13CanonicalBoundedBallsInput_holdsA`;
* `hwork`: `t18wl_denseWorking` (T18-WL, c6930888c);
* `hspan`: `S01.t15conv_s18CappedSpan` (T15-CONV, every `AH ≥ AH₀`) with the annulus-box core
  moments `S15.t13acm_coreMomentsField` (T13-ACM), whose one open input is the full-annulus
  prelimit moments `S15.T13ACMPrelimitAnnulusMoments p` — the clip `K_{80 e₁, 64}` instance of
  field 2 (`T131MPrelimitCoreMoments p`, `S15.t13acm_prelimitAnnulus_of_t131m`).

So `hwork` is PROVED from `0 < Q p`; `hspan` is CONDITIONAL on `T13ACMPrelimitAnnulusMoments p`
(implied by field 2 of the plan of record). Lemma 13.14 rests on (13.1) in the paper as well
(text 3424–3462: the proof of Lemma 13.14 bounds the inner spans by `Σ q^j s_j Y_j` with the core masses
`Y_j` of (13.1), text 2759), so this dependency is
the paper's, not an artefact.

Main results:
* `t18pdbc_xferA`, `t18pdbc_boundedBalls`: the bundle and bounded balls from `0 < Q p`;
* **`t18pdbc_denseWorking`**: `hwork` for canonical pairs (no input but `0 < Q p`);
* **`t18pdbc_cappedSpan`**, `t18pdbc_cappedSpan_of_field2`: `hspan` for canonical pairs at every
  `AUp ≥ AH₀`;
* **`t18pdbc_hypotheses`**: both at once, in the quantifier order of the record;
* **`t18pdbc_hbadL`**, **`t18pdbc_hbadL_union`**: the record field `hbadL` for
  `badL = t18pdbBadL …` (resp. `t18pdbBadL … ∪ Ex`, the form R2 fixes inside the record);
  `…_of_field2`: the same from field 2.

Probes of the finishing plan §C.2 (recorded in `planning/reports/D2-PDbClose.md`): none fires
on the two hypotheses. The vacuity probe identifies one *choice* that is not part of D2: the
label clause of `t18pdbBadL` is asked only when `G` is dense, and `G` is empty for a profile
family that is empty at some site (`t18pdbc_goodLevels_empty_of_site`, `t18pdbc_badL_eq_span`);
the content of `hbadL`'s label clause therefore depends on Proposition 13.19's marginal bound
`T18PDbMarginalBound p q₀ Work Gprof` (task D1), exactly as `t18pdb_not_badL_of_record` uses it.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-! ## The bundle and bounded balls from `0 < Q p` -/

/-- **XFER-1's A-form bundle from `0 < Q p` alone** (round 7: `UniformEstimates`, `pinnedCore`,
`S11StdCappedInput`). -/
theorem t18pdbc_xferA (p : Parameters) (hQ : 0 < Q p) : XferS11InputsA p :=
  S01.s09_xferS11InputsA_holds p hQ
    (S11.s10f_stdCappedInput_of_pinnedCore p (s09_uniformEstimates_holds p hQ)
      (S01.s09_pinnedCore_holds p hQ))

/-- **Bounded metric balls for canonical rules from `0 < Q p`.** -/
theorem t18pdbc_boundedBalls (p : Parameters) (hQ : 0 < Q p) : I13CanonicalBoundedBallsInput p :=
  I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ)

/-! ## Hypothesis 1: Lemma 2.9 for the working events, dense form -/

/-- **`hwork` for canonical pairs**: for `0 < a < 1 < b` there is `q₀ > 0` (depending only on
`d, a, b`) such that for every canonical `PreStrong` pair `(D, E)` and every countable profile
family `Θ` fitting the annuli `ann z (a 64^j) (b 64^j)`, SV-18's working events
`t18wlWork p D E Θ` satisfy Lemma 2.9's dense input at the good levels
`t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)`. -/
theorem t18pdbc_denseWorking (p : Parameters) (hQ : 0 < Q p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb1 : 1 < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d),
        (∀ z j k, (Θ z j k).Fits a b z j) →
        S18DenseWorkingLabelConcentrationInput (i11Law p) (t18wlWork p D E Θ)
          (t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)) := by
  obtain ⟨q₀, hq₀, hW⟩ := t18wl_denseWorking p ha ha1 hb1
  have hBB := t18pdbc_boundedBalls p hQ
  exact ⟨q₀, hq₀, fun D E hD hDpre hE hEpre ι _ Θ hΘ =>
    hW D E hDpre hEpre (hBB D hD) (hBB E hE) Θ hΘ⟩

/-! ## Hypothesis 2: Lemma 13.14, capped form -/

/-- **`hspan` for canonical pairs** at every span constant above a threshold: for a canonical
`PreStrong` pair `(D, E)` and a nonnegative rescaling profile `c` of `E`, from `0 < Q p` and the
full-annulus prelimit moments (T13-ACM's input, the clip `K_{80 e₁, 64}` of field 2). -/
theorem t18pdbc_cappedSpan (p : Parameters) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMoments p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c) :
    ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp := by
  have xfer := t18pdbc_xferA p hQ
  have hcore := S15.t13acm_coreMomentsField p xfer (s09_uniformEstimates_holds p hQ) hpre
  obtain ⟨AH₀, hAH⟩ := S01.t15conv_s18CappedSpan p xfer hcore hD hDpre hE hEpre hc0 hprof
  exact ⟨max AH₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun AUp hA => hAH AUp ((le_max_left _ _).trans hA)⟩

/-- `hspan` for canonical pairs from field 2 of the plan of record (`T131MPrelimitCoreMoments p`). -/
theorem t18pdbc_cappedSpan_of_field2 (p : Parameters) (hQ : 0 < Q p)
    (hT : T131MPrelimitCoreMoments p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c) :
    ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp :=
  t18pdbc_cappedSpan p hQ (S15.t13acm_prelimitAnnulus_of_t131m p hT) hD hDpre hE hEpre hc0 hprof

/-! ## Both hypotheses, in the record's quantifier order -/

/-- **The two hypotheses of `t18pdb_hbadL` for canonical pairs**: `q₀ = q₀(d, a, b)` first, then
for every canonical `PreStrong` pair and nonnegative rescaling profile `c` of `E` a threshold
`AH₀`, and for every `AUp ≥ AH₀` and every fitting profile family `Θ`, both inputs. -/
theorem t18pdbc_hypotheses (p : Parameters) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMoments p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb1 : 1 < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d),
          (∀ z j k, (Θ z j k).Fits a b z j) →
          S18DenseWorkingLabelConcentrationInput (i11Law p) (t18wlWork p D E Θ)
              (t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)) ∧
            S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp := by
  obtain ⟨q₀, hq₀, hW⟩ := t18pdbc_denseWorking p hQ ha ha1 hb1
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, hS⟩ := t18pdbc_cappedSpan p hQ hpre hD hDpre hE hEpre hc0 hprof
  exact ⟨AH₀, hAH₀, fun AUp hA ι _ Θ hΘ => ⟨hW D E hD hDpre hE hEpre Θ hΘ, hS AUp hA⟩⟩

/-! ## The record field `hbadL` for canonical pairs -/

/-- **The record field `hbadL` for canonical pairs** (`badL := t18pdbBadL …` with SV-18's working
events of the pair and Lemma 2.9's good levels): for every `AUp ≥ AH₀`, fitting `Θ`, `pUp > 0`,
cap `Lcap` and margin `ρ > 0` there is `ε₀ > 0` such that the field holds for every `εMax₀ ≤ ε₀`. -/
theorem t18pdbc_hbadL (p : Parameters) (hQ : 0 < Q p) (hpre : S15.T13ACMPrelimitAnnulusMoments p)
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d),
          (∀ z j k, (Θ z j k).Fits a b z j) →
          ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
            (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) (t18wlWork p D E Θ)
              (t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)) AUp Lcap ρ ε R) ≤ pUp / 24 := by
  obtain ⟨q₀, hq₀, hH⟩ := t18pdbc_hypotheses p hQ hpre ha ha1 hb1
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, hX⟩ := hH D E hD hDpre hE hEpre c hc0 hprof
  refine ⟨AH₀, hAH₀, fun AUp hA ι _ Θ hΘ pUp hpUp Lcap ρ hρ => ?_⟩
  obtain ⟨hwork, hspan⟩ := hX AUp hA Θ hΘ
  exact t18pdb_hbadL p D c _ _ hpUp hwork hspan Lcap hρ

/-- **`hbadL` for `badL = t18pdbBadL … ∪ Ex`** (the form the retyped record fixes, R2): further
failure events `Ex` of probability `≤ pUp/48` below `εMax₀ ≤ ε₀`. -/
theorem t18pdbc_hbadL_union (p : Parameters) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMoments p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb1 : 1 < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d),
          (∀ z j k, (Θ z j k).Fits a b z j) →
          ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
            (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
            ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
              (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) (t18wlWork p D E Θ)
                (t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)) AUp Lcap ρ ε R ∪ Ex ε R) ≤
                  pUp / 24 := by
  obtain ⟨q₀, hq₀, hH⟩ := t18pdbc_hypotheses p hQ hpre ha ha1 hb1
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, hX⟩ := hH D E hD hDpre hE hEpre c hc0 hprof
  refine ⟨AH₀, hAH₀, fun AUp hA ι _ Θ hΘ pUp hpUp Lcap ρ hρ => ?_⟩
  obtain ⟨hwork, hspan⟩ := hX AUp hA Θ hΘ
  exact t18pdb_hbadL_union p D c _ _ hpUp hwork hspan Lcap hρ

/-- `t18pdbc_hbadL` from field 2 of the plan of record. -/
theorem t18pdbc_hbadL_of_field2 (p : Parameters) (hQ : 0 < Q p) (hT : T131MPrelimitCoreMoments p)
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d),
          (∀ z j k, (Θ z j k).Fits a b z j) →
          ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
            (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) (t18wlWork p D E Θ)
              (t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)) AUp Lcap ρ ε R) ≤ pUp / 24 :=
  t18pdbc_hbadL p hQ (S15.t13acm_prelimitAnnulus_of_t131m p hT) ha ha1 hb1

/-- `t18pdbc_hbadL_union` from field 2 of the plan of record. -/
theorem t18pdbc_hbadL_union_of_field2 (p : Parameters) (hQ : 0 < Q p)
    (hT : T131MPrelimitCoreMoments p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ {ι : Type*} [Countable ι] (Θ : Space p.d → ℤ → ι → T18WLData p.d),
          (∀ z j k, (Θ z j k).Fits a b z j) →
          ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
            (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
            ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
              (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) (t18wlWork p D E Θ)
                (t18pdbGoodLevels p q₀ (t18wlWork p D E Θ)) AUp Lcap ρ ε R ∪ Ex ε R) ≤
                  pUp / 24 :=
  t18pdbc_hbadL_union p hQ (S15.t13acm_prelimitAnnulus_of_t131m p hT) ha ha1 hb1

/-! ## Probe record (§C.2 vacuity): the label clause needs a site-complete profile family

The record field `hbadL` alone is met by `badL = ∅`; its content is the choice
`badL = t18pdbBadL …`. Inside that event the label clause is asked only when the good levels are
dense (`T18PDbMarginalDenseAt`). The good levels quantify over **every** site `z`, so a profile
family that is empty at one site of a level makes that level bad (for `q₀ < 1`), as T21-R5W found
for grid-supported labels (`t21r5w_allSiteLevels_grid_empty`). Then the event reduces to the span
failure. So D2's theorems are true for every fitting `Θ`, but their label content requires the
marginal bound `T18PDbMarginalBound p q₀ (t18wlWork p D E Θ) Gprof` (task D1), which forces the
profile levels into `G`. -/

/-- A level at which the profile family is empty at some site is not good (`q₀ < 1`). -/
theorem t18pdbc_not_goodLevel_of_site (p : Parameters) (D E : Rule p) {ι : Type*}
    (Θ : Space p.d → ℤ → ι → T18WLData p.d) {q₀ : ℝ} (hq₀ : q₀ < 1) {z : Space p.d} {j : ℤ}
    (hz : IsEmpty ι ∨ ∀ k, t18wlEvent D E ((64 : ℝ) ^ j) z (Θ z j k) = ∅) :
    j ∉ t18pdbGoodLevels p q₀ (t18wlWork p D E Θ) := by
  intro hj
  have huniv : {h | ¬ t18wlWork p D E Θ h z j} = univ := by
    refine eq_univ_of_forall fun h ⟨k, hk⟩ => ?_
    rcases hz with hι | hz
    · exact hι.elim k
    · rw [hz k] at hk; exact hk
  have h := hj z
  rw [huniv, measure_univ] at h
  have := (ENNReal.one_le_ofReal).1 h
  linarith

/-- **For an empty profile family the good levels are empty** (`q₀ < 1`). -/
theorem t18pdbc_goodLevels_empty_of_site (p : Parameters) (D E : Rule p) {ι : Type*} [IsEmpty ι]
    (Θ : Space p.d → ℤ → ι → T18WLData p.d) {q₀ : ℝ} (hq₀ : q₀ < 1) :
    t18pdbGoodLevels p q₀ (t18wlWork p D E Θ) = ∅ :=
  eq_empty_of_forall_notMem fun j =>
    t18pdbc_not_goodLevel_of_site p D E Θ hq₀ (z := 0) (j := j) (Or.inl inferInstance)

/-- **With no good levels the working-cover failure is the span failure alone**: the label clause
of `t18pdbBadL` is vacuous unless the good levels are dense. -/
theorem t18pdbc_badL_eq_span {d : ℕ} {Ω : Type*} (A : Ω → ExtMetric (Space d))
    (s : ℝ → Space d → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop) {G : Set ℤ} (AH Lcap ρ ε R : ℝ)
    (hG : ¬ T18PDbMarginalDenseAt G ε R) :
    t18pdbBadL A s Work G AH Lcap ρ ε R =
      {ω | ¬ CappedSpanEvent (A ω) (fun r z => s r z ω) AH Lcap ρ R ε (s R 0 ω)} := by
  ext ω
  simp only [t18pdbBadL, mem_union, mem_ofPred_eq]
  exact ⟨fun h => h.resolve_left fun h' => hG h'.1, Or.inr⟩

/-- `T18PDbMarginalDenseAt ∅` never holds. -/
theorem t18pdbc_not_marginalDense_empty (ε R : ℝ) : ¬ T18PDbMarginalDenseAt (∅ : Set ℤ) ε R := by
  intro h
  unfold T18PDbMarginalDenseAt at h
  rw [inter_empty, ncard_empty, Nat.cast_zero] at h
  have : (0 : ℝ) ≤ (1 / 4 : ℝ) * ((scaleWin ε R).ncard : ℝ) := by positivity
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.t18pdbc_xferA
#print axioms PositiveQMetric.t18pdbc_boundedBalls
#print axioms PositiveQMetric.t18pdbc_denseWorking
#print axioms PositiveQMetric.t18pdbc_cappedSpan
#print axioms PositiveQMetric.t18pdbc_cappedSpan_of_field2
#print axioms PositiveQMetric.t18pdbc_hypotheses
#print axioms PositiveQMetric.t18pdbc_hbadL
#print axioms PositiveQMetric.t18pdbc_hbadL_union
#print axioms PositiveQMetric.t18pdbc_hbadL_of_field2
#print axioms PositiveQMetric.t18pdbc_hbadL_union_of_field2
#print axioms PositiveQMetric.t18pdbc_not_goodLevel_of_site
#print axioms PositiveQMetric.t18pdbc_goodLevels_empty_of_site
#print axioms PositiveQMetric.t18pdbc_badL_eq_span
#print axioms PositiveQMetric.t18pdbc_not_marginalDense_empty
