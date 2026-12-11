import PositiveQMetric.S18.T18PDbClose
import PositiveQMetric.S21.T131MQChain

/-!
# D2Q-Field2Q: field 4's span envelope `hspan` and `hbadL` from field 2 in its cubical form

Ruling Q38 restates field 2 with cubical buffers (`T131MPrelimitCoreMomentsQ p`, `S21/T131MQ.lean`).
`S18/T18PDbClose.lean` derives field 4's span envelope `hspan` (`t18pdbc_cappedSpan_of_field2`) and the
bad-label bound `hbadL` (`t18pdbc_hbadL_of_field2`, `t18pdbc_hbadL_union_of_field2`) from field 2 in
its Euclidean form `T131MPrelimitCoreMoments p`. This file gives the same three conclusions, verbatim,
from `T131MPrelimitCoreMomentsQ p`.

Route. Field 2 enters `t18pdbc_cappedSpan` only through T13-ACM:
`S15.t13acm_prelimitAnnulus_of_t131m` (buffered) → `S15.t13acm_coreMomentsField` (buffered hypothesis,
buffer-free conclusion `S01.T15ConvCoreMomentsField p`) → `S01.t15conv_s18CappedSpan` (buffer-free).
The first buffer-free object on the path is therefore `S01.T15ConvCoreMomentsField p`; we branch
there:
* `t18pdbc_cappedSpan_of_core`, `t18pdbc_hypotheses_of_core`, `t18pdbc_hbadL_of_core`,
  `t18pdbc_hbadL_union_of_core`: the proofs of `t18pdbc_cappedSpan`, `t18pdbc_hypotheses`,
  `t18pdbc_hbadL`, `t18pdbc_hbadL_union` with the hypothesis `hpre` replaced by the buffer-free
  `hcore : S01.T15ConvCoreMomentsField p` (and the one T13-ACM call dropped);
* the cubical instances, through R4a-CubField's copies (`S21/T131MQChain.lean`, b4667d8cd)
  `S15.t13acm_prelimitAnnulus_of_t131mQ` and `S15.t13acm_coreMomentsFieldQ`:
  `t18pdbc_cappedSpanQ`, `t18pdbc_hbadLQ`, `t18pdbc_hbadL_unionQ` (from
  `S15.T13ACMPrelimitAnnulusMomentsQ p`) and the targets
  **`t18pdbc_cappedSpan_of_field2Q`**, **`t18pdbc_hbadL_of_field2Q`**,
  **`t18pdbc_hbadL_union_of_field2Q`** (from `T131MPrelimitCoreMomentsQ p`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-! ## The buffer-free branch: from T13-ACM's annulus-core moments field -/

/-- **`hspan` for canonical pairs from the annulus-core moments field** (`S01.T15ConvCoreMomentsField
p`, buffer-free): `t18pdbc_cappedSpan` with its T13-ACM step taken as the hypothesis. -/
theorem t18pdbc_cappedSpan_of_core (p : Parameters) (hQ : 0 < Q p)
    (hcore : S01.T15ConvCoreMomentsField p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c) :
    ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp := by
  have xfer := t18pdbc_xferA p hQ
  obtain ⟨AH₀, hAH⟩ := S01.t15conv_s18CappedSpan p xfer hcore hD hDpre hE hEpre hc0 hprof
  exact ⟨max AH₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun AUp hA => hAH AUp ((le_max_left _ _).trans hA)⟩

/-- **The two hypotheses of `t18pdb_hbadL` for canonical pairs from the annulus-core moments
field**: `t18pdbc_hypotheses` with `hpre` replaced by `hcore`. -/
theorem t18pdbc_hypotheses_of_core (p : Parameters) (hQ : 0 < Q p)
    (hcore : S01.T15ConvCoreMomentsField p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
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
  obtain ⟨AH₀, hAH₀, hS⟩ := t18pdbc_cappedSpan_of_core p hQ hcore hD hDpre hE hEpre hc0 hprof
  exact ⟨AH₀, hAH₀, fun AUp hA ι _ Θ hΘ => ⟨hW D E hD hDpre hE hEpre Θ hΘ, hS AUp hA⟩⟩

/-- **The record field `hbadL` for canonical pairs from the annulus-core moments field**:
`t18pdbc_hbadL` with `hpre` replaced by `hcore`. -/
theorem t18pdbc_hbadL_of_core (p : Parameters) (hQ : 0 < Q p)
    (hcore : S01.T15ConvCoreMomentsField p)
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
  obtain ⟨q₀, hq₀, hH⟩ := t18pdbc_hypotheses_of_core p hQ hcore ha ha1 hb1
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, hX⟩ := hH D E hD hDpre hE hEpre c hc0 hprof
  refine ⟨AH₀, hAH₀, fun AUp hA ι _ Θ hΘ pUp hpUp Lcap ρ hρ => ?_⟩
  obtain ⟨hwork, hspan⟩ := hX AUp hA Θ hΘ
  exact t18pdb_hbadL p D c _ _ hpUp hwork hspan Lcap hρ

/-- **`hbadL` for `badL = t18pdbBadL … ∪ Ex` from the annulus-core moments field**:
`t18pdbc_hbadL_union` with `hpre` replaced by `hcore`. -/
theorem t18pdbc_hbadL_union_of_core (p : Parameters) (hQ : 0 < Q p)
    (hcore : S01.T15ConvCoreMomentsField p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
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
  obtain ⟨q₀, hq₀, hH⟩ := t18pdbc_hypotheses_of_core p hQ hcore ha ha1 hb1
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, hX⟩ := hH D E hD hDpre hE hEpre c hc0 hprof
  refine ⟨AH₀, hAH₀, fun AUp hA ι _ Θ hΘ pUp hpUp Lcap ρ hρ => ?_⟩
  obtain ⟨hwork, hspan⟩ := hX AUp hA Θ hΘ
  exact t18pdb_hbadL_union p D c _ _ hpUp hwork hspan Lcap hρ

/-! ## The annulus-core moments field from the cubical full-annulus input (R4a-CubField) -/

/-- T13-ACM's annulus-core moments field from `0 < Q p` and the cubical full-annulus prelimit input
(`S15.t13acm_coreMomentsFieldQ` with the A-form bundle and Theorem 11.1(1)). -/
theorem t18pdbc_coreField_of_annulusQ (p : Parameters) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMomentsQ p) : S01.T15ConvCoreMomentsField p :=
  S15.t13acm_coreMomentsFieldQ p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ) hpre

/-- T13-ACM's annulus-core moments field from `0 < Q p` and field 2 in its cubical form. -/
theorem t18pdbc_coreField_of_field2Q (p : Parameters) (hQ : 0 < Q p)
    (hT : T131MPrelimitCoreMomentsQ p) : S01.T15ConvCoreMomentsField p :=
  t18pdbc_coreField_of_annulusQ p hQ (S15.t13acm_prelimitAnnulus_of_t131mQ p hT)

/-! ## Cubical copies of `t18pdbc_cappedSpan`, `t18pdbc_hbadL`, `t18pdbc_hbadL_union` -/

/-- `t18pdbc_cappedSpan` from the cubical full-annulus prelimit input
`S15.T13ACMPrelimitAnnulusMomentsQ p`. -/
theorem t18pdbc_cappedSpanQ (p : Parameters) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMomentsQ p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c) :
    ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp :=
  t18pdbc_cappedSpan_of_core p hQ (t18pdbc_coreField_of_annulusQ p hQ hpre) hD hDpre hE hEpre
    hc0 hprof

/-- `t18pdbc_hbadL` from the cubical full-annulus prelimit input. -/
theorem t18pdbc_hbadLQ (p : Parameters) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMomentsQ p)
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
  t18pdbc_hbadL_of_core p hQ (t18pdbc_coreField_of_annulusQ p hQ hpre) ha ha1 hb1

/-- `t18pdbc_hbadL_union` from the cubical full-annulus prelimit input. -/
theorem t18pdbc_hbadL_unionQ (p : Parameters) (hQ : 0 < Q p)
    (hpre : S15.T13ACMPrelimitAnnulusMomentsQ p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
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
                  pUp / 24 :=
  t18pdbc_hbadL_union_of_core p hQ (t18pdbc_coreField_of_annulusQ p hQ hpre) ha ha1 hb1

/-! ## The targets: from field 2 in its cubical form (`T131MPrelimitCoreMomentsQ p`) -/

/-- **`hspan` for canonical pairs from field 2 with cubical buffers** (`T131MPrelimitCoreMomentsQ p`,
ruling Q38): `t18pdbc_cappedSpan_of_field2` with `hT` retyped, conclusion verbatim. -/
theorem t18pdbc_cappedSpan_of_field2Q (p : Parameters) (hQ : 0 < Q p)
    (hT : T131MPrelimitCoreMomentsQ p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hprof : I11RescalingProfile p E c) :
    ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp :=
  t18pdbc_cappedSpanQ p hQ (S15.t13acm_prelimitAnnulus_of_t131mQ p hT) hD hDpre hE hEpre hc0 hprof

/-- **`t18pdbc_hbadL` from field 2 with cubical buffers**: `t18pdbc_hbadL_of_field2` with `hT`
retyped, conclusion verbatim. -/
theorem t18pdbc_hbadL_of_field2Q (p : Parameters) (hQ : 0 < Q p) (hT : T131MPrelimitCoreMomentsQ p)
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
  t18pdbc_hbadLQ p hQ (S15.t13acm_prelimitAnnulus_of_t131mQ p hT) ha ha1 hb1

/-- **`t18pdbc_hbadL_union` from field 2 with cubical buffers**: `t18pdbc_hbadL_union_of_field2`
with `hT` retyped, conclusion verbatim. -/
theorem t18pdbc_hbadL_union_of_field2Q (p : Parameters) (hQ : 0 < Q p)
    (hT : T131MPrelimitCoreMomentsQ p) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b) :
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
  t18pdbc_hbadL_unionQ p hQ (S15.t13acm_prelimitAnnulus_of_t131mQ p hT) ha ha1 hb1

end PositiveQMetric

#print axioms PositiveQMetric.t18pdbc_cappedSpan_of_core
#print axioms PositiveQMetric.t18pdbc_hypotheses_of_core
#print axioms PositiveQMetric.t18pdbc_hbadL_of_core
#print axioms PositiveQMetric.t18pdbc_hbadL_union_of_core
#print axioms PositiveQMetric.t18pdbc_coreField_of_annulusQ
#print axioms PositiveQMetric.t18pdbc_coreField_of_field2Q
#print axioms PositiveQMetric.t18pdbc_cappedSpanQ
#print axioms PositiveQMetric.t18pdbc_hbadLQ
#print axioms PositiveQMetric.t18pdbc_hbadL_unionQ
#print axioms PositiveQMetric.t18pdbc_cappedSpan_of_field2Q
#print axioms PositiveQMetric.t18pdbc_hbadL_of_field2Q
#print axioms PositiveQMetric.t18pdbc_hbadL_union_of_field2Q
