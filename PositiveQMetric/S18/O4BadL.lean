import PositiveQMetric.S18.T18F4Obligations
import PositiveQMetric.S18.T18PDbCloseQ
import PositiveQMetric.S18.T18O3F4
import PositiveQMetric.S08.Prop82CubeExtMargin0Field2

/-!
# O4-BadL: field 4's obligation O4 — the bad-label bound for an arbitrary local `Work`

QAUDIT-9 §I10 O4 (`T18F4O4`, `S18/T18F4Obligations.lean`): for `0 < a < 1 < b` there is `q₀ > 0`
such that for every canonical `PreStrong` pair `(D, E)` and nonnegative rescaling profile `c` of `E`
there is `AH₀ > 0` such that for every `AUp ≥ AH₀` and **every** working predicate `Work` local on
`ann z (a 64^j) (b 64^j)` (`T18PDbWorkingLocality p a b Work`) the working-cover failure
`t18pdbBadL … Work (t18pdbGoodLevels p q₀ Work) …` united with any `Ex` of probability `≤ pUp/48`
has probability `≤ pUp/24` below some `ε₀`.

**Verdict: PROVED, as typed** (`t18F4_o4 : ∀ p, T18F4O4 p`). D2's lemmas were stated for SV-18's
fitting families `t18wlWork p D E Θ` only; the generalisation to an arbitrary local `Work` costs
nothing, because Lemma 2.9's engine `t18pdb_denseWorking_of_locality` (`S18/T18PDbField.lean`) gives one
`q₀ = q₀(d, a, b)` for **all** local working predicates at once, and Lemma 13.14's capped span envelope
(`t18pdbc_cappedSpan`) does not involve `Work`.

Contents.
* `t18o4_union_of_span` — the engine: `q₀(d, a, b)` first (only `0 < a < b`), then for every rule,
  profile, span constant, `pUp`, local `Work` and capped span envelope, the union bound.
* **`t18F4_o4`** — O4 exactly as typed (route: `hpre` → `t18pdbc_cappedSpan`, D2).
* **`t18o4_badL_of_Q`** — O4's conclusion from `0 < Q p` alone, with the weaker `0 < a < b`: the
  antecedent `S15.T13ACMPrelimitAnnulusMoments p` of O4 (field 2's Euclidean-buffer instance) is
  proved nowhere in the project; field 2 is closed in its cubical form (ruling Q38,
  `s01_prelimitCoreMomentsQ_of_Q_margin0`, e327285d8), which reaches the buffer-free core-moments
  field `S01.T15ConvCoreMomentsField p` (`t18pdbc_coreField_of_field2Q`) and from there the span
  envelope (`t18pdbc_cappedSpan_of_core`). O16's assembly should use this form (it needs no `hpre`).
  `t18o4_badL_of_core` is the same from the buffer-free field.
* Instances at O3's repaired locality (O3-F4, 838452409), from `0 < Q p` alone, with `q₀` chosen
  after the collar constant `a_f` only (before the pair, the profile and every other constant):
  `t18o4_badL_WorkR5W` (`t18o3_WorkR5W`, O2-F4's environment — the gate's `t18WorkG p D E c aH K Θ`
  is `t18o3_WorkR5W p D E c aH (t18gToO3 K) Θ` by `rfl`) and `t18o4_badL_WorkR5L`
  (`t18o3_WorkR5L`, the band-metric environment); `a = a_f/128`, `b = 64(4√d+1)`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## The engine: one `q₀(d, a, b)` for every local working predicate -/

/-- **The union bound for every local `Work` from a capped span envelope.** `q₀` depends only on
`d, a, b` (Lemma 2.9's engine `t18pdb_denseWorking_of_locality`); `0 < a < b` suffices. -/
theorem t18o4_union_of_span (p : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (D : Rule p) (c : ℝ → ℝ) (AUp : ℝ),
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp →
      ∀ Work : Distribution p.d → Space p.d → ℤ → Prop, T18PDbWorkingLocality p a b Work →
      ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
        (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
        ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work
            (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 := by
  obtain ⟨q₀, hq₀, hW⟩ := t18pdb_denseWorking_of_locality p ha hab
  exact ⟨q₀, hq₀, fun D c AUp hspan Work hloc pUp hpUp Lcap ρ hρ =>
    t18pdb_hbadL_union p D c Work _ hpUp (hW Work hloc) hspan Lcap hρ⟩

/-! ## O4 as typed -/

/-- **O4, PROVED as typed** (`T18F4O4`): from `0 < Q p` and the full-annulus prelimit moments
`S15.T13ACMPrelimitAnnulusMoments p` (D2's route `t18pdbc_cappedSpan`). -/
theorem t18F4_o4 (p : Parameters) : T18F4O4 p := by
  intro hQ hpre a b ha ha1 hb1
  obtain ⟨q₀, hq₀, H⟩ := t18o4_union_of_span p ha (ha1.trans hb1)
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, hS⟩ := t18pdbc_cappedSpan p hQ hpre hD hDpre hE hEpre hc0 hprof
  exact ⟨AH₀, hAH₀, fun AUp hA Work hloc pUp hpUp Lcap ρ hρ =>
    H D c AUp (hS AUp hA) Work hloc pUp hpUp Lcap ρ hρ⟩

/-! ## O4 without the Euclidean-buffer antecedent -/

/-- **O4's conclusion from the buffer-free core-moments field** (`S01.T15ConvCoreMomentsField p`),
for `0 < a < b`. -/
theorem t18o4_badL_of_core (p : Parameters) (hQ : 0 < Q p)
    (hcore : S01.T15ConvCoreMomentsField p) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ Work : Distribution p.d → Space p.d → ℤ → Prop, T18PDbWorkingLocality p a b Work →
        ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
          (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
          ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
            (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work
              (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 := by
  obtain ⟨q₀, hq₀, H⟩ := t18o4_union_of_span p ha hab
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, hS⟩ := t18pdbc_cappedSpan_of_core p hQ hcore hD hDpre hE hEpre hc0 hprof
  exact ⟨AH₀, hAH₀, fun AUp hA Work hloc pUp hpUp Lcap ρ hρ =>
    H D c AUp (hS AUp hA) Work hloc pUp hpUp Lcap ρ hρ⟩

/-- **O4's conclusion from `0 < Q p` alone** (no `S15.T13ACMPrelimitAnnulusMoments p`; `0 < a < b`):
field 2 in its cubical form (`s01_prelimitCoreMomentsQ_of_Q_margin0`) gives the buffer-free
core-moments field (`t18pdbc_coreField_of_field2Q`). -/
theorem t18o4_badL_of_Q (p : Parameters) (hQ : 0 < Q p) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ Work : Distribution p.d → Space p.d → ℤ → Prop, T18PDbWorkingLocality p a b Work →
        ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
          (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
          ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
            (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work
              (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24 :=
  t18o4_badL_of_core p hQ
    (t18pdbc_coreField_of_field2Q p hQ (s01_prelimitCoreMomentsQ_of_Q_margin0 p hQ)) ha hab

/-! ## Instances at O3's repaired locality (O3-F4) -/

/-- O3-F4's locality constants satisfy `0 < a < b` (indeed `a < 1 < b`) once `0 < a_f < 1`. -/
theorem t18o4_consts (p : Parameters) {af : ℝ} (haf : 0 < af) (haf1 : af < 1) :
    0 < af / 128 ∧ af / 128 < 1 ∧ 1 < 64 * (4 * Real.sqrt p.d + 1) := by
  have hs : 0 ≤ Real.sqrt p.d := Real.sqrt_nonneg _
  exact ⟨by positivity, by linarith, by nlinarith⟩

/-- **O4 at the working predicate with O2-F4's environment** (`t18o3_WorkR5W`, the gate's
`t18WorkG` up to `t18gToO3`), from `0 < Q p` alone. `q₀` is chosen after the collar constant `a_f`
only; then for every canonical pair, profile, `AUp ≥ AH₀`, `aH`, constant record `K` with
`K.a_f = af` and contract-satisfying label data `Θ`, the union bound holds at the good levels of
`t18o3_WorkR5W p D E c aH K Θ`. -/
theorem t18o4_badL_WorkR5W (p : Parameters) (hQ : 0 < Q p) {af : ℝ} (haf : 0 < af) (haf1 : af < 1) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ (aH : ℝ) (K : t18o3_C5Consts), K.a_f = af →
        ∀ Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d,
        (∀ z J k, t18o3_C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
          (Θ z J k).base.U (Θ z J k).base.c1) →
        ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
          (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
          ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
            (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c)
              (t18o3_WorkR5W p D E c aH K Θ)
              (t18pdbGoodLevels p q₀ (t18o3_WorkR5W p D E c aH K Θ)) AUp Lcap ρ ε R ∪ Ex ε R) ≤
                pUp / 24 := by
  obtain ⟨h0, h1, h2⟩ := t18o4_consts p haf haf1
  obtain ⟨q₀, hq₀, H⟩ := t18o4_badL_of_Q p hQ h0 (h1.trans h2)
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, H'⟩ := H D E hD hDpre hE hEpre c hc0 hprof
  refine ⟨AH₀, hAH₀, fun AUp hA aH K hK Θ hΘ => ?_⟩
  have hloc := t18o3_WorkR5W_locality_canonical p hQ hD hDpre hE hEpre c aH K Θ hΘ
  rw [hK] at hloc
  exact H' AUp hA _ hloc

/-- **O4 at O3-F4's repaired working predicate** (`t18o3_WorkR5L`, clause (i) in the band's internal
metric), from `0 < Q p` alone; `q₀` after `a_f` only. -/
theorem t18o4_badL_WorkR5L (p : Parameters) (hQ : 0 < Q p) {af : ℝ} (haf : 0 < af) (haf1 : af < 1) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ (aH : ℝ) (K : t18o3_C5Consts), K.a_f = af →
        ∀ Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d,
        (∀ z J k, t18o3_C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f
          (Θ z J k).base.U (Θ z J k).base.c1) →
        ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
          (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
          ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
            (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c)
              (t18o3_WorkR5L p D E c aH K Θ)
              (t18pdbGoodLevels p q₀ (t18o3_WorkR5L p D E c aH K Θ)) AUp Lcap ρ ε R ∪ Ex ε R) ≤
                pUp / 24 := by
  obtain ⟨h0, h1, h2⟩ := t18o4_consts p haf haf1
  obtain ⟨q₀, hq₀, H⟩ := t18o4_badL_of_Q p hQ h0 (h1.trans h2)
  refine ⟨q₀, hq₀, fun D E hD hDpre hE hEpre c hc0 hprof => ?_⟩
  obtain ⟨AH₀, hAH₀, H'⟩ := H D E hD hDpre hE hEpre c hc0 hprof
  refine ⟨AH₀, hAH₀, fun AUp hA aH K hK Θ hΘ => ?_⟩
  have hloc := t18o3_WorkR5L_locality_canonical p hQ hD hDpre hE hEpre c aH K Θ hΘ
  rw [hK] at hloc
  exact H' AUp hA _ hloc

end PositiveQMetric

end

#print axioms PositiveQMetric.t18o4_union_of_span
#print axioms PositiveQMetric.t18F4_o4
#print axioms PositiveQMetric.t18o4_badL_of_core
#print axioms PositiveQMetric.t18o4_badL_of_Q
#print axioms PositiveQMetric.t18o4_consts
#print axioms PositiveQMetric.t18o4_badL_WorkR5W
#print axioms PositiveQMetric.t18o4_badL_WorkR5L
