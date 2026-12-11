import PositiveQMetric.S18.T18PDbEvent
import PositiveQMetric.S18.AssemblyWorkingFiber
import PositiveQMetric.S18.AssemblyPairPredecessorFieldM

/-!
# T18-PDb: part (b) of `S18PairPredecessorDataR` for IF-11's law — the working-cover failure

The fields of `S18PairPredecessorDataR` (`S18/AssemblyPairPredecessorFieldM.lean`) of part (b):
```
(badL : ℝ → ℝ → Set (Distribution p.d))
(hbadL : ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24)
```
`badL` is SV-18.15's working-cover failure `t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp
Lcap ρ` (`T18PDbEvent.lean`) in the record's metric `i11Metric D`, unit `i11RawUnit p c` and
span constant `AUp`; `hbadL` holds for every `εMax₀ ≤ ε₀` (`t18pdb_hbadL`). Inputs:
* Lemma 2.9 for the working events, dense form: `S18DenseWorkingLabelConcentrationInput`, which
  `t18pdb_denseWorking_of_locality` derives from the locality of the working events
  (`T18PDbWorkingLocality`: null-measurable, and on a conull set determined by the recentred field
  on a region of `ann z (a 64^j) (b 64^j)`) through PR-SV-18's `s18_denseWorking_of_fiber_i11`
  (E-24's Lemma 2.9 engine); the good levels are `t18pdbGoodLevels p q₀ Work`;
* Lemma 13.14, PR-SV-15's capped form `S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D)
  (i11RawUnit p c) AUp` (PR-SV-15: `S15.i11_cappedSpanEnvelope_pair_of_xfer` for `d ≤ 3`,
  `…_of_xfer_dense` for every `d` with `CentreDenseFieldInput`; every `AUp ≥ AH₀`).
Proposition 13.19's marginal bound (the working events of the profile levels fail with
probability `≤ q₀`) is not needed for `hbadL`: the label part of `badL` is asked only when the
good levels are dense, so the marginal bound enters where the cover is used. With the record's
hypothesis `S18ScaleDensityAt θ Gprof ε R` of `hlabCR`, `θ > 1/4` and the marginal bound on
`Gprof` (`T18PDbMarginalBound`), `t18pdb_not_badL_of_record` gives, outside `badL`, the working
labels' half-density and the capped span event, and `t18pdb_cover_of_record` SV-18.15's cover.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric Assembly Interfaces

/-- **Lemma 2.9's locality input for the working events** (IF-11's law): each working event
`{Work · z j}` is null-measurable, and on a conull set of fields it is determined by the field
restricted to an open region `V z j ⊆ ann z (a 64^j) (b 64^j)`, recentred by its average on a
sphere `∂B(z, ρ z j)` inside the annulus (the hypotheses of `s18_denseWorking_of_fiber_i11`). -/
def T18PDbWorkingLocality (p : Parameters) (a b : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) : Prop :=
  ∃ (V : Space p.d → ℤ → TopologicalSpace.Opens (Space p.d)) (ρ : Space p.d → ℤ → ℝ)
    (Good : Distribution p.d → Prop),
    (∀ᵐ h ∂i11Law p, Good h) ∧
    (∀ z j, (V z j : Set (Space p.d)) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) ∧
    (∀ z j, 0 < ρ z j) ∧
    (∀ z j, Metric.sphere z (ρ z j) ⊆ ann z (a * (64 : ℝ) ^ j) (b * (64 : ℝ) ^ j)) ∧
    (∀ z j, NullMeasurableSet {h | Work h z j} (i11Law p)) ∧
    (∀ z j h h', Good h → Good h' →
      e24Recentered (V z j) z (ρ z j) h = e24Recentered (V z j) z (ρ z j) h' →
      (Work h z j ↔ Work h' z j))

/-- The good levels: every working event at the level fails with probability `≤ q₀`. -/
def t18pdbGoodLevels (p : Parameters) (q₀ : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) :
    Set ℤ :=
  {j | ∀ z, i11Law p {h | ¬ Work h z j} ≤ ENNReal.ofReal q₀}

/-- **Proposition 13.19's marginal bound at the profile levels**: at every level of `Gprof`, every
working event fails with probability `≤ q₀`. -/
def T18PDbMarginalBound (p : Parameters) (q₀ : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop)
    (Gprof : Set ℤ) : Prop :=
  Gprof ⊆ t18pdbGoodLevels p q₀ Work

/-- **Lemma 2.9 for the working events, dense form, from their locality** (PR-SV-18's
`s18_denseWorking_of_fiber_i11`; `q₀` depends only on `d, a, b`). -/
theorem t18pdb_denseWorking_of_locality (p : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ Work : Distribution p.d → Space p.d → ℤ → Prop,
      T18PDbWorkingLocality p a b Work →
      S18DenseWorkingLabelConcentrationInput (i11Law p) Work (t18pdbGoodLevels p q₀ Work) := by
  obtain ⟨q₀, hq₀, hW⟩ := s18_denseWorking_of_fiber_i11 p ha hab
  exact ⟨q₀, hq₀, fun Work ⟨V, ρ, Good, hGood, hV, hρ, hS, hnull, hfib⟩ =>
    hW Work V ρ Good hGood hV hρ hS hnull hfib⟩

/-- **Part (b) of `S18PairPredecessorDataR`: the field `hbadL`** for `badL := t18pdbBadL …` (the
working-cover failure in the record's metric, unit and span constant `AUp`), from Lemma 2.9 for
the working events (dense form) and Lemma 13.14 (capped form): for every cap `Lcap` and margin
`ρ > 0` there is `ε₀ > 0` such that the field holds for every `εMax₀ ≤ ε₀`. -/
theorem t18pdb_hbadL (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) {AUp pUp : ℝ} (hpUp : 0 < pUp)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) ≤
        pUp / 24 := by
  obtain ⟨ε₀, hε₀, h⟩ := t18pdb_badL_real_le (i11Law p) (i11Metric D) (i11RawUnit p c) Work G
    hwork hspan Lcap hρ (by positivity : (0 : ℝ) < pUp / 24)
  exact ⟨ε₀, hε₀, fun εMax₀ hle ε hε R hR => h ε ⟨hε.1, lt_of_lt_of_le hε.2 hle⟩ R hR⟩

/-- **`badL` with further failure events**: `hlabCR` may need other small events besides the
working-cover failure (SV-18.15's lower crossings, occupation, Gaussian maxima); with the working
cover at `pUp/48` and the others `Ex` at `pUp/48`, the union satisfies the field `hbadL`. -/
theorem t18pdb_hbadL_union (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) {AUp pUp : ℝ} (hpUp : 0 < pUp)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
      (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
      ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R) ≤
          pUp / 24 := by
  obtain ⟨ε₀, hε₀, h⟩ := t18pdb_badL_real_le (i11Law p) (i11Metric D) (i11RawUnit p c) Work G
    hwork hspan Lcap hρ (by positivity : (0 : ℝ) < pUp / 48)
  refine ⟨ε₀, hε₀, fun Ex εMax₀ hle hEx ε hε R hR => ?_⟩
  have h1 := h ε ⟨hε.1, lt_of_lt_of_le hε.2 hle⟩ R hR
  have h2 := hEx ε hε R hR
  calc (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R)
      ≤ (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R) +
          (i11Law p).real (Ex ε R) := measureReal_union_le _ _
    _ ≤ pUp / 24 := by linarith

/-- **Part (b), the field pair as typed**: for every `εMax₀ ≤ ε₀` there is `badL` satisfying
the field `hbadL`, and its complement gives the working labels' half-density (when the good
levels are dense) and Lemma 13.14's capped span event — what `hlabCR` uses. -/
theorem t18pdb_field (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) {AUp pUp : ℝ} (hpUp : 0 < pUp)
    (hwork : S18DenseWorkingLabelConcentrationInput (i11Law p) Work G)
    (hspan : S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp)
    (Lcap : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ →
      ∃ badL : ℝ → ℝ → Set (Distribution p.d),
        (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (badL ε R) ≤ pUp / 24) ∧
        ∀ (ε R : ℝ) (ω : Distribution p.d), ω ∉ badL ε R →
          (T18PDbMarginalDenseAt G ε R → T18PDbWorkingHalfDensity (Work ω) G ε R) ∧
          CappedSpanEvent (i11Metric D ω) (fun r z => i11RawUnit p c r z ω) AUp Lcap ρ R ε
            (i11RawUnit p c R 0 ω) := by
  obtain ⟨ε₀, hε₀, h⟩ := t18pdb_hbadL p D c Work G hpUp hwork hspan Lcap hρ
  exact ⟨ε₀, hε₀, fun εMax₀ hle => ⟨fun ε R => t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G
    AUp Lcap ρ ε R, h εMax₀ hle, fun ε R ω hω => t18pdb_not_badL_gen hω⟩⟩

/-- **Part (b) from the locality of the working events**: `t18pdb_hbadL` with Lemma 2.9's dense
input derived from `T18PDbWorkingLocality` (good levels `t18pdbGoodLevels p q₀ Work`, `q₀ = q₀(d,a,b)`). -/
theorem t18pdb_hbadL_of_locality (p : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ (D : Rule p) (c : ℝ → ℝ)
      (Work : Distribution p.d → Space p.d → ℤ → Prop) {AUp pUp : ℝ}, 0 < pUp →
      T18PDbWorkingLocality p a b Work →
      S18CappedSpanEnvelopeInput (i11Law p) (i11Metric D) (i11RawUnit p c) AUp →
      ∀ (Lcap ρ : ℝ), 0 < ρ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ εMax₀ : ℝ, εMax₀ ≤ ε₀ → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work
          (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ ε R) ≤ pUp / 24 := by
  obtain ⟨q₀, hq₀, hW⟩ := t18pdb_denseWorking_of_locality p ha hab
  exact ⟨q₀, hq₀, fun D c Work AUp pUp hpUp hloc hspan Lcap ρ hρ =>
    t18pdb_hbadL p D c Work _ hpUp (hW Work hloc) hspan Lcap hρ⟩

/-- **Outside `badL`, in `hlabCR`'s context**: at a scale with the record's profile-level
density `S18ScaleDensityAt θ Gprof ε R` (`θ > 1/4`) and Proposition 13.19's marginal bound on
`Gprof`, a field outside `badL` has the working labels' all-point half-density at the good
levels, these levels are dense, and Lemma 13.14's capped span event holds. -/
theorem t18pdb_not_badL_of_record (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) {q₀ θ AUp Lcap ρ ε R : ℝ} {Gprof : Set ℤ}
    (hθ : 1 / 4 < θ) (hmarg : T18PDbMarginalBound p q₀ Work Gprof) (hR : 0 < R) (hε : 0 < ε)
    (hε64 : ε < 1 / 64) (hdens : S18ScaleDensityAt θ Gprof ε R) {ω : Distribution p.d}
    (hω : ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ
      ε R) :
    T18PDbMarginalDenseAt (t18pdbGoodLevels p q₀ Work) ε R ∧
      T18PDbWorkingHalfDensity (Work ω) (t18pdbGoodLevels p q₀ Work) ε R ∧
      CappedSpanEvent (i11Metric D ω) (fun r z => i11RawUnit p c r z ω) AUp Lcap ρ R ε
        (i11RawUnit p c R 0 ω) := by
  have hpow : (64 : ℝ) ^ (-((0 : ℝ) + 1)) = 1 / 64 := by
    rw [zero_add, Real.rpow_neg_one]; norm_num
  have hWlong := scaleWin_long (N := 0) hε hε64 hR (by rw [hpow]; exact hε64)
  have hW : 0 < (scaleWin ε R).ncard := by exact_mod_cast hWlong
  have hD := t18pdb_marginalDense_of_scaleDensity hε hR hθ hmarg hW hdens
  obtain ⟨h1, h2⟩ := t18pdb_not_badL_gen hω
  exact ⟨hD, h1 hD, h2⟩

/-- **SV-18.15's working cover in `hlabCR`'s context**: outside `badL`, at a scale with the
record's profile-level density (`θ > 1/4`, marginal bound on `Gprof`) and `ε < ρ/(5(√d+1))`,
every unit-speed `D[K_R]`-geodesic of length `L ≤ Lcap s_R(0)` with clearance `ρR` whose central
half is `ρR`-far from both endpoints carries finitely many distinct working labels at good
levels, visited in the central half, with span `≤ AUp s` and `Σ s ≥ L/(6 AUp)`. -/
theorem t18pdb_cover_of_record (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) {q₀ θ AUp Lcap ρ ε R : ℝ} {Gprof : Set ℤ}
    (hAUp : 0 < AUp) (hρ : 0 < ρ) (hθ : 1 / 4 < θ) (hmarg : T18PDbMarginalBound p q₀ Work Gprof)
    (hR : 0 < R) (hε : 0 < ε) (hε64 : ε < 1 / 64) (hερ : ε < ρ / (5 * (Real.sqrt p.d + 1)))
    (hdens : S18ScaleDensityAt θ Gprof ε R) {ω : Distribution p.d}
    (hω : ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ
      ε R)
    {L : ℝ} (Q : ℝ → cappedConstraint (0 : Space p.d) R)
    (hgeo : ConstrainedGeodesic (i11Metric D ω) (cappedConstraint (0 : Space p.d) R) Q 0 L)
    (hunit : HasUnitSpeedOn ((i11Metric D ω).pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (hL : 0 < L) (hcont : ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L))
    (hcap : L ≤ Lcap * i11RawUnit p c R 0 ω)
    (hclear : ∀ τ ∈ Icc 0 L, ∀ y ∉ cappedConstraint (0 : Space p.d) R,
      ρ * R ≤ dist (Q τ : Space p.d) y)
    (hsep : ∀ t ∈ Icc (L / 4) (3 * L / 4), ρ * R ≤ dist (Q t : Space p.d) (Q 0 : Space p.d) ∧
      ρ * R ≤ dist (Q t : Space p.d) (Q L : Space p.d)) :
    ∃ Λ : Finset (t18pdbCoverLabels (fun r z => i11RawUnit p c r z ω) (Work ω)
        (t18pdbGoodLevels p q₀ Work) AUp ε R L fun τ => (Q τ : Space p.d)),
      L / (6 * AUp) ≤ ∑ i ∈ Λ, i11RawUnit p c ((64 : ℝ) ^ i.1.2) i.1.1 ω := by
  obtain ⟨hD, hhalf, hspan⟩ := t18pdb_not_badL_of_record p D c Work hθ hmarg hR hε hε64 hdens hω
  exact t18pdb_working_cover_central (i11Metric D ω) (fun r z => i11RawUnit p c r z ω) (Work ω)
    (t18pdbGoodLevels p q₀ Work) hAUp hR hρ hε hερ hD hhalf hspan Q hgeo hunit hL hcont hcap hclear
    hsep

end PositiveQMetric

#print axioms PositiveQMetric.t18pdb_denseWorking_of_locality
#print axioms PositiveQMetric.t18pdb_hbadL
#print axioms PositiveQMetric.t18pdb_hbadL_union
#print axioms PositiveQMetric.t18pdb_field
#print axioms PositiveQMetric.t18pdb_hbadL_of_locality
#print axioms PositiveQMetric.t18pdb_not_badL_of_record
#print axioms PositiveQMetric.t18pdb_cover_of_record
