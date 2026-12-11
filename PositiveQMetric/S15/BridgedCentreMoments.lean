import PositiveQMetric.S15.BridgedCentreSublevel

/-!
# PR-SV-15 round 4: the annulus-box cores and their moments

`CentreCoreDominationInput` and `CanonicalCoreMomentsInput` speak of an abstract family of core
coefficients `Y_{r,x,ε}`. Both hold for the canonical metric's own annulus-box cores
`annulusCoreExcess` (the core excess of `annulusBox(x, r, 64r)`, internal metric of the box,
normalized by `cp(κr) e^{ξ h_r(x)}`) as soon as these have uniform moments of every order
(`AnnulusCoreMomentsInput`, the paper's (13.1) moment clause for intrinsic cores): domination by
a.s. finiteness (first moment), moments since `ofReal |toReal e| ≤ e`.

* `annulusCoreExcess`, `AnnulusCoreMomentsInput`.
* **`coreInputs_of_annulusMoments`**.
* **`i11_cappedSpanEnvelope_of_annulusMoments`** (`d = 3`): the capped span envelope from XFER-1,
  S21's sublevel locality, the annulus-box core moments and (13.2);
  **`i11_cappedSpanEnvelope_pair`**: both orders of IF-11's pair with the common profile.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- The normalized core excess of the annulus box `annulusBox(x, r, 64r)` (internal metric of the
box), normalized by `cp(κ r) e^{ξ h_r(x)}`. -/
def annulusCoreExcess (ξ0 : ℝ) (cp : ℝ → ℝ) (κ : ℝ) {Ω : Type*}
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d)) (r : ℝ) (x : Space d)
    (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  localCoreExcess (localRho (A ω) (annulusBox x r (64 * r))) (annulusBox x r (64 * r))
    (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x (64 * r)) ε
    (cp (κ * r) * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) r x))

/-- **(13.1)'s moment clause for the annulus-box cores**: for every `ε > 0` the normalized
annulus-box core excesses are a.e.-measurable and have every positive moment, uniformly in the
radius and the centre. -/
def AnnulusCoreMomentsInput (ξ0 : ℝ) (cp : ℝ → ℝ) (κ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d)) :
    Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ r : ℝ, 0 < r → ∀ x : Space d, AEMeasurable (annulusCoreExcess ξ0 cp κ h A r x ε) P) ∧
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ x : Space d,
      ∫⁻ ω, annulusCoreExcess ξ0 cp κ h A r x ε ω ^ q ∂P ≤ ENNReal.ofReal C

/-- **The abstract core inputs from the annulus-box core moments**, with
`Y_{r,x,ε} = (annulus-box core excess).toReal`. -/
theorem coreInputs_of_annulusMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → HigherDimLQGMetric.DistRd d} {A : Ω → ExtMetric (Space d)} {ξ0 κ : ℝ}
    {cp : ℝ → ℝ} (hκ : 0 < κ) (hm : AnnulusCoreMomentsInput ξ0 cp κ P h A) :
    CanonicalCoreMomentsInput P
        (fun r x ε ω => (annulusCoreExcess ξ0 cp κ h A r x ε ω).toReal) ∧
      CentreCoreDominationInput ξ0 cp P h A
        (fun r x ε ω => (annulusCoreExcess ξ0 cp κ h A r x ε ω).toReal) := by
  refine ⟨fun ε hε => ⟨fun r hr x => ⟨((hm ε hε).1 r hr x).ennreal_toReal,
    ae_of_all _ fun ω => ENNReal.toReal_nonneg⟩, fun q hq => ?_⟩, κ, hκ, ?_⟩
  · obtain ⟨C, hC⟩ := (hm ε hε).2 q hq
    refine ⟨max C 0, le_max_right _ _, fun r hr x => ?_⟩
    refine le_trans (lintegral_mono fun ω => ?_) ((hC r hr x).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq.le
  · intro x r hr ε hε
    obtain ⟨C, hC⟩ := (hm ε hε).2 1 one_pos
    have hfin : ∫⁻ ω, annulusCoreExcess ξ0 cp κ h A r x ε ω ∂P ≠ ∞ := by
      have := hC r hr x
      simp only [ENNReal.rpow_one] at this
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
    filter_upwards [ae_lt_top' ((hm ε hε).1 r hr x) hfin] with ω hω
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
    exact le_rfl

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule (`d = 3`), from XFER-1, S21's
sublevel locality (PR-SV-21), the moments of the canonical metric's annulus-box cores ((13.1),
§10/SV-13.2) and (13.2).** -/
theorem i11_cappedSpanEnvelope_of_annulusMoments {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    (hsub : S21LocalSublevelInput p D) {κ : ℝ} (hκ : 0 < κ)
    (hm : AnnulusCoreMomentsInput p.ξ.1 cp κ (Interfaces.i11Law p) id
      (Interfaces.i11Metric D)) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_final hd3 H hD hDpre hc0 hraw (coreInputs_of_annulusMoments hκ hm).1
    hsub (coreInputs_of_annulusMoments hκ hm).2

/-- **IF-11's pair, both orders** (`d = 3`; common profile `c`, as in `I11Close4PairInputs`): the
capped span envelopes of `D` and of `E` in the raw unit of `c`, for all large `AUp`, `ARev`. -/
theorem i11_cappedSpanEnvelope_pair {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p) {D E : Assembly.Rule p}
    (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    (hE : Assembly.Canonical p E) (hEpre : Assembly.PreStrong p E)
    {c : ℝ → ℝ} (hc0 : ∀ r, 0 ≤ c r) {ξ Q : ℝ} (hraw : RawProfileRatioInput c ξ Q)
    (hsubD : S21LocalSublevelInput p D) (hsubE : S21LocalSublevelInput p E)
    {κD κE : ℝ} (hκD : 0 < κD) (hκE : 0 < κE)
    (hmD : AnnulusCoreMomentsInput p.ξ.1 c κD (Interfaces.i11Law p) id (Interfaces.i11Metric D))
    (hmE : AnnulusCoreMomentsInput p.ξ.1 c κE (Interfaces.i11Law p) id (Interfaces.i11Metric E)) :
    ∃ AH₀ : ℝ, ∀ AUp ARev : ℝ, AH₀ ≤ AUp → AH₀ ≤ ARev →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
          (Interfaces.i11RawUnit p c) AUp ∧
        S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric E)
          (Interfaces.i11RawUnit p c) ARev := by
  obtain ⟨AD, hAD⟩ := i11_cappedSpanEnvelope_of_annulusMoments hd3 H hD hDpre
    (fun r _ => hc0 r) hraw hsubD hκD hmD
  obtain ⟨AE, hAE⟩ := i11_cappedSpanEnvelope_of_annulusMoments hd3 H hE hEpre
    (fun r _ => hc0 r) hraw hsubE hκE hmE
  exact ⟨max AD AE, fun AUp ARev h1 h2 =>
    ⟨hAD AUp ((le_max_left _ _).trans h1), hAE ARev ((le_max_right _ _).trans h2)⟩⟩

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_pair
#print axioms PositiveQMetric.S15.coreInputs_of_annulusMoments
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_annulusMoments
