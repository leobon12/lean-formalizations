import PositiveQMetric.S15.BridgedCentreDenseD3

/-!
# PR-SV-15 round 4: the span envelope with comparable profiles only

The centre-unit chain uses (13.2) (`RawProfileRatioInput`) only through two consequences: the
profile is positive, and it is comparable at boundedly related scales (`profile_pos_of_raw`,
`profile_le_of_ratio`). `ProfileComparableInput` states exactly these, with no exponent; (13.2)
implies it (`profileComparable_of_raw`). The chain's entry points are restated with it:

* **`centreFieldData_of_comparable`** (the profile step);
* **`i11_cappedSpanEnvelope_of_denseField_cmp`** (every `d`, with `CentreDenseFieldInput`),
  **`i11_cappedSpanEnvelope_cmp`** (`d = 3`, `centreDenseField_d3`),
  **`i11_cappedSpanEnvelope_pair_cmp`** (IF-11's pair, both orders, common profile, `d = 3`).

So for IF-11's common profile `c` (a rescaling profile of `E`), the (13.2) input reduces to
comparability of `c` at boundedly related scales.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- **Comparable profile**: positive, and `cp r ≤ K cp r'` whenever `r, r'` are within a factor
`lam` of each other (`K` depending on `lam`). -/
def ProfileComparableInput (cp : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < cp r) ∧
    ∀ lam : ℝ, 1 ≤ lam → ∃ K : ℝ, 0 < K ∧ ∀ r r' : ℝ, 0 < r → 0 < r' → r ≤ lam * r' →
      r' ≤ lam * r → cp r ≤ K * cp r'

/-- (13.2) and nonnegativity give a comparable profile. -/
theorem profileComparable_of_raw {cp : ℝ → ℝ} {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    (hc0 : ∀ r, 0 < r → 0 ≤ cp r) : ProfileComparableInput cp :=
  ⟨fun _ hr => profile_pos_of_raw hraw hc0 hr, fun _ hlam => profile_le_of_ratio hraw hc0 hlam⟩

/-- **The profile ratios from comparability.** -/
theorem centreFieldData_of_comparable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    {S : Type*} [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞) (ξ0 : ℝ)
    (cp : ℝ → ℝ) (hcmp : ProfileComparableInput cp) (hdata : CentreProfileDataInput ξ0 cp P h A ev) :
    CentreFieldDataInput ξ0 cp P h A ev := by
  obtain ⟨κ, hκ, hdata⟩ := hdata
  have hκi : 0 < (4 * κ)⁻¹ := by positivity
  obtain ⟨Kc, hKc, hKcle⟩ := hcmp.2
    (lam := 4 * κ + (4 * κ)⁻¹ + 1) (by linarith)
  obtain ⟨K64, hK64, hK64le⟩ := hcmp.2 (lam := 64) (by norm_num)
  refine ⟨Kc, K64, hKc, hK64, fun ℓ hℓ a ha => ?_⟩
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata ℓ hℓ a ha
  refine ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, fun ρm hρm => ?_⟩
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsd1 : 0 < Real.sqrt d + 1 := by linarith
  set A1 : ℝ := 8192 * (Real.sqrt d + 1) / (κ * ρm) with hA1
  set A2 : ℝ := κ * ρm / (128 * (Real.sqrt d + 1)) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  obtain ⟨Kr, hKr, hKrle⟩ := hcmp.2 (lam := A1 + A2 + 1) (by linarith)
  refine ⟨Kr, hKr, fun Rr hRr x ρ jtop hρ hmarg hlow hcl => ?_⟩
  obtain ⟨U, W, F, Yret, hUK, hKU, hWann, hF, hloc, hYretm, hdom, hret1, hretM⟩ :=
    hdata ρm hρm Rr hRr x ρ jtop hρ hmarg hlow hcl
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  have hρ1 : ∀ k, ρ (k + 1) = ρ k / 64 := by
    intro k
    rw [hρ, hρ]
    have : jtop - ((k + 1 : ℕ) : ℤ) = (jtop - (k : ℤ)) - 1 := by push_cast; ring
    rw [this, zpow_sub_one₀ (by norm_num : (64 : ℝ) ≠ 0)]
    ring
  refine ⟨fun k => cp (κ * ρ (k + 1)), U, W, F, Yret, hUK, hKU, hWann, hF, hloc,
    fun k => hcmp.1 _ (mul_pos hκ (hρpos _)), hYretm, hdom, hret1, hretM,
    ?_, ?_, ?_⟩
  · -- the outer scale against the first core
    have hρ0 := hρpos 0
    have e1 : ρ (0 + 1) = ρ 0 / 64 := hρ1 0
    show cp Rr ≤ Kr * cp (κ * ρ (0 + 1))
    rw [e1]
    apply hKrle Rr (κ * (ρ 0 / 64)) hRr (by positivity)
    · have hA1x : A1 * (κ * (ρ 0 / 64)) = 128 * (Real.sqrt d + 1) * ρ 0 / ρm := by
        rw [hA1]; field_simp; ring
      have hR : Rr < 128 * (Real.sqrt d + 1) * ρ 0 / ρm := by
        rw [lt_div_iff₀ hρm]; linarith
      have : 0 ≤ (A2 + 1) * (κ * (ρ 0 / 64)) := by positivity
      nlinarith
    · have hA2x : κ * (ρ 0 / 64) ≤ A2 * Rr := by
        rw [hA2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hmarg hκ.le]
      have : 0 ≤ (A1 + 1) * Rr := by positivity
      nlinarith
  · -- consecutive cores
    intro k
    show cp (κ * ρ (k + 1)) ≤ K64 * cp (κ * ρ (k + 1 + 1))
    have hk := hρpos (k + 1)
    rw [hρ1 (k + 1)]
    apply hK64le _ _ (by positivity) (by positivity)
    · apply le_of_eq; ring
    · nlinarith
  · -- the cores against the site units
    intro k
    show cp (κ * ρ (k + 1)) ≤ Kc * cp (ρ (k + 1) / 4)
    have hk := hρpos (k + 1)
    apply hKcle _ _ (by positivity) (by positivity)
    · have : 0 ≤ ((4 * κ)⁻¹ + 1) * (ρ (k + 1) / 4) := by positivity
      nlinarith
    · have e : (4 * κ + (4 * κ)⁻¹ + 1) * (κ * ρ (k + 1)) =
          4 * κ * κ * ρ (k + 1) + ρ (k + 1) / 4 + κ * ρ (k + 1) := by
        field_simp
      rw [e]
      have : 0 ≤ 4 * κ * κ * ρ (k + 1) + κ * ρ (k + 1) := by positivity
      linarith

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, in every dimension, with a
comparable profile** (in place of (13.2)), from XFER-1, S21's sublevel locality, the annulus-box
core moments and the field's dense unit comparison. -/
theorem i11_cappedSpanEnvelope_of_denseField_cmp {p : Assembly.Parameters} {γ : ℝ}
    (hγ1 : 1 / 2 < γ) (hγ2 : γ ≤ 1) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hcmp : ProfileComparableInput cp)
    (hsub : S21LocalSublevelInput p D) {κ : ℝ} (hκ : 0 < κ)
    (hm : AnnulusCoreMomentsInput p.ξ.1 cp κ (Interfaces.i11Law p) id
      (Interfaces.i11Metric D))
    (hdense : CentreDenseFieldInput γ p.ξ.1 (Interfaces.i11Law p) id) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH := by
  have hc0 : ∀ r, 0 < r → 0 ≤ cp r := fun r hr => (hcmp.1 r hr).le
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (Interfaces.i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  have hval : ∀ᵐ ω ∂(Interfaces.i11Law p), Continuous (Interfaces.i11Metric D ω).val :=
    (Interfaces.i11_unitSpeedGeodesic_of_xfer H hD hDpre).mono fun _ hh => hh.1
  have hcore := coreInputs_of_annulusMoments hκ hm
  have hunit := centreUnitData_of_centreCore (Interfaces.i11Law p) h2 id hh _ _ _ p.ξ.1 cp
    (centreCoreData_of_centreField (Interfaces.i11Law p) h2 id hh _ _ p.ξ.1 cp hc0
      (centreFieldData_of_comparable (Interfaces.i11Law p) id (Interfaces.i11Metric D) _
        p.ξ.1 cp hcmp
        (centreProfileData_of_localRule (Interfaces.i11Law p) id (Interfaces.i11Metric D) _
          p.ξ.1 cp _ hcore.1 (centreLocalRule_of_sublevel hsub hcore.2))))
  obtain ⟨AH₀, hAH₀0, hAH₀⟩ := perChainSpanG_of_denseData (Interfaces.i11Law p) (by omega) id hh
    (Interfaces.i11Metric D) hval (Interfaces.i11RawUnit p cp)
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d)
    (annularDenseData_of_centreUnit (Interfaces.i11Law p) id (Interfaces.i11Metric D) _ hc0
      hdense hunit)
  exact ⟨AH₀, fun AH hAH => s18CappedSpanEnvelope_of_perChainSpanG hγ1 hγ2
    _ _ _ _ hval
    (hAH₀0.trans hAH) (fun r hr _ _ => mul_nonneg (hc0 r hr) (Real.exp_pos _).le) (hAH₀ AH hAH)⟩

/-- **`d = 3` with a comparable profile**: the capped span envelope from XFER-1, S21's sublevel
locality, the annulus-box core moments and `ProfileComparableInput`. -/
theorem i11_cappedSpanEnvelope_cmp {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hcmp : ProfileComparableInput cp)
    (hsub : S21LocalSublevelInput p D) {κ : ℝ} (hκ : 0 < κ)
    (hm : AnnulusCoreMomentsInput p.ξ.1 cp κ (Interfaces.i11Law p) id
      (Interfaces.i11Metric D)) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_of_denseField_cmp (by norm_num) (by norm_num) H hD hDpre hcmp hsub hκ
    hm (centreDenseField_d3 hd3 H.hQ.le)

/-- **IF-11's pair, both orders, `d = 3`, with a comparable common profile.** -/
theorem i11_cappedSpanEnvelope_pair_cmp {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p) {D E : Assembly.Rule p}
    (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    (hE : Assembly.Canonical p E) (hEpre : Assembly.PreStrong p E)
    {c : ℝ → ℝ} (hcmp : ProfileComparableInput c)
    (hsubD : S21LocalSublevelInput p D) (hsubE : S21LocalSublevelInput p E)
    {κD κE : ℝ} (hκD : 0 < κD) (hκE : 0 < κE)
    (hmD : AnnulusCoreMomentsInput p.ξ.1 c κD (Interfaces.i11Law p) id (Interfaces.i11Metric D))
    (hmE : AnnulusCoreMomentsInput p.ξ.1 c κE (Interfaces.i11Law p) id (Interfaces.i11Metric E)) :
    ∃ AH₀ : ℝ, ∀ AUp ARev : ℝ, AH₀ ≤ AUp → AH₀ ≤ ARev →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
          (Interfaces.i11RawUnit p c) AUp ∧
        S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric E)
          (Interfaces.i11RawUnit p c) ARev := by
  obtain ⟨AD, hAD⟩ := i11_cappedSpanEnvelope_cmp hd3 H hD hDpre hcmp hsubD hκD hmD
  obtain ⟨AE, hAE⟩ := i11_cappedSpanEnvelope_cmp hd3 H hE hEpre hcmp hsubE hκE hmE
  exact ⟨max AD AE, fun AUp ARev h1 h2 =>
    ⟨hAD AUp ((le_max_left _ _).trans h1), hAE ARev ((le_max_right _ _).trans h2)⟩⟩

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.profileComparable_of_raw
#print axioms PositiveQMetric.S15.centreFieldData_of_comparable
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_denseField_cmp
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_cmp
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_pair_cmp
