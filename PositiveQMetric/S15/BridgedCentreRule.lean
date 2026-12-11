import PositiveQMetric.S15.BridgedCentreProfile

/-!
# PR-SV-15 round 4: the core moments from §10

`CentreProfileDataInput` still asks for retained cores `Yret_k` with uniform moments of orders `1`
and `6ℓ + 1`. They come from the (13.1) core coefficients `Y_{r,z,ε}`: if the normalized core excess
on the chain annulus `k` is a.s. dominated by `|Y_{ρ_{k+1}, x, ε}|` (the (13.1) admissibility,
SV-13.2) for every `ε > 0`, then S15's `CanonicalCoreMomentsInput` (all moments, uniformly in radius
and centre; §10) gives the moments, with `ε = e^{-a}`.

* `CentreLocalRuleInput ξ0 cp Y`: the §12 local rule on annular buffers and the (13.1) domination.
* **`centreProfileData_of_localRule`**.
* **`i11_cappedSpanEnvelope_of_localRule`** (`d ≤ 3`, `0 ≤ Q`): the capped span envelope from
  the §12 local rule, the (13.1) domination, `CanonicalCoreMomentsInput` and (13.2).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

open Classical in
/-- **The §12 local rule on the annular buffers of the 64-adic chains, and the (13.1) domination of
the chain cores** (normalized by `cp(κ ρ_{k+1}) e^{ξ h_{ρ_{k+1}}(x)}`) by the core coefficients
`|Y_{ρ_{k+1}, x, ε}|`, for every `ε > 0`. -/
def CentreLocalRuleInput (ξ0 : ℝ) (cp : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d)) {S : Type*}
    [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞)
    (Y : ℝ → Space d → ℝ → Ω → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
  ∀ ρm : ℝ, 0 < ρm →
  ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
    Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
    (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
    ∃ (U W : ℕ → Set (Space d)) (F : ℕ → Ω → S),
      (∀ k, U k ⊆ cappedConstraint (0 : Space d) Rr) ∧
      (∀ k, annulusBox x (ρ (k + 1)) (ρ k) ⊆ U k) ∧
      (∀ k, W k ⊆ HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k)
        ((2 * (Real.sqrt d + 1)) * ρ k)) ∧
      (∀ k, Measurable[restrictionSigma h (W k)] (F k)) ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ y ∈ annulusBox x (ρ (k + 1)) (ρ k),
        ∀ z ∈ annulusBox x (ρ (k + 1)) (ρ k),
          ev (F k ω) y z = ENNReal.ofReal (Real.exp
            (-ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)) *
            localRho (A ω) (U k) y z) ∧
      (∀ ε : ℝ, 0 < ε → ∀ k, ∀ᵐ ω ∂P, localCoreExcess (localRho (A ω) (U k))
        (annulusBox x (ρ (k + 1)) (ρ k))
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (cp (κ * ρ (k + 1)) *
          Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)) ≤
        ENNReal.ofReal |Y (ρ (k + 1)) x ε ω|)

/-- **The core moments from `CanonicalCoreMomentsInput`.** -/
theorem centreProfileData_of_localRule {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    {S : Type*} [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞) (ξ0 : ℝ)
    (cp : ℝ → ℝ) (Y : ℝ → Space d → ℝ → Ω → ℝ) (hY : CanonicalCoreMomentsInput P Y)
    (hdata : CentreLocalRuleInput ξ0 cp P h A ev Y) :
    CentreProfileDataInput ξ0 cp P h A ev := by
  obtain ⟨κ, hκ, hdata⟩ := hdata
  refine ⟨κ, hκ, fun ℓ hℓ a ha => ?_⟩
  have hε : 0 < Real.exp (-a) := Real.exp_pos _
  obtain ⟨hYm, hYmom⟩ := hY (Real.exp (-a)) hε
  obtain ⟨C₁, -, hC₁⟩ := hYmom 1 one_pos
  obtain ⟨Ct, -, hCt⟩ := hYmom ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) (by positivity)
  refine ⟨Real.exp (-a), hε.le, div_le_self hε.le (by linarith), ENNReal.ofReal C₁,
    ENNReal.ofReal Ct, ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top,
    fun ρm hρm Rr hRr x ρ jtop hρ hmarg hlow hcl => ?_⟩
  obtain ⟨U, W, F, hUK, hKU, hWann, hF, hloc, hdom⟩ :=
    hdata ρm hρm Rr hRr x ρ jtop hρ hmarg hlow hcl
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  refine ⟨U, W, F, fun k ω => ENNReal.ofReal |Y (ρ (k + 1)) x (Real.exp (-a)) ω|,
    hUK, hKU, hWann, hF, hloc, ?_, fun k => hdom _ hε k, ?_, ?_⟩
  · intro k
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hYm _ (hρpos (k + 1)) x).1)
  · intro k
    exact hC₁ _ (hρpos (k + 1)) x
  · intro k
    exact hCt _ (hρpos (k + 1)) x

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, from the §12 local rule, the
(13.1) domination, the §10 core moments and (13.2)** (`d ≤ 3`, `0 ≤ Q`). Everything else (the
core moments' use, the profile ratios, the initial envelope, the centre units, their ratios and
moments (Lemma 2.1), the unit cover and the dense count (Lemma 2.3)) is proved. -/
theorem i11_cappedSpanEnvelope_of_localRule {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    {Y : ℝ → Space p.d → ℝ → HigherDimLQGMetric.DistRd p.d → ℝ}
    (hY : CanonicalCoreMomentsInput (Interfaces.i11Law p) Y)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : CentreLocalRuleInput p.ξ.1 cp (Interfaces.i11Law p) id
      (Interfaces.i11Metric D) ev Y) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_of_centreProfileData hd3 hQ H hD hDpre hc0 hraw ev hev
    (centreProfileData_of_localRule (Interfaces.i11Law p) id (Interfaces.i11Metric D) ev p.ξ.1
      cp Y hY hdata)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.centreProfileData_of_localRule
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_localRule
