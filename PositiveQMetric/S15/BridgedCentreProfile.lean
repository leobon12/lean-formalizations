import PositiveQMetric.S15.BridgedCentreField
import PositiveQMetric.S15.Inputs

/-!
# PR-SV-15 round 4: the profile ratios from (13.2)

`CentreFieldDataInput` still asks for three deterministic profile ratios of the core normalizers
`c_k`: `c_k ≤ K64 c_{k+1}`, `c_k ≤ Kc cp(ρ_{k+1}/4)` and `cp(R) ≤ K_r c_0`. With the paper's choice
`c_k = cp(κ ρ_{k+1})` (any fixed `κ > 0`) all three follow from (13.2), S15's
`RawProfileRatioInput cp ξ Q` (`(r/R)^{ξQ+η}/C ≤ c_r/c_R ≤ C (r/R)^{ξQ-η}`; discharged modulo §10 by
`rawProfileRatioInput_of_canonical`), since each compares the profile at scales within a bounded
ratio (`64`; `4κ + 1/(4κ) + 1`; `8192(√d+1)/(κρm) + κρm/(128(√d+1)) + 1` by the margins).

* `profile_pos_of_raw`, **`profile_le_of_ratio`**: (13.2) and `cp ≥ 0` give `cp > 0` and
  `cp r ≤ K cp r'` whenever `r/r' ∈ [1/λ, λ]`.
* `CentreProfileDataInput ξ0 cp`: `CentreFieldDataInput` with `c_k = cp(κ ρ_{k+1})` and no ratios.
* **`centreFieldData_of_centreProfile`**.
* **`i11_cappedSpanEnvelope_of_centreProfileData`** (`d ≤ 3`, `0 ≤ Q`): the capped span envelope from
  the §12 local rule, the (13.1) cores normalized by `cp(κ ρ_{k+1}) e^{ξ h_{ρ_{k+1}}(x)}` and (13.2).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- (13.2) and nonnegativity force a positive profile. -/
theorem profile_pos_of_raw {cp : ℝ → ℝ} {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {r : ℝ} (hr : 0 < r) : 0 < cp r := by
  obtain ⟨C, hC1, hC⟩ := hraw 1 one_pos
  have hCpos : 0 < C := by linarith
  have h := (hC r r hr le_rfl).1
  rw [div_self hr.ne', Real.one_rpow, mul_one] at h
  have hpos : 0 < cp r / cp r := lt_of_lt_of_le (inv_pos.mpr hCpos) h
  rcases (hc0 r hr).lt_or_eq with h' | h'
  · exact h'
  · rw [← h', div_zero] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- **Profile comparison at boundedly related scales from (13.2).** -/
theorem profile_le_of_ratio {cp : ℝ → ℝ} {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {lam : ℝ} (hlam : 1 ≤ lam) :
    ∃ K : ℝ, 0 < K ∧ ∀ r r' : ℝ, 0 < r → 0 < r' → r ≤ lam * r' → r' ≤ lam * r →
      cp r ≤ K * cp r' := by
  set η : ℝ := |ξ * Q| + 1 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C, hC1, hC⟩ := hraw η hη0
  have hCpos : 0 < C := by linarith
  have hlam0 : 0 < lam := by linarith
  refine ⟨C * lam ^ (2 * η), mul_pos hCpos (Real.rpow_pos_of_pos hlam0 _), ?_⟩
  intro r r' hr hr' h1 h2
  have hpos := profile_pos_of_raw hraw hc0 hr'
  have hposr := profile_pos_of_raw hraw hc0 hr
  rcases le_total r r' with hle | hle
  · have hb := (hC r r' hr hle).2
    set e : ℝ := ξ * Q - η with he
    have he0 : e ≤ 0 := by have := le_abs_self (ξ * Q); linarith
    have hx : lam⁻¹ ≤ r / r' := by
      rw [inv_eq_one_div, div_le_div_iff₀ hlam0 hr']; linarith
    have hq : (r / r') ^ e ≤ lam ^ (2 * η) := by
      calc (r / r') ^ e ≤ (lam⁻¹) ^ e :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hlam0) hx he0
        _ = lam ^ (-e) := by rw [Real.inv_rpow hlam0.le, Real.rpow_neg hlam0.le]
        _ ≤ lam ^ (2 * η) := Real.rpow_le_rpow_of_exponent_le hlam
            (by have := neg_abs_le (ξ * Q); linarith)
    have h1' := (div_le_iff₀ hpos).mp hb
    calc cp r ≤ C * (r / r') ^ e * cp r' := h1'
      _ ≤ C * lam ^ (2 * η) * cp r' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hCpos.le) hpos.le
  · have hb := (hC r' r hr' hle).1
    set e : ℝ := ξ * Q + η with he
    have he0 : 0 ≤ e := by have := neg_abs_le (ξ * Q); linarith
    have hx : lam⁻¹ ≤ r' / r := by
      rw [inv_eq_one_div, div_le_div_iff₀ hlam0 hr]; linarith
    have hq : (lam ^ e)⁻¹ ≤ (r' / r) ^ e := by
      rw [← Real.inv_rpow hlam0.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hlam0.le) hx he0
    have hLpos : 0 < lam ^ e := Real.rpow_pos_of_pos hlam0 _
    have hCL : 0 < C * lam ^ e := mul_pos hCpos hLpos
    have hmain : (C * lam ^ e)⁻¹ * cp r ≤ cp r' := by
      have : (C * lam ^ e)⁻¹ ≤ cp r' / cp r := by
        rw [mul_inv]
        calc C⁻¹ * (lam ^ e)⁻¹ ≤ C⁻¹ * (r' / r) ^ e :=
              mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hCpos.le)
          _ ≤ cp r' / cp r := hb
      rwa [le_div_iff₀ hposr] at this
    have hLe : lam ^ e ≤ lam ^ (2 * η) :=
      Real.rpow_le_rpow_of_exponent_le hlam (by have := le_abs_self (ξ * Q); linarith)
    calc cp r = (C * lam ^ e) * ((C * lam ^ e)⁻¹ * cp r) := by
          rw [← mul_assoc, mul_inv_cancel₀ hCL.ne', one_mul]
      _ ≤ (C * lam ^ e) * cp r' := mul_le_mul_of_nonneg_left hmain hCL.le
      _ ≤ (C * lam ^ (2 * η)) * cp r' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe hCpos.le) hpos.le

open Classical in
/-- **SV-15.15's centre-core data with the paper's core normalizers** `c_k = cp(κ ρ_{k+1})`: the §12
local rule on annular buffers (normalized by `e^{-ξ h_{ρ_{k+1}}(x)}`) and the (13.1) cores
normalized by `cp(κ ρ_{k+1}) e^{ξ h_{ρ_{k+1}}(x)}`, with uniform moments. -/
def CentreProfileDataInput (ξ0 : ℝ) (cp : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d)) {S : Type*}
    [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
  ∀ ℓ : ℕ, 0 < ℓ → ∀ a : ℝ, 0 < a →
  ∃ ε : ℝ, 0 ≤ ε ∧ ε / (1 + ε) ≤ Real.exp (-a) ∧
  ∃ M₁ Mt : ℝ≥0∞, M₁ < ∞ ∧ Mt < ∞ ∧
  ∀ ρm : ℝ, 0 < ρm →
  ∀ Rr : ℝ, 0 < Rr → ∀ (x : Space d) (ρ : ℕ → ℝ) (jtop : ℤ),
    (∀ k : ℕ, ρ k = 4 * (64 : ℝ) ^ (jtop - (k : ℤ))) →
    Real.sqrt d * ρ 0 + ρ 0 ≤ ρm * Rr / 2 → ρm * Rr / 128 < Real.sqrt d * ρ 0 + ρ 0 →
    (∀ y ∉ cappedConstraint (0 : Space d) Rr, ρm * Rr / 2 ≤ dist x y) →
    ∃ (U W : ℕ → Set (Space d)) (F : ℕ → Ω → S) (Yret : ℕ → Ω → ℝ≥0∞),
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
      (∀ k, AEMeasurable (Yret k) P) ∧
      (∀ k, ∀ᵐ ω ∂P, localCoreExcess (localRho (A ω) (U k))
        (annulusBox x (ρ (k + 1)) (ρ k))
        (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
        (cp (κ * ρ (k + 1)) *
          Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) (ρ (k + 1)) x)) ≤ Yret k ω) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ (1 : ℝ) ∂P ≤ M₁) ∧
      (∀ k, ∫⁻ ω, Yret k ω ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂P ≤ Mt)

/-- **The profile ratios from (13.2).** -/
theorem centreFieldData_of_centreProfile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    {S : Type*} [MeasurableSpace S] (ev : S → Space d → Space d → ℝ≥0∞) (ξ0 : ℝ)
    (cp : ℝ → ℝ) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    (hcp : ∀ r, 0 < r → 0 ≤ cp r) (hdata : CentreProfileDataInput ξ0 cp P h A ev) :
    CentreFieldDataInput ξ0 cp P h A ev := by
  obtain ⟨κ, hκ, hdata⟩ := hdata
  have hκi : 0 < (4 * κ)⁻¹ := by positivity
  obtain ⟨Kc, hKc, hKcle⟩ := profile_le_of_ratio hraw hcp
    (lam := 4 * κ + (4 * κ)⁻¹ + 1) (by linarith)
  obtain ⟨K64, hK64, hK64le⟩ := profile_le_of_ratio hraw hcp (lam := 64) (by norm_num)
  refine ⟨Kc, K64, hKc, hK64, fun ℓ hℓ a ha => ?_⟩
  obtain ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, hdata⟩ := hdata ℓ hℓ a ha
  refine ⟨ε, hε, hqa, M₁, Mt, hM₁, hMt, fun ρm hρm => ?_⟩
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsd1 : 0 < Real.sqrt d + 1 := by linarith
  set A1 : ℝ := 8192 * (Real.sqrt d + 1) / (κ * ρm) with hA1
  set A2 : ℝ := κ * ρm / (128 * (Real.sqrt d + 1)) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  obtain ⟨Kr, hKr, hKrle⟩ := profile_le_of_ratio hraw hcp (lam := A1 + A2 + 1) (by linarith)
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
    fun k => profile_pos_of_raw hraw hcp (mul_pos hκ (hρpos _)), hYretm, hdom, hret1, hretM,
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

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, from the §12 local rule, the
(13.1) cores normalized by `cp(κ ρ_{k+1}) e^{ξ h_{ρ_{k+1}}(x)}` and (13.2)** (`d ≤ 3`, `0 ≤ Q`). The
profile ratios, the initial envelope, the centre units, their ratios and moments (Lemma 2.1), the
unit cover and the dense count (Lemma 2.3) are proved. -/
theorem i11_cappedSpanEnvelope_of_centreProfileData {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : CentreProfileDataInput p.ξ.1 cp (Interfaces.i11Law p) id
      (Interfaces.i11Metric D) ev) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_of_centreFieldData hd3 hQ H hD hDpre hc0 ev hev
    (centreFieldData_of_centreProfile (Interfaces.i11Law p) id (Interfaces.i11Metric D) ev p.ξ.1
      cp hraw hc0 hdata)

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.profile_pos_of_raw
#print axioms PositiveQMetric.S15.profile_le_of_ratio
#print axioms PositiveQMetric.S15.centreFieldData_of_centreProfile
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_centreProfileData
