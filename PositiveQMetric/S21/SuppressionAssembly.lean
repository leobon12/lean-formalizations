import PositiveQMetric.S21.Uniqueness
import PositiveQMetric.S21.UniformWitness

/-!
# SV-21.18: the suppression data with Lemma 13.44 supplied

Theorem 13.46, paper p. 97, text lines 5126–5138, with Lemma 13.44 (SV-21.5).
`S21SuppressionData` bundles the conclusions used by SV-21.18. Its uniform
capped-witness field is exactly the conclusion of
`s21_uniform_capped_witness_probability` (centre `0`, a fixed macro radius `R`,
unit `s R 0`), so here it is *derived* from SV-21.5's hypotheses (Lemma 2.9's
label input, SV-21.3's good-time envelope, the two covariance bridges). The
remaining fields are the SV-21.6/.9 transfer, the menu/bin cardinalities and
the SV-21.13/.17 counts and moments, passed through unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-21.18's data, with SV-21.5 discharged by its proof.** -/
theorem s21_suppressionData_of_uniform_witness {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C aH AH pStar R : ℝ} (hR : 0 < R) (hpStar : 0 < pStar)
    (hC : 0 < C) (haH : 0 < aH) (hAH2 : 2 * aH ≤ AH) (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    (hlabel : E24DenseLabelConcentrationInput P D E s C aH AH pStar)
    (hspanI : S21GoodTimeSpanEnvelope P D E s C AH)
    (hbuf : ∀ c : ℝ, C / 2 ≤ c → c < C → ∃ p aBuf ABuf ρBuf ρEnd R' : ℝ,
      0 < p ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧ 0 < R' ∧
      ENNReal.ofReal p ≤ S18BufferedProbability P D E (fun R ω => s R 0 ω)
        (C - (C - c) * aH / AH / 128) aBuf ABuf ρBuf ρEnd R')
    (hscale : ∀ c r r' : ℝ, 0 < r → 0 < r' →
      P {ω | CappedWitness (D ω) (E ω) 0 r c (s r 0 ω) AH} =
        P {ω | CappedWitness (D ω) (E ω) 0 r' c (s r' 0 ω) AH})
    {ι β : Type} (menu : ℝ → Finset ι) (bins : ℝ → Finset β) (event bad : ℝ → Set Ω)
    (A : ℝ → ι → β → ℕ → Ω → ℝ) (q : ℝ → β → ℝ) (r k a : ℕ)
    {εMax γ v₀ cCount CM CB Cmoment Ecost : ℝ}
    (hεMax : 0 < εMax) (hγ : 0 ≤ γ) (hv₀ : 0 < v₀) (hcCount : 0 < cCount)
    (hCM : 0 ≤ CM) (hCB : 0 ≤ CB) (hCmoment : 0 ≤ Cmoment) (hdecay : Ecost < γ * (r : ℝ))
    (hmenu : ∀ ε ∈ Ioo 0 εMax, ((menu ε).card : ℝ) ≤ CM * ε ^ (-Ecost))
    (hbins : ∀ ε ∈ Ioo 0 εMax, ((bins ε).card : ℝ) ≤ CB * (Real.log ε⁻¹) ^ a)
    (hq : ∀ ε ∈ Ioo 0 εMax, ∀ b ∈ bins ε, 0 ≤ q ε b)
    (hA : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ menu ε, ∀ b ∈ bins ε,
      ∀ m ∈ Finset.Icc r k, ∀ ω, 0 ≤ A ε e b m ω)
    (htransfer : ∀ ε ∈ Ioo 0 εMax, ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧
      {ω | CappedWitness (D ω) (E ω) 0 R u (s R 0 ω) AH} ⊆ bad ε ∪ event ε)
    (hbad : ∀ ε ∈ Ioo 0 εMax, P.real (bad ε) ≤ pStar / 4)
    (hpoint : ∀ ε ∈ Ioo 0 εMax, S21WeightedOutputCount (event ε) (menu ε) (bins ε)
      (A ε) (q ε) r k cCount (v₀ / (Real.log ε⁻¹) ^ 2))
    (hmoment : ∀ ε ∈ Ioo 0 εMax,
      S21OutputMoment P (menu ε) (bins ε) (A ε) (q ε) r k Cmoment ε γ) :
    S21SuppressionData P D E C := by
  have hdens := s21_uniform_capped_density_dense P D E s hC haH hAH2 hs hcomp hlabel hspanI
  have huni := s21_uniform_capped_witness_probability P D E (fun R ω => s R 0 ω) hdens hbuf
    hscale
  exact ⟨0, R, AH, pStar, fun ω => s R 0 ω, ι, β, menu, bins, event, bad, A, q, r, k, a,
    εMax, γ, v₀, cCount, CM, CB, Cmoment, Ecost, hpStar,
    fun c hc1 hc2 => huni c hc1 hc2 R hR, hεMax, hγ, hv₀, hcCount, hCM, hCB, hCmoment, hdecay,
    hmenu, hbins, hq, hA, htransfer, hbad, hpoint, hmoment⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_suppressionData_of_uniform_witness
