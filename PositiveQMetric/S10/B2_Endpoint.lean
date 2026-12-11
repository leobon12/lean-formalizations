import PositiveQMetric.S10.B2_Vanishing
import PositiveQMetric.S10.BridgedFinal

/-!
# SV-10.12 for I06 from §10's actual-field comparisons: I06 without the endpoint input

Packet PR-SV-10-B2. The forward prover's `s10br_endpointMoments_final`
(`S10/BridgedFinal.lean`, 67faf6df1) proves SV-10.12 / Theorem 11.1(3) for the actual field
(I06's `S10StationaryEndpointMoments`) from the normalizer comparisons
`B_n ≤ K₁ b_n`, the integer ratios (11.1) and the fractional bridge. These are proved here for
the actual field (Theorem 10.3 `s10b2_theorem_10_3_source`, SV-10.8
`s10b2_integer_normalizers_source`, SV-10.10 `s10b2_fractional_bridge_source`), so I06 needs
no endpoint input:

* `s10b2_endpoint_source`: SV-10.12 at one realization from `S10B2RealizationInputs`;
* `s10b2_i06Section10Input_noEnd`, `s10b2_i06_holds_noEnd`: I06 from `S10B2Inputs`;
* `s10b2_i06Section10Input_local'`, `s10b2_i06_holds_local'`: I06 from `S10B2LocalInputs`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **SV-10.12 for the actual field at one realization**, from the carried inputs. -/
theorem s10b2_endpoint_source (p : Parameters) [NeZero p.d] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) {Hs : ℝ≥0 → Space p.d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (hQ : 0 < Q p)
    (hQa : annularQ K p.ξ.1 = Q p) {R : ℕ} (hR : 0 < R)
    (hin : S10B2RealizationInputs P K p.ρ Fd Hs (fun k => (hH k).continuous) p.ξ.1 (Q p) R)
    {q : ℝ} (hq : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 / 2) (hq1 : q < 1) :
    S10StationaryEndpointMoments p P Fd (s10b2b P p.ρ Fd p.ξ.1 q) := by
  have hd := p.dimension
  have hd0 : 0 < p.d := by omega
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hR1 : (2 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast; linarith
  have hq0 : 0 < q := by nlinarith
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨hRaw, pm, hpm, hpm8, hpmQ, hMoment, hSharp, RK, Rρ, p₀, θ, hK, hRK, hRρ, hρ, hp₀,
    hp₀h, hθ1, hθ, hpSmall, hsmall5, η₀, hη₀, hvanish⟩ := hin
  have hp₁ : p₀ < 1 := by linarith
  have hErase : S04WeightedErasureInput p.d := S04.B2.s04WeightedErasureInput_holds
  have hRate := s10b2_annularRate_sharp hd hW K hH hξ hQa hR hp₀ hp₁
  -- Theorem 10.3, SV-10.8, SV-10.10 for the actual field
  obtain ⟨⟨KR, hKR1, hKR⟩, -, -⟩ := s10b2_theorem_10_3_source hd hW K hF p.ρ hH hK hRK hRρ hρ
    hErase hξ hQ hη₀ hpm hpm8 hpmQ hR hp₀ hp₁ hθ1 hpSmall hθ hRate hRaw hMoment hSharp
    (hvanish η₀ hη₀ le_rfl) hq0 hq1
  obtain ⟨-, hratio⟩ := s10b2_integer_normalizers_source hd hW K hF p.ρ hH hK hRK hRρ hρ hErase
    hξ hQ hη₀ hpm hpm8 hpmQ hR hp₀ hp₀h hθ1 hpSmall hθ hRate hRaw hMoment hSharp hvanish hq hq1
  obtain ⟨kf, Kf, hkf, hKf, hfrac⟩ := s10b2_fractional_bridge_source hd hW K hF p.ρ hH hK hRK
    hRρ hρ hErase hξ hQ hη₀ hpm hpm8 hpmQ hR hp₀ hp₀h hθ1 hpSmall hsmall5 hθ hRate hRaw hMoment
    hSharp (hvanish η₀ hη₀ le_rfl) hq hq1
  -- `B_n ≤ (R+1) KR b_n`
  set A := s10b2A P p.ρ Fd p.ξ.1 pm with hAdef
  set c := s10b2c P p.ρ Fd p.ξ.1 R p₀ with hcdef
  set C := s10b2C P p.ρ Fd p.ξ.1 (Q p) η₀ R p₀ with hCdef
  set b := s10b2b P p.ρ Fd p.ξ.1 q with hbdef
  have hc : ∀ n, 0 < c n := by
    intro n
    rw [hcdef, s10b2c, s10b2_crossingQuantile_eq]
    exact lowCrossingQuantile_pos hd0 P (convField p.ρ Fd) (measurable_convField hF p.ρ) p.ξ.1
      hp₀ hp₁ hR n
  have hCpos : ∀ n, 0 < C n := crossingEnvelope_pos hc _
  have hbudget : ((R + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 - p₀ := by linarith
  set J : ℝ := ((R + 1 : ℕ) : ℝ) with hJdef
  have hBb : ∀ n : ℕ, s07Envelope P (srcX p.ρ Fd) p.ξ.1 pm (annularQ K p.ξ.1) R η₀
      (ENNReal.ofReal p₀) n ≤ (J * KR) * b n := by
    intro n
    have e : s07Envelope P (srcX p.ρ Fd) p.ξ.1 pm (annularQ K p.ξ.1) R η₀ (ENNReal.ofReal p₀) n =
        combinedEnvelope A C n := by
      rw [hQa]; rfl
    rw [e]
    have h1 : combinedEnvelope A C n ≤ KR * C n :=
      mul_le_mul_of_nonneg_right (hKR n) (hCpos n).le
    have h2 : C n ≤ c n := crossingEnvelope_le c _ n
    have h3 : c n ≤ J * b n :=
      s10b2_crossing_le_point_real hW K hF p.ρ p.ξ.1 hR hp₀ hp₁ hq0 hq1 hbudget n
    nlinarith
  have hpQ2 : 8 * pm * p.ξ.1 < annularQ K p.ξ.1 := by rw [hQa]; exact hpmQ
  exact s10br_endpointMoments_final p hW K hF hK hRK hRρ hρ hRr hη₀ hpm
    (ENNReal.ofReal_pos.mpr hp₀) (ENNReal.ofReal_lt_one.mpr hp₁) hθ1 hpSmall hθ
    (by rw [hQa]; exact hQ) hpm8 (δ0 := (p.ξ.1 * annularQ K p.ξ.1 - 2 * pm * p.ξ.1 ^ 2) / 2)
    (by nlinarith) (by nlinarith) b (s10b2b_pos hF.measurable p.ρ p.ξ.1 hq0 hq1)
    (by nlinarith) hBb (fun η hη => hratio η hη) ⟨kf, Kf, hkf, hKf, hfrac⟩

/-- **IF-06's `I06Section10Input` from `S10B2Inputs` alone** (the endpoint clause from
`s10b2_endpoint_source`). -/
theorem s10b2_i06Section10Input_noEnd (p : Parameters) (hin : S10B2Inputs p) :
    I06Section10Input p := by
  have hNZ : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro hQ hexp Ω _ P W hW K F Hs hF hH
  have hP := hW.isProbabilityMeasure
  have hQa : annularQ K p.ξ.1 = Q p := s10b2_annularQIdentification p K hQ
  refine ⟨s10b2_e21RealDepthSupMoment_source hW K hH, ?_⟩
  obtain ⟨R, hR, hinR⟩ := hin hQ hexp K
  obtain ⟨hq, hq1, hq78⟩ := s10b2Level_spec hR
  obtain ⟨Cn, hCn, htail, hbC, hrat, hfrac⟩ := s10b2_section10_source p.dimension hW K hF p.ρ
    hH p.ξ.2 hQ hQa hR (hinR hW F Hs hF hH) hq hq1
  refine ⟨s10b2b P p.ρ F p.ξ.1 (s10b2Level R), Cn, s10b2b_pos hF.measurable p.ρ p.ξ.1
    (by linarith) hq1, hCn, fun A₁ A₂ h0 h1 => htail 0 A₁ A₂ h0.le h1, hbC, ?_, ?_,
    s10b2_endpoint_source p hW K hF hH hQ hQa hR (hinR hW F Hs hF hH) hq hq1⟩
  · intro η hη
    obtain ⟨clo, chi, hclo, hchi, h⟩ := hrat η hη
    exact ⟨clo, chi, hclo, hchi, fun s t hst => h s t hst⟩
  · obtain ⟨kf, Kf, hkf, hKf, h⟩ := hfrac
    exact ⟨kf, Kf, hkf, hKf, h⟩

/-- **I06 from `S10B2Inputs` alone.** -/
theorem s10b2_i06_holds_noEnd (p : Parameters) (hQ : 0 < Q p) (hin : S10B2Inputs p) :
    QuantitativeOutputStatement p :=
  i06_holds_closed p hQ (s10b2_i06Section10Input_noEnd p hin)

/-- **IF-06's `I06Section10Input` from the local inputs alone** (localized Lemmas 5.3–5.4,
Proposition 9.3 on those menus, SV-10.3 at the shell radius). -/
theorem s10b2_i06Section10Input_local' (p : Parameters) (h : S10B2LocalInputs p) :
    I06Section10Input p :=
  s10b2_i06Section10Input_noEnd p (s10b2_inputs_of_vanishing p (s10b2_vanishingInputs_of_local p h))

/-- **I06 (Theorem 11.1 items 1–3, pinned) from the local inputs alone.** -/
theorem s10b2_i06_holds_local' (p : Parameters) (hQ : 0 < Q p) (h : S10B2LocalInputs p) :
    QuantitativeOutputStatement p :=
  i06_holds_closed p hQ (s10b2_i06Section10Input_local' p h)

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_endpoint_source
#print axioms PositiveQMetric.s10b2_i06Section10Input_noEnd
#print axioms PositiveQMetric.s10b2_i06_holds_noEnd
#print axioms PositiveQMetric.s10b2_i06Section10Input_local'
#print axioms PositiveQMetric.s10b2_i06_holds_local'
