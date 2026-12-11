import PositiveQMetric.S10.BridgedEndpoint

/-!
# SV-10.11, the stretched log-Gaussian tail, for the actual stationary field

Packet PR-SV-10 (round 2, bridged forms). Paper Theorem 11.1(2), text lines 2081–2087 ("More
precisely, the lower tail is bounded by `C exp[-c(log T)²/log log T]` at threshold `b_t/T` for
sufficiently large `T`"); blueprint step SV-10.11.

For the actual F-0 fields, the field-level inputs of `s10_real_inverse_tail_gen_T`
(`S10/InverseGeneral.lean`) are discharged: (2.10) (F-0), the mollifier support, and the
Gaussian tail of the bounded-depth coarse supremum (`s10br_e21RealDepthSupGaussian_sharp`,
`BridgedField.lean`, no input). What remains is Lemma 5.2 for annuli about `0`
(`S05InverseCrossingTailInput`; for the actual field this is §5's input-free
`crossing_inverse_tail_conv`, instantiated by PR-SV-10-B2 as `s10b2_crossingTail_source`) and
the normalizer comparisons `b_{n+θ} ≤ K_f b_n`, `b_n ≤ K C_n` (SV-10.8/10.10, PR-SV-10-B2).

The inverse moments of SV-10.11 for the actual field are derived by I06's `I06Close.lean` from
`s10_real_inverse_moment_gen`; they are not repeated here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

/-- **SV-10.11, tail, for the actual stationary field and every fixed cubical annulus**
`{r_i ≤ |x - c|_∞ ≤ r_o}`: `P[D_t(across A) < b_t/T] ≤ C_A exp(-c_A (log T)²/log log T)` for all
real `t ≥ 0` and `T ≥ T_A ≥ e^e`. -/
theorem s10br_inverseTail [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ) (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ ρo ρi : ℝ, 0 < ρi → ρi < ρo → S05InverseCrossingTailInput P
      (fun n ω => acrossDist ξ (sourceStationary ρ Fd n ω) 0 ρo ρi) Cn)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) (hfrac : S10StationaryFractionalBridge b) {Kb : ℝ}
    (hKb : 0 < Kb) (hbC : ∀ n : ℕ, b n ≤ Kb * Cn n)
    (c : Space d) {ri ro : ℝ} (hri : 0 < ri) (hro : ri < ro) :
    ∃ CA cA TA : ℝ, 0 < CA ∧ 0 < cA ∧ Real.exp (Real.exp 1) ≤ TA ∧
      ∀ t : ℝ≥0, ∀ T : ℝ, TA ≤ T →
        P.real {ω | acrossDist ξ (sourceStationary ρ Fd t ω) c ro ri < b t / T} ≤
          CA * Real.exp (-cA * Real.log T ^ 2 / Real.log (Real.log T)) := by
  have hP := hW.isProbabilityMeasure
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  choose Hs hHs using fun k : ℝ≥0 => exists_sharpVersion hW K k
  have h210 := Bridges.ConvolutionDecompositionInput_holds hW K hF ρ hHs
  obtain ⟨Rρ, hRρ, hSupport⟩ := s10br_mollifier_support ρ
  have hG := s10br_e21RealDepthSupGaussian_sharp hW K hHs
  obtain ⟨K₀, hK₀, hKr⟩ := s10_exists_thin_count hri hro
  obtain ⟨kf, Kf, hkf, hKf, hfr⟩ := hfrac
  exact s10_real_inverse_tail_gen_T hd h210 hRρ hSupport hG hξ c hri hK₀ hKr Cn hCn
    (fun j _ => htail _ _ (by unfold s10GenInner; positivity) (s10Gen_lt hri hK₀ hKr j))
    b hb hKf hKb (fun n θ hθ => (hfr n θ hθ).2) hbC

end PositiveQMetric

#print axioms PositiveQMetric.s10br_inverseTail
