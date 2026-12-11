import PositiveQMetric.S10.BridgedInverse
import PositiveQMetric.S10.RealRatios
import PositiveQMetric.S10.B_16
import PositiveQMetric.Interfaces.I07CloseResidual
import PositiveQMetric.Interfaces.I03Pinned

/-!
# Proposition 11.2 (SV-10.13–10.16) for the actual stationary field, reduced form

Packet PR-SV-10 (round 2, bridged forms). Paper Proposition 11.2 and its proof, text lines
2123–2147; blueprint steps SV-10.13 (route (b)), SV-10.14, SV-10.15, SV-10.16.

For the stationary convolution field `X_t = mollify ρ 2^{-t} Fd` of an actual white noise
(`IsFineVersion`), with the LFPP metric of `X_t`, the band `A` of an `Annulus`, its buffer
`annularBuffer A` and its two box frontiers:

* `s10br_cappedMenu`: the capped deterministic menu of SV-10.14 (`S10BCappedMenuInput`), by
  I07's generic composition `i07c_cappedMenu_of_residual` (§10's `s10_real_core_residual`,
  route (b) of SV-10.13, then `s10_capped_core_generic`, then realization of the capped cores),
  applied to the fine field `Fd` instead of the pinned field;
* `s10br_proposition_11_2`: the measurable local event of SV-10.16 (PR-SV-10-B's
  `s10b_local_metric_event`), whose two-arm clause is SV-10.15.

Discharged here: the crossing lower tail of SV-10.11 in `b_t` units (`s10br_crossing_lower`,
from `s10br_inverseTail` and the identification `i03_crossing_eq` of I07's `crossing` with
`acrossDist`), and the all-real lower ratio (11.1) (`s10br_ratio_lower`, from the integer ratios
and the fractional bridge with §10's `s10_real_ratios_of_fractional_bridge`). Continuity,
measurability, the open buffer and the disjoint frontiers are proved.

Carried:
* **§8** (route (b) of SV-10.13, the blueprint's §8 provider obligation):
  `S08ResidualCommonCoreInput` for the LFPP metric of `X_t` on the buffer, the first-good-depth
  tail (8.3) (`Mdep`, `hMtail`), and the finite grid unions `S L M ⊆` buffer;
* the comparisons of the θ-shifted envelopes of that input with `b` (`hA`, `hc₁`, `hcJ`: SV-10.8
  along each sequence `n + θ`, uniformly in θ, as in the proof of Theorem 11.1);
* Lemma 5.2 for annuli about `0` (§5) and `b_n ≤ K C_n`, the integer ratios and the fractional
  bridge (SV-10.8/10.10 for the actual field, PR-SV-10-B2).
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

/-- The normalizer on real cutoffs: `b_t` for `t ≥ 0` (`b_0` for `t < 0`). -/
def s10brR (b : ℝ≥0 → ℝ) : ℝ → ℝ := fun t => b t.toNNReal

/-- The stretched log-Gaussian tail is eventually below any `η > 0`. -/
theorem s10br_tail_small {CA cA TA : ℝ} (hCA : 0 < CA) (hcA : 0 < cA)
    (hTA : Real.exp (Real.exp 1) ≤ TA) {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, TA ≤ T ∧ CA * Real.exp (-cA * Real.log T ^ 2 / Real.log (Real.log T)) ≤ η := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = max (max 1 (Real.log (Real.log TA))) (Real.log (CA / η) / cA) :=
    ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by rw [hv]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hv2 : Real.log (Real.log TA) ≤ v := by
    rw [hv]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hv3 : Real.log (CA / η) / cA ≤ v := by rw [hv]; exact le_max_right _ _
  have hTA0 : 0 < TA := (Real.exp_pos _).trans_le hTA
  have hlogTA : 0 < Real.log TA := by
    have : Real.exp 1 ≤ Real.log TA := by rw [Real.le_log_iff_exp_le hTA0]; exact hTA
    linarith [Real.exp_pos 1]
  refine ⟨Real.exp (Real.exp v), ?_, ?_⟩
  · calc TA = Real.exp (Real.exp (Real.log (Real.log TA))) := by
          rw [Real.exp_log hlogTA, Real.exp_log hTA0]
      _ ≤ _ := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hv2)
  · rw [Real.log_exp, Real.log_exp]
    have hvpos : 0 < v := by linarith
    have hev : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have hkey : v ≤ Real.exp v ^ 2 / v := by
      rw [le_div_iff₀ hvpos]; nlinarith
    have h1 : CA * Real.exp (-cA * Real.exp v ^ 2 / v) ≤ CA * Real.exp (-cA * v) := by
      apply mul_le_mul_of_nonneg_left _ hCA.le
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hkey hcA.le
    refine h1.trans ?_
    have h3 : Real.log (CA / η) ≤ cA * v := by
      have := (div_le_iff₀ hcA).mp hv3; linarith
    have h2 : CA / η ≤ Real.exp (cA * v) :=
      calc CA / η = Real.exp (Real.log (CA / η)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.mpr h3
    rw [div_le_iff₀ hη] at h2
    have hpos := Real.exp_pos (cA * v)
    rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ hpos]
    linarith

/-- **The crossing lower tail of SV-10.11 in I07's form**, for the actual stationary field:
for every `η > 0` some `lower > 0` has `P[crossing_t(A) < lower · b_t] ≤ η` for all `t ≥ 0`. -/
theorem s10br_crossing_lower (p : Parameters) [NeZero p.d] (A : Annulus p.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ ρo ρi : ℝ, 0 < ρi → ρi < ρo → S05InverseCrossingTailInput P
      (fun n ω => acrossDist p.ξ.1 (sourceStationary p.ρ Fd n ω) 0 ρo ρi) Cn)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) (hfrac : S10StationaryFractionalBridge b) {Kb : ℝ}
    (hKb : 0 < Kb) (hbC : ∀ n : ℕ, b n ≤ Kb * Cn n) :
    ∀ η : ℝ, 0 < η → ∃ lower : ℝ, 0 < lower ∧ ∀ t : ℝ, 0 ≤ t →
      P {ω | crossing p (i07cScale t) A (Fd ω) < ENNReal.ofReal (lower * s10brR b t)} ≤
        ENNReal.ofReal η := by
  have hP := hW.isProbabilityMeasure
  obtain ⟨CA, cA, TA, hCA, hcA, hTA, htl⟩ := s10br_inverseTail hW K hF p.ρ p.ξ.2 Cn hCn htail
    b hb hfrac hKb hbC A.center A.inner.2 A.lt
  intro η hη
  obtain ⟨T, hTT, hsmall⟩ := s10br_tail_small hCA hcA hTA hη
  have hT0 : 0 < T := (Real.exp_pos _).trans_le (hTA.trans hTT)
  refine ⟨1 / T, by positivity, fun t _ => ?_⟩
  have hsub : {ω | crossing p (i07cScale t) A (Fd ω) < ENNReal.ofReal (1 / T * s10brR b t)} ⊆
      {ω | acrossDist p.ξ.1 (sourceStationary p.ρ Fd t.toNNReal ω) A.center A.outer.1
        A.inner.1 < b t.toNNReal / T} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [i03_crossing_eq] at hω
    have hpos : 0 < 1 / T * s10brR b t := by
      unfold s10brR; have := hb t.toNNReal; positivity
    rw [ENNReal.ofReal_lt_ofReal_iff hpos] at hω
    have e : 1 / T * s10brR b t = b t.toNNReal / T := by unfold s10brR; ring
    rw [e] at hω
    exact hω
  calc P {ω | crossing p (i07cScale t) A (Fd ω) < ENNReal.ofReal (1 / T * s10brR b t)}
      ≤ P {ω | acrossDist p.ξ.1 (sourceStationary p.ρ Fd t.toNNReal ω) A.center A.outer.1
        A.inner.1 < b t.toNNReal / T} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | acrossDist p.ξ.1 (sourceStationary p.ρ Fd t.toNNReal ω)
        A.center A.outer.1 A.inner.1 < b t.toNNReal / T}) :=
        (ofReal_measureReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal ((htl t.toNNReal T hTT).trans hsmall)

/-- **The all-real lower ratio of (11.1)** for any envelope slope `a₀ < χ`, from the integer
ratios and the fractional bridge (SV-10.8, SV-10.10). -/
theorem s10br_ratio_lower (p : Parameters) (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t)
    (hint : S10StationaryIntegerRatios p b) (hfrac : S10StationaryFractionalBridge b)
    {a₀ : ℝ} (ha₀ : a₀ < χ p) :
    ∃ cη : ℝ, 0 < cη ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      cη * pow2 (a₀ * (t - s)) ≤ s10brR b s / s10brR b t := by
  obtain ⟨clo, chi, hclo, hchi, hr⟩ := hint (χ p - a₀) (by linarith)
  obtain ⟨kf, Kf, hkf, hKf, hfr⟩ := hfrac
  have hnat : ∀ n : ℕ, s10brR b n = b n := fun n => by
    unfold s10brR; rw [Real.toNNReal_natCast]
  obtain ⟨c, C, hc, hC, hreal⟩ := s10_real_ratios_of_fractional_bridge (s10brR b)
    (fun t _ => hb _) hkf hKf hclo hchi (lo := a₀) (hi := χ p + (χ p - a₀))
    (fun n θ hθ0 hθ1 => by
      have hθ' : θ.toNNReal ≤ 1 := by
        rw [Real.toNNReal_le_iff_le_coe]; simpa using hθ1
      have e : s10brR b ((n : ℝ) + θ) = b ((n : ℝ≥0) + θ.toNNReal) := by
        unfold s10brR
        rw [Real.toNNReal_add (Nat.cast_nonneg n) hθ0, Real.toNNReal_natCast]
      rw [e, hnat]
      exact hfr n θ.toNNReal hθ')
    (fun i j hij => by
      obtain ⟨h1, h2⟩ := hr i j hij
      rw [hnat, hnat]
      refine ⟨?_, ?_⟩
      · have e : χ p - (χ p - a₀) = a₀ := by ring
        rw [e] at h1; exact h1
      · exact h2)
  exact ⟨c, hc, fun s t hs hst => (hreal s t hs hst).1⟩

/-- **SV-10.14 for the actual stationary field** (`S10BCappedMenuInput`), reduced to §8's
route-(b) input with its θ-envelope comparisons, Lemma 5.2 and the normalizer comparisons. -/
theorem s10br_cappedMenu (p : Parameters) [NeZero p.d] (A : Annulus p.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) (hint : S10StationaryIntegerRatios p b)
    (hfrac : S10StationaryFractionalBridge b)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ ρo ρi : ℝ, 0 < ρi → ρi < ρo → S05InverseCrossingTailInput P
      (fun n ω => acrossDist p.ξ.1 (sourceStationary p.ρ Fd n ω) 0 ρo ρi) Cn)
    {Kb : ℝ} (hKb : 0 < Kb) (hbC : ∀ n : ℕ, b n ≤ Kb * Cn n)
    {Aθ cθ : ℝ → ℕ → ℝ} {a₀ : ℝ} (ha₀ : a₀ < χ p) {L₀ : ℕ} {C c : ℝ}
    {Mdep : ℝ → ℕ → Ω → ℕ} {S : ℕ → ℕ → Set (Space p.d)} {K₁ k₁ J : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c)
    (hres : S08ResidualCommonCoreInput P (fun t ω => i07cMetric p t (Fd ω)) (annularBuffer A)
      (i07cArmRange p A) (fun t ω => i07cArmLen p A t (Fd ω)) Aθ cθ a₀ L₀ C c Mdep S)
    (hK₁ : 0 ≤ K₁) (hk₁ : 0 < k₁)
    (hA : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * s10brR b (n + θ))
    (hc₁ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * s10brR b (n + θ) ≤ cθ θ n)
    (hcJ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * s10brR b (n + θ))
    (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → P.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (hS : ∀ L M, (S L M).Finite) (hSV : ∀ L M, S L M ⊆ annularBuffer A) :
    S10BCappedMenuInput P p.ξ.1 (fun t ω => i07cField p t (Fd ω)) (annularBuffer A)
      (i07cInner A) (i07cOuter A) (s10brR b) := by
  have hP := hW.isProbabilityMeasure
  obtain ⟨cη, hcη, hratio⟩ := s10br_ratio_lower p b hb hint hfrac ha₀
  exact i07c_cappedMenu_of_residual p A P Fd hF.measurable (s10brR b) (fun t _ => hb _) hC hc
    hres hK₁ hk₁ hcη hA hc₁ hcJ hratio hMm hMtail hS hSV
    (s10br_crossing_lower p A hW K hF Cn hCn htail b hb hfrac hKb hbC)

/-- **Proposition 11.2 for the actual stationary field** (SV-10.13–10.16): for every `ε > 0` and
`0 < p_* < 1` there are a deterministic finite menu `S` in the buffer and constants such that
for all large real `t` an event of probability at least `1 - p_*`, measurable for the density
σ-algebra of the field on the buffer, carries a connected core with eligible vertices in `S`,
mass at most `T_c b_t`, every crossing arm of cost at least `a b_t`, every arm attached to the
core at cost at most `ε len_t(P)`, and every two arms joined at cost `C (len P₁ + len P₂)`
(the two-arm estimate (11.3), SV-10.15). -/
theorem s10br_proposition_11_2 (p : Parameters) [NeZero p.d] (A : Annulus p.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) {Fd : Ω → Distribution p.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (b : ℝ≥0 → ℝ) (hb : ∀ t, 0 < b t) (hint : S10StationaryIntegerRatios p b)
    (hfrac : S10StationaryFractionalBridge b)
    (Cn : ℕ → ℝ) (hCn : ∀ n, 0 < Cn n)
    (htail : ∀ ρo ρi : ℝ, 0 < ρi → ρi < ρo → S05InverseCrossingTailInput P
      (fun n ω => acrossDist p.ξ.1 (sourceStationary p.ρ Fd n ω) 0 ρo ρi) Cn)
    {Kb : ℝ} (hKb : 0 < Kb) (hbC : ∀ n : ℕ, b n ≤ Kb * Cn n)
    {Aθ cθ : ℝ → ℕ → ℝ} {a₀ : ℝ} (ha₀ : a₀ < χ p) {L₀ : ℕ} {C c : ℝ}
    {Mdep : ℝ → ℕ → Ω → ℕ} {S : ℕ → ℕ → Set (Space p.d)} {K₁ k₁ J : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c)
    (hres : S08ResidualCommonCoreInput P (fun t ω => i07cMetric p t (Fd ω)) (annularBuffer A)
      (i07cArmRange p A) (fun t ω => i07cArmLen p A t (Fd ω)) Aθ cθ a₀ L₀ C c Mdep S)
    (hK₁ : 0 ≤ K₁) (hk₁ : 0 < k₁)
    (hA : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, Aθ θ n ≤ K₁ * s10brR b (n + θ))
    (hc₁ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, k₁ * s10brR b (n + θ) ≤ cθ θ n)
    (hcJ : ∀ θ, 0 ≤ θ → θ < 1 → ∀ n : ℕ, cθ θ n ≤ J * s10brR b (n + θ))
    (hMm : ∀ t L, Measurable (Mdep t L))
    (hMtail : ∀ L : ℕ, L₀ ≤ L → ∃ Cm cm : ℝ, 0 < Cm ∧ 0 < cm ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ m : ℕ, L ≤ m → P.real {ω | m < Mdep t L ω} ≤
        Cm * Real.exp (-cm * (m : ℝ) ^ 2 / Real.log (m + 2)))
    (hS : ∀ L M, (S L M).Finite) (hSV : ∀ L M, S L M ⊆ annularBuffer A)
    {ε pStar : ℝ} (hε : 0 < ε) (hp0 : 0 < pStar) (hp1 : pStar < 1) :
    ∃ (S' : Finset (Space p.d)) (C' Tc a t₀ : ℝ), (↑S' : Set (Space p.d)) ⊆ annularBuffer A ∧
      0 ≤ C' ∧ 0 < Tc ∧ 0 < a ∧ ∀ t : ℝ, t₀ ≤ t → ∃ E : Set Ω,
        MeasurableSet[s10bDensitySigma (fun ω => i07cField p t (Fd ω)) (annularBuffer A)] E ∧
        MeasurableSet E ∧ ENNReal.ofReal (1 - pStar) ≤ P E ∧
        ∀ ω ∈ E, ∃ G : S10BFieldCore p.ξ.1 (i07cField p t (Fd ω)) (annularBuffer A),
          (∀ v ∈ G.eligible, G.vertex v ∈ S') ∧
          G.mass ≤ ENNReal.ofReal (Tc * s10brR b t) ∧
          (∀ Q, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) Q →
            ENNReal.ofReal (a * s10brR b t) ≤ weightedLength p.ξ.1 (i07cField p t (Fd ω)) Q) ∧
          (∀ Q, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) Q →
            ∃ v ∈ G.eligible, ∃ s ∈ Icc (0 : ℝ) 1,
              weightedDistanceIn p.ξ.1 (i07cField p t (Fd ω)) (annularBuffer A) (Q s)
                (G.vertex v) ≤
                ENNReal.ofReal ε * weightedLength p.ξ.1 (i07cField p t (Fd ω)) Q) ∧
          ∀ Q₁ Q₂, S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) Q₁ →
            S10BIsArm (annularBuffer A) (i07cInner A) (i07cOuter A) Q₂ →
            ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1,
              weightedDistanceIn p.ξ.1 (i07cField p t (Fd ω)) (annularBuffer A) (Q₁ s₁)
                (Q₂ s₂) ≤ ENNReal.ofReal C' *
                  (weightedLength p.ξ.1 (i07cField p t (Fd ω)) Q₁ +
                    weightedLength p.ξ.1 (i07cField p t (Fd ω)) Q₂) := by
  have hP := hW.isProbabilityMeasure
  have hcap := s10br_cappedMenu p A hW K hF b hb hint hfrac Cn hCn htail hKb hbC ha₀ hC hc hres
    hK₁ hk₁ hA hc₁ hcJ hMm hMtail hS hSV
  exact s10b_local_metric_event (μ := P) (ξ := p.ξ.1) (fun t ω => i07cField p t (Fd ω))
    (fun t ω => continuous_mollify p.ρ _ _) (fun t z => s10br_measX hF p.ρ t.toNNReal z)
    (i07c_isOpen_annularBuffer A)
    (Set.disjoint_left.mpr fun x hx hy => i07c_arm_ends_ne A hx hy rfl)
    (s10brR b) (fun t _ => hb _) hcap hε hp0 hp1

end PositiveQMetric

#print axioms PositiveQMetric.s10br_tail_small
#print axioms PositiveQMetric.s10br_crossing_lower
#print axioms PositiveQMetric.s10br_ratio_lower
#print axioms PositiveQMetric.s10br_cappedMenu
#print axioms PositiveQMetric.s10br_proposition_11_2
