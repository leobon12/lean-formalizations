import PositiveQMetric.S03.Quantile
import PositiveQMetric.S08.Inputs
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Quantile thresholds are dominated by moment envelopes (Markov)

SV-08.4, proof of (8.3), paper text lines 1692–1698 (PDF p. 31): "declare upper/nice labels using
local fine point-edge thresholds `K 2^{-ℓ} B_{N-ℓ}` ... The moment bound and the low quantile make
the bad probabilities uniformly small." The §3 source labels (`fineGoodLabel`) use the quantile
threshold `2^{-ℓ} b_{N-ℓ}(q)` instead. This file supplies the comparison between the two: if a
nonnegative variable has `E[Y^p] ≤ A^p`, its lower `q`-quantile is at most `A (1-q)^{-1/p}`. With
`Y` the §3 reference internal point distance and `A = K^{1/p} B_n` from (7.4), this bounds the §3
thresholds by a fixed multiple of `B_{N-ℓ}`, so the §3 good/nice event and its proved tail can
serve as the upper part of the §8 records (route recorded as SIMPLER in the report).
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- Markov for quantiles: `E[Y^p] ≤ A^p` implies `b(q) ≤ A (1-q)^{-1/p}` for `0 < q < 1`. -/
theorem lowerQuantile_le_of_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    {p A q : ℝ} (hp : 0 < p) (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hmom : ∫⁻ ω, ENNReal.ofReal (Y ω) ^ p ∂P ≤ ENNReal.ofReal A ^ p) :
    LQGMetric.lowerQuantile (P.map Y) (ENNReal.ofReal q) ≤ A * (1 - q) ^ (-1 / p) := by
  set T := A * (1 - q) ^ (-1 / p) with hTdef
  have h1q : 0 < 1 - q := by linarith
  have hT : 0 < T := mul_pos hA (Real.rpow_pos_of_pos h1q _)
  have hTp : T ^ p = A ^ p / (1 - q) := by
    rw [hTdef, Real.mul_rpow hA.le (Real.rpow_nonneg h1q.le _), ← Real.rpow_mul h1q.le]
    rw [show -1 / p * p = -1 by field_simp, Real.rpow_neg_one, div_eq_mul_inv]
  -- Markov
  have hfm : AEMeasurable (fun ω => ENNReal.ofReal (Y ω) ^ p) P :=
    (ENNReal.measurable_ofReal.comp hY).pow_const p |>.aemeasurable
  have hmk := mul_meas_ge_le_lintegral₀ hfm (ENNReal.ofReal T ^ p)
  have hsub : {ω | T ≤ Y ω} ⊆ {ω | ENNReal.ofReal T ^ p ≤ ENNReal.ofReal (Y ω) ^ p} := by
    intro ω hω
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) hp.le
  have hTpE : ENNReal.ofReal T ^ p = ENNReal.ofReal (T ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg hT.le hp.le
  have hApE : ENNReal.ofReal A ^ p = ENNReal.ofReal (A ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg hA.le hp.le
  have hTp0 : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  have hbad : P {ω | T ≤ Y ω} ≤ ENNReal.ofReal (1 - q) := by
    have h2 : P {ω | T ≤ Y ω} * ENNReal.ofReal (T ^ p) ≤ ENNReal.ofReal (A ^ p) := by
      rw [← hTpE, ← hApE, mul_comm]
      exact (mul_le_mul' le_rfl (measure_mono hsub)).trans (hmk.trans hmom)
    have h3 : P {ω | T ≤ Y ω} ≤ ENNReal.ofReal (A ^ p) / ENNReal.ofReal (T ^ p) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mpr h2
    rw [← ENNReal.ofReal_div_of_pos hTp0, hTp] at h3
    have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hA p
    rwa [div_div_cancel₀ hAp.ne'] at h3
  have hgood : ENNReal.ofReal q ≤ (P.map Y) (Iic T) := by
    rw [Measure.map_apply hY measurableSet_Iic]
    have hc : {ω | T ≤ Y ω}ᶜ ⊆ Y ⁻¹' Iic T := by
      intro ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω
      exact hω.le
    have hmeas : MeasurableSet {ω | T ≤ Y ω} := measurableSet_le measurable_const hY
    calc ENNReal.ofReal q = 1 - ENNReal.ofReal (1 - q) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1q.le]
          congr 1; ring
      _ ≤ 1 - P {ω | T ≤ Y ω} := tsub_le_tsub le_rfl hbad
      _ = P {ω | T ≤ Y ω}ᶜ := (prob_compl_eq_one_sub hmeas).symm
      _ ≤ P (Y ⁻¹' Iic T) := measure_mono hc
  unfold LQGMetric.lowerQuantile
  refine csInf_le ?_ (show T ∈ {x | ENNReal.ofReal q ≤ (P.map Y) (Iic x)} from hgood)
  refine ⟨0, fun x hx => ?_⟩
  by_contra hneg
  push Not at hneg
  have hzero : (P.map Y) (Iic x) = 0 := by
    rw [Measure.map_apply hY measurableSet_Iic]
    have : Y ⁻¹' Iic x = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hneg.trans_le (hY0 ω)
    rw [this, measure_empty]
  have hx' : ENNReal.ofReal q ≤ (P.map Y) (Iic x) := hx
  rw [hzero] at hx'
  exact (ENNReal.ofReal_pos.mpr hq0).ne' (le_antisymm hx' bot_le)

/-- **SV-08.4, upper thresholds.** Under (7.4) for the §3 reference geometry, the §3 quantile
threshold is at most a fixed multiple of the combined envelope:
`b_n(q) ≤ K^{1/p} (1-q)^{-1/p} B_n` for every cutoff `n`. Hence the §3 good-label threshold
`2^{-ℓ} b_{N-ℓ}(q)` is at most `C 2^{-ℓ} B_{N-ℓ}`, as required by the upper charge of SV-08.5. -/
theorem pointQuantile_le_envelope {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → C(Space d, ℝ))
    (hX : ∀ n, Measurable (X n)) {ξ p : ℝ} (hp : 0 < p) {B : ℕ → ℝ} (hB : ∀ n, 0 < B n)
    (hmom : S08ReferenceUpperMomentInput μ X ξ p B) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℝ, 0 < q → q < 1 → ∀ n : ℕ,
      pointQuantile μ X ξ q n ≤ K ^ (1 / p) * (1 - q) ^ (-1 / p) * B n := by
  obtain ⟨K, hK, hbound⟩ := hmom
  refine ⟨K, hK, fun q hq0 hq1 n => ?_⟩
  have hBn := hB n
  have hA : 0 < K ^ (1 / p) * B n := mul_pos (Real.rpow_pos_of_pos hK _) hBn
  have hY0 : ∀ ω, 0 ≤ pointDistance ξ X n ω := fun ω => (pointDistance_pos hd ξ X n ω).le
  have hmom' : ∫⁻ ω, ENNReal.ofReal (pointDistance ξ X n ω) ^ p ∂μ ≤
      ENNReal.ofReal (K ^ (1 / p) * B n) ^ p := by
    have hpt : ∀ ω, ENNReal.ofReal (pointDistance ξ X n ω) ^ p =
        ENNReal.ofReal (pointDistance ξ X n ω / B n) ^ p * ENNReal.ofReal (B n) ^ p := by
      intro ω
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (div_nonneg (hY0 ω) hBn.le),
        div_mul_cancel₀ _ hBn.ne']
    simp_rw [hpt]
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
    calc (∫⁻ ω, ENNReal.ofReal (pointDistance ξ X n ω / B n) ^ p ∂μ) * ENNReal.ofReal (B n) ^ p
        ≤ ENNReal.ofReal K * ENNReal.ofReal (B n) ^ p := mul_le_mul' (hbound n) le_rfl
      _ = ENNReal.ofReal (K ^ (1 / p) * B n) ^ p := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _),
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK.le _) hp.le,
          ← Real.rpow_mul hK.le, show 1 / p * p = 1 by field_simp, Real.rpow_one]
  have h := lowerQuantile_le_of_moment μ (measurable_pointDistance ξ X hX n) hY0 hp hA hq0 hq1
    hmom'
  calc pointQuantile μ X ξ q n ≤ K ^ (1 / p) * B n * (1 - q) ^ (-1 / p) := h
    _ = K ^ (1 / p) * (1 - q) ^ (-1 / p) * B n := by ring

end PositiveQMetric

#print axioms PositiveQMetric.lowerQuantile_le_of_moment
#print axioms PositiveQMetric.pointQuantile_le_envelope
