import NonposCharge.Proofs.S03InvGood
import NonposCharge.Proofs.S03InvInf
import NonposCharge.Proofs.S03InvNum
import PositiveQMetric.S05.InverseMoment

/-!
# Lemma 3.4 (`lem:invtail`): the inverse tail
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- Step 4 for `v ≥ v₀`. -/
theorem escape_tail_large (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (V : Set (Space d)) (ϱ : ℝ) (hV : Bornology.IsBounded V)
    (hϱ : 0 < ϱ) : ∃ c C v₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ v₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (v : ℝ), v₀ ≤ v →
        P {ω | escape ξ (S.sharp t ω) V ϱ < ENNReal.ofReal (Real.exp (-v) * S.a ξ t)} ≤
          ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨M, hM, hbox⟩ := exists_box hV ϱ
  obtain ⟨θ, CA, cA, ℓ₀, hθ, hCA, hcA, hgood⟩ := one_good_piece hd K hξ hϱ hM hbox
  obtain ⟨R, hR⟩ := ((isCompact_cbox (0 : Space d) (M : ℝ)).isBounded.subset (HigherDimLFPP.DGZ.obox_subset_cbox _ _)).subset_closedBall 0
  have hR' : obox (0 : Space d) (M : ℝ) ⊆ Metric.closedBall 0 (max R 0) := hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Kc, hKc, hinf⟩ := infimum_lower_tail K (le_max_right R 0)
  have hKc0 : 0 < Kc := by linarith
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (by omega : 1 ≤ d) K
  set a₀ := S₀.a ξ 0 with ha₀
  have ha₀0 : 0 < a₀ := S₀.a_pos hξ 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := ξ ^ 2 / 2 * Real.log 2 + Real.log 2 + |Real.log θ| + ξ * Kc + |Real.log (a₀ / ϱ)| with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨c, C, v₀, hc, hC, hv₀, hdepth⟩ := exists_depth d ℓ₀ hξ hKc0 hCA hcA hA0
  refine ⟨c, C, v₀, hc, hC, hv₀, fun {Ω} _ {P} S t v hv => ?_⟩
  obtain ⟨ℓ, hℓ, hloss, hsum, hgauss⟩ := hdepth v hv
  have hu : 0 ≤ v / (2 * ξ) := div_nonneg (hv₀.trans hv) (by positivity)
  rcases le_or_gt (ℓ : ℝ≥0) t with hlt | hlt
  · obtain ⟨E, hE, hEgood⟩ := hgood S t ℓ hℓ hlt
    have hi := hinf S (ℓ : ℝ≥0) _ hu
    rw [NNReal.coe_natCast] at hi
    refine (measure_mono (t := E ∪ {ω | ∃ x ∈ Metric.closedBall (0 : Space d) (max R 0), S.H 0 ℓ x ω < -Kc * ((ℓ : ℝ) + 1) - v / (2 * ξ)})
      fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add hE hi).trans ?_))
    · by_contra hno
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hno
      have h1 := hEgood ω hno.1 _ fun x hx => hno.2 x (hR' hx)
      have h2 := (normalizer_upper_ratio hd hξ S).2 (t - ℓ) ℓ
      rw [tsub_add_cancel_of_le hlt, NNReal.coe_natCast] at h2
      have h3 := loss_deep hξ hθ (Nat.cast_nonneg ℓ) (K := Kc) (v := v) (A := A) (by rw [hA]; linarith [abs_nonneg (Real.log (a₀ / ϱ))]) hloss
      refine absurd (hω : _ < _) (not_lt.2 ((ENNReal.ofReal_le_ofReal ?_).trans h1))
      have ha := (S.a_pos hξ (t - ℓ)).le
      calc Real.exp (-v) * S.a ξ t ≤ Real.exp (-v) * ((2 : ℝ) ^ (ξ ^ 2 * ℓ / 2) * S.a ξ (t - ℓ)) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (-v) * (2 : ℝ) ^ (ξ ^ 2 * ℓ / 2) * S.a ξ (t - ℓ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 ha
        _ = _ := by ring
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsum
  · have hlt' : (t : ℝ) ≤ ℓ := by exact_mod_cast hlt.le
    refine (measure_mono fun ω hω => ?_).trans ((hinf S t _ hu).trans (ENNReal.ofReal_le_ofReal (hgauss t t.coe_nonneg hlt')))
    by_contra hno
    simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
    have h1 := le_escape_of_le hd0 hξ.le (S.sharp t ω).continuous hϱ fun x hx y hy => hno y (hR' (hbox x hx hy))
    have h2 := (normalizer_upper_ratio hd hξ S).2 0 t
    rw [zero_add, S.a_eq S₀ ξ 0, ← ha₀] at h2
    have h3 := loss_shallow hξ hKc0.le hϱ ha₀0 t.coe_nonneg hlt' (v := v) (A := A) (by rw [hA]; linarith [abs_nonneg (Real.log θ)]) hloss
    exact absurd (hω : _ < _) (not_lt.2 ((ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h3)).trans h1))

/-- Step 4: the inverse tail (3.4). -/
theorem escape_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (V : Set (Space d)) (ϱ : ℝ) (hV : Bornology.IsBounded V)
    (hϱ : 0 < ϱ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (v : ℝ), 0 ≤ v →
        P {ω | escape ξ (S.sharp t ω) V ϱ < ENNReal.ofReal (Real.exp (-v) * S.a ξ t)} ≤
          ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  obtain ⟨c, C, v₀, hc, hC, hv₀, h⟩ := escape_tail_large hd K hξ V ϱ hV hϱ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c, C + Real.exp (c * v₀ ^ 2 / Real.log 2), hc, by positivity, fun {Ω} _ {P} S t v hv => ?_⟩
  have := S.isProbabilityMeasure
  rcases le_total v₀ v with hv1 | hv1
  · refine (h S t v hv1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    linarith [Real.exp_pos (c * v₀ ^ 2 / Real.log 2)]
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : c * v ^ 2 / Real.log (v + 2) ≤ c * v₀ ^ 2 / Real.log 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv1 2) hc.le) hlog2
        (Real.log_le_log two_pos (by linarith))
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (c * v₀ ^ 2 / Real.log 2 + -c * v ^ 2 / Real.log (v + 2)) := Real.exp_le_exp.2 (by rw [neg_mul, neg_div]; linarith)
      _ = Real.exp (c * v₀ ^ 2 / Real.log 2) * Real.exp (-c * v ^ 2 / Real.log (v + 2)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Step 5: all negative moments of `T_t/a_t`. -/
theorem inverse_moments (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (u : ℝ) (hu : 0 < u) : ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
        ∫⁻ ω, (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ (-u) ∂P ≤ ENNReal.ofReal C := by
  have hb : Bornology.IsBounded (cbox (0 : Space d) 1) := (isCompact_cbox _ _).isBounded
  obtain ⟨c, C, hc, hC, htail⟩ := escape_tail hd K hξ (cbox 0 1) 1 hb one_pos
  refine ⟨Real.exp (u * max 4 (LQGMetric.DDDF.T20B.tailX0 u 1 C (c / 4))) + 1, by positivity, fun {Ω} _ {P} S t => ?_⟩
  have := S.isProbabilityMeasure
  have ha := S.a_pos hξ t
  set τ : Ω → ℝ := fun ω => (S.T ξ t ω).toReal with hτ
  have hτ0 : ∀ ω, 0 < τ ω := fun ω => ENNReal.toReal_pos (S.T_pos ξ t ω).ne' (S.T_lt_top ξ t ω).ne
  have hτT : ∀ ω, S.T ξ t ω = ENNReal.ofReal (τ ω) := fun ω => (ENNReal.ofReal_toReal (S.T_lt_top ξ t ω).ne).symm
  set Y : Ω → ℝ := fun ω => max 0 (Real.log (S.a ξ t / τ ω)) with hY
  have hYm : Measurable Y := measurable_const.max ((measurable_const.div (S.measurable_T ξ t).ennreal_toReal).log)
  have hYt : ∀ s, 4 < s → P {ω | s ≤ Y ω} ≤ ENNReal.ofReal (1 * C * Real.exp (-(c / 4) * s ^ 2 / Real.log s)) := fun s hs => by
    refine (measure_mono fun ω hω => ?_).trans ((htail S t (s / 2) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
    · have h1 : s ≤ Real.log (S.a ξ t / τ ω) := (le_max_iff.1 hω).resolve_left (by linarith)
      have h2 : Real.exp (s / 2) < S.a ξ t / τ ω := (Real.lt_log_iff_exp_lt (div_pos ha (hτ0 ω))).1 (by linarith)
      have h3 := (lt_div_iff₀ (hτ0 ω)).1 h2
      refine (escape_le_crossing ξ _).trans_lt ((hτT ω).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_))
      rw [Real.exp_neg]
      exact (lt_inv_mul_iff₀ (Real.exp_pos _)).2 h3
    · rw [one_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
      have h1 : 0 < Real.log (s / 2 + 2) := Real.log_pos (by linarith)
      have h2 : Real.log (s / 2 + 2) ≤ Real.log s := Real.log_le_log (by linarith) (by linarith)
      have h3 := div_le_div_of_nonneg_left (show 0 ≤ c * (s / 2) ^ 2 by positivity) h1 h2
      calc -c * (s / 2) ^ 2 / Real.log (s / 2 + 2) = -(c * (s / 2) ^ 2 / Real.log (s / 2 + 2)) := by ring
        _ ≤ -(c * (s / 2) ^ 2 / Real.log s) := neg_le_neg h3
        _ = _ := by ring
  refine le_trans (lintegral_mono fun ω => ?_) (SupercriticalLQGUniqueness.B2.DG20Conc.laneC_lintegral_exp_le_of_tail_logsq_above (P := P)
    (X := Y) (fun ω => le_max_left _ _) hYm.aemeasurable hu zero_le_one hC (by positivity : 0 < c / 4) (by norm_num : (0 : ℝ) ≤ 4) hYt)
  rw [hτT ω, ← ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_rpow_of_pos (div_pos (hτ0 ω) ha), Real.rpow_def_of_pos (div_pos (hτ0 ω) ha)]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : Real.log (S.a ξ t / τ ω) ≤ Y ω := le_max_right _ _
  have h2 : Real.log (τ ω / S.a ξ t) = -Real.log (S.a ξ t / τ ω) := by rw [← Real.log_inv, inv_div]
  rw [h2]
  nlinarith

/-- **Lemma 3.4** (`lem:invtail`). -/
theorem inverse_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ (V : Set (Space d)) (ϱ : ℝ), Bornology.IsBounded V → 0 < ϱ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (v : ℝ), 0 ≤ v →
        P {ω | escape ξ (S.sharp t ω) V ϱ < ENNReal.ofReal (Real.exp (-v) * S.a ξ t)} ≤
          ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2)))) ∧
    ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
        ∫⁻ ω, (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ (-u) ∂P ≤ ENNReal.ofReal C :=
  ⟨fun V ϱ hV hϱ => escape_tail hd K hξ V ϱ hV hϱ, fun u hu => inverse_moments hd K hξ u hu⟩

end NonposCharge.Proofs
