import AllChargeCovariance.CerTail
import NonposCharge.Proofs.S14SysE
import NonposCharge.Proofs.S09Apx

/-!
# The escape bounds and the field bounds at every label
`tail_noise` is the lemma of `NonposCharge` (`S14SysE`) without a sign condition; `fieldReg_tail` is the part of Proposition 9.9(b) for the field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open NonposCharge
open NonposCharge.Proofs
open scoped NNReal ENNReal RealInnerProductSpace

namespace AllChargeCovariance.Cer

section
variable {d : ℕ} [NeZero d]

/-- `axioms_inverse_tail` of `NonposCharge` for every sign of the charge. -/
theorem axioms_inverse_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ (charge K ξ) X) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (v : ℝ), 0 ≤ v →
      P {ω | ⨅ x ∈ cbox (0 : Space d) 3, ⨅ y ∈ (obox x (1 / 4))ᶜ, S.barMet X ω (x, y) < ENNReal.ofReal (Real.exp (-v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) :=
  axioms_escape_tail hd K hξ hX _ _ (NonposCharge.isCompact_cbox _ _).isBounded (by norm_num)

/-- **The bounds (9.6) for the field alone**, at every label. -/
theorem fieldReg_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (j J : ℕ), 1 ≤ J →
      P {ω | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (S.levels ω) z j) l} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  have hlog := Real.log_pos one_lt_two
  obtain ⟨δ₂, hδ₂⟩ : ∃ δ₂ : ℝ, δ₂ = Real.log 2 / (400 * (1 + ξ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ₂ := by rw [hδ₂]; positivity
  have hε₀ : 0 < δ₂ / 4 := by positivity
  obtain ⟨C₂, hC₂, hsup⟩ := Apx.sup_tail K
  obtain ⟨c₁, C₁, hc₁, hC₁, hreg⟩ := Apx.reg_tail hd K (δ := δ₂ / 20) (by positivity)
  obtain ⟨c₄, C₄, hc₄, hC₄, hcrs⟩ := Proofs.coarse_field_at_label hd K
  refine ⟨C₂ + δ₂ / 4, by positivity, fun K' hK' => ?_⟩
  have hK0 : 0 ≤ K' := by linarith
  obtain ⟨B₁, hB₁, hb₁⟩ := Apx.tl_le_pow hc₁ hK0
  have hc₄' : 0 < c₄ * (δ₂ / 4) ^ 2 := by positivity
  obtain ⟨B₄, hB₄, hb₄⟩ := Apx.tl_le_pow (half_pos hc₄') hK0
  refine ⟨4 + C₁ * B₁ + C₄ * B₄, by positivity, fun {Ω _ P} S z j J hJ => ?_⟩
  have := S.isProbabilityMeasure
  have hX : 0 < (2 : ℝ) ^ (-(K' * J)) := Real.rpow_pos_of_pos two_pos _
  obtain ⟨S', hS'⟩ := Apx.exists_label_setup hd S ξ z j
  have h1 := hsup K' hK' S' J hJ
  have h2 := (hreg S' J).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb₁ J) hC₁.le))
  have h4 := (((hcrs S).1 z j).2 (δ₂ / 4 * J) (by positivity)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (show _ ≤ B₄ * (2 : ℝ) ^ (-(K' * J)) by
      refine le_trans ?_ (hb₄ J)
      have e : -c₄ * (δ₂ / 4 * J) ^ 2 = -(c₄ * (δ₂ / 4) ^ 2) * (J : ℝ) ^ 2 := by ring
      rw [e]; exact S05Mta.sq_tail_le hc₄' J) hC₄.le))
  have hsum := add_le_add (add_le_add h1 h2) h4
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  refine le_trans ?_ (hsum.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  filter_upwards [hS' j le_rfl] with ω hω h
  by_contra hcon
  simp only [mem_union, not_or, notMem_ofPred_iff, not_not] at hcon
  obtain ⟨⟨a1, a2⟩, a4⟩ := hcon
  refine h ?_
  rw [hω.1]
  exact fun l hl => Apx.fieldReg_of hδ₂ hδ0.le (Real.one_le_sqrt.2 hK') hε₀.le le_rfl hJ a1 a2 (fun x hx => (a4 x hx).1) hl

end

section
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X D : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {B B' : Noise d → ExtMetric (Space d)}

/-- The escape bound for the scaled metric at one vertex. -/
theorem tail_point (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hB : IsBar S X B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (z : Space d) (j : ℕ) (v : ℝ), 0 ≤ v →
      noiseLaw S {w | esc (zoomMet ξ (twoPow (chi K ξ * j)) (lev S w j) z j (B w)) < ENNReal.ofReal (Real.exp (-v))} ≤
        ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
  obtain ⟨c, C, hc, hC, h⟩ := axioms_inverse_tail hd K hξ hX
  refine ⟨c, C, hc, hC, fun z j v hv => ?_⟩
  have h1 : noiseLaw S {w | esc (B w) < ENNReal.ofReal (Real.exp (-v))} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2 / Real.log (v + 2))) := by
    refine (measure_mono_ae ?_).trans (h (setup₀ S) v hv)
    filter_upwards [hB.ae_eq] with w hw hlt
    have hlt' : esc (B w) < _ := hlt
    rw [hw] at hlt'
    exact hlt'
  rw [← noiseLaw_sim S z j] at h1
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply (measurable_noiseR _).aemeasurable _).trans h1)
  filter_upwards [bar_zoom hd hξ hX hB z j] with w hw hlt
  have hlt' : esc (zoomMet ξ (twoPow (chi K ξ * j)) (lev S w j) z j (B w)) < _ := hlt
  rw [hw] at hlt'
  exact hlt'

/-- The escape bounds for all `ℓ ≥ J`. -/
theorem tail_noise (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hB : IsBar S X B) {K' : ℝ} (hK' : 0 ≤ K') :
    ∃ C : ℝ, 0 < C ∧ ∀ b J : ℕ, noiseLaw S {w | ¬ ∀ l : ℕ, J ≤ l → EscAt ξ (chi K ξ) (lev S w) (B w) b l} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨c, C, hc, hC, h⟩ := tail_point hd hξ hX hB
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set a : ℝ := Real.log 2 / 100 with ha
  have ha0 : 0 < a := by positivity
  have hc' : 0 < c * a ^ 2 := by positivity
  obtain ⟨C₁, hC₁, h1⟩ := S05Mta.absorb hc' (C := 35 ^ d * C) (q := d * Real.log 2) (by positivity) (by positivity)
  obtain ⟨C₂, hC₂, h2⟩ := Apx.union_tail (half_pos hc') hC₁
  obtain ⟨C₃, hC₃, h3⟩ := Apx.tl_le_pow (half_pos (half_pos hc')) hK'
  refine ⟨C₂ * C₃, by positivity, fun b J => (h2 (fun l w => EscAt ξ (chi K ξ) (lev S w) (B w) b l) J fun l _ => ?_).trans
    (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h3 J) hC₂.le))⟩
  have hv : 0 ≤ a * l := by positivity
  have e : {w | ¬ EscAt ξ (chi K ξ) (lev S w) (B w) b l} ⊆ ⋃ n ∈ boxF (0 : Zd d) (17 * 2 ^ l),
      {w | esc (zoomMet ξ (twoPow (chi K ξ * ((b + l : ℕ) : ℝ))) (lev S w (b + l)) (latPt ((2 : ℝ) ^ (-((b + l : ℕ) : ℝ))) n) (b + l) (B w)) < ENNReal.ofReal (Real.exp (-(a * l)))} := by
    intro w hw
    by_contra hno
    exact hw fun n hn => not_lt.1 fun hlt => hno (mem_iUnion₂.2 ⟨n, hn, hlt⟩)
  refine (measure_mono e).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun n _ => h _ (b + l) _ hv).trans ?_))
  rw [card_boxF, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h1 l))
  have hcard : (((2 * (17 * 2 ^ l) + 1) ^ d : ℕ) : ℝ) ≤ 35 ^ d * Real.exp (d * Real.log 2 * l) := by
    have h4 : (2 * (17 * 2 ^ l) + 1) ^ d ≤ (35 * 2 ^ l) ^ d := Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := l); omega) d
    have h5 : ((2 : ℝ) ^ l) ^ d = Real.exp (d * Real.log 2 * l) := by
      rw [← pow_mul, ← Real.exp_log (pow_pos two_pos (l * d)), Real.log_pow]; congr 1; push_cast; ring
    rw [← h5, ← mul_pow]
    exact_mod_cast h4
  have hexp : Real.exp (-c * (a * l) ^ 2 / Real.log (a * l + 2)) ≤ Real.exp (-(c * a ^ 2) * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2)) := by
    refine Real.exp_le_exp.2 ?_
    have h6 : 0 < Real.log (a * l + 2) := Real.log_pos (by linarith)
    have h7 : Real.log (a * l + 2) ≤ Real.log (l + 2) := by
      refine Real.log_le_log (by linarith) ?_
      have : a * l ≤ 1 * l := mul_le_mul_of_nonneg_right (by rw [ha]; linarith) l.cast_nonneg
      linarith
    have h8 : c * a ^ 2 * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2) ≤ c * a ^ 2 * (l : ℝ) ^ 2 / Real.log (a * l + 2) := div_le_div_of_nonneg_left (by positivity) h6 h7
    have e1 : -c * (a * l) ^ 2 / Real.log (a * l + 2) = -(c * a ^ 2 * (l : ℝ) ^ 2 / Real.log (a * l + 2)) := by ring
    have e2 : -(c * a ^ 2) * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2) = -(c * a ^ 2 * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2)) := by ring
    rw [e1, e2]; exact neg_le_neg h8
  calc _ ≤ (35 ^ d * Real.exp (d * Real.log 2 * l)) * (C * Real.exp (-(c * a ^ 2) * (l : ℝ) ^ 2 / Real.log ((l : ℝ) + 2))) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left hexp hC.le) (by positivity) (by positivity)
    _ = _ := by ring

end

end AllChargeCovariance.Cer
