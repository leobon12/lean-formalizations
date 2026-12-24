import ChargeContinuity.D1Prob
import ChargeContinuity.D1Evt
import ChargeContinuity.D1Shift

/-!
# Lemma 4.1(a), (b)

`main : 2 ≤ d → (∀ K, StB2 d K) → (∀ K, StB5 d K) → StD1 d`. The event for `h` is `exists_det` with `exists_loc`; the event for `h - ⟨h,η⟩` follows by `LocEv.shift`, off `|⟨h,η⟩| > N` (`pin_tail`).
`c₁ = min(1, a log 2/2)`, `b₁` is the exponent of `StB2`(b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open AllChargeCovariance (IsAdmissible)
open HigherDimLQGMetric (affineComp)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D1
open A1 (InT)

variable {d : ℕ}

theorem affineComp_one_zero (g : Distr d) : affineComp 1 0 g = g := by
  have h2 := HigherDimLQGMetric.affineComp_inv_affineComp (r := 1) one_ne_zero (0 : Space d) g
  rw [HigherDimLQGMetric.affineComp_affineComp] at h2
  simpa only [inv_one, mul_one, smul_zero, neg_zero, add_zero, one_ne_zero] using h2

/-- the field pinned at `(0,1)` is the field minus its average -/
theorem pinF_eq (η : PinDensity (Space d)) (g : Distr d) : pinF η g 0 1 = addF g fun _ => -(g η.toFun) := by rw [pinF, affineComp_one_zero]; rfl

variable [NeZero d] {K : NoiseKernel d}

/-- the additive constant has a Gaussian tail -/
theorem pin_tail (hd : 2 ≤ d) (K : NoiseKernel d) (η : PinDensity (Space d)) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (N : ℝ), 1 ≤ N → Off P (C * Real.exp (-(c * N))) fun ω => |S.h ω η.toFun| ≤ N := by
  obtain ⟨c, C, hc, hC, h⟩ := A2.avg_sub_tail K hd η (F := {0}) Bornology.isBounded_singleton
  refine ⟨c, C, hc, hC, fun {Ω _ P} S N hN => ?_⟩
  have e : ∀ ω, smoothAvg η (S.h ω) 0 0 - S.H 0 (0 : ℕ) 0 ω = S.h ω η.toFun := fun ω => by
    have h1 : S.H 0 ((0 : ℕ) : ℝ) 0 ω = 0 := by simp [S.band_self]
    rw [h1, sub_zero, smoothAvg, Can.similar_eq (NeZero.pos d)]
    simp only [pow_zero, affineComp_one_zero]
  refine le_trans (measure_mono fun ω hω => ?_) ((h S 0 N (by linarith)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)))
  · exact ⟨0, rfl, by rw [e]; exact not_le.1 hω⟩
  · have : c * N ≤ c * N ^ 2 := by gcongr; exact le_self_pow₀ hN two_ne_zero
    rw [Nat.cast_zero, mul_zero, zero_sub]; linarith

/-- **`StD1`, Lemma 4.1(a),(b)**, from the statements of `StB2` and `StB5` -/
theorem main (hd : 2 ≤ d) (hB2 : ∀ K : NoiseKernel d, StB2 d K) (hB5 : ∀ K : NoiseKernel d, StB5 d K) : StD1 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := exists_det hd (hB2 K) (hB5 K)
  refine ⟨p₀, p₁, hp₀, hp₁, fun a b Λ => ?_⟩
  by_cases ha : 0 < a
  swap; · exact ⟨1, 1, one_pos, one_pos, le_rfl, fun χ D β θ R hW => absurd hW.pos ha⟩
  obtain ⟨b₁, hb₁, h1⟩ := h b Λ
  have hl := Real.log_pos one_lt_two
  refine ⟨b₁, min 1 (2 * (a * Real.log 2 / 4)), hb₁, lt_min one_pos (by positivity), min_le_left _ _, fun χ D β θ R hW hχ ν φ ρ L w₀ hρ hL hw₀ => ?_⟩
  obtain ⟨Λ', Ca, C₀, c, Ψ, hΛ', hCa, hC₀, hc, hΨ, h2⟩ := h1 χ D a β θ R hW hχ φ ρ hρ
  have hab := hW.le
  have hb : 0 < b := ha.trans_le hab
  have hdat := hW.data a ⟨le_rfl, hab⟩
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hχ a ⟨le_rfl, hab⟩)
  obtain ⟨C, Φ, hC, hΦ, h3⟩ := exists_loc (d := d) (ρ := ρ) (A := 8 * (d + 1)) ha hab hΛ hdat.theta_pos hdat.theta_le hdat.one_le_R hL hw₀ hΛ'.le hCa hC₀ hΨ (by have := d.cast_nonneg (α := ℝ); linarith)
  -- the event for `h`
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
      Off P (C₀ * Real.exp (-(c * N))) fun ω => LocEv (D t (S.h ω)).toExtMetric φ (S.h ω) χ t b₁ (min 1 (2 * (a * Real.log 2 / 4))) ρ L w₀ C N Φ := fun S t ht N hN =>
    (h2 S t ht N hN).mono fun ω ⟨hE, ⟨Rep, hDet⟩, hlow⟩ => h3 _ φ (S.h ω) χ t b₁ N Rep ht (hχ t ht) hN hE hDet hlow
  cases ν with
  | sph =>
    refine ⟨2 * C + b + 1 + C₀, c, Φ, by positivity, hc, hΦ, fun {Ω _ P} S t ht N hN => ?_⟩
    refine ((key S t ht N hN).le (by gcongr; linarith)).mono fun ω hω => hω.mono_C hC.le (by linarith) hN
  | pin η =>
    obtain ⟨c', C', hc', hC', h5⟩ := pin_tail hd K η
    refine ⟨2 * C + b + 1 + (C₀ + C'), min c c', Φ, by positivity, lt_min hc hc', hΦ, fun {Ω _ P} S t ht N hN => ?_⟩
    have := S.isProbabilityMeasure
    have ht0 : 0 < t := ha.trans_le ht.1
    have hN0 : 0 ≤ N := zero_le_one.trans hN
    have hadm : IsAdmissible (E := Space d) S.h P := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
    refine (((key S t ht N hN).and (h5 S N hN) (by positivity) (by positivity)).le ?_).of_ae ?_
    · have e1 : Real.exp (-(c * N)) ≤ Real.exp (-(min c c' * N)) := Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (min_le_left c c') hN0; linarith)
      have e2 : Real.exp (-(c' * N)) ≤ Real.exp (-(min c c' * N)) := Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right (min_le_right c c') hN0; linarith)
      calc _ ≤ C₀ * Real.exp (-(min c c' * N)) + C' * Real.exp (-(min c c' * N)) := by gcongr
        _ = (C₀ + C') * Real.exp (-(min c c' * N)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · filter_upwards [(hW.fam t ht0).weyl P S.h hadm, (hW.fam t ht0).length P S.h hadm] with ω hweyl hlen hω
      have h6 : nf S (.pin η) ω = addF (S.h ω) fun _ => -(S.h ω η.toFun) := pinF_eq η (S.h ω)
      rw [h6]
      refine (hω.1.shift (M' := D t (addF (S.h ω) fun _ => -(S.h ω η.toFun))) (g' := addF (S.h ω) fun _ => -(S.h ω η.toFun)) (r := S.h ω η.toFun) ht0 ht.2 hC hN hω.2 (fun x y => ?_) fun k x => ?_).mono_C (by positivity) (by linarith) hN
      · refine (hweyl (ContinuousMap.const (Space d) (-(S.h ω η.toFun))) x y).trans ((NonposCharge.weyl_const _ hlen (Real.exp_pos (t * -(S.h ω η.toFun))) x y).trans ?_)
        rw [mul_neg]; rfl
      · rw [ST.smoothAvg_addConst (NeZero.pos d)]; ring

end ChargeContinuity.D1
