import NonposCharge.Proofs.S05MtaClu
import NonposCharge.Proofs.S03Inv

/-!
# Lemma 5.5 (`lem:Mtail`): the tail of the events `𝓢_k`

Lemma 3.3 and Lemma 3.4 with `v = k log 2/200`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S05Mta

/-- The form of all tails. -/
def tl (c : ℝ) (k : ℕ) : ℝ := Real.exp (-c * (k : ℝ) ^ 2 / Real.log ((k : ℝ) + 2))

theorem tl_pos (c : ℝ) (k : ℕ) : 0 < tl c k := Real.exp_pos _

theorem tl_anti {c c' : ℝ} (h : c ≤ c') (k : ℕ) : tl c' k ≤ tl c k := by
  refine Real.exp_le_exp.2 ?_
  rw [tail_eq, tail_eq]
  have h1 := log_pos' k
  exact neg_le_neg (mul_le_mul_of_nonneg_right h (by positivity))

theorem tl_add {c₁ c₂ C₁ C₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) (k : ℕ) {p p₁ p₂ : ℝ≥0∞} (hp : p ≤ p₁ + p₂) (hp₁ : p₁ ≤ ENNReal.ofReal (C₁ * tl c₁ k))
    (hp₂ : p₂ ≤ ENNReal.ofReal (C₂ * tl c₂ k)) : p ≤ ENNReal.ofReal ((C₁ + C₂) * tl (min c₁ c₂) k) := by
  refine hp.trans ((add_le_add hp₁ hp₂).trans ?_)
  rw [← ENNReal.ofReal_add (mul_pos h₁ (tl_pos _ _)).le (mul_pos h₂ (tl_pos _ _)).le, add_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left (tl_anti (min_le_left _ _) k) h₁.le)
    (mul_le_mul_of_nonneg_left (tl_anti (min_le_right _ _) k) h₂.le))

/-- Small `k` are absorbed by the constant. -/
theorem patch {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (k₀ k : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) (h : k₀ ≤ k → p ≤ ENNReal.ofReal (C * tl c k)) :
    p ≤ ENNReal.ofReal ((C + Real.exp (c * (2 * (k₀ : ℝ) ^ 2))) * tl c k) := by
  have h0 := tl_pos c k
  have h2 := Real.exp_pos (c * (2 * (k₀ : ℝ) ^ 2))
  rcases le_total k₀ k with h1 | h1
  · exact (h h1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) h0.le))
  · refine hp.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((one_le_tail hc h1).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) h0.le

variable {d : ℕ}

theorem latPt_mem_bigBox {G : Geometry d} {N : ℕ} (hN : ∀ x ∈ G.domPlus, ∀ i, |x i| ≤ N) {k : ℕ} {n : Zd d} (hn : latPt ((2 : ℝ) ^ (-(k : ℝ))) n ∈ G.domPlus) :
    n ∈ bigBox d N k := by
  refine mem_bigBox fun i => ?_
  have h1 := hN _ hn i
  have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  rw [HigherDimLFPP.DGZ.latPt_apply, abs_mul, abs_of_pos (scale_pos _)] at h1
  have h4 : |(n i : ℝ)| ≤ N * 2 ^ k := le_of_scale (a := 1) (k := k) le_rfl (abs_nonneg _) (by rwa [one_mul])
  nlinarith

variable [NeZero d]

/-- One shell. -/
theorem shell_tail (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    (t : ℝ≥0) (k : ℕ), (k : ℝ≥0) ≤ t → ∀ z : Space d, P {ω | shellCross ξ (fun x => S.H k t x ω) k z < ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k))} ≤
      ENNReal.ofReal (C * tl c k) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨c, C, hc, hC, h⟩ := escape_tail hd K hξ (cbox 0 1) 1 (isCompact_cbox _ _).isBounded one_pos
  have hl := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  refine ⟨c * (Real.log 2 / 200) ^ 2, C, by positivity, hC, fun {Ω _ P} S t k hkt z => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  set v : ℝ := k * (Real.log 2 / 200) with hv
  have hv0 : 0 ≤ v := by positivity
  have hvk : v ≤ k := by nlinarith
  obtain ⟨hlaw, hmb⟩ := shell_scaling hd hξ hR S hkt z
  have hr0 := scale_pos (-(k : ℝ))
  set r := (2 : ℝ) ^ (-(k : ℝ)) with hr
  have hm1 : Measurable fun ω => shellCross ξ (fun x => S.H k t x ω) k z := hmb.mono (wnsComplete_le _ P) le_rfl
  have hm2 : Measurable fun ω => ENNReal.ofReal r * S.T ξ (t - k) ω := (S.measurable_T ξ _).const_mul _
  have e : (2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k) = r * (Real.exp (-v) * S.a ξ (t - k)) := by
    rw [← mul_assoc]
    congr 1
    rw [hr, two_rpow_eq_exp, two_rpow_eq_exp, ← Real.exp_add]
    congr 1; rw [hv]; ring
  rw [e]
  have h1 := congrArg (fun μ : Measure ℝ≥0∞ => μ (Iio (ENNReal.ofReal (r * (Real.exp (-v) * S.a ξ (t - k)))))) hlaw
  simp only [Measure.map_apply hm1 measurableSet_Iio, Measure.map_apply hm2 measurableSet_Iio] at h1
  refine (h1.le.trans (measure_mono fun ω hω => ?_)).trans ((h S (t - k) v hv0).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)))
  · have hω' : ENNReal.ofReal r * S.T ξ (t - k) ω < ENNReal.ofReal (r * (Real.exp (-v) * S.a ξ (t - k))) := hω
    rw [ENNReal.ofReal_mul hr0.le] at hω'
    exact (escape_le_crossing ξ _).trans_lt (lt_of_mul_lt_mul_left' hω')
  · have h2 : 0 < Real.log (v + 2) := Real.log_pos (by linarith)
    have h3 : Real.log (v + 2) ≤ Real.log ((k : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
    have h4 := div_le_div_of_nonneg_left (show 0 ≤ c * v ^ 2 by positivity) h2 h3
    calc -c * v ^ 2 / Real.log (v + 2) = -(c * v ^ 2 / Real.log (v + 2)) := by ring
      _ ≤ -(c * v ^ 2 / Real.log ((k : ℝ) + 2)) := neg_le_neg h4
      _ = _ := by rw [hv]; ring

/-- **The tail of `𝓢_k`.** -/
theorem tail_S (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (G : Geometry d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (C₀ : ℝ) (P₀ : Polynomial ℝ) (m₀ : ℕ) (B : ℝ≥0 → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (k : ℕ), (k : ℝ≥0) ≤ t →
      P {ω | ¬ S.eventS ξ ⟨G, C₀, P₀, m₀, B⟩ t k ω} ≤ ENNReal.ofReal (C * tl c k) := by
  obtain ⟨c, C, hc, hC, h⟩ := shell_tail hd K hξ
  obtain ⟨N, hN⟩ := exists_geo_bound G
  obtain ⟨C', hC', habs⟩ := absorb hc (C := C * (2 * N + 5) ^ d) (q := d * Real.log 2) (by positivity) (mul_nonneg d.cast_nonneg (Real.log_nonneg one_le_two))
  refine ⟨c / 2, C', half_pos hc, hC', fun C₀ P₀ m₀ B {Ω _ P} S t k hkt => ?_⟩
  have hsub : {ω | ¬ S.eventS ξ ⟨G, C₀, P₀, m₀, B⟩ t k ω} ⊆ ⋃ n ∈ bigBox d N k, {ω | shellCross ξ (fun x => S.H k t x ω) k (latPt ((2 : ℝ) ^ (-(k : ℝ))) n) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 + 1 / 200) * (k : ℝ)) * S.a ξ (t - k))} := fun ω hω => by
    have h1 : ¬ ∀ n : Zd d, latPt ((2 : ℝ) ^ (-(k : ℝ))) n ∈ G.domPlus → _ := hω
    push Not at h1
    obtain ⟨n, hn, hlt⟩ := h1
    exact mem_iUnion₂.2 ⟨n, latPt_mem_bigBox hN hn, hlt⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => h S t k hkt _).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (habs k))
  calc ((bigBox d N k).card : ℝ) * (C * tl c k) ≤ ((2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k)) * (C * tl c k) :=
        mul_le_mul_of_nonneg_right (card_bigBox d N k) (mul_pos hC (tl_pos _ _)).le
    _ = _ := by unfold tl; ring

end NonposCharge.Proofs.S05Mta
