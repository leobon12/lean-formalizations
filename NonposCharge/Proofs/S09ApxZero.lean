import NonposCharge.Proofs.S09ApxCrt
import NonposCharge.Proofs.S09ApxTail
import NonposCharge.Proofs.S06Tam
import NonposCharge.Proofs.S05Mta
import NonposCharge.Proofs.S11ProfRoutes

/-!
# Proposition 9.9 (`prop:certapprox`), part 6: the probabilities for the label `(0,0)`

`zero_prob`: `(H, d_t)` is `L`-certified with margins with probability at least `1 - p/2` if `L ≥ A log(e/p)`. `zero_lower`: the lower bound (C2) for all levels `l ≥ J`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open NonposCharge.Proofs.S05Mta
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Apx

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The constants of the good depth for the profile `C̄ a_t`, chosen once. -/
theorem exists_depth (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ (Cb K₀ C₀ : ℝ) (P₀ : Polynomial ℝ) (c C : ℝ), 0 < Cb ∧ 0 < C₀ ∧ IsRoutePoly d P₀ ∧ 0 < c ∧ 0 < C ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), IsUpperProfile S ξ univ K₀ (fun t => Cb * S.a ξ t)) ∧
      ∀ (m₀ : ℕ) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) (t : ℝ≥0) (m : ℕ), m₀ ≤ m → (m : ℝ≥0) ≤ t →
        P {ω | ¬ X.depth (par (S.a ξ) C₀ P₀ m₀ Cb) t ω ≤ m} ≤ ENNReal.ofReal (C * tl c m) := by
  obtain ⟨Cb, K₀, _, hCb, hprof⟩ := Clo.exists_profile.{u} hd K hξ hq
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨_, -, htail⟩ := good_depth_tail hd R
  obtain ⟨C₀, hC₀, htail⟩ := htail K hR ξ hξ hq (S06Mom.geo d 17 (by norm_num)) K₀ P₀ hP₀
  obtain ⟨c, C, hc, hC, htail⟩ := htail C₀ le_rfl
  exact ⟨Cb, K₀, C₀, P₀, c, C, hCb, hC₀, hP₀, hc, hC, fun S => (hprof S).1, fun m₀ {Ω _ P S} X t m hm hmt =>
    (htail m₀ X univ _ (hprof S).1 t (mem_univ _) m hm hmt).1⟩

theorem dMet_pull {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} (S : Setup K P) {e : Ω' → Ω}
    (he : MeasurePreserving e P' P) (t : ℝ≥0) (p : Ω') : (S06Tam.pull S he).dMet ξ t p = S.dMet ξ t (e p) := by
  rw [Setup.dMet, Setup.dMet, (S06Tam.pull S he).a_eq S]; rfl

/-- The numerical part of `zero_prob`; `s = log(e/p)`. -/
theorem prob_num {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ A : ℝ, 0 < A ∧ ∀ p ∈ Ioo (0 : ℝ) 1, ∀ L : ℕ, 1 ≤ L → A * (1 - Real.log p) ≤ L →
    C * tl c L + 4 * (2 : ℝ) ^ (-(1 * (L : ℝ))) ≤ p / 2 := by
  have hl := Real.log_pos one_lt_two
  set c' := min (c / 2) (Real.log 2) with hc'
  have hc0 : 0 < c' := lt_min (by positivity) hl
  have hB : 1 ≤ 2 * (C + 4) := by linarith
  have hlB := Real.log_nonneg hB
  refine ⟨(Real.log (2 * (C + 4)) + 1) / c', by positivity, fun p hp L hL1 hL => ?_⟩
  have hlp : Real.log p < 0 := Real.log_neg hp.1 hp.2
  have h1 : tl c L ≤ Real.exp (-c' * L) := (S06Tam.tail_exp_le hc hL1).trans (Real.exp_le_exp.2 (by nlinarith [min_le_left (c / 2) (Real.log 2), L.cast_nonneg (α := ℝ)]))
  have h2 : (2 : ℝ) ^ (-(1 * (L : ℝ))) ≤ Real.exp (-c' * L) := by
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.2 (by nlinarith [min_le_right (c / 2) (Real.log 2), L.cast_nonneg (α := ℝ)])
  have h3 : Real.exp (-c' * L) ≤ p / (2 * (C + 4)) := by
    rw [← Real.exp_log (div_pos hp.1 (by linarith : 0 < 2 * (C + 4))), Real.log_div hp.1.ne' (by linarith)]
    refine Real.exp_le_exp.2 ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0] at hL
    nlinarith
  calc C * tl c L + 4 * (2 : ℝ) ^ (-(1 * (L : ℝ))) ≤ C * Real.exp (-c' * L) + 4 * Real.exp (-c' * L) := by gcongr
    _ = (C + 4) * Real.exp (-c' * L) := by ring
    _ ≤ (C + 4) * (p / (2 * (C + 4))) := by gcongr
    _ = p / 2 := by field_simp

theorem zero_prob (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ p ∈ Ioo (0 : ℝ) 1, ∀ L : ℕ, A * (1 - Real.log p) ≤ L → ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0), (L : ℝ≥0) ≤ t →
      P {ω | ¬ CertifiedM ξ (charge K ξ) L (⌊t⌋₊ : ℕ∞) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω)} ≤ ENNReal.ofReal (p / 2) := by
  obtain ⟨Cb, K₀, C₀, P₀, c, C, hCb, hC₀, hP₀, hc, hC, hprof, htail⟩ := exists_depth.{u} hd K hξ hq
  obtain ⟨C₂, hC₂, hsup⟩ := sup_tail K
  obtain ⟨m₁, Λ₀, hcert⟩ := cert_zero.{u} hd K hξ hq hCb K₀ hP₀ hC₀ (C₂ * √1)
  obtain ⟨A, hA, hnum⟩ := prob_num hc hC
  refine ⟨max A (max 1 (max m₁ Λ₀)), lt_max_of_lt_left hA, fun p hp L hL {Ω _ P} S t hLt => ?_⟩
  have hlp : 0 ≤ -Real.log p := neg_nonneg.2 (Real.log_neg hp.1 hp.2).le
  have hs1 : 1 ≤ 1 - Real.log p := by linarith
  have hmax : ∀ x : ℝ, x ≤ max A (max 1 (max m₁ Λ₀)) → 0 < max A (max 1 (max m₁ Λ₀)) → x ≤ L := fun x hx h0 => (hx.trans (le_mul_of_one_le_right h0.le hs1)).trans hL
  have h0 : 0 < max A (max 1 (max (m₁ : ℝ) Λ₀)) := lt_max_of_lt_left hA
  have hL1 : 1 ≤ L := by exact_mod_cast hmax 1 (by simp) h0
  have hLm : m₁ ≤ L := by exact_mod_cast hmax m₁ (by simp) h0
  have hLΛ : Λ₀ ≤ L := hmax Λ₀ (by simp) h0
  have hLA : A * (1 - Real.log p) ≤ L := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hL
  obtain ⟨Ω', _, P', e, he, ⟨X⟩, hP⟩ := S06Tam.exists_mesh S ξ
  refine (hP _).trans ?_
  have h1 := htail m₁ X t L hLm hLt
  have h2 := hsup 1 le_rfl (S06Tam.pull S he) L hL1
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hcert m₁ le_rfl X (hprof _) t] with ω hω h
    by_contra hcon
    rw [mem_union, not_or, notMem_ofPred_iff, notMem_ofPred_iff, not_not, not_not] at hcon
    have h3 := hω L hLΛ hcon.1 hcon.2
    rw [dMet_pull] at h3
    exact h h3
  · rw [← ENNReal.ofReal_add (mul_pos hC (tl_pos _ _)).le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hnum p hp L hL1 hLA)

theorem zero_lower (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ c₀ c C : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (J : ℕ),
      P {ω | ¬ ∀ l : ℕ, J ≤ l → (l : ℝ≥0) ≤ t → ∀ x ∈ cbox (0 : Space d) 17, ∀ y, y ∉ obox x (3 * (2 : ℝ) ^ (-(l : ℝ))) →
        ENNReal.ofReal (c₀ * (2 : ℝ) ^ ((14 / 1000 : ℝ) * l) * uFun ξ (charge K ξ) (S.levels ω) l x) ≤ S.dMet ξ t ω (x, y)} ≤ ENNReal.ofReal (C * tl c J) := by
  obtain ⟨Cb, K₀, C₀, P₀, c, C, hCb, hC₀, hP₀, hc, hC, hprof, htail⟩ := exists_depth.{u} hd K hξ hq
  obtain ⟨c₀, hc₀, hlow⟩ := lower_zero.{u} hd K hξ hq
  refine ⟨c₀, c, C, hc₀, hc, hC, fun {Ω _ P} S t J => ?_⟩
  by_cases hJt : (J : ℝ≥0) ≤ t
  swap
  · refine (measure_mono_null (t := ∅) (fun ω h => ?_) measure_empty).trans_le zero_le
    exact absurd (fun l hl hlt => absurd ((Nat.cast_le.2 hl).trans hlt) hJt) h
  obtain ⟨Ω', _, P', e, he, ⟨X⟩, hP⟩ := S06Tam.exists_mesh S ξ
  refine (hP _).trans ((measure_mono_ae ?_).trans (htail 0 X t J J.zero_le hJt))
  filter_upwards [hlow (par ((S06Tam.pull S he).a ξ) C₀ P₀ 0 Cb) hP₀ X t] with ω hω h hcon
  refine h fun l hl hlt x hx y hy => ?_
  have h3 := hω l (hcon.trans (by exact_mod_cast hl)) hlt x (fun i => (hx i).trans_lt (by norm_num)) y hy
  rw [dMet_pull] at h3
  exact h3

end NonposCharge.Proofs.Apx
