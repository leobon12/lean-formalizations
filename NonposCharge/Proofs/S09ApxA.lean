import NonposCharge.Proofs.S09ApxZero
import NonposCharge.Proofs.S02PinCoarse

/-!
# Proposition 9.9 (`prop:certapprox`), part 7: part (a)

`lam A B ξ p` is the number `Λ(p)`; `s = 1 - log p = log(e/p)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Apx

universe u

/-- The level for the label `(0,0)`. -/
def lam₀ (A p : ℝ) : ℕ := ⌈A * (1 - Real.log p)⌉₊

/-- The bound for the coarse field. -/
def crs (B p : ℝ) : ℝ := B * √(1 - Real.log p)

/-- `Λ(p)`. -/
def lam (A B ξ p : ℝ) : ℕ := ⌈1 * (1 : ℝ) ^ 2 * Real.exp (2 * ξ * crs B p) * (lam₀ A p + crs B p + 1)⌉₊ + lam₀ A p

theorem lam_le {A B ξ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hξ : 0 < ξ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, (lam A B ξ p : ℝ) ≤ C * p ^ (-ε) := by
  refine ⟨(2 * A + B + 4) * (2 / ε) * Real.exp (2 * (ξ * B) ^ 2 / ε) * Real.exp ε, fun p hp => ?_⟩
  have hlp : Real.log p < 0 := Real.log_neg hp.1 hp.2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 - Real.log p := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by linarith
  have hsq : √s * √s = s := Real.mul_self_sqrt (by linarith)
  have hsq1 : 1 ≤ √s := Real.one_le_sqrt.2 hs1
  have hsqs : √s ≤ s := by nlinarith
  have hp' : p ^ (-ε) * Real.exp ε = Real.exp (ε * s) := by
    rw [Real.rpow_def_of_pos hp.1, ← Real.exp_add, hs]; congr 1; ring
  have h0 : (lam₀ A p : ℝ) ≤ A * s + 1 := by rw [lam₀, ← hs]; exact (Nat.ceil_lt_add_one (by positivity)).le
  set E := Real.exp (2 * ξ * (B * √s)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h1 : (lam A B ξ p : ℝ) ≤ E * ((2 * A + B + 4) * s) := by
    rw [lam, Nat.cast_add, crs, ← hs, one_pow, one_mul, one_mul, ← hE]
    have h2 := (Nat.ceil_lt_add_one (a := E * (lam₀ A p + B * √s + 1)) (by positivity)).le
    have h3 : E * (lam₀ A p + B * √s + 1) ≤ E * (A * s + 1 + B * s + 1) := by gcongr
    have h4 : A * s + 2 ≤ E * (A * s + 2) := le_mul_of_one_le_left (by positivity) hE1
    have h5 : E * (4 * 1) ≤ E * (4 * s) := by gcongr
    nlinarith
  have h2 : E ≤ Real.exp (2 * (ξ * B) ^ 2 / ε) * Real.exp (ε / 2 * s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : ∀ r : ℝ, 2 * (ξ * B) ^ 2 / ε + ε / 2 * (r * r) - 2 * ξ * (B * r) = (2 * (ξ * B) - ε * r) ^ 2 / (2 * ε) := fun r => by
      field_simp; ring
    have h3 := h3 √s
    rw [hsq] at h3
    have h4 : 0 ≤ (2 * (ξ * B) - ε * √s) ^ 2 / (2 * ε) := by positivity
    linarith
  have h3 : s ≤ 2 / ε * Real.exp (ε / 2 * s) := by
    have h4 := (Real.add_one_le_exp (ε / 2 * s))
    calc s = 2 / ε * (ε / 2 * s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hABp : 0 < 2 * A + B + 4 := by positivity
  calc (lam A B ξ p : ℝ) ≤ E * ((2 * A + B + 4) * s) := h1
    _ ≤ (Real.exp (2 * (ξ * B) ^ 2 / ε) * Real.exp (ε / 2 * s)) * ((2 * A + B + 4) * (2 / ε * Real.exp (ε / 2 * s))) := by gcongr
    _ = (2 * A + B + 4) * (2 / ε) * Real.exp (2 * (ξ * B) ^ 2 / ε) * (Real.exp (ε / 2 * s) * Real.exp (ε / 2 * s)) := by ring
    _ = (2 * A + B + 4) * (2 / ε) * Real.exp (2 * (ξ * B) ^ 2 / ε) * (p ^ (-ε) * Real.exp ε) := by
        rw [hp', ← Real.exp_add]; congr 2; ring
    _ = _ := by ring

theorem crs_num {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Ioo (0 : ℝ) 1, C * Real.exp (-c * crs B p ^ 2) ≤ p / 2 := by
  set b := (max 0 (Real.log (2 * C)) + 1) / c with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨√b, Real.sqrt_nonneg _, fun p hp => ?_⟩
  have hlp : Real.log p < 0 := Real.log_neg hp.1 hp.2
  have e : -c * crs (√b) p ^ 2 = -((max 0 (Real.log (2 * C)) + 1) * (1 - Real.log p)) := by
    rw [crs, mul_pow, Real.sq_sqrt hb0, Real.sq_sqrt (by linarith), hb]; field_simp
  have h : Real.exp (-c * crs (√b) p ^ 2) ≤ p / (2 * C) := by
    rw [e, ← Real.exp_log (div_pos hp.1 (by linarith : 0 < 2 * C)), Real.log_div hp.1.ne' (by linarith)]
    refine Real.exp_le_exp.2 ?_
    nlinarith [le_max_left 0 (Real.log (2 * C)), le_max_right 0 (Real.log (2 * C)), mul_nonneg (le_max_left 0 (Real.log (2 * C))) (neg_nonneg.2 hlp.le)]
  calc C * Real.exp (-c * crs (√b) p ^ 2) ≤ C * (p / (2 * C)) := by gcongr
    _ = p / 2 := by field_simp

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Proposition 9.9(a).** -/
theorem part_a (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Λ : ℝ → ℕ, (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, (Λ p : ℝ) ≤ C * p ^ (-ε)) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (j : ℕ)
        (t : ℝ≥0), ((j + Λ p : ℕ) : ℝ≥0) ≤ t →
        P {ω | ¬ LabelCertifiedM ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) (Λ p)
          ((⌊t⌋₊ - j : ℕ) : ℕ∞) z j} ≤ ENNReal.ofReal p := by
  obtain ⟨A, hA, hzero⟩ := zero_prob.{u} hd K hξ hq
  obtain ⟨c, C, hc, hC, hcrs⟩ := coarse_field_at_label hd K
  obtain ⟨B, hB, hnum⟩ := crs_num hc hC
  refine ⟨lam A B ξ, fun ε hε => lam_le hA hB hξ hε, fun p hp {Ω _ P} S z j t ht => ?_⟩
  have hjt : (j : ℝ≥0) ≤ t := (Nat.cast_le.2 (Nat.le_add_right _ _)).trans ht
  have hM : 0 ≤ crs B p := mul_nonneg hB (Real.sqrt_nonneg _)
  have hLt : ((lam₀ A p : ℕ) : ℝ≥0) ≤ t - j := by
    refine le_tsub_of_add_le_left ((Nat.cast_le.2 ?_).trans' (Nat.cast_add j (lam₀ A p)).ge |>.trans ht)
    rw [lam]; omega
  obtain ⟨S', hS'⟩ := exists_label_setup hd S ξ z j
  have h1 := hzero p hp (lam₀ A p) (Nat.le_ceil _) S' (t - j) hLt
  have h2 := ((hcrs S).1 z j).2 (crs B p) hM
  have hsum := add_le_add h1 (h2.trans (ENNReal.ofReal_le_ofReal (hnum p hp)))
  rw [← ENNReal.ofReal_add (by linarith [hp.1]) (by linarith [hp.1]), add_halves] at hsum
  refine le_trans ((measure_mono_ae ?_).trans (measure_union_le _ _)) hsum
  filter_upwards [hS' t hjt] with ω hω h
  by_contra hcon
  rw [mem_union, not_or, notMem_ofPred_iff, notMem_ofPred_iff, not_not, not_not] at hcon
  obtain ⟨hcert, hc20⟩ := hcon
  refine h ?_
  rw [Nat.floor_sub_natCast] at hcert
  have hone : (1 : ℝ) ∈ Icc (1 : ℝ)⁻¹ 1 := by simp
  have hfin := certifiedM_shift (L' := lam A B ξ p) (g := fun x => S.coarseAt z j x ω) hξ le_rfl hM (by
      rw [lam, Nat.cast_add]
      exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (dMet_isLocallyRegular S' ξ (t - j) ω) (dMet_isLocallyRegular S' ξ (t - j) ω) (continuous_coarseAt S z j ω) hone hone (fun x hx => (hc20 x hx).1) hcert
  simp only [one_mul] at hfin
  rw [LabelCertifiedM, hω.1, hω.2]
  exact hfin

end NonposCharge.Proofs.Apx
