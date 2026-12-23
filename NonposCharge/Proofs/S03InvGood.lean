import NonposCharge.Proofs.S03InvDet
import NonposCharge.Proofs.S03InvLab
import NonposCharge.Proofs.S03Rat
import NonposCharge.Proofs.S11ProfCluster
import PositiveQMetric.S05.DetectionScales

/-!
# Step 3 of the proof of Lemma 3.4 (`lem:invtail`): one good piece
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem boxF_eq_Icc (N : ℕ) : boxF (0 : Zd d) N = Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ)) := by
  ext y
  rw [mem_boxF, Finset.mem_Icc]
  simp only [WithinInf, Pi.zero_apply, sub_zero, abs_le, Pi.le_def]
  exact forall_and

/-- A bounded set and the cubes `C_ϱ(x)` about its points lie in a cube `C°_M(0)`. -/
theorem exists_box {V : Set (Space d)} (hV : Bornology.IsBounded V) (ϱ : ℝ) : ∃ M : ℕ, 1 ≤ M ∧ ∀ x ∈ V, cbox x ϱ ⊆ obox 0 (M : ℝ) := by
  obtain ⟨r, hr⟩ := hV.subset_closedBall 0
  refine ⟨⌈r + ϱ⌉₊ + 1, by omega, fun x hx y hy i => ?_⟩
  have h1 := (HigherDimLFPP.DGZ.abs_apply_le_norm x i).trans (mem_closedBall_zero_iff.1 (hr hx))
  have h2 := abs_sub_le (y i) (x i) 0
  have h3 := Nat.le_ceil (r + ϱ)
  have h4 := hy i
  rw [sub_zero, sub_zero] at h2
  rw [PiLp.zero_apply, sub_zero]
  push_cast
  linarith

/-- The cluster bound in the form `C 2^{dℓ} e^{-c 2^ℓ}`. -/
theorem cluster_bound {C c : ℝ} (hC : 0 < C) (M : ℕ) {h ℓ : ℕ} (hhe : h ≤ ℓ) :
    C * ((2 * (M * 2 ^ ℓ) + 1) ^ d : ℕ) * Real.exp (-c * ((2 ^ (ℓ - h) : ℕ) : ℝ)) ≤
      C * (2 * (M : ℝ) + 1) ^ d * Real.exp ((d : ℝ) * ℓ * Real.log 2 - c * rscale h * (2 : ℝ) ^ ℓ) := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have hcard : ((2 * (M * 2 ^ ℓ) + 1) ^ d : ℕ) ≤ (2 * (M : ℝ) + 1) ^ d * Real.exp ((d : ℝ) * ℓ * Real.log 2) := by
    have h1 : Real.exp ((d : ℝ) * ℓ * Real.log 2) = ((2 : ℝ) ^ ℓ) ^ d := by
      rw [show (d : ℝ) * ℓ * Real.log 2 = ((ℓ * d : ℕ) : ℝ) * Real.log 2 by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_mul]
    rw [h1, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have hspan : ((2 ^ (ℓ - h) : ℕ) : ℝ) = rscale h * (2 : ℝ) ^ ℓ := by
    push_cast
    calc (2 : ℝ) ^ (ℓ - h) = (rscale ℓ * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ (ℓ - h) := by rw [rscale_mul_two_pow, one_mul]
      _ = (rscale ℓ * (2 : ℝ) ^ (ℓ - h)) * (2 : ℝ) ^ ℓ := by ring
      _ = rscale h * (2 : ℝ) ^ ℓ := by rw [rscale_mul_span hhe]
  rw [hspan, sub_eq_add_neg, Real.exp_add, show -c * (rscale h * (2 : ℝ) ^ ℓ) = -(c * rscale h * (2 : ℝ) ^ ℓ) by ring]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le) (Real.exp_pos (-(c * rscale h * (2 : ℝ) ^ ℓ))).le
  exact h2.trans_eq (by ring)

/-- **Step 3**: outside an event of probability `C 2^{dℓ} e^{-c 2^ℓ}` every path from `x ∈ V` to `∂C_ϱ(x)` completes a good piece. -/
theorem one_good_piece [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {V : Set (Space d)} {ϱ : ℝ} (hϱ : 0 < ϱ)
    {M : ℕ} (hM : 1 ≤ M) (hV : ∀ x ∈ V, cbox x ϱ ⊆ obox 0 (M : ℝ)) :
    ∃ (θ C c : ℝ) (ℓ₀ : ℕ), 0 < θ ∧ 0 < C ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (ℓ : ℕ), ℓ₀ ≤ ℓ → (ℓ : ℝ≥0) ≤ t →
        ∃ E : Set Ω, P E ≤ ENNReal.ofReal (C * Real.exp ((d : ℝ) * ℓ * Real.log 2 - c * (2 : ℝ) ^ ℓ)) ∧
          ∀ ω ∉ E, ∀ m₀ : ℝ, (∀ x ∈ obox (0 : Space d) (M : ℝ), m₀ ≤ S.H 0 ℓ x ω) →
            ENNReal.ofReal (θ * (2 : ℝ) ^ (-(ℓ : ℝ)) * S.a ξ (t - ℓ) * Real.exp (ξ * m₀)) ≤ escape ξ (S.sharp t ω) V ϱ := by
  obtain ⟨R, hR⟩ : ∃ R, IsKernelRadius K R := by
    obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
    exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩
  obtain ⟨θ, c, C, hθ, hc, hC, hcl⟩ := cluster_tail_of_dist_le hd (R₀ := 4 + 2 * R) (by linarith [hR.1]) le_rfl
  obtain ⟨h, hh⟩ := exists_detection_scale one_pos hϱ
  refine ⟨θ, C * (2 * (M : ℝ) + 1) ^ d, c * rscale h, h, hθ, by positivity, mul_pos hc (rscale_pos h), fun {Ω} _ {P} S t ℓ hℓ hℓt => ?_⟩
  have := S.isProbabilityMeasure
  have hℓt' : (ℓ : ℝ) ≤ t := by exact_mod_cast hℓt
  have hs : rscale ℓ = (2 : ℝ) ^ (-(ℓ : ℝ)) := by
    rw [rscale, inv_pow, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  obtain ⟨hs1, hs2⟩ := hh ℓ hℓ
  rw [hs] at hs1 hs2
  have hbox : obox (latPt ((2 : ℝ) ^ (-(ℓ : ℝ))) (0 : Zd d)) ((2 : ℝ) ^ (-(ℓ : ℝ)) * ((M * 2 ^ ℓ : ℕ) : ℝ)) = obox 0 (M : ℝ) := by
    rw [HigherDimLFPP.DGZ.latPt_zero, ← hs]
    congr 1
    push_cast
    rw [mul_left_comm, rscale_mul_two_pow, mul_one]
  have hsplit := ae_band_add S (Nat.cast_nonneg ℓ) hℓt'
  have hprob := hcl P (shellBad S ξ θ ℓ t) (measurableSet_shellBad hd hξ hR S θ hℓt) (finiteRange_shellBad hd hξ hR S θ hℓt)
    (measure_shellBad_le hd hξ S hθ hℓt) (fun _ => -((M * 2 ^ ℓ : ℕ) : ℤ)) (fun _ => ((M * 2 ^ ℓ : ℕ) : ℤ)) ((2 * (M * 2 ^ ℓ) + 1) ^ d)
    ((2 ^ (ℓ - h) : ℕ) : ℝ) (by rw [← boxF_eq_Icc, card_boxF]) (by exact_mod_cast Nat.one_le_two_pow)
  rw [← boxF_eq_Icc] at hprob
  refine ⟨{ω | ¬ ∀ x, S.H 0 t x ω = S.H 0 ℓ x ω + S.H ℓ t x ω} ∪ largeBadKComponent 1 (shellBad S ξ θ ℓ t) (boxF 0 (M * 2 ^ ℓ)) ((2 ^ (ℓ - h) : ℕ) : ℝ), ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [ae_iff.1 hsplit, zero_add]
    exact hprob.trans (ENNReal.ofReal_le_ofReal (cluster_bound hC M hℓ))
  · intro ω hω m₀ hm₀
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hω
    refine le_escape_of_no_chain hξ.le (f := S.sharp t ω) (G := fun x => S.H 0 ℓ x ω) (F := fun x => S.H ℓ t x ω) (S.continuous_H hℓt' ω)
      hω.1 hϱ (m := ℓ) (N := M * 2 ^ ℓ) (L := 2 ^ (ℓ - h)) rfl (fun x hx => hbox ▸ hV x hx) (Nat.mul_pos hM (by positivity))
      (fun z => ω ∈ shellBad S ξ θ ℓ t z) (fun z hz => not_lt.1 hz) (hbox ▸ hm₀) hs1 hs2 fun hch => hω.2 (mem_largeBad_of_chain hch)

end NonposCharge.Proofs
