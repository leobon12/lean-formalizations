import NonposCharge.Proofs.S10SysH
import NonposCharge.Proofs.S09CorCnt

/-!
# Corollary 10.3 (`cor:certsystem`): certified labels for scale families

Union bound over the sequences of centers of the points of `C_{2^{-i}R}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace Sys

variable {d : ℕ}

theorem isDyadic_centerAt (j : ℕ) (x : Space d) : IsDyadic (centerAt j x) :=
  ⟨j + 9, _, by rw [centerAt]; congr 1; push_cast; ring_nf⟩

/-- The number of the integers `⌈2^{i+m+10} x⌉` for `x ∈ C_{2^{-i}R}` does not depend on `i`. -/
theorem idx_mem_scaled {R i m : ℕ} {x : Space d} (hx : x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(i : ℝ)) * R)) : Cor.idx (i + m) x ∈ Cor.idxBox d R m := by
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  have h1 : Cor.idx (i + m) x = Cor.idx m ((2 : ℝ) ^ i • x) := funext fun k => by
    simp only [Cor.idx, PiLp.smul_apply, smul_eq_mul]
    congr 1; ring
  rw [h1]
  refine Cor.idx_mem fun k => ?_
  have h3 : |x k - (0 : Space d) k| ≤ _ := hx k
  simp only [PiLp.zero_apply, sub_zero] at h3
  simp only [PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul]
  rw [abs_mul, abs_of_pos h2]
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast] at h3
  calc (2 : ℝ) ^ i * |x k| ≤ 2 ^ i * ((2 ^ i)⁻¹ * R) := by gcongr
    _ = R := by rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]

end Sys

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

/-- **Corollary 10.3** (`cor:certsystem`), certified labels for scale families. -/
theorem certified_labels_scaleFamily (hd : 3 ≤ d) (hξ : 0 < ξ) (_hq : charge K ξ ≤ 0) (A : ScaleData d O)
    (hA : IsScaleFamily K ξ A) :
    ∀ ϑ ∈ Ioo (0 : ℝ) 1, ∀ B : ℝ, ∃ (Λ Js : ℕ) (C : ℝ), ∀ (ω : O) (V : A.Field K ω) (i R J : ℕ), 1 ≤ R → Js ≤ J →
      A.law ω {p | ¬ ∀ x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(i : ℝ)) * R), (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + 2 * J ∧
        ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 Λ ⊤ (centerAt j x) j} : ℝ) ≤
          ϑ * J} ≤ ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(B * J))) := by
  intro ϑ hϑ B
  obtain ⟨Λ, L, hL, hfix⟩ := Sys.fixed_centers hd hξ A hA hϑ (B := max B 0 + 2 * d) (by positivity)
  -- The first level `i + J` of the fixed sequences must be at least `J`.
  refine ⟨Λ, L, L * 3 * (2 : ℝ) ^ (12 * d), fun ω V i R J hR hJ => ?_⟩
  let bad : (ℕ → Space d) → Set (Triple d) := fun z => {p | ϑ * J < (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + J + J ∧
    ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 Λ ⊤ (z j) j} : ℝ)}
  have hsub : {p | ¬ ∀ x ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(i : ℝ)) * R), (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + 2 * J ∧
        ¬ LabelCertified ξ (charge K ξ) (A.kD · ω) (A.kE · ω) (V.1.levels p) p.2.1 p.2.2 Λ ⊤ (centerAt j x) j} : ℝ) ≤ ϑ * J} ⊆
      ⋃ v ∈ Cor.idxBox d R (2 * J), bad fun j => centerAt j (Cor.gpt (i + 2 * J) v) := by
    intro p hp
    rw [mem_ofPred_eq] at hp
    push Not at hp
    obtain ⟨x, hx, hxp⟩ := hp
    refine mem_iUnion₂.2 ⟨Cor.idx (i + 2 * J) x, Sys.idx_mem_scaled hx, ?_⟩
    refine hxp.trans_eq ?_
    congr 2
    ext j
    simp only [mem_ofPred_eq]
    rw [show i + J + J = i + 2 * J by ring]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [Cor.centerAt_gpt h x]
  have hone : ∀ v ∈ Cor.idxBox d R (2 * J), A.law ω (bad fun j => centerAt j (Cor.gpt (i + 2 * J) v)) ≤
      ENNReal.ofReal (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)))) := fun v _ =>
    hfix ω V (i + J) J _ (fun j => Sys.isDyadic_centerAt j _) (fun j j' h => by
      have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) (Cor.gpt (i + 2 * J) v)
      rwa [Int.cast_natCast] at h1) hJ (Nat.le_add_left _ _)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)) ≤ (2 : ℝ) ^ (-(B * J)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : B * J ≤ max B 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg J)
    push_cast
    linarith
  calc ((Cor.idxBox d R (2 * J)).card : ℝ) * (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))))
      ≤ ((2 : ℝ) ^ (12 * d) * R ^ d * 2 ^ (d * (2 * J))) * (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)))) := by
        gcongr; exact Cor.card_idxBox hR _
    _ = L * 3 * (2 : ℝ) ^ (12 * d) * R ^ d * ((2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))) := by ring
    _ ≤ _ := by gcongr

end NonposCharge.Proofs
