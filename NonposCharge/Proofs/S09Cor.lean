import NonposCharge.Proofs.S09CorFix
import NonposCharge.Proofs.S09CorCnt

/-!
# Corollary 9.12 (`cor:certapprox`): certified labels for the approximations

Union bound over the sequences of centers.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- **Corollary 9.12** (`cor:certapprox`), certified labels for the approximations. -/
theorem certified_labels_approximations (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ Ls : ℕ, 1 ≤ Ls ∧ ∀ L : ℕ, Ls ≤ L → ∃ C : ℝ, ∀ ϑ ∈ Ioo (0 : ℝ) 1, ∀ B : ℝ, ∃ Λ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (R J : ℕ) (t : ℝ≥0), 1 ≤ R → 2 * L ≤ J →
        ((2 * J + Λ : ℕ) : ℝ≥0) ≤ t →
        P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ L ∣ j ∧
          ¬ LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) Λ
            ((⌊t⌋₊ - j : ℕ) : ℕ∞) (centerAt j x) j} : ℝ) ≤ ϑ * J} ≤
          ENNReal.ofReal (C * R ^ d * (2 : ℝ) ^ (-(B * J))) := by
  obtain ⟨Ls, hLs, hfix⟩ := Cor.fixed_centers hd K hξ hq
  refine ⟨Ls, hLs, fun L hL => ⟨3 * (2 : ℝ) ^ (12 * d), fun ϑ hϑ B => ?_⟩⟩
  obtain ⟨Λ, hΛ⟩ := hfix L hL ϑ hϑ (max B 0 + 2 * d) (by positivity)
  refine ⟨Λ, fun {Ω _ P} S R J t hR hJ ht => ?_⟩
  let bad : (ℕ → Space d) → Set Ω := fun z => {ω | ϑ * J < (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ L ∣ j ∧
          ¬ LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) Λ
            ((⌊t⌋₊ - j : ℕ) : ℕ∞) (z j) j} : ℝ)}
  have hsub : {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, (Set.ncard {j : ℕ | J ≤ j ∧ j ≤ 2 * J ∧ L ∣ j ∧
          ¬ LabelCertified ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) Λ
            ((⌊t⌋₊ - j : ℕ) : ℕ∞) (centerAt j x) j} : ℝ) ≤ ϑ * J} ⊆
      ⋃ v ∈ Cor.idxBox d R (2 * J), bad fun j => centerAt j (Cor.gpt (2 * J) v) := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨x, hx, hxω⟩ := hω
    refine mem_iUnion₂.2 ⟨Cor.idx (2 * J) x, Cor.idx_mem hx, ?_⟩
    refine hxω.trans_eq ?_
    congr 2
    ext j
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [Cor.centerAt_gpt h x]
  have hone : ∀ v ∈ Cor.idxBox d R (2 * J), P (bad fun j => centerAt j (Cor.gpt (2 * J) v)) ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))) := fun v _ =>
    hΛ S J t _ (fun j j' h => by
      have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) (Cor.gpt (2 * J) v)
      rwa [Int.cast_natCast] at h1) hJ ht
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)) ≤ (2 : ℝ) ^ (-(B * J)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : B * J ≤ max B 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg J)
    push_cast
    linarith
  calc ((Cor.idxBox d R (2 * J)).card : ℝ) * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)))
      ≤ ((2 : ℝ) ^ (12 * d) * R ^ d * 2 ^ (d * (2 * J))) * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))) := by
        gcongr; exact Cor.card_idxBox hR _
    _ = 3 * (2 : ℝ) ^ (12 * d) * R ^ d * ((2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))) := by ring
    _ ≤ _ := by gcongr

end NonposCharge.Proofs
