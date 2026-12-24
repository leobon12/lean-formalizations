import AllChargeCovariance.LowDen
import AllChargeCovariance.CerTail
import AllChargeCovariance.CerWindows
import AllChargeCovariance.PulFinal

/-!
# `Ske.LowerWindows` from `Coa.LabelTail`

`lowerWindows_of`: union over the centres, as in `Cer.certifiedWindows_of_unit`.
`lowerWindows`: the same with `Pul.pullTheory`, `Cer.inverseTail` and `Coa.labelTail` put in.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Low

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- (C2) for the pulled-back metric at most labels of a window, from the bound at one label. -/
theorem lowerWindows_of (hd : 3 ≤ d) (hξ : 0 < ξ) (T : Pul.PullTheory ξ (charge K ξ) X) {R₀ : ℝ} (hR₀ : 4096 * (d : ℝ) ≤ R₀) (hL : Coa.LabelTail K ξ X R₀) :
    Ske.LowerWindows K ξ X R₀ := by
  intro ϑ hϑ B
  obtain ⟨Λ, L, hΛ, hL12, hfix⟩ := fixed_centers hd hξ T hR₀ hL hϑ (B := max B 0 + 2 * d) (by positivity)
  refine ⟨Λ, L, L * 3 * (2 : ℝ) ^ (12 * d) * 2 ^ d, hΛ, fun {Ω _ P} S {p} hp hpR M hM z i R J hR hJ => ?_⟩
  let cen : Zd d → ℕ → Space d := fun v j => centerAt j (Cor.gpt (i + 2 * J) (v + Cor.idx (i + 2 * J) z))
  let bad : Zd d → Set Ω := fun v => {ω | (∃ x ∈ cbox (0 : Space d) 2, v = Cor.idx (i + 2 * J) x - Cor.idx (i + 2 * J) z) ∧ ϑ * J < (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + J + J ∧
    ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) Λ (cen v j) j} : ℝ)}
  have hcen : ∀ x : Space d, ∀ j ≤ i + 2 * J, cen (Cor.idx (i + 2 * J) x - Cor.idx (i + 2 * J) z) j = centerAt j x := fun x j hj => by
    simp only [cen, sub_add_cancel]
    exact (Cor.centerAt_gpt hj x).symm
  have hsub : {ω | ¬ ∀ x ∈ cbox z ((2 : ℝ) ^ (-(i : ℝ)) * R), x ∈ cbox 0 2 → (Set.ncard {j : ℕ | i + J ≤ j ∧ j ≤ i + 2 * J ∧
      ¬ Ske.LabelLower ξ (charge K ξ) (Cer.kapX K ξ) (S.levels ω) (M ω) Λ (centerAt j x) j} : ℝ) ≤ ϑ * J} ⊆ ⋃ v ∈ Cor.idxBox d (R + 1) (2 * J), bad v := by
    intro ω hω
    rw [mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨x, hx, hx2, hxp⟩ := hω
    refine mem_iUnion₂.2 ⟨_, Cer.idx_mem_shift hx, ⟨x, hx2, rfl⟩, hxp.trans_eq ?_⟩
    congr 2
    ext j
    rw [mem_ofPred_eq, mem_ofPred_eq, show i + J + J = i + 2 * J by ring]
    refine and_congr_right fun _ => and_congr_right fun h => ?_
    rw [hcen x j h]
  have hone : ∀ v ∈ Cor.idxBox d (R + 1) (2 * J), P (bad v) ≤ ENNReal.ofReal (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)))) := fun v _ => by
    by_cases hv : ∃ x ∈ cbox (0 : Space d) 2, v = Cor.idx (i + 2 * J) x - Cor.idx (i + 2 * J) z
    · obtain ⟨x, hx2, rfl⟩ := hv
      refine (measure_mono fun ω hω => ?_).trans (hfix S hp hpR M hM (i + J) J (fun j => centerAt j x) (fun j => ?_) (fun j j' h => ?_) hJ (Nat.le_add_left _ _))
      · refine hω.2.trans_eq ?_
        congr 2
        ext j
        rw [mem_ofPred_eq, mem_ofPred_eq]
        refine and_congr_right fun _ => and_congr_right fun h => ?_
        rw [hcen x j (by omega)]
      · have h := Ske.center_box hx2 j
        rwa [show (2 : ℝ) + 1 = 3 by norm_num] at h
      · have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) x
        rwa [Int.cast_natCast] at h1
    · rw [show bad v = ∅ from eq_empty_of_forall_notMem fun ω hω => hv hω.1, measure_empty]; exact zero_le
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)) ≤ (2 : ℝ) ^ (-(B * J)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h1 : B * J ≤ max B 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg J)
    push_cast
    linarith
  have hR2 : ((R + 1 : ℕ) : ℝ) ^ d ≤ 2 ^ d * (R : ℝ) ^ d := by
    rw [← mul_pow]
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
  calc ((Cor.idxBox d (R + 1) (2 * J)).card : ℝ) * (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))))
      ≤ ((2 : ℝ) ^ (12 * d) * (2 ^ d * (R : ℝ) ^ d) * 2 ^ (d * (2 * J))) * (L * (3 * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J)))) := by
        refine mul_le_mul_of_nonneg_right ((Cor.card_idxBox (by omega) _).trans ?_) (by positivity)
        gcongr
    _ = L * 3 * (2 : ℝ) ^ (12 * d) * 2 ^ d * R ^ d * ((2 : ℝ) ^ (d * (2 * J)) * (2 : ℝ) ^ (-((max B 0 + 2 * d) * J))) := by ring
    _ ≤ _ := by gcongr

/-- **(C2) at most labels of a window**, for every strong metric and `R₀ ≥ 4096 d`. -/
theorem lowerWindows (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) {R₀ : ℝ} (hR₀ : 4096 * (d : ℝ) ≤ R₀) : Ske.LowerWindows K ξ X R₀ :=
  have T : Pul.PullTheory ξ (charge K ξ) X := Pul.pullTheory hd K hξ hX
  have h : Ske.LowerWindows K ξ X (4096 * d) := lowerWindows_of hd hξ T le_rfl (Coa.labelTail hd hξ hX T (Cer.inverseTail hd K hξ hX.strong))
  fun ϑ hϑ B => by
    obtain ⟨Λ, Js, C, hΛ, h1⟩ := h ϑ hϑ B
    exact ⟨Λ, Js, C, hΛ, fun {Ω _ P} S {p} hp hpR => h1 S hp (hR₀.trans hpR)⟩

end AllChargeCovariance.Low
