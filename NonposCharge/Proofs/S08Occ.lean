import NonposCharge.Proofs.S08OccAsm
import NonposCharge.Proofs.S08OccCnt

/-!
# Proposition 8.2 (`prop:occupation`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

namespace Occ

omit [NeZero d] in
/-- The scales `k/2` and `k/4`. -/
theorem scale_gap {q k : ℕ} (hk : 4 * q + 8 ≤ k) : (q : ℝ) * (2 : ℝ) ^ (-((k / 2 + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((k / 4 + 1 : ℕ) : ℝ)) := by
  have h1 : q ≤ k / 2 - k / 4 := by omega
  have h2 : q < 2 ^ (k / 2 - k / 4) := Nat.lt_of_le_of_lt h1 Nat.lt_two_pow_self
  have h3 : (q : ℝ) ≤ (2 : ℝ) ^ ((k / 2 - k / 4 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast h2.le
  refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg two_pos.le _)).trans_eq ?_
  rw [← Real.rpow_add two_pos]
  congr 1
  have h4 : ((k / 2 - k / 4 : ℕ) : ℝ) + ((k / 4 : ℕ) : ℝ) = ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k / 2 - k / 4 + k / 4 = k / 2)
  push_cast at h4 ⊢
  linarith

/-- The numbers in the final bound. -/
theorem final_bound {L k m N J : ℕ} {C c ρ₁ R lam s δ : ℝ} (hρ₁ : 0 < ρ₁) (hR : 1 ≤ R) (hlam : 1 ≤ lam) (hs : 1 ≤ s) (hδ : 0 ≤ δ) (hk : 0 < k) (hN : 0 < N)
    (hNk : (k : ℝ) ≤ 8 * L * N) (hmk : m ≤ k) (hJ : c * k ≤ J) (h1 : 256 * L * ρ₁ ≤ C) (h2 : 240 ≤ C) :
    16 * (ρ₁ * R) * (2 / N) + 2 * (lam * (12 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(J : ℝ)) * (m + s + 10))) + δ ≤
      C * R / k + C * lam * (2 : ℝ) ^ ((m : ℝ) - c * k) * (k + s + 1) + C * δ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have e1 : 2 / (N : ℝ) ≤ 16 * L / k := by rw [div_le_div_iff₀ hN' hk']; linarith
  have e2 : 16 * (ρ₁ * R) * (2 / N) ≤ C * R / k := by
    calc _ ≤ 16 * (ρ₁ * R) * (16 * L / k) := by gcongr
      _ = 256 * L * ρ₁ * R / k := by ring
      _ ≤ _ := by gcongr
  have e3 : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(J : ℝ)) ≤ (2 : ℝ) ^ ((m : ℝ) - c * k) := by
    rw [← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) - c * k) := Real.rpow_pos_of_pos two_pos _
  have e4 : 2 * (lam * (12 * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(J : ℝ)) * (m + s + 10))) ≤ C * lam * (2 : ℝ) ^ ((m : ℝ) - c * k) * (k + s + 1) := by
    calc _ = 24 * lam * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(J : ℝ))) * (m + s + 10) := by ring
      _ ≤ 24 * lam * (2 : ℝ) ^ ((m : ℝ) - c * k) * (10 * (k + s + 1)) := by gcongr; linarith
      _ = 240 * lam * (2 : ℝ) ^ ((m : ℝ) - c * k) * (k + s + 1) := by ring
      _ ≤ _ := by gcongr
  nlinarith

end Occ

open Occ

/-- **Proposition 8.2** (`prop:occupation`). -/
theorem occupation_estimate (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Cpp : ℝ} (hC : IsFloorConst K Cpp) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (S : Setup K P) (M : MarkData d), M.Valid → ∀ k : ℕ,
        C * (M.m + S.sN ξ η M.n + Real.log (M.lam + 1) + 1) ≤ k → (k : ℝ) ≤ M.n - C →
        P {ω | ¬ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ G ∈ S.nearMin ξ η (expA ξ Cpp) M (S.levels ω) δ, ∀ x : Space d,
          S.theta ξ η (expA ξ Cpp) M (S.levels ω) G (cbox x ((2 : ℝ) ^ (-(k : ℝ)))) ≤
            ENNReal.ofReal (C * S.envR ξ η M.n / k +
              C * M.lam * (2 : ℝ) ^ ((M.m : ℝ) - c * k) * (k + S.sN ξ η M.n + 1) + C * δ)} ≤
          ENNReal.ofReal (C * Real.exp (-c * k)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hin⟩ := near_minimizers_inside hd K hξ hq hC
  obtain ⟨L, C₂, ρ₁, hL, hC₂, hρ₁, hcnt⟩ := scales_count hd K hξ hq
  set a := expA ξ Cpp
  obtain ⟨q, hqd⟩ : ∃ q : ℕ, q = 12 * a + 48 * d := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 240 + C₁ + C₂ + 3 * 19 ^ d + 256 * L * ρ₁ + 8 * L + (4 * q + 8) := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hq0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have h19 : (0 : ℝ) < 3 * 19 ^ d := by positivity
  have hLρ : 0 < 256 * L * ρ₁ := by positivity
  have hC240 : 240 ≤ C := by rw [hCd]; linarith
  have hc2 : 0 < min (1 / 2) (c₁ / 4) := lt_min (by norm_num) (by linarith)
  refine ⟨min (1 / 2) (c₁ / 4), C, hc2, by linarith, fun η hη {Ω} _ {P} S M hM k hk hkn => ?_⟩
  set c := min (1 / 2) (c₁ / 4)
  have hs := S.one_le_sN ξ η M.n
  have hR := S.one_le_envR ξ η M.n
  have hlog : 0 ≤ Real.log (M.lam + 1) := Real.log_nonneg (by linarith [hM.one_le])
  have hm0 : (0 : ℝ) ≤ M.m := M.m.cast_nonneg
  have hk1 : C ≤ k := le_trans (le_mul_of_one_le_right (by linarith) (by linarith)) hk
  have hk2 : 240 * (M.m + S.sN ξ η M.n) ≤ k := le_trans (mul_le_mul hC240 (by linarith) (by linarith) (by linarith)) hk
  have hmk : M.m ≤ k := by
    have : (M.m : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk3 : 8 * L ≤ k := by
    have : (8 : ℝ) * L ≤ k := by linarith
    exact_mod_cast this
  have hk4 : 4 * q + 8 ≤ k := by
    have : (4 : ℝ) * q + 8 ≤ k := by linarith
    exact_mod_cast this
  have hk5 : 240 ≤ k := by
    have : (240 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkn' : k ≤ M.n := by
    have : (k : ℝ) ≤ M.n := by linarith
    exact_mod_cast this
  have hi4 : (k : ℝ) / 4 ≤ ((k / 4 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : k ≤ (k / 4 + 1) * 4)
  have hJ2 : (k : ℝ) / 2 ≤ ((k / 2 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : k ≤ (k / 2 + 1) * 2)
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hN : 0 < k / (4 * L) := Nat.div_pos (by omega) (by omega)
  have hNk := scale_count_le (L := L) (k := k) (by omega) hk3
  set bad1 : Set Ω := {ω | ¬ ∀ G ∈ S.nearMin ξ η a M (S.levels ω) 1, G ⊆ obox (0 : Space d) (8 - (2 : ℝ) ^ (-((k / 4 + 1 : ℕ) : ℝ)))}
  set bad2 : Zd d → Set Ω := fun z => {ω | 1 / 2 * ((k / (4 * L) : ℕ) : ℝ) ≤ Set.ncard {i : Fin (k / (4 * L)) | ¬ AnnGood ξ (fun x => S.H 0 (M.n : ℝ) x ω)
    (latPt ((2 : ℝ) ^ (-(k : ℝ))) z) ((2 : ℝ) ^ (-((k / 2 + 1 + i * L : ℕ) : ℝ))) (ρ₁ * S.envR ξ η M.n)}} with hbad2
  have hsub : {ω | ¬ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ G ∈ S.nearMin ξ η a M (S.levels ω) δ, ∀ x : Space d,
          S.theta ξ η a M (S.levels ω) G (cbox x ((2 : ℝ) ^ (-(k : ℝ)))) ≤
            ENNReal.ofReal (C * S.envR ξ η M.n / k +
              C * M.lam * (2 : ℝ) ^ ((M.m : ℝ) - c * k) * (k + S.sN ξ η M.n + 1) + C * δ)} ⊆ bad1 ∪ ⋃ z ∈ boxF (0 : Zd d) (9 * 2 ^ k), bad2 z := by
    intro ω hω
    by_contra hcon
    rw [mem_union, not_or, notMem_ofPred_iff, not_not] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine hω fun δ hδ G hG x => ?_
    have hf : Continuous (S.levels ω M.n) := S.continuous_H (Nat.cast_nonneg _) ω
    refine (outcome S hξ η a hM hf (k := k) (J := k / 2 + 1) (L := L) (N := k / (4 * L)) (r := (2 : ℝ) ^ (-((k / 4 + 1 : ℕ) : ℝ))) (ρ := ρ₁ * S.envR ξ η M.n) hL hN
      (fun i => ?_) (Real.rpow_pos_of_pos two_pos _) (by positivity) ?_ (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (Nat.cast_nonneg _))) h1
      (fun z hz h => h2 (mem_iUnion₂.2 ⟨z, hz, h⟩)) hδ hG x).trans (ENNReal.ofReal_le_ofReal ?_)
    · have := scale_bounds (k := k) (by omega : 1 ≤ L) i.2
      omega
    · have := scale_gap hk4
      rw [hqd] at this
      push_cast at this ⊢
      exact this
    · exact final_bound hρ₁ hR hM.one_le hs hδ.1 (by omega) hN hNk hmk (le_trans (by nlinarith [min_le_left (1 / 2) (c₁ / 4)]) hJ2) (by rw [hCd]; linarith) hC240
  have hp1 : P bad1 ≤ ENNReal.ofReal (C₁ * Real.exp (-c * k)) := by
    refine (hin η hη S M hM (k / 4 + 1) (by linarith) (by omega)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le))
    have h1 : c * k ≤ c₁ / 4 * k := mul_le_mul_of_nonneg_right (min_le_right _ _) hk0
    have h2 := mul_le_mul_of_nonneg_left hi4 hc₁.le
    linarith
  have hp2 : P (⋃ z ∈ boxF (0 : Zd d) (9 * 2 ^ k), bad2 z) ≤ ENNReal.ofReal (3 * 19 ^ d * Real.exp (-c * k)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ => hcnt η hη S M.n k (latPt ((2 : ℝ) ^ (-(k : ℝ))) z) (by linarith) (by linarith)).trans ?_)
    rw [card_boxF, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (((2 * (9 * 2 ^ k) + 1) ^ d : ℕ) : ℝ) ≤ 19 ^ d * Real.exp (d * k) := by
      have h2 : (((2 * (9 * 2 ^ k) + 1) ^ d : ℕ) : ℝ) ≤ ((19 * 2 ^ k) ^ d : ℕ) := by
        exact_mod_cast Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := k); omega) d
      refine h2.trans ?_
      push_cast
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.exp_nat_mul, ← mul_one (k : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k) d
    calc _ ≤ 19 ^ d * Real.exp (d * k) * (3 * Real.exp (-(((d + 1 : ℕ) : ℝ) * k))) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 3 * 19 ^ d * Real.exp (-k) := by
          rw [show 19 ^ d * Real.exp (d * k) * (3 * Real.exp (-(((d + 1 : ℕ) : ℝ) * k))) = 3 * 19 ^ d * (Real.exp (d * k) * Real.exp (-(((d + 1 : ℕ) : ℝ) * k))) by ring, ← Real.exp_add]
          congr 2; push_cast; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h19.le
          have : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
          nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hp1 hp2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by rw [hCd]; linarith) (Real.exp_pos _).le)

end NonposCharge.Proofs
