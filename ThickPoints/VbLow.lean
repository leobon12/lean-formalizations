import StrongConfluence.CrsMain

/-!
# Step S6, part 2: a lower bound for the crossings at all points of the grids `2^{-m} ℤ^d`

`ae_lower`: for every `η > 0`, almost surely, for every box and all large `m`: every cubic shell `c + 2^{-m} A(2,3)`, `c` a point of the grid of mesh `2^{-m}` in the box, has crossing cost at least `2^{-mη}` in the unit
`2^{-mξq} e^{ξ g_{2^{-m}}(c)}`. From the inverse moments of the crossing cost (`StrongConfluence.Crs.cross_inverse_moments`), Markov and Borel–Cantelli.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric
open HigherDimLFPP.DGZ (latPt)
open StrongConfluence StrongConfluence.Crs
open AllChargeCovariance (IsWholeSpaceField)
open scoped ENNReal

namespace ThickPoints.Vb

variable {d : ℕ} {ξ q : ℝ} {ρ : PinDensity (Space d)} {D : Distribution d → LSCMetric (Space d)}

/-- The lower tail of one crossing, of every polynomial order. -/
theorem ratio_tail (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {p : ℝ} (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution d), IsWholeSpaceField g P → ∀ (z : Space d) (r t : ℝ), 0 < r → 0 < t → P {ω | ratio ξ q ρ D z r 2 3 (g ω) < ENNReal.ofReal t} ≤ ENNReal.ofReal (C * t ^ p) := by
  obtain ⟨C, hC, H⟩ := cross_inverse_moments hd hξ hD 3 hp
  refine ⟨C, hC, fun {Ω _} P _ g hg z r t hr ht => ?_⟩
  have h1 := H P g hg z r 2 1 hr two_pos one_pos le_rfl (by norm_num)
  simp only [Real.one_rpow, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] at h1
  have hm := ((aemeasurable_ratio_field hd hD hg z hr (by norm_num : (2 : ℝ) ≤ 3)).inv).pow_const p
  have h2 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (t⁻¹ ^ p))
  have ht' : 0 < t⁻¹ ^ p := Real.rpow_pos_of_pos (inv_pos.2 ht) p
  have h3 : P {ω | ENNReal.ofReal (t⁻¹ ^ p) ≤ (ratio ξ q ρ D z r 2 3 (g ω))⁻¹ ^ p} ≤ ENNReal.ofReal (C / t⁻¹ ^ p) := by
    rw [ENNReal.ofReal_div_of_pos ht', ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht').ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2.trans h1
  rw [Real.inv_rpow ht.le, div_inv_eq_mul] at h3
  refine (measure_mono fun ω hω => ?_).trans h3
  change ENNReal.ofReal (t ^ p)⁻¹ ≤ (ratio ξ q ρ D z r 2 3 (g ω))⁻¹ ^ p
  rw [← Real.inv_rpow ht.le, ← ENNReal.ofReal_rpow_of_pos (inv_pos.2 ht), ENNReal.ofReal_inv_of_pos ht]
  exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 (le_of_lt hω)) hp.le

/-- The indices of the grid points of mesh `2^{-m}` in the box of radius `R`. -/
def box (d R m : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-((R * 2 ^ m : ℕ) : ℤ)) ((R * 2 ^ m : ℕ) : ℤ)

theorem mem_box {R m : ℕ} {k : Fin d → ℤ} : k ∈ box d R m ↔ ∀ i, |(k i : ℝ)| ≤ R * 2 ^ m := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem card_box_le (R m : ℕ) : ((box d R m).card : ℝ) ≤ (2 * R + 1) ^ d * (2 ^ m) ^ d := by
  have h : (box d R m).card = (2 * (R * 2 ^ m) + 1) ^ d := by
    rw [box, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  rw [h, ← mul_pow]
  push_cast
  have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

/-- **Crossings at all grid points.** -/
theorem ae_lower (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsExponentialMetric ξ q ρ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → Distribution d}
    (hg : IsWholeSpaceField g P) {η : ℝ} (hη : 0 < η) : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ k ∈ box d R m,
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ η) ≤ ratio ξ q ρ D (latPt ((2 : ℝ)⁻¹ ^ m) k) (2⁻¹ ^ m) 2 3 (g ω) := by
  refine ae_all_iff.2 fun R => ?_
  obtain ⟨C, hC, H⟩ := ratio_tail hd hξ hD (p := ((d : ℝ) + 1) / η) (by positivity)
  let A : ℕ → Set Ω := fun m => ⋃ k ∈ box d R m, {ω | ratio ξ q ρ D (latPt ((2 : ℝ)⁻¹ ^ m) k) (2⁻¹ ^ m) 2 3 (g ω) < ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ η)}
  have hA : ∀ m, P (A m) ≤ ENNReal.ofReal ((2 * R + 1) ^ d * C * 2⁻¹ ^ m) := fun m => by
    have hr : (0 : ℝ) < 2⁻¹ ^ m := by positivity
    have e : (((2 : ℝ)⁻¹ ^ m) ^ η) ^ (((d : ℝ) + 1) / η) = (2⁻¹ ^ m) ^ d * 2⁻¹ ^ m := by
      rw [← Real.rpow_mul hr.le, mul_div_cancel₀ _ hη.ne', ← pow_succ, ← Real.rpow_natCast _ (d + 1)]
      push_cast; rfl
    calc P (A m) ≤ ∑ k ∈ box d R m, P {ω | ratio ξ q ρ D (latPt ((2 : ℝ)⁻¹ ^ m) k) (2⁻¹ ^ m) 2 3 (g ω) < ENNReal.ofReal (((2 : ℝ)⁻¹ ^ m) ^ η)} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ box d R m, ENNReal.ofReal (C * ((2⁻¹ ^ m) ^ d * 2⁻¹ ^ m)) := Finset.sum_le_sum fun k _ => by
          rw [← e]; exact H P g hg _ _ _ hr (Real.rpow_pos_of_pos hr η)
      _ = ENNReal.ofReal ((box d R m).card * (C * ((2⁻¹ ^ m) ^ d * 2⁻¹ ^ m))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_box_le R m) (by positivity)).trans (le_of_eq ?_))
          have h1 : ((2 : ℝ) ^ m) ^ d * (2⁻¹ ^ m) ^ d = 1 := by rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_pow]
          calc (2 * (R : ℝ) + 1) ^ d * (2 ^ m) ^ d * (C * ((2⁻¹ ^ m) ^ d * 2⁻¹ ^ m)) = (2 * (R : ℝ) + 1) ^ d * C * 2⁻¹ ^ m * ((2 ^ m) ^ d * (2⁻¹ ^ m) ^ d) := by ring
            _ = _ := by rw [h1, mul_one]
  have hs : Summable fun m : ℕ => (2 * (R : ℝ) + 1) ^ d * C * 2⁻¹ ^ m := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hfin : ∑' m, P (A m) ≠ ∞ := ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hA)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with m hm k hk
  by_contra hlt
  exact hm (mem_iUnion₂.2 ⟨k, hk, not_le.1 hlt⟩)

end ThickPoints.Vb
