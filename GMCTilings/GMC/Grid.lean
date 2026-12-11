import GMCTilings.GMC.Moll

/-!
# Grids in `ℝ^d`

`exists_grid`: for `0 < τ ≤ 1` and `R ≥ 0` there is a finite `τ`-net of `B̄(0, R)` in `B̄(0, R + τ)`, with at most `(C/τ)^d` points. (Used for the union bounds of Lemma 3.B.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The grid point `ε k`. -/
noncomputable def netPt (ε : ℝ) (k : Fin d → ℤ) : Rd d := WithLp.toLp 2 fun i => ε * (k i : ℝ)

theorem norm_sub_netPt_le {ε : ℝ} (hε : 0 ≤ ε) {z : Rd d} {k : Fin d → ℤ} (h : ∀ i, |z i - ε * (k i : ℝ)| ≤ ε) :
    ‖z - netPt ε k‖ ≤ Real.sqrt d * ε := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(z - netPt ε k) i‖ ^ 2 ≤ d * ε ^ 2 := by
    calc ∑ i, ‖(z - netPt ε k) i‖ ^ 2 ≤ ∑ _i : Fin d, ε ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa [netPt, Real.norm_eq_abs] using h i
      _ = d * ε ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖(z - netPt ε k) i‖ ^ 2) ≤ Real.sqrt (d * ε ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * ε := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε]

/-- The constant of the grid. -/
noncomputable def cGrid (d : ℕ) (R : ℝ) : ℝ := (2 * R * ((d : ℝ) + 1) + 5) ^ d

/-- **The grid.** -/
theorem exists_grid (d : ℕ) {τ R : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : 0 ≤ R) :
    ∃ S : Finset (Rd d), (S.card : ℝ) ≤ cGrid d R * τ⁻¹ ^ d ∧ (∀ l ∈ S, ‖l‖ ≤ R + τ) ∧
      ∀ z : Rd d, ‖z‖ ≤ R → ∃ l ∈ S, ‖z - l‖ ≤ τ := by
  classical
  set ε := τ / ((d : ℝ) + 1) with hε
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hεpos : 0 < ε := div_pos hτ hd0
  set N : ℕ := ⌈R / ε⌉₊ + 1 with hN
  let Box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsq : Real.sqrt d * ε ≤ τ := by
    have h1 : Real.sqrt d ≤ (d : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith
    calc Real.sqrt d * ε ≤ ((d : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right h1 hεpos.le
      _ = τ := by rw [hε]; field_simp
  let S : Finset (Rd d) := (Box.image (netPt ε)).filter fun l => ‖l‖ ≤ R + τ
  refine ⟨S, ?_, fun l hl => (Finset.mem_filter.1 hl).2, fun z hz => ?_⟩
  · have hcard : (S.card : ℝ) ≤ (Box.card : ℝ) := by
      have h1 : S.card ≤ (Box.image (netPt ε)).card := Finset.card_filter_le _ _
      have h2 : (Box.image (netPt ε)).card ≤ Box.card := Finset.card_image_le
      exact_mod_cast h1.trans h2
    have hbox : (Box.card : ℝ) = (2 * (N : ℝ) + 1) ^ d := by
      simp only [Box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      push_cast
      congr 1
      have h3 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [h3]
      push_cast
      ring
    refine hcard.trans ?_
    rw [hbox]
    have hNle : (N : ℝ) ≤ R * ((d : ℝ) + 1) / τ + 2 := by
      have h4 : ((⌈R / ε⌉₊ : ℕ) : ℝ) ≤ R / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h5 : R / ε = R * ((d : ℝ) + 1) / τ := by
        rw [hε]
        field_simp
      rw [hN]
      push_cast
      linarith
    have hbase : 2 * (N : ℝ) + 1 ≤ (2 * R * ((d : ℝ) + 1) + 5) * τ⁻¹ := by
      have h6 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ1
      have h7 : R * ((d : ℝ) + 1) / τ = R * ((d : ℝ) + 1) * τ⁻¹ := by rw [div_eq_mul_inv]
      calc 2 * (N : ℝ) + 1 ≤ 2 * (R * ((d : ℝ) + 1) * τ⁻¹ + 2) + 1 := by
            rw [← h7]
            linarith
        _ = 2 * R * ((d : ℝ) + 1) * τ⁻¹ + 5 := by ring
        _ ≤ 2 * R * ((d : ℝ) + 1) * τ⁻¹ + 5 * τ⁻¹ := by linarith
        _ = _ := by ring
    calc (2 * (N : ℝ) + 1) ^ d ≤ ((2 * R * ((d : ℝ) + 1) + 5) * τ⁻¹) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = _ := by rw [mul_pow, cGrid]
  · -- round down each coordinate
    let k : Fin d → ℤ := fun i => ⌊z i / ε⌋
    have hcoord : ∀ i, |z i| ≤ R := by
      intro i
      refine le_trans ?_ hz
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hk : k ∈ Box := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h1 := abs_le.1 (hcoord i)
      have h2 : |z i / ε| ≤ R / ε := by
        rw [abs_div, abs_of_pos hεpos]
        exact div_le_div_of_nonneg_right (hcoord i) hεpos.le
      have h3 : R / ε ≤ (⌈R / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h4 := abs_le.1 (h2.trans h3)
      constructor
      · have h5 : -((N : ℤ) : ℝ) ≤ ((⌊z i / ε⌋ : ℤ) : ℝ) := by
          have h6 := Int.lt_floor_add_one (z i / ε)
          rw [hN]
          push_cast
          linarith [h4.1]
        exact_mod_cast h5
      · have h5 : ((⌊z i / ε⌋ : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
          have h6 := Int.floor_le (z i / ε)
          rw [hN]
          push_cast
          linarith [h4.2]
        exact_mod_cast h5
    have hdiff : ∀ i, |z i - ε * (k i : ℝ)| ≤ ε := by
      intro i
      have h1 := Int.floor_le (z i / ε)
      have h2 := Int.lt_floor_add_one (z i / ε)
      have e : z i = ε * (z i / ε) := by field_simp
      rw [abs_le]
      constructor
      · have : ε * (⌊z i / ε⌋ : ℝ) ≤ ε * (z i / ε) := mul_le_mul_of_nonneg_left h1 hεpos.le
        simp only [k]
        nlinarith
      · have : ε * (z i / ε) ≤ ε * ((⌊z i / ε⌋ : ℝ) + 1) := mul_le_mul_of_nonneg_left h2.le hεpos.le
        simp only [k]
        nlinarith
    have hnorm : ‖z - netPt ε k‖ ≤ τ := (norm_sub_netPt_le hεpos.le hdiff).trans hsq
    refine ⟨netPt ε k, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hk, ?_⟩, hnorm⟩
    have := norm_le_norm_add_norm_sub z (netPt ε k)
    have h2 := norm_le_norm_add_norm_sub' (netPt ε k) z
    rw [norm_sub_rev] at h2
    linarith

end GMCTilings
