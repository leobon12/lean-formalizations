import PositiveQMetric.S05.ExitArms
import HigherDimLFPP.Perc.Clusters

/-!
# Predetermined arm centers and buffered coordinate intervals

SV-05.8, Lemma 5.3, paper text lines 1269–1283 (PDF p. 24).
The mesh is fixed before the path. The scalar grid interval has a positive
buffer at both ends of the arm's coordinate projection.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (cbox latPt)

namespace PositiveQMetric

/-- A deterministic finite mesh covering a bounded coordinate cube. The
Euclidean rounding error is at most `r/4`, and its exact cardinality is
displayed before any asymptotic notation is used. -/
theorem exists_finite_arm_mesh {d : ℕ} (hd : 0 < d) {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ s : ℝ, 0 < s ∧ ∃ N : ℕ,
      (∀ x ∈ cbox (0 : Space d) M, ∃ z ∈ boxF (0 : Zd d) N,
        dist x (latPt s z) ≤ r / 4) ∧
      (boxF (0 : Zd d) N).card = (2 * N + 1) ^ d ∧
      (N : ℝ) ≤ 2 * Real.sqrt d * M / r + 2 := by
  let s := r / (2 * Real.sqrt d)
  have hdpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hs : 0 < s := div_pos hr (by positivity)
  let N := ⌈M / s⌉₊ + 1
  refine ⟨s, hs, N, ?_, card_boxF _ _, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := S04.exists_nearest_mesh hs x
    have hzN : z ∈ boxF (0 : Zd d) N := by
      apply mem_boxF.mpr
      intro i
      have hcoord : |x i| ≤ M := by simpa only [PiLp.zero_apply, sub_zero] using hx i
      have htri := abs_sub_le (latPt s z i) (x i) 0
      have hz' : |latPt s z i - x i| ≤ s / 2 := by
        simpa only [abs_sub_comm] using hz i
      have hceil : M / s ≤ (⌈M / s⌉₊ : ℝ) := Nat.le_ceil _
      have hceil' : M ≤ s * (⌈M / s⌉₊ : ℝ) := by
        simpa only [mul_comm] using (div_le_iff₀ hs).mp hceil
      have habsz : |(z i : ℝ)| ≤ N := by
        have he : |latPt s z i| = s * |(z i : ℝ)| := by
          simp only [HigherDimLFPP.DGZ.latPt_apply, abs_mul, abs_of_pos hs]
        simp only [sub_zero] at htri
        rw [he] at htri
        dsimp [N]
        push_cast
        nlinarith
      simpa only [Pi.zero_apply, sub_zero] using (show |z i| ≤ (N : ℤ) by exact_mod_cast habsz)
    refine ⟨z, hzN, ?_⟩
    rw [dist_eq_norm]
    have hp : ‖WithLp.ofLp (x - latPt s z)‖ ≤ s / 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hz i
    have hn := HigherDimLFPP.Upper.norm_le_sqrt_mul_sup (x - latPt s z)
    have hh := mul_le_mul_of_nonneg_left hp hdpos.le
    have he : Real.sqrt (d : ℝ) * (s / 2) = r / 4 := by dsimp [s]; field_simp; norm_num
    linarith
  · have hceil := Nat.ceil_lt_add_one (show 0 ≤ M / s from div_nonneg hM hs.le)
    have he : M / s = 2 * Real.sqrt d * M / r := by dsimp [s]; field_simp
    dsimp [N]
    push_cast
    linarith

/-- Every scalar displacement of at least four grid steps contains a
whole grid interval, with one full grid step of buffer at both ends. -/
theorem exists_buffered_grid_interval {x y h : ℝ} (hh : 0 < h)
    (hdisp : 4 * h ≤ |y - x|) :
    ∃ k : ℤ,
      min x y + h ≤ (k : ℝ) * h ∧
      ((k : ℝ) + 1) * h ≤ max x y - h := by
  let k : ℤ := ⌈(min x y + h) / h⌉
  have hk₁ := Int.le_ceil ((min x y + h) / h)
  have hk₂ := Int.ceil_lt_add_one ((min x y + h) / h)
  have hl : min x y + h ≤ (k : ℝ) * h := (div_le_iff₀ hh).mp hk₁
  have hu : (k : ℝ) * h < min x y + 2 * h := by
    have h := mul_lt_mul_of_pos_right hk₂ hh
    dsimp [k]
    field_simp at h
    nlinarith
  have hwidth : 4 * h ≤ max x y - min x y := by
    rwa [max_sub_min_eq_abs, abs_sub_comm] at *
  exact ⟨k, hl, by linarith⟩

/-- The mesh cardinality is `O(r⁻ᵈ)` with a constant fixed independently
of the path and the depth. -/
theorem exists_arm_mesh_card_bound {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ s : ℝ, 0 < s ∧ ∃ N : ℕ,
        (∀ x ∈ cbox (0 : Space d) M, ∃ z ∈ boxF (0 : Zd d) N,
          dist x (latPt s z) ≤ r / 4) ∧
        ((boxF (0 : Zd d) N).card : ℝ) ≤ C * (r⁻¹) ^ d := by
  let C := (4 * Real.sqrt d * M + 5) ^ d
  refine ⟨C, by dsimp [C]; positivity, fun r hr hr1 => ?_⟩
  obtain ⟨s, hs, N, hcover, hcard, hN⟩ := exists_finite_arm_mesh hd hr hM
  refine ⟨s, hs, N, hcover, ?_⟩
  rw [hcard]
  push_cast
  have hbase : 2 * (N : ℝ) + 1 ≤ (4 * Real.sqrt d * M + 5) * r⁻¹ := by
    have hrinv : (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
    rw [div_eq_mul_inv] at hN
    nlinarith
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * N + 1) hbase d
  simpa only [mul_pow, C] using hp

/-- Every full arm has a buffered interval on the fixed grid of spacing
`r/(100d)`. The same spacing and buffer work for every selected coordinate. -/
theorem FiniteExitDecomposition.buffered_coordinate_interval {d : ℕ} (hd : 0 < d)
    {P : ℝ → Space d} {a b r : ℝ} (S : FiniteExitDecomposition P a b r)
    (hr : 0 < r) {i : ℕ} (hi : i < S.count) :
    ∃ (j : Fin d) (k : ℤ),
      let h := r / (100 * (d : ℝ))
      min (P (S.time i) j) (P (S.time (i + 1)) j) + h ≤ (k : ℝ) * h ∧
      ((k : ℝ) + 1) * h ≤
        max (P (S.time i) j) (P (S.time (i + 1)) j) - h := by
  obtain ⟨j, hj⟩ := S.large_coordinate hd hi
  let h := r / (100 * (d : ℝ))
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hdsqrt : Real.sqrt (d : ℝ) ≤ d := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have h := Real.sqrt_le_sqrt (show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hdpos.le] at h
  have hwidth : 4 * h ≤ r / Real.sqrt d := by
    dsimp [h]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : (0 : ℝ) < 100 * d) hsqrt]
    nlinarith [mul_le_mul_of_nonneg_left hdsqrt hr.le]
  obtain ⟨k, hk⟩ := exists_buffered_grid_interval
    (show 0 < h by dsimp [h]; positivity) (hwidth.trans hj)
  exact ⟨j, k, hk⟩

/-- A predetermined grid interval list in a coordinate window of radius
`2r` has at most `400d+2` entries, uniformly in its center and in `r`. -/
theorem coordinate_grid_candidates {d : ℕ} (hd : 0 < d) (z : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ K : Finset ℤ, K.card ≤ 400 * d + 2 ∧
      ∀ k : ℤ, z - 2 * r ≤ (k : ℝ) * (r / (100 * d)) →
        (k : ℝ) * (r / (100 * d)) ≤ z + 2 * r → k ∈ K := by
  let h := r / (100 * (d : ℝ))
  have hh : 0 < h := by dsimp [h]; exact div_pos hr (by positivity : (0 : ℝ) < 100 * d)
  let l : ℤ := ⌈(z - 2 * r) / h⌉
  let u : ℤ := ⌊(z + 2 * r) / h⌋
  refine ⟨Finset.Icc l u, ?_, ?_⟩
  · rw [Int.card_Icc]
    apply Int.toNat_le.mpr
    have hl := Int.le_ceil ((z - 2 * r) / h)
    have hu := Int.floor_le ((z + 2 * r) / h)
    have he : (z + 2 * r) / h - (z - 2 * r) / h = 400 * (d : ℝ) := by
      dsimp [h]
      field_simp
      ring
    have hreal : (u : ℝ) + 1 - l ≤ 400 * (d : ℝ) + 2 := by
      dsimp [u, l]
      linarith
    exact_mod_cast hreal
  · intro k hk₁ hk₂
    apply Finset.mem_Icc.mpr
    exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hh).mpr hk₁),
      Int.le_floor.mpr ((le_div_iff₀ hh).mpr hk₂)⟩

end PositiveQMetric

#print axioms PositiveQMetric.exists_finite_arm_mesh
#print axioms PositiveQMetric.exists_buffered_grid_interval
#print axioms PositiveQMetric.exists_arm_mesh_card_bound
#print axioms PositiveQMetric.FiniteExitDecomposition.buffered_coordinate_interval
#print axioms PositiveQMetric.coordinate_grid_candidates
