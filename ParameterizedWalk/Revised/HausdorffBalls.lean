import ParameterizedWalk.Tiling.ZeroPerimeter

/-!
# Remark 1.2: covers by balls and `H^{d-1} = 0`

Paper Remark 1.2 (revised paper, PDF p. 3): "if `\widetilde{B_{r_j}(x_j)} ∪ B_{r_j}(x_j)` is replaced by `B_{r_j}(x_j)` in
condition 2, this is exactly the statement that `H^{d-1}(X) = 0`". This holds for every set `S ⊆ ℝ^d`, `d ≥ 2`:

* `BallCoverCondition S`: for every `ε > 0` there are `x_j ∈ ℝ^d`, `r_j > 0` (`j ∈ ℕ`) with `S ⊆ ⋃_j B_{r_j/2}(x_j)` and
  `∑_j Vol_d(B_{r_j}(x_j))/r_j ≤ ε` (condition 2 of Definition 1.1 with the balls alone);
* `ballCoverCondition_iff`: `BallCoverCondition S ↔ H^{d-1}(S) = 0`. The direction `⇒` is the existing
  `hausdorffMeasure_eq_zero_of_ball_covers`, since `Vol_d(B_r)/r = ω_d r^{d-1}` (`volume_ball_div`); the direction `⇐` takes
  a Hausdorff cover `S ⊆ ⋃ t_n` with `∑ diam(t_n)^{d-1}` small, a point `x_n ∈ t_n` and `r_n = 3 diam(t_n) + η_n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne

namespace ParameterizedWalk.Revised

variable {d : ℕ}

/-- Condition 2 of Definition 1.1 with `\widetilde{B_{r_j}(x_j)} ∪ B_{r_j}(x_j)` replaced by `B_{r_j}(x_j)` (Remark 1.2). -/
def BallCoverCondition (S : Set (Euc d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (x : ℕ → Euc d) (r : ℕ → ℝ), (∀ j, 0 < r j) ∧ S ⊆ ⋃ j, ball (x j) (r j / 2) ∧
    ∑' j, volume (ball (x j) (r j)) / ENNReal.ofReal (r j) ≤ ENNReal.ofReal ε

/-- `Vol_d(B_r(x))/r = ω_d r^{d-1}` for a real radius `r > 0`. -/
lemma volume_ball_div_ofReal (hd : 2 ≤ d) (x : Euc d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) / ENNReal.ofReal r = omega d * ENNReal.ofReal r ^ (d - 1) := by
  have h := volume_ball_div hd x r.toNNReal
  rw [Real.coe_toNNReal r hr.le] at h
  rw [ENNReal.ofReal, h]

/-- `BallCoverCondition S ⇒ H^{d-1}(S) = 0`. -/
theorem hausdorffMeasure_eq_zero_of_ballCoverCondition (hd : 2 ≤ d) {S : Set (Euc d)} (h : BallCoverCondition S) :
    μH[((d - 1 : ℕ) : ℝ)] S = 0 := by
  refine hausdorffMeasure_eq_zero_of_ball_covers (by omega) (c := (omega d)⁻¹)
    (ENNReal.inv_ne_top.mpr omega_pos.ne') fun ε hε => ?_
  obtain ⟨x, r, hr, hcover, hsum⟩ := h ε hε
  refine ⟨x, fun j => (r j).toNNReal, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hy)
    exact mem_iUnion.2 ⟨j, by rwa [Real.coe_toNNReal _ (hr j).le]⟩
  · rw [← ENNReal.mul_le_iff_le_inv omega_pos.ne' omega_ne_top, ← ENNReal.tsum_mul_left]
    refine le_trans (le_of_eq (tsum_congr fun j => ?_)) hsum
    rw [volume_ball_div_ofReal hd (x j) (hr j)]
    rfl

/-- `H^{d-1}(S) = 0 ⇒ BallCoverCondition S`. -/
theorem ballCoverCondition_of_hausdorffMeasure_eq_zero (hd : 2 ≤ d) {S : Set (Euc d)}
    (h : μH[((d - 1 : ℕ) : ℝ)] S = 0) : BallCoverCondition S := by
  classical
  set m : ℕ := d - 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  intro ε hε
  set K : ℝ≥0∞ := omega d * 2 ^ (m - 1) * (3 ^ m + 1) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    exact mul_ne_zero (mul_ne_zero omega_pos.ne' (pow_ne_zero _ two_ne_zero)) (by simp)
  have hKtop : K ≠ ⊤ := by
    rw [hK]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top omega_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      (ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top ENNReal.ofNat_ne_top, ENNReal.one_ne_top⟩)
  set ε' : ℝ≥0∞ := ENNReal.ofReal ε / K with hε'
  have hε'0 : ε' ≠ 0 := ENNReal.div_ne_zero.2 ⟨(ENNReal.ofReal_pos.2 hε).ne', hKtop⟩
  have hε'top : ε' ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hK0
  -- a Hausdorff cover with small sum
  have hinf : (⨅ (t : ℕ → Set (Euc d)) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ)) = 0 := by
    refine le_antisymm ?_ bot_le
    have h1 := Measure.hausdorffMeasure_apply ((m : ℕ) : ℝ) S
    rw [h] at h1
    rw [h1]
    exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set (Euc d)) (_ : S ⊆ ⋃ n, t n)
      (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ)) 1 one_pos
  obtain ⟨t, hcov, hdiam, hsum⟩ : ∃ t : ℕ → Set (Euc d), S ⊆ ⋃ n, t n ∧ (∀ n, ediam (t n) ≤ 1) ∧
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ) < ε' := by
    have hlt : (⨅ (t : ℕ → Set (Euc d)) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ 1),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ)) < ε' := by
      rw [hinf]
      exact pos_iff_ne_zero.2 hε'0
    simp only [iInf_lt_iff] at hlt
    obtain ⟨t, ht, hdt, hlt⟩ := hlt
    exact ⟨t, ht, hdt, hlt⟩
  have hfin : ∀ n, ediam (t n) ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam n)
  -- centers and radii
  set ε₁ : ℝ≥0 := min 1 ε'.toNNReal with hε₁
  have hε₁0 : 0 < ε₁ := lt_min one_pos (ENNReal.toNNReal_pos hε'0 hε'top)
  set η : ℕ → ℝ≥0 := fun n => ε₁ * (1 / 2) ^ (n + 1) with hη
  have hη0 : ∀ n, 0 < η n := fun n => mul_pos hε₁0 (pow_pos (by norm_num) _)
  have hη1 : ∀ n, η n ≤ 1 := fun n =>
    mul_le_one' (min_le_left _ _) (pow_le_one₀ (by positivity) (by norm_num))
  set D : ℕ → ℝ≥0 := fun n => (ediam (t n)).toNNReal with hD
  set x : ℕ → Euc d := fun n => if hn : (t n).Nonempty then hn.some else 0 with hx
  set r : ℕ → ℝ≥0 := fun n => 3 * D n + η n with hr
  have hrpos : ∀ n, 0 < r n := fun n => add_pos_of_nonneg_of_pos (by positivity) (hη0 n)
  refine ⟨x, fun n => (r n : ℝ), fun n => NNReal.coe_pos.2 (hrpos n), ?_, ?_⟩
  · -- the cover
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hy)
    have hne : (t n).Nonempty := ⟨y, hn⟩
    have hxn : x n ∈ t n := by
      simp only [hx, hne, dite_true]
      exact hne.some_mem
    refine mem_iUnion.2 ⟨n, mem_ball.2 ?_⟩
    have hdist : dist y (x n) ≤ (D n : ℝ) :=
      (Metric.dist_le_diam_of_mem' (hfin n) hn hxn).trans_eq rfl
    have hηn : (0 : ℝ) < η n := NNReal.coe_pos.2 (hη0 n)
    have hDn : (0 : ℝ) ≤ D n := NNReal.coe_nonneg _
    simp only [hr, NNReal.coe_add, NNReal.coe_mul]
    push_cast
    linarith
  · -- the sum
    have hterm : ∀ n, volume (ball (x n) (r n : ℝ)) / ENNReal.ofReal (r n : ℝ) =
        omega d * ((r n : ℝ≥0∞) ^ m) := by
      intro n
      rw [volume_ball_div_ofReal hd (x n) (NNReal.coe_pos.2 (hrpos n)), ENNReal.ofReal_coe_nnreal]
    have hrpow : ∀ n, (r n : ℝ≥0∞) ^ m ≤
        2 ^ (m - 1) * (3 ^ m * (⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ)) + ε₁ * (1 / 2) ^ (n + 1)) := by
      intro n
      have h1 : r n ^ m ≤ 2 ^ (m - 1) * ((3 * D n) ^ m + η n ^ m) := add_pow_le (by positivity) (by positivity) m
      have h2 : η n ^ m ≤ η n := pow_le_of_le_one (by positivity) (hη1 n) hm0
      have h3 : ((D n : ℝ≥0∞)) ^ m = ⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ) := by
        by_cases hne : (t n).Nonempty
        · rw [iSup_pos hne, ENNReal.rpow_natCast, hD, ENNReal.coe_toNNReal (hfin n)]
        · rw [iSup_neg hne]
          have : t n = ∅ := not_nonempty_iff_eq_empty.1 hne
          simp [hD, this, hm0]
      calc (r n : ℝ≥0∞) ^ m = ((r n ^ m : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
        _ ≤ ((2 ^ (m - 1) * ((3 * D n) ^ m + η n) : ℝ≥0) : ℝ≥0∞) := by
          have h4 : r n ^ m ≤ 2 ^ (m - 1) * ((3 * D n) ^ m + η n) := h1.trans (by gcongr)
          exact_mod_cast h4
        _ = 2 ^ (m - 1) * (3 ^ m * (D n : ℝ≥0∞) ^ m + ε₁ * (1 / 2) ^ (n + 1)) := by
          push_cast [hη, mul_pow]
          ring
        _ = _ := by rw [h3]
    have hgeo : ∑' n : ℕ, ((1 : ℝ≥0∞) / 2) ^ (n + 1) = 1 := by
      simp_rw [pow_succ]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      rw [one_div, ENNReal.one_sub_inv_two, inv_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    have hε₁le : (ε₁ : ℝ≥0∞) ≤ ε' := by
      calc (ε₁ : ℝ≥0∞) ≤ (ε'.toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.2 (min_le_right _ _)
        _ = ε' := ENNReal.coe_toNNReal hε'top
    calc ∑' n, volume (ball (x n) (r n : ℝ)) / ENNReal.ofReal (r n : ℝ)
        = omega d * ∑' n, (r n : ℝ≥0∞) ^ m := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr hterm
      _ ≤ omega d * ∑' n, 2 ^ (m - 1) *
            (3 ^ m * (⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ)) + ε₁ * (1 / 2) ^ (n + 1)) := by
          gcongr with n
          exact hrpow n
      _ = omega d * (2 ^ (m - 1) * (3 ^ m * ∑' n, (⨆ _ : (t n).Nonempty, ediam (t n) ^ ((m : ℕ) : ℝ)) +
            ε₁ * ∑' n : ℕ, ((1 : ℝ≥0∞) / 2) ^ (n + 1))) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ omega d * (2 ^ (m - 1) * (3 ^ m * ε' + ε')) := by
          rw [hgeo, mul_one]
          gcongr
      _ = K * ε' := by rw [hK]; ring
      _ = ENNReal.ofReal ε := by
          rw [hε', ENNReal.mul_div_cancel hK0 hKtop]

/-- **Remark 1.2, second sentence**: the ball form of condition 2 is exactly `H^{d-1}(S) = 0`. -/
theorem ballCoverCondition_iff (hd : 2 ≤ d) (S : Set (Euc d)) :
    BallCoverCondition S ↔ μH[((d - 1 : ℕ) : ℝ)] S = 0 :=
  ⟨hausdorffMeasure_eq_zero_of_ballCoverCondition hd, ballCoverCondition_of_hausdorffMeasure_eq_zero hd⟩

end ParameterizedWalk.Revised
