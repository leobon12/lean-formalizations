import ChargeContinuity.SkelB

/-!
# `StD1`, part 1: chains of links for one metric (deterministic)

* `Lk`: the links of `StB5` for one parameter. `rd A k = A(k+1)²2^{-k}`, so `nr A k x = B̄(x, rd A k)`.
* `sh k = 3⌈log₂(k+2)⌉`: the links start at the depth `k + sh k`, so that all their balls have radius `≤ 2^{-k}` (`rd_shift`), while `2^{sh k} ≤ 8(k+2)³`.
* `tail_le`: from a representative to the point, if the costs of the links decay like `Me^{-ηj}`.
* `chain_le`: along finitely many points at one level.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D1

variable {d : ℕ}

/-! ### Radii -/

/-- the radius of `nr A k x` -/
def rd (A : ℝ) (k : ℕ) : ℝ := A * (k + 1) ^ 2 * msh k

theorem msh_succ (k : ℕ) : msh (k + 1) = msh k / 2 := by rw [msh, msh, pow_succ]; ring
theorem msh_add (k l : ℕ) : msh (k + l) = msh k * msh l := pow_add _ _ _
theorem msh_mul_pow (k : ℕ) : msh k * 2 ^ k = 1 := by rw [msh, ← mul_pow]; norm_num

theorem rd_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : 0 ≤ rd A k := by have := msh_pos k; unfold rd; positivity

theorem rd_succ_le {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : 2 ≤ k) : rd A (k + 1) ≤ rd A k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := msh_pos k
  have h2 : ((k : ℝ) + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hA h1.le)
  rw [rd, rd, msh_succ]; push_cast; nlinarith

theorem rd_anti {A : ℝ} (hA : 0 ≤ A) {k j : ℕ} (hk : 2 ≤ k) (hj : k ≤ j) : rd A j ≤ rd A k := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (rd_succ_le hA (hk.trans hj)).trans ih

/-- the shift of the depth at which the links start -/
def sh (k : ℕ) : ℕ := 3 * Nat.clog 2 (k + 2)

theorem pow_sh_ge (k : ℕ) : ((k : ℝ) + 2) ^ 3 ≤ 2 ^ sh k := by
  have h : k + 2 ≤ 2 ^ Nat.clog 2 (k + 2) := Nat.le_pow_clog one_lt_two _
  have h' : (k : ℝ) + 2 ≤ 2 ^ Nat.clog 2 (k + 2) := by exact_mod_cast h
  rw [sh, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h' 3

theorem pow_sh_le (k : ℕ) : (2 : ℝ) ^ sh k ≤ 8 * (k + 2) ^ 3 := by
  have h0 : 0 < Nat.clog 2 (k + 2) := Nat.clog_pos one_lt_two (by omega)
  have h : 2 ^ (Nat.clog 2 (k + 2)).pred < k + 2 := Nat.pow_pred_clog_lt_self one_lt_two (by omega)
  have h1 : 2 ^ Nat.clog 2 (k + 2) ≤ 2 * (k + 2) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hn] at h ⊢; rw [Nat.pred_succ] at h; rw [pow_succ]; omega
  have h' : (2 : ℝ) ^ Nat.clog 2 (k + 2) ≤ 2 * (k + 2) := by exact_mod_cast h1
  rw [sh, mul_comm, pow_mul]
  calc _ ≤ (2 * ((k : ℝ) + 2)) ^ 3 := pow_le_pow_left₀ (by positivity) h' 3
    _ = _ := by ring

theorem sh_le (k : ℕ) : sh k ≤ 3 * (k + 2) := Nat.mul_le_mul_left 3 (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

theorem sh_le_log (k : ℕ) : (sh k : ℝ) ≤ 12 * Real.log (k + 2) := by
  have h1 := Real.log_le_log (by positivity) (pow_sh_le k)
  have hl := Real.log_two_gt_d9
  have h2 : Real.log 2 ≤ Real.log (k + 2) := Real.log_le_log two_pos (by have := k.cast_nonneg (α := ℝ); linarith)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  have h3 : (0 : ℝ) ≤ sh k := Nat.cast_nonneg _
  nlinarith

/-- at the shifted depth the balls of the links have radius `≤ 2^{-k}` -/
theorem rd_shift {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : 16 * A ≤ k + 2) : rd A (k + sh k) ≤ msh k := by
  have h1 := pow_sh_ge k
  have h2 : (sh k : ℝ) ≤ 3 * (k + 2) := by exact_mod_cast sh_le k
  have h3 := msh_pos k
  have h4 : msh (sh k) * 2 ^ sh k = 1 := msh_mul_pow _
  have h5 := msh_pos (sh k)
  have h6 : ((k + sh k : ℕ) : ℝ) + 1 ≤ 4 * (k + 2) := by push_cast; linarith
  have h7 : A * (((k + sh k : ℕ) : ℝ) + 1) ^ 2 ≤ 2 ^ sh k := by
    calc _ ≤ A * (4 * ((k : ℝ) + 2)) ^ 2 := by gcongr
      _ = 16 * A * (k + 2) ^ 2 := by ring
      _ ≤ (k + 2) * (k + 2) ^ 2 := by gcongr
      _ ≤ _ := by rw [← pow_succ']; exact h1
  calc rd A (k + sh k) = msh k * (A * (((k + sh k : ℕ) : ℝ) + 1) ^ 2 * msh (sh k)) := by rw [rd, msh_add]; ring
    _ ≤ msh k * (2 ^ sh k * msh (sh k)) := by gcongr
    _ = msh k := by rw [mul_comm (2 ^ _), h4, mul_one]

/-! ### Links for one parameter -/

/-- `Linked` for one metric -/
structure Lk (E : ExtMetric (Space d)) (Rep : ℕ → Set (Space d)) (A Λ c : ℝ) (k : ℕ) (x : Space d) : Prop where
  rep : ∃ v ∈ Rep k, v ∈ nr A k x
  join : ∀ y ∈ nr A k x, ∀ v ∈ Rep k, ∀ w ∈ Rep k, v ∈ nr A k x → w ∈ nr A k y → intDist E (nr Λ k x) v w ≤ ENNReal.ofReal c
  link : ∀ v ∈ Rep k, ∀ w ∈ Rep (k + 1), v ∈ nr A k x → w ∈ nr A (k + 1) x → intDist E (nr Λ k x) v w ≤ ENNReal.ofReal c

theorem Lk.of_linked {E : ℝ → ExtMetric (Space d)} {t : ℝ} {Rep : ℕ → Set (Space d)} {A Λ : ℝ} {c : ℝ → ℝ} {k : ℕ} {x : Space d} (h : Linked E {t} Rep A Λ c k x) {c' : ℝ} (hc : c t ≤ c') : Lk (E t) Rep A Λ c' k x :=
  ⟨h.rep, fun y hy v hv w hw h1 h2 => (h.join y hy v hv w hw h1 h2 t rfl).trans (ENNReal.ofReal_le_ofReal hc),
    fun v hv w hw h1 h2 => (h.link v hv w hw h1 h2 t rfl).trans (ENNReal.ofReal_le_ofReal hc)⟩

variable {E : ExtMetric (Space d)} {Rep : ℕ → Set (Space d)} {A Λ : ℝ} {U : Set (Space d)} {x v w : Space d}

theorem inv_one_sub_exp {η : ℝ} (hη : 0 < η) : (1 - Real.exp (-η))⁻¹ ≤ 1 + 1 / η := by
  have h1 := Real.add_one_le_exp η
  have h2 : Real.exp (-η) ≤ (η + 1)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h1
  have h3 : 1 + 1 / η = (1 - (η + 1)⁻¹)⁻¹ := by
    have h4 : 1 - (η + 1)⁻¹ = η / (η + 1) := by field_simp; ring
    rw [h4, inv_div, add_div, div_self hη.ne']
  rw [h3]
  refine inv_anti₀ ?_ (by linarith)
  have : (η + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

/-- **From a representative to the point**, costs `≤ Me^{-ηj}` at the levels `j ≥ k`. -/
theorem tail_le (hE : Tkt.Reg E) {c : ℕ → ℝ} {k : ℕ} {M η : ℝ} (hL : ∀ j, k ≤ j → Lk E Rep A Λ (c j) j x) (hU : ∀ j, k ≤ j → nr Λ j x ⊆ U) (hx : x ∈ U)
    (hM : 0 ≤ M) (hη : 0 < η) (hc : ∀ j : ℕ, k ≤ j → c j ≤ M * Real.exp (-(η * j))) (hv : v ∈ Rep k) (hv' : v ∈ nr A k x) :
    intDist E U v x ≤ ENNReal.ofReal (M * (1 + 1 / η) * Real.exp (-(η * k))) := by
  choose q hq hq' using fun j : ℕ => (hL (k + j) (Nat.le_add_right _ _)).rep
  let p : ℕ → Space d := fun j => if j = 0 then v else q j
  have hp : ∀ j, p j ∈ Rep (k + j) ∧ p j ∈ nr A (k + j) x := fun j => by
    by_cases h : j = 0
    · subst h; simpa [p] using ⟨hv, hv'⟩
    · simpa only [p, ite_eq_right h] using ⟨hq j, hq' j⟩
  have hlim : Tendsto p atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => (hp j).2) ?_
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (2 : ℝ)⁻¹) (by norm_num [abs_of_pos])).comp (tendsto_add_atTop_nat (k + 1))
    have h2 := h.const_mul (2 * A)
    rw [mul_zero] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp, msh]
    rw [show j + (k + 1) = (k + j) + 1 by ring, pow_succ (2 : ℝ)⁻¹]; push_cast; ring
  have hq0 : 0 ≤ Real.exp (-η) := (Real.exp_pos _).le
  have hq1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hsum : HasSum (fun j : ℕ => M * Real.exp (-(η * k)) * Real.exp (-η) ^ j) (M * Real.exp (-(η * k)) * (1 - Real.exp (-η))⁻¹) := (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have h := A7.intDist_le_tsum (S := U) hE hx hlim
  calc intDist E U v x ≤ _ := h
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (M * Real.exp (-(η * k)) * Real.exp (-η) ^ j) := ENNReal.tsum_le_tsum fun j => by
        refine (Tkt.intDist_anti (hU _ (Nat.le_add_right k j)) _ _).trans
          (((hL (k + j) (Nat.le_add_right _ _)).link _ (hp j).1 _ (hp (j + 1)).1 (hp j).2 (hp (j + 1)).2).trans (ENNReal.ofReal_le_ofReal ((hc _ (Nat.le_add_right _ _)).trans (le_of_eq ?_))))
        rw [mul_assoc M, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
    _ = ENNReal.ofReal (M * Real.exp (-(η * k)) * (1 - Real.exp (-η))⁻¹) := by rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ M * Real.exp (-(η * k)) * (1 + 1 / η) := by gcongr; exact inv_one_sub_exp hη
          _ = _ := by ring

/-- **Along finitely many points at one level.** -/
theorem chain_le (hA : 0 ≤ A) {k n : ℕ} {z : ℕ → Space d} {c : ℝ} (hc : 0 ≤ c) (hL : ∀ i ≤ n, Lk E Rep A Λ c k (z i)) (hU : ∀ i ≤ n, nr Λ k (z i) ⊆ U) (hs : ∀ i < n, ‖z (i + 1) - z i‖ ≤ rd A k)
    (hv : v ∈ Rep k) (hv' : v ∈ nr A k (z 0)) (hw : w ∈ Rep k) (hw' : w ∈ nr A k (z n)) : intDist E U v w ≤ ENNReal.ofReal ((n + 1) * c) := by
  have key : ∀ i : ℕ, i ≤ n → ∀ w ∈ Rep k, w ∈ nr A k (z i) → intDist E U v w ≤ ENNReal.ofReal ((i + 1) * c) := by
    intro i
    induction i with
    | zero =>
      intro h0 w hw hw'
      rw [Nat.cast_zero, zero_add, one_mul]
      exact (Tkt.intDist_anti (hU 0 h0) _ _).trans ((hL 0 h0).join _ (Metric.mem_closedBall_self (rd_nonneg hA k)) v hv w hw hv' hw')
    | succ i ih =>
      intro hi w hw hw'
      have hi' : i ≤ n := by omega
      obtain ⟨u, hu, hu'⟩ := (hL i hi').rep
      refine (Tkt.intDist_triangle v u w).trans ((add_le_add (ih hi' u hu hu') ((Tkt.intDist_anti (hU i hi') _ _).trans ((hL i hi').join _ ?_ u hu w hw hu' hw'))).trans (le_of_eq ?_))
      · rw [nr, Metric.mem_closedBall, dist_eq_norm]; exact hs i (by omega)
      · rw [← ENNReal.ofReal_add (by positivity) hc]; congr 1; push_cast; ring
  exact key n le_rfl w hw hw'

end ChargeContinuity.D1
