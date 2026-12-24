import ChargeContinuity.SkelDDef
import ChargeContinuity.B5Tail

/-!
# `StD2`, part 1: thresholds, and one event for all accuracies and all depths

* `thr`: `M (1 + log(k+2)) ≤ εk` for `k ≥ Φ(1/ε)`.
* `unif`: a property `A ε k`, monotone in `ε`, which fails with probability `≤ C exp(Ck - cε²k²/log(k+2))` for `k ≥ Φ(1/ε)`, holds off probability `C'e^{-N}` for all `ε ∈ (0,1]` and all `k ≥ N + Φ'(1/ε)` at once. `C'`, `Φ'` depend on `c, C, Φ` only.
* `depth`: the depth `m = 4p + 2 ≈ 4 log₂(k+2)` below `k` at which the links run.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)

namespace ChargeContinuity.D2

theorem log_nn (k : ℕ) : 1 / 2 ≤ Real.log ((k : ℝ) + 2) := B5.half_le_log k

theorem thr {M : ℝ} (hM : 0 ≤ M) : ∃ Φ : ℝ → ℝ, InT Φ ∧ ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → Φ (1 / ε) ≤ k → M * (1 + Real.log (k + 2)) ≤ ε * k := by
  refine ⟨fun x => ((2 * M + 2) * x) ^ 2, (InT.id.const_mul (by linarith)).pow 2, fun ε k h0 h1 hk => ?_⟩
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  set w := √((k : ℝ) + 2) with hw
  have hw2 : w ^ 2 = k + 2 := Real.sq_sqrt (by linarith)
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hlog : 1 + Real.log (k + 2) ≤ 2 * w := by
    rw [← hw2, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hw0]
  have h2 : (2 * M + 2) * (1 / ε) ≤ w := by
    refine le_of_sq_le_sq ?_ hw0.le
    rw [hw2]; linarith
  have h3 : 2 * M + 2 ≤ ε * w := by
    have := mul_le_mul_of_nonneg_left h2 h0.le
    rwa [show ε * ((2 * M + 2) * (1 / ε)) = 2 * M + 2 by field_simp] at this
  have h4 : 1 ≤ w := by nlinarith
  calc M * (1 + Real.log (k + 2)) ≤ M * (2 * w) := by gcongr
    _ ≤ ε * k := by
      have h5 : (2 * M + 2) * w ≤ ε * w * w := by gcongr
      have h6 : (k : ℝ) = w * w - 2 := by nlinarith
      rw [h6]; nlinarith

theorem unif {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {Φ : ℝ → ℝ} (hΦ : InT Φ) : ∃ (C' : ℝ) (Φ' : ℝ → ℝ), 0 < C' ∧ InT Φ' ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (A : ℝ → ℕ → Ω → Prop), (∀ ε ε' k ω, 0 < ε → ε ≤ ε' → A ε k ω → A ε' k ω) →
      (∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → Φ (1 / ε) ≤ k → Off P (C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2))) (A ε k)) →
      ∀ N : ℝ, 0 ≤ N → Off P (C' * Real.exp (-N)) fun ω => ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℕ, N + Φ' (1 / ε) ≤ k → A ε k ω := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := thr (M := (C + 3) / c) (by positivity)
  set q : ℝ := Real.exp (-1)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hs1 : Summable fun n : ℕ => q ^ n := summable_geometric_of_lt_one hq0.le hq1
  have hs2 : Summable fun p : ℕ × ℕ => q ^ p.1 * q ^ p.2 := hs1.mul_of_nonneg hs1 (fun _ => by positivity) fun _ => by positivity
  let Ξ : ℝ → ℝ := fun x => Φ x + (Ψ (x ^ 2) + x)
  have hΞ : InT Ξ := hΦ.add ((hΨ.comp (InT.id.pow 2)).add InT.id)
  refine ⟨C * (∑' p : ℕ × ℕ, q ^ p.1 * q ^ p.2) + 1, fun x => Ξ (2 * x), by positivity, hΞ.comp (InT.id.const_mul (by norm_num)), fun {Ω _ P} A hmono hA N hN => ?_⟩
  -- the accuracies `1/(n+1)`
  let B : ℕ × ℕ → Ω → Prop := fun p ω => N + Ξ (p.1 + 1) ≤ p.2 → A (1 / ((p.1 : ℝ) + 1)) p.2 ω
  have hB : ∀ p, Off P (C * Real.exp (-N) * (q ^ p.1 * q ^ p.2)) (B p) := fun ⟨n, k⟩ => by
    by_cases h : N + Ξ (n + 1) ≤ k
    swap
    · have e : {ω | ¬ B (n, k) ω} = ∅ := eq_empty_of_forall_notMem fun ω hω => hω fun h' => absurd h' h
      rw [Off, e, measure_empty]; exact zero_le
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have hx : (1 : ℝ) ≤ n + 1 := by linarith
    set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by linarith)]; exact hx
    have hεi : 1 / ε = n + 1 := by rw [hε, one_div_one_div]
    have h1 := hΦ.pos hx
    have h2 := hΨ.pos (one_le_pow₀ hx (n := 2))
    have h3 : N + (Φ (n + 1) + (Ψ ((n + 1) ^ 2) + (n + 1))) ≤ k := h
    refine ((hA ε k hε0 hε1 (by rw [hεi]; linarith)).mono fun ω hω _ => hω).le ?_
    have h4 := hΨ' (ε ^ 2) k (by positivity) (pow_le_one₀ hε0.le hε1) (by rw [← one_div_pow, hεi]; linarith)
    have hl : 0 < Real.log ((k : ℝ) + 2) := by linarith [log_nn k]
    have h5 : (C + 3) * k ≤ c * ε ^ 2 * k ^ 2 / Real.log (k + 2) := by
      rw [le_div_iff₀ hl]
      have h6 : (C + 3) * Real.log (k + 2) ≤ c * (ε ^ 2 * k) := by
        calc (C + 3) * Real.log (k + 2) ≤ (C + 3) * (1 + Real.log (k + 2)) := by gcongr; linarith
          _ = c * ((C + 3) / c * (1 + Real.log (k + 2))) := by field_simp
          _ ≤ _ := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right h6 hk0]
    have e1 : ∀ m : ℕ, q ^ m = Real.exp (-m) := fun m => by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e1, e1, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    simp only
    linarith
  have hall := Off.all hB (fun p => by positivity) (hs2.mul_left _)
  rw [tsum_mul_left] at hall
  refine (hall.mono fun ω hω ε h0 h1 k hk => ?_).le ?_
  · set n := ⌊1 / ε⌋₊
    have hx : 1 ≤ 1 / ε := (one_le_div h0).2 h1
    have hn : (n : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    have hn' : 1 / ε < n + 1 := Nat.lt_floor_add_one _
    refine hmono _ _ k ω (by positivity) ?_ (hω (n, k) (le_trans ?_ hk))
    · rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hn'.le h0.le
      rwa [mul_one_div_cancel h0.ne'] at this
    · have := hΞ.le_of_le (x := (n : ℝ) + 1) (y := 2 * (1 / ε)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
      linarith
  · have := Real.exp_pos (-N); nlinarith

/-! ### The depth of the links -/

/-- `p(k) = ⌊log₂(k+2)⌋ + 1` -/
def pp (k : ℕ) : ℕ := Nat.log 2 (k + 2) + 1

theorem lt_pp (k : ℕ) : (k : ℝ) + 2 ≤ 2 ^ pp k := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (k + 2)).le

theorem pp_log (k : ℕ) : 4 * (pp k : ℝ) + 2 ≤ 20 * Real.log (k + 2) := by
  have h1 : ((k : ℝ) + 2) ≥ 2 ^ (Nat.log 2 (k + 2)) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (Nat.log 2 (k + 2) : ℝ) * Real.log 2 ≤ Real.log (k + 2) := by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
  have h3 := Real.log_two_gt_d9
  have h4 : Real.log 2 ≤ Real.log (k + 2) := Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h5 := Nat.cast_nonneg (α := ℝ) (Nat.log 2 (k + 2))
  rw [pp]; push_cast; nlinarith

/-- the balls of the links at the depth `k + 4p + 2` are small in the ball of radius `2^{-k}` -/
theorem depth_rad {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (hk : 144 * B ≤ k) : B * ((k + (4 * pp k + 2) : ℕ) + 1 : ℝ) ^ 2 * msh (k + (4 * pp k + 2)) ≤ msh k / 16 := by
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have h1 : (pp k : ℝ) ≤ k + 2 := by
    have : pp k ≤ k + 2 := Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
    exact_mod_cast this
  have h2 := lt_pp k
  have e : msh (k + (4 * pp k + 2)) = msh k / (4 * (2 ^ pp k) ^ 4) := by
    rw [msh, msh, pow_add, pow_add, pow_mul']; simp only [inv_pow]; field_simp; norm_num
  rw [e]
  have h3 : ((k + (4 * pp k + 2) : ℕ) + 1 : ℝ) ^ 2 ≤ 36 * (k + 2) ^ 2 := by
    push_cast
    calc _ ≤ (6 * ((k : ℝ) + 2)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h4 : ((k : ℝ) + 2) ^ 4 ≤ (2 ^ pp k) ^ 4 := by gcongr
  have h5 := msh_pos k
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  have h6 : B * 36 * 16 ≤ 4 * ((k : ℝ) + 2) ^ 2 := by nlinarith
  calc B * ((k + (4 * pp k + 2) : ℕ) + 1 : ℝ) ^ 2 * msh k * 16 ≤ B * (36 * (k + 2) ^ 2) * msh k * 16 := by gcongr
    _ = (B * 36 * 16) * ((k + 2) ^ 2 * msh k) := by ring
    _ ≤ (4 * ((k : ℝ) + 2) ^ 2) * ((k + 2) ^ 2 * msh k) := by gcongr
    _ = msh k * (4 * (k + 2) ^ 4) := by ring
    _ ≤ _ := by gcongr

/-- the number of steps of the chain -/
theorem two_pow_le (p : ℕ) : 6 * (2 : ℝ) ^ (4 * p) ≤ Real.exp (4 * p + 2) := by
  have h1 : (2 : ℝ) ^ (4 * p) ≤ Real.exp (4 * p) := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (2 : ℝ) ^ (4 * p) ≤ Real.exp 1 ^ (4 * p) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : (6 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  rw [Real.exp_add, mul_comm]; gcongr

end ChargeContinuity.D2
