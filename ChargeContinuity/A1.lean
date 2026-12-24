import ChargeContinuity.A1Growth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The scale sequence for the chaining (paper, page 40)

`scales`: for `Ψ ∈ 𝒯` there are `m_0 < m_1 < …` with `Ψ(2^i) ≤ 2^{m_i}` and
`Ψ(2^i) (m_{i+1} + i + log Ψ(2^i)) ≤ 2^{m_i}` for EVERY `i` (large `i` would be enough).
`scales_edge`, `scales_summable`: the two consequences used by the chaining (`S3`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter

namespace ChargeContinuity.A1

/-- One more exponential absorbs a power in the argument and a linear factor outside. -/
theorem tow_absorb (j : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, c * Tow j (C * y ^ C) + c ≤ Tow (j + 1) y := by
  have key : ∀ (j : ℕ) (c : ℝ), 0 < c → ∀ᶠ y : ℝ in atTop, c * Tow j (C * y ^ C) + c ≤ Tow (j + 1) y := by
    intro j
    induction j with
    | zero =>
      intro c hc
      have h1 := (isLittleO_rpow_exp_atTop C).bound (c := 1 / (2 * c * (|C| + 1))) (by positivity)
      filter_upwards [h1, eventually_ge_atTop (2 * c), eventually_ge_atTop (0 : ℝ)] with y hy hyc hy0
      have hp : 0 ≤ y ^ C := Real.rpow_nonneg hy0 _
      rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Real.exp_pos y).le, one_div,
        inv_mul_eq_div, le_div_iff₀ (by positivity)] at hy
      have h2 : c * (C * y ^ C) ≤ Real.exp y / 2 := by
        have h3 : C * y ^ C ≤ (|C| + 1) * y ^ C := by gcongr; linarith [le_abs_self C]
        nlinarith
      rw [tow_succ, tow_zero, tow_zero]
      linarith [Real.add_one_le_exp y]
    | succ j ih =>
      intro c hc
      filter_upwards [ih (max 1 (2 * c)) (by positivity), eventually_ge_atTop (2 * c),
        eventually_ge_atTop (0 : ℝ)] with y hy hyc hy0
      set T := Tow j (C * y ^ C) with hT
      have hbig : 2 * c ≤ Tow (j + 1 + 1) y := hyc.trans (le_tow _ y)
      have hm1 : (1 : ℝ) ≤ max 1 (2 * c) := le_max_left _ _
      have hm2 : 2 * c ≤ max 1 (2 * c) := le_max_right _ _
      have h2 : 2 * c ≤ Real.exp (max 1 (2 * c)) := by linarith [Real.add_one_le_exp (max 1 (2 * c))]
      have h3 : T + max 1 (2 * c) ≤ Tow (j + 1) y ∨ T < 0 := by
        rcases lt_or_ge T 0 with h | h
        · exact Or.inr h
        · left; nlinarith
      rw [tow_succ j (C * y ^ C), ← hT]
      rcases h3 with h3 | h3
      · have h4 : Real.exp T * (2 * c) ≤ Tow (j + 1 + 1) y := by
          rw [tow_succ (j + 1)]
          calc Real.exp T * (2 * c) ≤ Real.exp T * Real.exp (max 1 (2 * c)) := by gcongr
            _ = Real.exp (T + max 1 (2 * c)) := (Real.exp_add _ _).symm
            _ ≤ _ := Real.exp_le_exp.2 h3
        linarith
      · have h4 : Real.exp T ≤ 1 := Real.exp_le_one_iff.2 h3.le
        nlinarith
  exact key j c hc

/-- Every member of `𝒯` is eventually below a pure tower. -/
theorem InT.eventually_le_tow {Φ : ℝ → ℝ} (h : InT Φ) : ∃ n : ℕ, 1 ≤ n ∧ ∀ᶠ x in atTop, Φ x ≤ Tow n x := by
  obtain ⟨j, C, hC, hb⟩ := h.bound
  refine ⟨j + 1, by omega, ?_⟩
  filter_upwards [tow_absorb j C one_pos, eventually_ge_atTop (1 : ℝ)] with x hx h1
  linarith [hb x h1]

/-- A test of the class: the diagonal function `n ↦ E_n(n)` is not bounded by a member of `𝒯`. -/
theorem InT.not_diagonal {Φ : ℝ → ℝ} (h : InT Φ) : ∀ᶠ n : ℕ in atTop, Φ n < Tow n n := by
  obtain ⟨k, _, hk⟩ := h.eventually_le_tow
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hk, eventually_ge_atTop (k + 1)] with n hn hkn
  have h1 : Tow k (n : ℝ) < Tow (k + 1) n := by
    rw [tow_succ]; linarith [Real.add_one_le_exp (Tow k (n : ℝ))]
  exact hn.trans_lt (h1.trans_le (tow_mono_height hkn _))

/-- The inequality at one large scale `x = 2^i`; `M` is the integer of the next scale. -/
theorem scale_step {Ψ : ℝ → ℝ} (h : InT Ψ) : ∃ n : ℕ, ∀ᶠ x : ℝ in atTop, ∀ m M l : ℝ,
    Tow n x ≤ m → M ≤ Tow n (2 * x) + 1 → l ≤ x → Ψ x * (M + l + Real.log (Ψ x)) ≤ 2 ^ m := by
  obtain ⟨n, hn, hle⟩ := h.eventually_le_tow
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨k + 1, ?_⟩
  filter_upwards [hle, tow_absorb k 2 (c := 4) (by norm_num), eventually_ge_atTop (1 : ℝ)]
    with x hx hab h1 m M l hm hM hl
  have ha0 : 0 < Ψ x := h.pos h1
  have hlog : Real.log (Ψ x) ≤ Ψ x := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have hS : 4 * Tow k (2 * x) + 4 ≤ Tow (k + 1) x := by
    refine le_trans ?_ hab
    have : 2 * x ≤ 2 * x ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    linarith [tow_mono k this]
  have hT2 : Tow (k + 1) x ≤ Tow (k + 1) (2 * x) := tow_mono _ (by linarith)
  have hxT : x ≤ Tow (k + 1) x := le_tow _ x
  set T := Tow (k + 1) x
  set U := Tow (k + 1) (2 * x) with hU
  have hU1 : 1 ≤ U := by linarith
  calc Ψ x * (M + l + Real.log (Ψ x)) ≤ Ψ x * (4 * U) :=
        mul_le_mul_of_nonneg_left (by linarith) ha0.le
    _ ≤ U * (4 * U) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = 2 * 2 * (U * U) := by ring
    _ ≤ Real.exp 1 * Real.exp 1 * (U * U) := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        gcongr
    _ = Real.exp (2 * Tow k (2 * x) + 2) := by
        rw [hU, tow_succ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log 2 * m) := by
        refine Real.exp_le_exp.2 ?_
        have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
          linarith
        have h3 : 1 / 2 * m ≤ Real.log 2 * m := mul_le_mul_of_nonneg_right h2 (by linarith)
        linarith
    _ = 2 ^ m := (Real.rpow_def_of_pos (by norm_num) m).symm

/-- **`A1`(b).** The scale sequence, with both inequalities at every `i`. -/
theorem scales {Ψ : ℝ → ℝ} (h : InT Ψ) : ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ i : ℕ,
    Ψ (2 ^ i) ≤ 2 ^ m i ∧
    Ψ (2 ^ i) * ((m (i + 1) : ℝ) + i + Real.log (Ψ (2 ^ i))) ≤ 2 ^ m i := by
  obtain ⟨n, hn⟩ := scale_step h
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually hn)
  have hp : ∀ i : ℕ, (1 : ℝ) ≤ 2 ^ i := fun i => one_le_pow₀ (by norm_num)
  let M : ℕ → ℕ := fun i => ⌈Tow n (2 ^ i)⌉₊
  have hM : StrictMono M := strictMono_nat_of_lt_succ fun i => by
    have h1 := tow_expand n (x := 2 ^ i) (y := 2 ^ (i + 1)) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i))
    have h2 : (2 : ℝ) ^ (i + 1) - 2 ^ i = 2 ^ i := by ring
    have h3 : 0 ≤ Tow n ((2 : ℝ) ^ i) := (zero_le_one.trans (hp i)).trans (le_tow _ _)
    have h4 : (M i : ℝ) < Tow n (2 ^ i) + 1 := Nat.ceil_lt_add_one h3
    have h5 : Tow n (2 ^ (i + 1)) ≤ (M (i + 1) : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (M i : ℝ) < M (i + 1) by linarith [hp i])
  have key : ∀ i : ℕ, Ψ (2 ^ i) * ((M (i + 1 + i₀) : ℝ) + i + Real.log (Ψ (2 ^ i))) ≤ 2 ^ M (i + i₀) := by
    intro i
    have h1 := hi₀ (i + i₀) (by omega) (M (i + i₀)) (M (i + 1 + i₀)) (i + i₀ : ℕ) (Nat.le_ceil _)
      (by
        have h3 : 0 ≤ Tow n ((2 : ℝ) ^ (i + 1 + i₀)) := (zero_le_one.trans (hp _)).trans (le_tow _ _)
        have h4 : (M (i + 1 + i₀) : ℝ) < Tow n (2 ^ (i + 1 + i₀)) + 1 := Nat.ceil_lt_add_one h3
        have h5 : (2 : ℝ) ^ (i + 1 + i₀) = 2 * 2 ^ (i + i₀) := by ring
        rw [h5] at h4; exact h4.le)
      (by exact_mod_cast (Nat.lt_two_pow_self (n := i + i₀)).le)
    rw [Real.rpow_natCast] at h1
    have h2 : Ψ (2 ^ i) ≤ Ψ (2 ^ (i + i₀)) :=
      h.le_of_le (hp i) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h3 : Real.log (Ψ (2 ^ i)) ≤ Real.log (Ψ (2 ^ (i + i₀))) := Real.log_le_log (h.pos (hp i)) h2
    have h4 : 0 ≤ Real.log (Ψ (2 ^ i)) := Real.log_nonneg (h.one_le _ (hp i))
    refine (mul_le_mul h2 ?_ (by positivity) (h.pos (hp _)).le).trans h1
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i₀]
  refine ⟨fun i => M (i + i₀), fun a b hab => hM (by omega), fun i => ⟨?_, key i⟩⟩
  refine le_trans ?_ (key i)
  have h1 : 1 ≤ M (i + 1 + i₀) := by
    have := hM (show i + i₀ < i + 1 + i₀ by omega)
    omega
  have h2 : (1 : ℝ) ≤ M (i + 1 + i₀) := by exact_mod_cast h1
  have h4 : 0 ≤ Real.log (Ψ (2 ^ i)) := Real.log_nonneg (h.one_le _ (hp i))
  exact le_mul_of_one_le_right (h.pos (hp i)).le (by linarith [Nat.cast_nonneg (α := ℝ) i])

/-- One edge of length `0 < δ ≤ 2^{-m_i}`: it is allowed at accuracy `2^{-i}`, and its tail is `≤ e^{-m_{i+1}-i}`. -/
theorem scales_edge {Ψ : ℝ → ℝ} (h : InT Ψ) {m : ℕ → ℕ} {i : ℕ}
    (h1 : Ψ (2 ^ i) ≤ 2 ^ m i)
    (h2 : Ψ (2 ^ i) * ((m (i + 1) : ℝ) + i + Real.log (Ψ (2 ^ i))) ≤ 2 ^ m i)
    {δ : ℝ} (hδ : 0 < δ) (hδm : δ ≤ (2 ^ m i)⁻¹) :
    δ ≤ 1 / Ψ (2 ^ i) ∧
    Ψ (2 ^ i) * Real.exp (-(1 / (Ψ (2 ^ i) * δ))) ≤ Real.exp (-((m (i + 1) : ℝ) + i)) := by
  have ha : 0 < Ψ (2 ^ i) := h.pos (one_le_pow₀ (by norm_num))
  constructor
  · rw [one_div]; exact hδm.trans (inv_anti₀ ha h1)
  · have h3 : (2 : ℝ) ^ m i ≤ 1 / δ := by
      rw [one_div]; exact (le_inv_comm₀ hδ (by positivity)).1 hδm
    have h4 : (m (i + 1) : ℝ) + i + Real.log (Ψ (2 ^ i)) ≤ 1 / (Ψ (2 ^ i) * δ) := by
      rw [one_div, mul_inv, ← one_div δ, inv_mul_eq_div, le_div_iff₀ ha]
      linarith
    calc Ψ (2 ^ i) * Real.exp (-(1 / (Ψ (2 ^ i) * δ)))
        = Real.exp (Real.log (Ψ (2 ^ i)) + -(1 / (Ψ (2 ^ i) * δ))) := by
          rw [Real.exp_add, Real.exp_log ha]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The union bound over `C 2^{m_{i+1}}` edges is summable. -/
theorem scales_summable (m : ℕ → ℕ) (C : ℝ) :
    Summable fun i : ℕ => C * 2 ^ m (i + 1) * Real.exp (-((m (i + 1) : ℝ) + i)) := by
  have h1 : Summable fun i : ℕ => |C| * Real.exp (-1) ^ i :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)).mul_left _
  refine Summable.of_norm_bounded h1 fun i => ?_
  have h2 : (2 : ℝ) ^ m (i + 1) ≤ Real.exp (m (i + 1)) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  calc (2 : ℝ) ^ m (i + 1) * Real.exp (-((m (i + 1) : ℝ) + i))
      ≤ Real.exp (m (i + 1)) * Real.exp (-((m (i + 1) : ℝ) + i)) := by gcongr
    _ = Real.exp (-1) ^ i := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring

end ChargeContinuity.A1
