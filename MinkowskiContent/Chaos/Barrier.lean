import MinkowskiContent.Chaos.Martingale
import ConformalDimension.Chaos.Deficit

/-!
# The global barrier (10.4) (blueprint C.10.4)

Source: [MC] §10, (10.4); blueprint `blueprint/C.md` **C.10.4** (**[CHANGED: from ConformalDimension's uniform deficit
lemma `IsBandField.ae_deficit` instead of the paper's (6.4)]**).

* `barrier P W Q a K` — **`E_a(K)`** `= {Y^a_t(x) > 0 for all x ∈ K, t ≥ 0}`; monotone in `a` and antitone in `K`
  (`barrier_mono`); on it every point of `K` is alive at every time (`mem_alive_of_mem_barrier`).
* **C.10.4** `ae_barrier`: with `c₁ = (Q − √(2d))/2 > 0`, a.s., for every compact `K` there is `C₀ ≥ 0` with
  `Qt − X_t(x) ≥ c₁t − C₀` for all `x ∈ K`, `t ≥ 0`; consequently `E_a(K)` holds for every `a > C₀`, and for every `a`,
  `e^{−2δY^a_t(x)} ≤ e^{2δ(C₀ − a)} e^{−2δc₁t}` on `K`.
* `ae_eventually_mem_barrier`: a.s., for every compact `K`, `E_n(K)` holds for all large integers `n` (one event for
  all compacts); `measure_compl_iUnion_barrier`: `P(⋃_{a∈ℕ} E_a(K)) = 1`, i.e. the complement is `P`-null.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Filtration

namespace MinkowskiContent.Chaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `d > 0` under the standing parameters (`d = γ²/2 + γδ`). -/
theorem IsParam.neZero {γ δ Q : ℝ} (hp : IsParam d γ δ Q) : NeZero d := by
  refine ⟨fun h => ?_⟩
  have h1 := hp.hd
  rw [hp.Q_eq, h, Nat.cast_zero] at h1
  have := hp.γ_pos
  have := hp.δ_pos
  nlinarith

/-- **The barrier event** `E_a(K) = {Y^a_t(x) > 0 for all x ∈ K and t ≥ 0}` (blueprint C §C.0). -/
def barrier (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a : ℝ) (K : Set (Rd d)) : Set Ω :=
  {ω | ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → 0 < height P W Q a t x ω}

theorem mem_alive_of_mem_barrier {Q a : ℝ} {K : Set (Rd d)} {ω : Ω} (hω : ω ∈ barrier P W Q a K) {x : Rd d}
    (hx : x ∈ K) (t : ℝ) : ω ∈ alive P W Q a t x :=
  fun u hu => hω x hx u hu.1

/-- `E_a(K) ⊆ E_{a'}(K')` for `a ≤ a'`, `K' ⊆ K`. -/
theorem barrier_mono {Q a a' : ℝ} {K K' : Set (Rd d)} (haa' : a ≤ a') (hKK' : K' ⊆ K) :
    barrier P W Q a K ⊆ barrier P W Q a' K' := by
  intro ω hω x hx t ht
  have h := hω x (hKK' hx) t ht
  simp only [height] at h ⊢
  linarith

/-- **C.10.4, (10.4)**: with `c₁ = (Q − √(2d))/2`, a.s., for every compact `K` there is `C₀ ≥ 0` such that
`Qt − X_t(x) ≥ c₁ t − C₀` for all `x ∈ K`, `t ≥ 0`; hence `E_a(K)` holds for every `a > C₀`, and for every `a`,
`e^{−2δ Y^a_t(x)} ≤ e^{2δ(C₀ − a)} e^{−2δ c₁ t}` for `x ∈ K`, `t ≥ 0`. -/
theorem ae_barrier (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → (Q - √(2 * d)) / 2 * t - C₀ ≤ Q * t - bandField P W t x ω) ∧
      (∀ a : ℝ, C₀ < a → ω ∈ barrier P W Q a K) ∧
      (∀ a : ℝ, ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → Real.exp (-(2 * δ * height P W Q a t x ω)) ≤
        Real.exp (2 * δ * (C₀ - a)) * Real.exp (-(2 * δ * ((Q - √(2 * d)) / 2) * t))) := by
  have := hp.neZero
  have hc : (Q - √(2 * d)) / 2 < Q - √(2 * d) := by linarith [hp.sqrt_lt]
  filter_upwards [(ConformalDimension.Chaos.isBandField_bandField hW).ae_deficit hW Q] with ω hω K hK
  obtain ⟨C₀, hC₀⟩ := hω K hK _ hc
  have hc1 : 0 ≤ (Q - √(2 * d)) / 2 := by linarith [hp.sqrt_lt]
  by_cases hKe : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hKe
    have h0 : 0 ≤ C₀ := by
      have := hC₀ x₀ hx₀ 0 le_rfl
      rw [ConformalDimension.Chaos.bandField_of_nonpos le_rfl] at this
      linarith
    refine ⟨C₀, h0, hC₀, fun a ha x hx t ht => ?_, fun a x hx t ht => ?_⟩
    · have h := hC₀ x hx t ht
      simp only [height]
      nlinarith
    · have h := hC₀ x hx t ht
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      simp only [height]
      nlinarith [hp.δ_pos]
  · rw [not_nonempty_iff_eq_empty] at hKe
    subst hKe
    exact ⟨0, le_rfl, fun x hx => hx.elim, fun a _ x hx => hx.elim, fun a x hx => hx.elim⟩

/-- A.s., for every compact `K`, `E_n(K)` holds for all large integers `n` (so `P(⋃_{a ∈ ℕ} E_a(K)) = 1`). -/
theorem ae_eventually_mem_barrier (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ᶠ n : ℕ in atTop, ω ∈ barrier P W Q n K := by
  filter_upwards [ae_barrier hW hp] with ω hω K hK
  obtain ⟨C₀, -, -, hbar, -⟩ := hω K hK
  obtain ⟨N, hN⟩ := exists_nat_gt C₀
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hbar n (hN.trans_le (by exact_mod_cast hn))

/-- `P(⋃_{a ∈ ℕ} E_a(K)) = 1` for every compact `K` (the complement is null; no measurability of `E_a(K)` is used). -/
theorem measure_compl_iUnion_barrier (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {K : Set (Rd d)}
    (hK : IsCompact K) : P (⋃ a : ℕ, barrier P W Q a K)ᶜ = 0 := by
  have h : ∀ᵐ ω ∂P, ω ∈ ⋃ a : ℕ, barrier P W Q a K := by
    filter_upwards [ae_eventually_mem_barrier hW hp] with ω hω
    obtain ⟨n, hn⟩ := (hω K hK).exists
    exact mem_iUnion.2 ⟨n, hn⟩
  exact h

end MinkowskiContent.Chaos
