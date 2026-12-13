import CriticalCase.CD.Deficit.Tilt
import CriticalCase.Chaos.GridPlug
import ConformalDimension.Chaos.Deficit

/-!
# Packet SUM: Lemma 6.1 at `Q = γ_c = √(2d)` ((6.4), cell-chain form) (CD l. 890–949; blueprint `CD-C.md` §3.6)

Notation: `H_t(x) = bandField P W t x`, `γ = √(2d)`, `V_t(x) = γ t − H_t(x)` (`Deficit.defV`).

* `Deficit.cellSup P W η C₀ x k ω`: the cell-column supremum
  `sup_{t ∈ [k, k+1]} sup_{‖y − x‖ ≤ C₀ e^{−k}} e^{−η V_t(y)}` (in `ℝ≥0∞`).
* Per column, two bounds:
  - `Deficit.cellSup_le_of_grid`: from CH-GRID's real-time deficit growth `V_t(y) ≥ a₀ log t` on a compact set,
    `cellSup ≤ k^{−η a₀}` (used for the few visits);
  - `Deficit.cellSup_le_of_osc`: from OSC's column oscillation at the nearest scale-`k` grid point (`ε = 1/2`), a
    non-visit `V_k(x) > B log N` (`N ≤ k ≤ 2N`) gives `cellSup ≤ e^{η(2c+1)} N^{−ηB/3}`.
* `Deficit.block_sum_le`: the block `[N, 2N]`: at most `(log N)⁴` visits (VIS) of size `≤ N^{−p}`, at most `N + 1`
  non-visits of size `≤ E N^{−(1+q)}`, total `≤ (1 + 2E) N^{−q}`.
* `Deficit.tsum_le_tsum_blocks`, `Deficit.tsum_ofReal_block_eq`: summation over the dyadic blocks `[m 2^j, m 2^{j+1}]`.
* **Headline (conditional on OSC and VIS, plan rule D-6)** `Deficit.ae_tsum_cellDeficit_le_of`.
* Node theorems (conditional): `Deficit.ae_tsum_exp_defV_le_of` (`cd.lem.6.1#discrete`),
  `Deficit.ae_integral_exp_defV_le_of` (`cd.lem.6.1#integral-version`), `Deficit.lemma61_of` (`cd.lem.6.1`).

CH-GRID enters through its landed unconditional headline `CriticalCase.Chaos.ae_eventually_deficit_ge` (stated for
`Ω : Type`, ruling CR17), so the theorems that use it are stated for `Ω : Type`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.CD

open ConformalDimension.Chaos (bandField gridN exists_gridN isBandField_bandField)

variable {d : ℕ}

/-! ### Deterministic summation tools -/

/-- The dyadic blocks `[m 2^j, 2 m 2^j]` cover `[m, ∞)`. -/
theorem Deficit.exists_block {m k : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    ∃ j : ℕ, m * 2 ^ j ≤ k ∧ k ≤ 2 * (m * 2 ^ j) := by
  set q := k / m with hq
  have hq0 : q ≠ 0 := (Nat.div_pos hk hm).ne'
  refine ⟨Nat.log 2 q, ?_, ?_⟩
  · calc m * 2 ^ Nat.log 2 q ≤ m * q := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hq0)
      _ ≤ k := Nat.mul_div_le k m
  · have h1 : q < 2 ^ (Nat.log 2 q).succ := Nat.lt_pow_succ_log_self (by norm_num) q
    have h2 : k < m * (q + 1) := Nat.lt_mul_div_succ k hm
    calc k ≤ m * (q + 1) := h2.le
      _ ≤ m * 2 ^ (Nat.log 2 q).succ := Nat.mul_le_mul_left _ h1
      _ = 2 * (m * 2 ^ Nat.log 2 q) := by rw [pow_succ]; ring

/-- A tail sum is at most the sum of its dyadic block sums. -/
theorem Deficit.tsum_le_tsum_blocks (f : ℕ → ℝ≥0∞) {m : ℕ} (hm : 0 < m) :
    ∑' n : ℕ, f (m + n) ≤ ∑' j : ℕ, ∑ k ∈ Finset.Icc (m * 2 ^ j) (2 * (m * 2 ^ j)), f k := by
  set s : ℕ → Set ℕ := fun j => ↑(Finset.Icc (m * 2 ^ j) (2 * (m * 2 ^ j))) with hs
  have h1 : ∀ n, f (m + n) ≤ ∑' j, (s j).indicator f (m + n) := by
    intro n
    obtain ⟨j, hj1, hj2⟩ := Deficit.exists_block hm (Nat.le_add_right m n)
    calc f (m + n) = (s j).indicator f (m + n) := by
          rw [Set.indicator_of_mem]
          simp only [hs, Finset.coe_Icc, mem_Icc]
          exact ⟨hj1, hj2⟩
      _ ≤ ∑' j, (s j).indicator f (m + n) :=
          ENNReal.le_tsum (f := fun j => (s j).indicator f (m + n)) j
  calc ∑' n, f (m + n) ≤ ∑' n, ∑' j, (s j).indicator f (m + n) := ENNReal.tsum_le_tsum h1
    _ = ∑' j, ∑' n, (s j).indicator f (m + n) := ENNReal.tsum_comm
    _ ≤ ∑' j, ∑' k, (s j).indicator f k := ENNReal.tsum_le_tsum fun j =>
        ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective m) _
    _ = ∑' j, ∑ k ∈ Finset.Icc (m * 2 ^ j) (2 * (m * 2 ^ j)), f k := by
        congr 1; funext j; rw [sum_eq_tsum_indicator]

/-- The geometric sum over the dyadic blocks: `∑_j K (m 2^j)^{−q} = K m^{−q} (1 − 2^{−q})^{−1}`. -/
theorem Deficit.tsum_ofReal_block_eq {K q : ℝ} (hK : 0 ≤ K) (hq : 0 < q) (m : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (K * ((m * 2 ^ j : ℕ) : ℝ) ^ (-q)) =
      ENNReal.ofReal (K * (m : ℝ) ^ (-q) * (1 - (2 : ℝ) ^ (-q))⁻¹) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-q) := by positivity
  have hr1 : (2 : ℝ) ^ (-q) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have e : ∀ j : ℕ, K * ((m * 2 ^ j : ℕ) : ℝ) ^ (-q) = K * (m : ℝ) ^ (-q) * ((2 : ℝ) ^ (-q)) ^ j := by
    intro j
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ)]
    ring
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

/-- `(log N)⁴ N^{−p} ≤ N^{−q}` for all large `N`, when `q < p`. -/
theorem Deficit.eventually_log_pow_mul_rpow_le {p q : ℝ} (hqp : q < p) :
    ∀ᶠ N : ℕ in atTop, Real.log N ^ 4 * (N : ℝ) ^ (-p) ≤ (N : ℝ) ^ (-q) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (sub_pos.2 hqp)).bound one_pos
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h'] with N hN
  obtain ⟨hN, hN1⟩ := hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have e4 : Real.log N ^ (4 : ℝ) = Real.log N ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by rw [e4]; positivity), Real.norm_of_nonneg (by positivity), one_mul, e4] at hN
  calc Real.log N ^ 4 * (N : ℝ) ^ (-p) ≤ (N : ℝ) ^ (p - q) * (N : ℝ) ^ (-p) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = (N : ℝ) ^ (-q) := by rw [← Real.rpow_add hN0]; ring_nf

/-- `K m^{−q} ≤ m^{−θ}` for all large `m`, when `θ < q`. -/
theorem Deficit.eventually_const_mul_rpow_le (K : ℝ) {q θ : ℝ} (hθq : θ < q) :
    ∀ᶠ m : ℕ in atTop, K * (m : ℝ) ^ (-q) ≤ (m : ℝ) ^ (-θ) := by
  have h := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.2 hθq)).eventually_ge_atTop K)
  filter_upwards [h, eventually_ge_atTop 1] with m hm hm1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  calc K * (m : ℝ) ^ (-q) ≤ (m : ℝ) ^ (q - θ) * (m : ℝ) ^ (-q) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = (m : ℝ) ^ (-θ) := by rw [← Real.rpow_add hm0]; ring_nf

/-- **The block bound** (CD l. 945–946, deterministic). On `[N, 2N]`: every term is `≤ k^{−p} ≤ N^{−p}`, at most
`(log N)⁴` terms have `V_k ≤ b`, and every other term is `≤ E N^{−s}` with `s ≥ 1 + q`; if
`(log N)⁴ N^{−p} ≤ N^{−q}`, the block sum is `≤ (1 + 2E) N^{−q}`. -/
theorem Deficit.block_sum_le (f : ℕ → ℝ≥0∞) (V : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) {p q b s E : ℝ}
    (hE : 0 ≤ E) (hs : 1 + q ≤ s) (hp : 0 ≤ p)
    (hA : ∀ k ∈ Finset.Icc N (2 * N), f k ≤ ENNReal.ofReal ((k : ℝ) ^ (-p)))
    (hB : ∀ k ∈ Finset.Icc N (2 * N), b < V k → f k ≤ ENNReal.ofReal (E * (N : ℝ) ^ (-s)))
    (hcard : (((Finset.Icc N (2 * N)).filter fun k => V k ≤ b).card : ℝ) ≤ Real.log N ^ 4)
    (hlog : Real.log N ^ 4 * (N : ℝ) ^ (-p) ≤ (N : ℝ) ^ (-q)) :
    ∑ k ∈ Finset.Icc N (2 * N), f k ≤ ENNReal.ofReal ((1 + 2 * E) * (N : ℝ) ^ (-q)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => V k ≤ b)]
  -- the visits
  have h1 : ∑ k ∈ (Finset.Icc N (2 * N)).filter (fun k => V k ≤ b), f k ≤
      ENNReal.ofReal ((N : ℝ) ^ (-q)) := by
    calc ∑ k ∈ (Finset.Icc N (2 * N)).filter (fun k => V k ≤ b), f k
        ≤ ∑ k ∈ (Finset.Icc N (2 * N)).filter (fun k => V k ≤ b), ENNReal.ofReal ((N : ℝ) ^ (-p)) := by
          refine Finset.sum_le_sum fun k hk => (hA k (Finset.mem_filter.1 hk).1).trans ?_
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hN0 ?_ (by linarith))
          exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
      _ = ENNReal.ofReal ((((Finset.Icc N (2 * N)).filter fun k => V k ≤ b).card : ℝ) *
            (N : ℝ) ^ (-p)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-q)) :=
          ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans hlog)
  -- the non-visits
  have h2 : ∑ k ∈ (Finset.Icc N (2 * N)).filter (fun k => ¬V k ≤ b), f k ≤
      ENNReal.ofReal (2 * E * (N : ℝ) ^ (-q)) := by
    have hcard2 : ((((Finset.Icc N (2 * N)).filter fun k => ¬V k ≤ b).card : ℕ) : ℝ) ≤ N + 1 := by
      have : ((Finset.Icc N (2 * N)).filter fun k => ¬V k ≤ b).card ≤ N + 1 := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hpow : (N : ℝ) ^ (-s) ≤ (N : ℝ) ^ (-(1 + q)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hsplit : (N : ℝ) ^ (-q) = (N : ℝ) * (N : ℝ) ^ (-(1 + q)) := by
      rw [show -q = 1 + -(1 + q) by ring, Real.rpow_add hN0, Real.rpow_one]
    calc ∑ k ∈ (Finset.Icc N (2 * N)).filter (fun k => ¬V k ≤ b), f k
        ≤ ∑ k ∈ (Finset.Icc N (2 * N)).filter (fun k => ¬V k ≤ b), ENNReal.ofReal (E * (N : ℝ) ^ (-s)) :=
          Finset.sum_le_sum fun k hk =>
            hB k (Finset.mem_filter.1 hk).1 (not_le.1 (Finset.mem_filter.1 hk).2)
      _ = ENNReal.ofReal ((((Finset.Icc N (2 * N)).filter fun k => ¬V k ≤ b).card : ℝ) *
            (E * (N : ℝ) ^ (-s))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (2 * E * (N : ℝ) ^ (-q)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hNpow : 0 ≤ (N : ℝ) ^ (-(1 + q)) := by positivity
          calc ((((Finset.Icc N (2 * N)).filter fun k => ¬V k ≤ b).card : ℝ) * (E * (N : ℝ) ^ (-s)))
              ≤ (N + 1) * (E * (N : ℝ) ^ (-(1 + q))) :=
                mul_le_mul hcard2 (mul_le_mul_of_nonneg_left hpow hE) (by positivity) (by positivity)
            _ ≤ 2 * E * (N : ℝ) ^ (-q) := by
                rw [hsplit]; nlinarith [mul_nonneg hE hNpow]
  calc _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-q)) + ENNReal.ofReal (2 * E * (N : ℝ) ^ (-q)) := add_le_add h1 h2
    _ = ENNReal.ofReal ((1 + 2 * E) * (N : ℝ) ^ (-q)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- A compact set lies in some closed ball `B̄(0, R)` with `R ≥ 0`. -/
theorem Deficit.exists_closedBall_of_isCompact {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ closedBall (0 : Rd d) R := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  exact ⟨max r 0, le_max_right r 0, hr.trans (closedBall_subset_closedBall (le_max_left r 0))⟩

/-! ### The cell-column supremum and its two bounds -/

section Column

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The cell-column supremum `sup_{t ∈ [k, k+1]} sup_{‖y − x‖ ≤ C₀ e^{−k}} e^{−η V_t(y)}` (in `ℝ≥0∞`); the summand of
the SUM headline at `k = m + n`. -/
def Deficit.cellSup (P : Measure Ω) (W : WN d → Ω → ℝ) (η C₀ : ℝ) (x : Rd d) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (k : ℝ) (k + 1), ⨆ y ∈ closedBall x (C₀ * Real.exp (-(k : ℝ))),
    ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω))

/-- The SUM headline's summand is `cellSup` at `k = m + n`. -/
theorem Deficit.cellSup_add (P : Measure Ω) (W : WN d → Ω → ℝ) (η C₀ : ℝ) (x : Rd d) (m n : ℕ) (ω : Ω) :
    (⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1), ⨆ y ∈ closedBall x (C₀ * Real.exp (-(m + n : ℕ))),
      ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω))) = Deficit.cellSup P W η C₀ x (m + n) ω := by
  simp only [Deficit.cellSup, Nat.cast_add]

/-- The point itself lies in its own column: `e^{−η V_t(x)} ≤ cellSup` for `t ∈ [k, k+1]`. -/
theorem Deficit.ofReal_le_cellSup {η C₀ : ℝ} (hC₀ : 0 ≤ C₀) (x : Rd d) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) (k + 1)) (ω : Ω) :
    ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t x ω)) ≤ Deficit.cellSup P W η C₀ x k ω :=
  le_iSup₂_of_le (f := fun t (_ : t ∈ Icc (k : ℝ) (k + 1)) => ⨆ y ∈ closedBall x (C₀ * Real.exp (-(k : ℝ))),
      ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω))) t ht
    (le_iSup₂_of_le (f := fun y (_ : y ∈ closedBall x (C₀ * Real.exp (-(k : ℝ)))) =>
      ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω))) x
      (mem_closedBall_self (by positivity)) le_rfl)

/-- **Column bound from the deficit growth (CH-GRID)**: if `V_t(y) ≥ a₀ log t` for `t ≥ T₀` and `‖y‖ ≤ R + C₀`, then for
`k ≥ max(1, T₀)` and `‖x‖ ≤ R`, `cellSup ≤ k^{−η a₀}`. -/
theorem Deficit.cellSup_le_of_grid {R C₀ η a₀ T₀ : ℝ} (hη : 0 < η) (ha₀ : 0 ≤ a₀) (hC₀ : 0 ≤ C₀) {ω : Ω}
    (hT : ∀ t ≥ T₀, ∀ y ∈ closedBall (0 : Rd d) (R + C₀),
      a₀ * Real.log t ≤ Real.sqrt (2 * d) * t - bandField P W t y ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : T₀ ≤ k) {x : Rd d} (hx : x ∈ closedBall (0 : Rd d) R) :
    Deficit.cellSup P W η C₀ x k ω ≤ ENNReal.ofReal ((k : ℝ) ^ (-(η * a₀))) := by
  refine iSup₂_le fun t ht => iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
  have hy' : y ∈ closedBall (0 : Rd d) (R + C₀) := by
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rw [mem_closedBall, dist_eq_norm] at hy
    have he : C₀ * Real.exp (-(k : ℝ)) ≤ C₀ :=
      mul_le_of_le_one_right hC₀ (Real.exp_le_one_iff.2 (by simp))
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ R + C₀ := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkt : (k : ℝ) ≤ t := ht.1
  have h := hT t (hkT.trans hkt) y hy'
  have hlog : Real.log k ≤ Real.log t := Real.log_le_log hk0 hkt
  rw [Real.rpow_def_of_pos hk0]
  apply Real.exp_le_exp.2
  simp only [Deficit.defV]
  have h1 := mul_le_mul_of_nonneg_left h hη.le
  have h2 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hη.le ha₀)
  nlinarith

/-- A point of the closed ball `B̄(0, R)` lies in the box `[−R, R]^d`. -/
private theorem mem_box_of_mem_closedBall {R : ℝ} {x : Rd d} (hx : x ∈ closedBall (0 : Rd d) R) :
    x ∈ HigherDimLFPP.Osc.box 0 R := fun i => by
  have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
  have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  simp only [PiLp.zero_apply, sub_zero]
  exact h2.trans h1

/-- **Column bound at a non-visit (OSC, `ε = 1/2`)** (CD l. 945–946). Let `z` be the nearest scale-`k` grid point of
`x`. If OSC holds at level `k` (buffer `C₀ + 1`, constant `c₀ ≤ c`, `c ≥ 0`), `N ≤ k ≤ 2N`, `N ≥ 1`, `B ≥ 3/2` and
`V_k(x) > B log N`, then every `(t, y)` of the column has `V_t(y) ≥ (B/3) log N − (2c + 1)`, hence
`cellSup ≤ e^{η(2c+1)} N^{−η B/3}`. -/
theorem Deficit.cellSup_le_of_osc [NeZero d] {R C₀ η c₀ c B : ℝ} (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hc₀ : c₀ ≤ c)
    (hc : 0 ≤ c) (hB : 3 / 2 ≤ B)
    {ω : Ω} {k N : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) (hk2 : k ≤ 2 * N)
    (hosc : ∀ z ∈ gridN d R k, ∀ k' : ℕ, k' ≤ k → ∀ t ∈ Icc (k' : ℝ) (k' + 1),
      ∀ y ∈ closedBall z ((C₀ + 1) * Real.exp (-(k : ℝ))),
        |bandField P W t y ω - bandField P W k' z ω| ≤
          1 / 2 * max (Real.log k) (Deficit.defV P W k z ω) + c₀)
    {x : Rd d} (hx : x ∈ closedBall (0 : Rd d) R) (hV : B * Real.log N < Deficit.defV P W k x ω) :
    Deficit.cellSup P W η C₀ x k ω ≤
      ENNReal.ofReal (Real.exp (η * (2 * c + 1)) * (N : ℝ) ^ (-(η * (B / 3)))) := by
  obtain ⟨z, hz, hxz⟩ := exists_gridN (R := R) k (mem_box_of_mem_closedBall hx)
  have hek : 0 < Real.exp (-(k : ℝ)) := Real.exp_pos _
  have hxz' : x ∈ closedBall z ((C₀ + 1) * Real.exp (-(k : ℝ))) := by
    rw [mem_closedBall, dist_eq_norm]
    exact hxz.trans (le_mul_of_one_le_left hek.le (by linarith))
  have h2 := hosc z hz k le_rfl k ⟨le_rfl, by linarith⟩ x hxz'
  refine iSup₂_le fun t ht => iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
  have hyz : y ∈ closedBall z ((C₀ + 1) * Real.exp (-(k : ℝ))) := by
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y - z‖ = ‖(y - x) + (x - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
      _ ≤ (C₀ + 1) * Real.exp (-(k : ℝ)) := by linarith [add_mul C₀ 1 (Real.exp (-(k : ℝ)))]
  have h1 := hosc z hz k le_rfl t ht y hyz
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hk0 : (0 : ℝ) < k := by
    have : (N : ℝ) ≤ k := by exact_mod_cast hNk
    linarith
  have hlogk : Real.log k ≤ 1 + Real.log N := by
    have hk2' : (k : ℝ) ≤ 2 * N := by exact_mod_cast hk2
    calc Real.log k ≤ Real.log (2 * N) := Real.log_le_log hk0 hk2'
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hN0.ne'
      _ ≤ 1 + Real.log N := by linarith [Real.log_two_lt_d9]
  have hγ : 0 ≤ Real.sqrt (2 * d) := Real.sqrt_nonneg _
  have hγt : Real.sqrt (2 * d) * k ≤ Real.sqrt (2 * d) * t := mul_le_mul_of_nonneg_left ht.1 hγ
  have hBl : B / 3 * Real.log N ≤ (B - 1) * Real.log N := mul_le_mul_of_nonneg_right (by linarith) hlogN
  -- the lower deficit bound on the column
  have hVty : B / 3 * Real.log N - (2 * c + 1) ≤ Deficit.defV P W t y ω := by
    set v := Deficit.defV P W k z ω with hv
    have hv' : v = Real.sqrt (2 * d) * k - bandField P W k z ω := rfl
    have hu' : Deficit.defV P W k x ω = Real.sqrt (2 * d) * k - bandField P W k x ω := rfl
    have hw' : Deficit.defV P W t y ω = Real.sqrt (2 * d) * t - bandField P W t y ω := rfl
    have ha1 := abs_le.1 h1
    have ha2 := abs_le.1 h2
    rcases le_total (Real.log k) v with hlv | hlv
    · rw [max_eq_right hlv] at ha1 ha2
      nlinarith
    · rw [max_eq_left hlv] at ha1 ha2
      nlinarith
  rw [show Real.exp (η * (2 * c + 1)) * (N : ℝ) ^ (-(η * (B / 3))) =
      Real.exp (η * (2 * c + 1) + Real.log N * (-(η * (B / 3)))) by
    rw [Real.exp_add, ← Real.rpow_def_of_pos hN0]]
  apply Real.exp_le_exp.2
  nlinarith

end Column

/-! ### The headline, conditional on OSC and VIS (plan rule D-6) -/

section Headline

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

set_option linter.unusedVariables false in
/-- **SUM headline, conditional on OSC and VIS (plan rule D-6)**: Lemma 6.1 at `Q = √(2d)`, (6.4) in cell-chain form
(CD l. 890–897, proof l. 945–949; blueprint `CD-C.md` §3.6). For `R ≥ 0`, `η > 0`, `0 < θ < η/(2√(2d))` and `C₀ > 0`:
almost surely, for all large `m`, every `x ∈ B̄(0, R)` has
`∑_{n ≥ 0} sup_{t ∈ [m+n, m+n+1]} sup_{‖y − x‖ ≤ C₀ e^{−(m+n)}} e^{−η V_t(y)} ≤ m^{−θ}`.

The hypotheses `hOSC` and `hVIS` are OSC's and VIS's plan headlines `Deficit.ae_eventually_oscCol_le` and
`Deficit.ae_eventually_card_visits_le` (PACKETS-CD.md), copied verbatim as `Prop`-valued binders (universally
quantified over the white-noise space, `Ω : Type`). CH-GRID enters through its landed headline
`CriticalCase.Chaos.ae_eventually_deficit_ge`.

Route: choose `θ < q < p < η/(2γ)`, `a₀ = p/η < 1/(2γ)` and `B = 3(1+q)/η + 3/2`. On a block `[N, 2N]`, the at most
`(log N)⁴` visits `V_k(x) ≤ B log N` (VIS) have columns `≤ k^{−p}` (CH-GRID on `B̄(0, R + C₀)`, real times), and every
other column is `≤ e^{η(2c+1)} N^{−(1+q)}` (OSC with `ε = 1/2` at the nearest scale-`k` grid point). The block sum is
`≤ K' N^{−q}`; summing over the dyadic blocks `[m 2^j, m 2^{j+1}]` gives `≤ K' m^{−q}/(1 − 2^{−q}) ≤ m^{−θ}`. -/
theorem Deficit.ae_tsum_cellDeficit_le_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    (hVIS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B),
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
        (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
          Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    {R η θ C₀ : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d)))
    (hC₀ : 0 < C₀) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
      ∑' n : ℕ, ⨆ t ∈ Icc ((m + n : ℕ) : ℝ) (m + n + 1), ⨆ y ∈ closedBall x (C₀ * Real.exp (-(m + n : ℕ))),
        ENNReal.ofReal (Real.exp (-η * Deficit.defV P W t y ω)) ≤ ENNReal.ofReal ((m : ℝ) ^ (-θ)) := by
  set γ := Real.sqrt (2 * d) with hγdef
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ0 : 0 < γ := Real.sqrt_pos.2 (by linarith)
  have hγd : γ ^ 2 = 2 * d := Deficit.sqrt_two_mul_sq d
  -- the exponents `θ < q < p < η/(2γ)`, `p < θ + 1`
  set p : ℝ := (θ + min (η / (2 * γ)) (θ + 1)) / 2 with hp
  have hm1 : θ < min (η / (2 * γ)) (θ + 1) := lt_min hθη (by linarith)
  have hθp : θ < p := by rw [hp]; linarith
  have hpη : p < η / (2 * γ) := by rw [hp]; linarith [min_le_left (η / (2 * γ)) (θ + 1)]
  set q : ℝ := (θ + p) / 2 with hq
  have hθq : θ < q := by rw [hq]; linarith
  have hqp : q < p := by rw [hq]; linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 ≤ p := by linarith
  set a₀ : ℝ := p / η with ha₀def
  have ha₀0 : 0 ≤ a₀ := div_nonneg hp0 hη.le
  have hηa₀ : η * a₀ = p := by rw [ha₀def]; field_simp
  have ha₀ : a₀ < 1 / (2 * γ) := by
    rw [ha₀def, div_lt_iff₀ hη]
    calc p < η / (2 * γ) := hpη
      _ = 1 / (2 * γ) * η := by ring
  set B : ℝ := 3 * (1 + q) / η + 3 / 2 with hBdef
  have hB32 : 3 / 2 ≤ B := by
    have : 0 ≤ 3 * (1 + q) / η := div_nonneg (by linarith) hη.le
    rw [hBdef]; linarith
  have hB0 : 0 < B := by linarith
  have hBη : 1 + q ≤ η * (B / 3) := by
    have e : η * (B / 3) = 1 + q + η / 2 := by rw [hBdef]; field_simp
    rw [e]; linarith
  -- OSC with buffer `C₀ + 1` and `ε = 1/2`
  obtain ⟨c₀, hosc⟩ := hOSC (P := P) (W := W) hd hW hR (by linarith : (0 : ℝ) < C₀ + 1)
    (by norm_num : (0 : ℝ) < 1 / 2)
  set c : ℝ := max c₀ 0 with hc
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcc : c₀ ≤ c := le_max_left _ _
  set E : ℝ := Real.exp (η * (2 * c + 1)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set K' : ℝ := 1 + 2 * E with hK'
  have hK'0 : 0 ≤ K' := by rw [hK']; linarith
  have hvis := hVIS (P := P) (W := W) hd hW hR hB0
  filter_upwards [hosc, hvis, CriticalCase.Chaos.ae_eventually_deficit_ge hW hγ0 hγd] with ω hω1 hω2 hω3
  -- CH-GRID on `B̄(0, R + C₀)` with `a₀`
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hω3 (closedBall 0 (R + C₀)) (isCompact_closedBall _ _) a₀ ha₀)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (Deficit.eventually_log_pow_mul_rpow_le hqp)
  set N₁ : ℕ := max (max n₀ N₀) (max N₂ (max ⌈T₀⌉₊ 1)) with hN₁
  -- the block bound for `N ≥ N₁`
  have hblock : ∀ N : ℕ, N₁ ≤ N → ∀ x ∈ closedBall (0 : Rd d) R,
      ∑ k ∈ Finset.Icc N (2 * N), Deficit.cellSup P W η C₀ x k ω ≤ ENNReal.ofReal (K' * (N : ℝ) ^ (-q)) := by
    intro N hN x hx
    have hNn₀ : n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hNN₀ : N₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNT : ⌈T₀⌉₊ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) hN
    have hN1 : 1 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) hN
    refine Deficit.block_sum_le (fun k => Deficit.cellSup P W η C₀ x k ω) (fun k => Deficit.defV P W k x ω)
      hN1 (b := B * Real.log N) (s := η * (B / 3)) hE0 hBη hp0 ?_ ?_ (hN₀ N hNN₀ x hx) (hN₂ N hNN₂)
    · intro k hk
      have hNk : N ≤ k := (Finset.mem_Icc.1 hk).1
      have hTk : T₀ ≤ (k : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast hNT.trans hNk)
      have h := Deficit.cellSup_le_of_grid (P := P) (W := W) (η := η) hη ha₀0 hC₀.le
        (fun t ht y hy => hT₀ t ht y hy) (hN1.trans hNk) hTk hx
      rwa [hηa₀] at h
    · intro k hk hV
      obtain ⟨hNk, hk2⟩ := Finset.mem_Icc.1 hk
      exact Deficit.cellSup_le_of_osc hC₀.le hη hcc hc0 hB32 hN1 hNk hk2
        (hn₀ k (hNn₀.trans hNk)) hx hV
  -- summation over the dyadic blocks
  have hK := Deficit.eventually_const_mul_rpow_le (K' * (1 - (2 : ℝ) ^ (-q))⁻¹) hθq
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop 1, hK] with m hm hm1 hmK x hx
  simp_rw [Deficit.cellSup_add]
  calc ∑' n : ℕ, Deficit.cellSup P W η C₀ x (m + n) ω
      ≤ ∑' j : ℕ, ∑ k ∈ Finset.Icc (m * 2 ^ j) (2 * (m * 2 ^ j)), Deficit.cellSup P W η C₀ x k ω :=
        Deficit.tsum_le_tsum_blocks (fun k => Deficit.cellSup P W η C₀ x k ω) hm1
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K' * ((m * 2 ^ j : ℕ) : ℝ) ^ (-q)) :=
        ENNReal.tsum_le_tsum fun j =>
          hblock (m * 2 ^ j) (hm.trans (Nat.le_mul_of_pos_right m (by positivity))) x hx
    _ = ENNReal.ofReal (K' * (m : ℝ) ^ (-q) * (1 - (2 : ℝ) ^ (-q))⁻¹) :=
        Deficit.tsum_ofReal_block_eq hK'0 hq0 m
    _ ≤ ENNReal.ofReal ((m : ℝ) ^ (-θ)) := by
        refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hmK)
        ring

/-! ### The node theorems of Lemma 6.1 (conditional on OSC and VIS) -/

set_option linter.unusedVariables false in
/-- **Node `cd.lem.6.1#discrete`** (contract `cd.lem.6.1#discrete@crit-1`; CD (6.4), l. 890–896, proof l. 945–947),
conditional on OSC's and VIS's plan headlines (plan rule D-6; closes nothing). For every compact `K` (in particular
every compact box `J`), `η > 0` and `0 < θ < η/(2√(2d))`: almost surely, for all large `m`, every `x ∈ K` has
`∑_{n ≥ m} e^{−η V_n(x)} ≤ m^{−θ}` (the series converges); the constant of (6.4) is `1`. -/
theorem Deficit.ae_tsum_exp_defV_le_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    (hVIS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B),
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
        (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
          Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
      Summable (fun n : ℕ => Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω)) ∧
        ∑' n : ℕ, Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω) ≤ (m : ℝ) ^ (-θ) := by
  obtain ⟨R, hR, hKR⟩ := Deficit.exists_closedBall_of_isCompact hK
  filter_upwards [Deficit.ae_tsum_cellDeficit_le_of hOSC hVIS hd hW hR hη hθ hθη one_pos] with ω hω
  filter_upwards [hω] with m hm x hx
  have h := hm x (hKR hx)
  simp_rw [Deficit.cellSup_add] at h
  have hle : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω)) ≤
      ENNReal.ofReal ((m : ℝ) ^ (-θ)) :=
    (ENNReal.tsum_le_tsum fun n => Deficit.ofReal_le_cellSup zero_le_one x
      ⟨le_rfl, by linarith⟩ ω).trans h
  have hsum : Summable (fun n : ℕ => Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω)) := by
    have := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) hsum] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

set_option linter.unusedVariables false in
/-- **Node `cd.lem.6.1#integral-version`** (contract `cd.lem.6.1#integral-version@crit-1`; CD l. 897, proof
l. 947–949), conditional on OSC's and VIS's plan headlines (plan rule D-6; closes nothing). For every compact `K`,
`η > 0` and `0 < θ < η/(2√(2d))`: almost surely, for all large `m`, every `x ∈ K` has `t ↦ e^{−η V_t(x)}` integrable
on `(m, ∞)` and `∫_m^∞ e^{−η V_t(x)} dt ≤ m^{−θ}`. The unit-time oscillation is already inside the headline's
`t`-supremum over the column, so no coefficient below `η` is needed. -/
theorem Deficit.ae_integral_exp_defV_le_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    (hVIS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B),
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
        (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
          Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
      IntegrableOn (fun t => Real.exp (-η * Deficit.defV P W t x ω)) (Ioi (m : ℝ)) ∧
        ∫ t in Ioi (m : ℝ), Real.exp (-η * Deficit.defV P W t x ω) ≤ (m : ℝ) ^ (-θ) := by
  obtain ⟨R, hR, hKR⟩ := Deficit.exists_closedBall_of_isCompact hK
  filter_upwards [Deficit.ae_tsum_cellDeficit_le_of hOSC hVIS hd hW hR hη hθ hθη one_pos] with ω hω
  filter_upwards [hω] with m hm x hx
  have h := hm x (hKR hx)
  simp_rw [Deficit.cellSup_add] at h
  set g : ℝ → ℝ := fun t => Real.exp (-η * Deficit.defV P W t x ω) with hg
  have hgc : Continuous g := Real.continuous_exp.comp (continuous_const.mul
    ((continuous_const.mul continuous_id).sub ((isBandField_bandField hW).continuous_time x ω)))
  have hcover : Ioi (m : ℝ) ⊆ ⋃ n : ℕ, Icc ((m + n : ℕ) : ℝ) ((m + n : ℕ) + 1) := by
    intro t ht
    have h0 : 0 ≤ t - m := by linarith [mem_Ioi.1 ht]
    refine mem_iUnion.2 ⟨⌊t - m⌋₊, ?_, ?_⟩
    · push_cast; linarith [Nat.floor_le h0]
    · push_cast; linarith [Nat.lt_floor_add_one (t - m)]
  have hlint : ∫⁻ t in Ioi (m : ℝ), ENNReal.ofReal (g t) ≤ ENNReal.ofReal ((m : ℝ) ^ (-θ)) := by
    calc ∫⁻ t in Ioi (m : ℝ), ENNReal.ofReal (g t)
        ≤ ∫⁻ t in ⋃ n : ℕ, Icc ((m + n : ℕ) : ℝ) ((m + n : ℕ) + 1), ENNReal.ofReal (g t) :=
          lintegral_mono_set hcover
      _ ≤ ∑' n : ℕ, ∫⁻ t in Icc ((m + n : ℕ) : ℝ) ((m + n : ℕ) + 1), ENNReal.ofReal (g t) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, Deficit.cellSup P W η 1 x (m + n) ω := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          calc ∫⁻ t in Icc ((m + n : ℕ) : ℝ) ((m + n : ℕ) + 1), ENNReal.ofReal (g t)
              ≤ ∫⁻ _ in Icc ((m + n : ℕ) : ℝ) ((m + n : ℕ) + 1), Deficit.cellSup P W η 1 x (m + n) ω :=
                setLIntegral_mono measurable_const fun t ht => Deficit.ofReal_le_cellSup zero_le_one x ht ω
            _ = Deficit.cellSup P W η 1 x (m + n) ω := by
                rw [setLIntegral_const, Real.volume_Icc]; simp
      _ ≤ _ := h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (m : ℝ))] g := Eventually.of_forall fun t => (Real.exp_pos _).le
  have hint : IntegrableOn g (Ioi (m : ℝ)) :=
    ⟨hgc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hgc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

set_option linter.unusedVariables false in
/-- **Node `cd.lem.6.1`** (contract `cd.lem.6.1@crit-1`; Lemma 6.1 at `Q = γ_c`, CD l. 890–897, proof l. 898–949),
conditional on OSC's and VIS's plan headlines (plan rule D-6; closes nothing). For every compact `K` (every compact box
`J`), `η > 0` and `0 < θ < η/(2√(2d))`: almost surely, for all large `m`, every `x ∈ K` satisfies (6.4)
`∑_{n ≥ m} e^{−η V_n(x)} ≤ m^{−θ}` and its integral version `∫_m^∞ e^{−η V_t(x)} dt ≤ m^{−θ}` (`C = 1`). -/
theorem Deficit.lemma61_of
    (hOSC : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R C₀ ε : ℝ} (hR : 0 ≤ R) (hC₀ : 0 < C₀) (hε : 0 < ε),
      ∃ c₀ : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ gridN d R n, ∀ k : ℕ, k ≤ n →
        ∀ t ∈ Icc (k : ℝ) (k + 1), ∀ x ∈ closedBall z (C₀ * Real.exp (-n)),
          |bandField P W t x ω - bandField P W k z ω| ≤ ε * max (Real.log n) (Deficit.defV P W n z ω) + c₀)
    (hVIS : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
      (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B),
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall (0 : Rd d) R,
        (((Finset.Icc N (2 * N)).filter fun k : ℕ =>
          Deficit.defV P W k x ω ≤ B * Real.log N).card : ℝ) ≤ Real.log N ^ 4)
    [IsProbabilityMeasure P] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) {K : Set (Rd d)} (hK : IsCompact K)
    {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ) (hθη : θ < η / (2 * Real.sqrt (2 * d))) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop, ∀ x ∈ K,
      (Summable (fun n : ℕ => Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω)) ∧
        ∑' n : ℕ, Real.exp (-η * Deficit.defV P W (m + n : ℕ) x ω) ≤ (m : ℝ) ^ (-θ)) ∧
      (IntegrableOn (fun t => Real.exp (-η * Deficit.defV P W t x ω)) (Ioi (m : ℝ)) ∧
        ∫ t in Ioi (m : ℝ), Real.exp (-η * Deficit.defV P W t x ω) ≤ (m : ℝ) ^ (-θ)) := by
  filter_upwards [Deficit.ae_tsum_exp_defV_le_of hOSC hVIS hd hW hK hη hθ hθη,
    Deficit.ae_integral_exp_defV_le_of hOSC hVIS hd hW hK hη hθ hθη] with ω h1 h2
  filter_upwards [h1, h2] with m hm1 hm2 x hx
  exact ⟨hm1 x hx, hm2 x hx⟩

end Headline

end CriticalCase.CD
