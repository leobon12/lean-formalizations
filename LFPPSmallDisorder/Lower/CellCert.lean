import LFPPSmallDisorder.Defs.Lower
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# LC — the cell estimate (3.6) and the integer certificate (3.7) (packet P-LS-LC)

SD l. 631–665, at the parameters `(R, B, H₀, K) = (4, 16, 3, 1)` (ruling of the plan, `N = 4096` cells):

* `#truncation`: `S_ϕ(t) ≤ Σ_{h=1}^{3} 16^{-h} ϕ({16^h t}) + 1/(4·16³·15)` because `ϕ ≤ 1/4`;
* on the `k`-th cell `[k/N, (k+1)/N]` every `{16^h t}` (`h ≤ 3`) is affine, so `ϕ − 4S_ϕ` is bounded below by a
  quadratic polynomial `qLow k`;
* `#jensen-cell`: `∫_cell [q]₊ ≥ [∫_cell q]₊` (Jensen for the positive part, in the form `[·]₊ ≥ 0` and `[·]₊ ≥ ·`);
* `#cell-average`: `∫_cell qLow k = W_k / (30 N³)` with an integer `W_k = cPos k − cNeg k` (`W_k = V_k/6` in SD's notation);
* (3.7): `Σ_k [W_k]₊ = 257186162688`, checked by the kernel (`decide +kernel` on a structurally recursive `ℕ` loop;
  truncated subtraction on `ℕ` is the positive part).

Then `cGeoPhi ≥ 3 Σ_k [W_k]₊ / (19 N³) = 376737543 / 637534208`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace LFPPSmallDisorder

namespace CellCert

/-! ### The atom -/

lemma phiAtom_nonneg {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ phiAtom y := by
  unfold phiAtom; nlinarith

lemma phiAtom_le_quarter (y : ℝ) : phiAtom y ≤ 1 / 4 := by
  unfold phiAtom; nlinarith [sq_nonneg (y - 1 / 2)]

lemma continuous_phiAtom : Continuous phiAtom := by
  show Continuous fun t : ℝ => t * (1 - t)
  fun_prop

lemma continuous_phiAtom_lin (c m : ℝ) : Continuous fun t : ℝ => phiAtom (c * t - m) :=
  continuous_phiAtom.comp (by fun_prop)

/-- On `[m, m+1]` the fractional part may be replaced by `x − m`, endpoints included (`ϕ(0) = ϕ(1) = 0`). -/
lemma phiAtom_fract_eq {x : ℝ} (m : ℕ) (h1 : (m : ℝ) ≤ x) (h2 : x ≤ m + 1) :
    phiAtom (Int.fract x) = phiAtom (x - m) := by
  rcases h2.lt_or_eq with h | h
  · have hfl : ⌊x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr ⟨by simpa using h1, by simpa using h⟩
    rw [Int.fract, hfl]
    simp
  · have hx : x = ((m + 1 : ℕ) : ℤ) := by push_cast; linarith
    rw [hx, Int.fract_intCast]
    simp [phiAtom]

/-! ### Truncation of the geometric sum (`SD:eq3.6#truncation`) -/

/-- The `h`-th summand of `SphiAtom` (level `h + 1`). -/
def sTerm (t : ℝ) (h : ℕ) : ℝ :=
  (16 : ℝ)⁻¹ ^ (h + 1) * phiAtom (Int.fract ((16 : ℝ) ^ (h + 1) * t))

lemma sphiAtom_eq_tsum (t : ℝ) : SphiAtom t = ∑' h, sTerm t h := rfl

lemma sTerm_nonneg (t : ℝ) (h : ℕ) : 0 ≤ sTerm t h :=
  mul_nonneg (by positivity) (phiAtom_nonneg (Int.fract_nonneg _) (Int.fract_lt_one _).le)

lemma sTerm_le (t : ℝ) (h : ℕ) : sTerm t h ≤ 1 / 4 * (16 : ℝ)⁻¹ ^ (h + 1) := by
  unfold sTerm
  rw [mul_comm (1 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (phiAtom_le_quarter _) (by positivity)

lemma summable_geom16 : Summable fun i : ℕ => (16 : ℝ)⁻¹ ^ i :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma summable_sTerm (t : ℝ) : Summable (sTerm t) := by
  refine Summable.of_nonneg_of_le (sTerm_nonneg t) (sTerm_le t) ?_
  exact ((summable_nat_add_iff 1).mpr summable_geom16).mul_left (1 / 4)

lemma sphiAtom_nonneg (t : ℝ) : 0 ≤ SphiAtom t := tsum_nonneg (sTerm_nonneg t)

lemma tail_le (t : ℝ) : ∑' i, sTerm t (i + 3) ≤ 1 / 245760 := by
  calc ∑' i, sTerm t (i + 3) ≤ ∑' i : ℕ, (1 / 4 * (16 : ℝ)⁻¹ ^ 4) * (16 : ℝ)⁻¹ ^ i := by
        refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff 3).mpr (summable_sTerm t))
          (summable_geom16.mul_left _)
        calc sTerm t (i + 3) ≤ 1 / 4 * (16 : ℝ)⁻¹ ^ (i + 3 + 1) := sTerm_le t _
          _ = _ := by ring
    _ = 1 / 245760 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num

/-- `SD:eq3.6#truncation`: `S_ϕ ≤ Σ_{h ≤ 3} 16^{-h} ϕ({16^h t}) + 1/(4·16³·15)`. -/
lemma sphiAtom_le (t : ℝ) : SphiAtom t ≤ sTerm t 0 + sTerm t 1 + sTerm t 2 + 1 / 245760 := by
  have h := (summable_sTerm t).sum_add_tsum_nat_add 3
  rw [sphiAtom_eq_tsum, ← h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [tail_le t]

/-! ### Measurability and integrability of the integrand of `cGeoPhi` -/

lemma measurable_sTerm (h : ℕ) : Measurable fun t => sTerm t h := by
  unfold sTerm
  exact measurable_const.mul
    (continuous_phiAtom.measurable.comp (measurable_fract.comp (measurable_const.mul measurable_id)))

lemma measurable_sphiAtom : Measurable SphiAtom := by
  refine measurable_of_tendsto_metrizable (f := fun n t => ∑ i ∈ Finset.range n, sTerm t i)
    (fun n => Finset.measurable_sum _ (fun i _ => measurable_sTerm i)) ?_
  exact tendsto_pi_nhds.mpr fun t => (summable_sTerm t).hasSum.tendsto_sum_nat

/-- The integrand of `cGeoPhi`. -/
def gInt (t : ℝ) : ℝ := max 0 (phiAtom t - 4 * SphiAtom t)

lemma intervalIntegrable_gInt : IntervalIntegrable gInt volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 1 / 4) measure_Icc_lt_top.ne ?_ (ae_of_all _ fun t => ?_)
  · exact (measurable_const.max
      (continuous_phiAtom.measurable.sub (measurable_const.mul measurable_sphiAtom))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [phiAtom_le_quarter t, sphiAtom_nonneg t])

/-! ### The lower quadratic on a cell -/

/-- On the `k`-th cell, the lower bound for `ϕ − 4 S_ϕ` (a quadratic polynomial). -/
def qLow (k : ℕ) (t : ℝ) : ℝ :=
  phiAtom t - 4 * ((16 : ℝ)⁻¹ * phiAtom (16 * t - ((k / 256 : ℕ) : ℝ))
    + (256 : ℝ)⁻¹ * phiAtom (256 * t - ((k / 16 : ℕ) : ℝ)) + (4096 : ℝ)⁻¹ * phiAtom (4096 * t - (k : ℝ)))
    - 1 / 61440

lemma continuous_qLow (k : ℕ) : Continuous (qLow k) := by
  unfold qLow
  have := continuous_phiAtom_lin
  exact (continuous_phiAtom.sub (continuous_const.mul
    (((continuous_const.mul (this _ _)).add (continuous_const.mul (this _ _))).add
      (continuous_const.mul (this _ _))))).sub continuous_const

lemma sTerm_cell (t : ℝ) (h m : ℕ) (h1 : (m : ℝ) ≤ (16 : ℝ) ^ (h + 1) * t)
    (h2 : (16 : ℝ) ^ (h + 1) * t ≤ m + 1) :
    sTerm t h = (16 : ℝ)⁻¹ ^ (h + 1) * phiAtom ((16 : ℝ) ^ (h + 1) * t - m) := by
  unfold sTerm; rw [phiAtom_fract_eq m h1 h2]

/-- Pointwise: on the closed `k`-th cell, `qLow k ≤ ϕ − 4 S_ϕ`. -/
lemma qLow_le (k : ℕ) {t : ℝ} (ht : t ∈ Icc ((k : ℝ) / 4096) (((k : ℝ) + 1) / 4096)) :
    qLow k t ≤ phiAtom t - 4 * SphiAtom t := by
  obtain ⟨ht1, ht2⟩ := ht
  have ht1' : (k : ℝ) ≤ 4096 * t := by rw [div_le_iff₀ (by norm_num)] at ht1; linarith
  have ht2' : 4096 * t ≤ (k : ℝ) + 1 := by rw [le_div_iff₀ (by norm_num)] at ht2; linarith
  have hk1 : (k : ℝ) = 256 * ((k / 256 : ℕ) : ℝ) + ((k % 256 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 256).symm
  have hk2 : (k : ℝ) = 16 * ((k / 16 : ℕ) : ℝ) + ((k % 16 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 16).symm
  have hr1 : ((k % 256 : ℕ) : ℝ) + 1 ≤ 256 := by
    have := Nat.mod_lt k (show 256 > 0 by norm_num); exact_mod_cast this
  have hr2 : ((k % 16 : ℕ) : ℝ) + 1 ≤ 16 := by
    have := Nat.mod_lt k (show 16 > 0 by norm_num); exact_mod_cast this
  have hr1' : (0 : ℝ) ≤ ((k % 256 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr2' : (0 : ℝ) ≤ ((k % 16 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e0 : sTerm t 0 = (16 : ℝ)⁻¹ * phiAtom (16 * t - ((k / 256 : ℕ) : ℝ)) := by
    rw [sTerm_cell t 0 (k / 256) (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  have e1 : sTerm t 1 = (256 : ℝ)⁻¹ * phiAtom (256 * t - ((k / 16 : ℕ) : ℝ)) := by
    rw [sTerm_cell t 1 (k / 16) (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  have e2 : sTerm t 2 = (4096 : ℝ)⁻¹ * phiAtom (4096 * t - (k : ℝ)) := by
    rw [sTerm_cell t 2 k (by norm_num; linarith) (by norm_num; linarith)]; norm_num
  have := sphiAtom_le t
  rw [e0, e1, e2] at this
  unfold qLow
  linarith

/-! ### The cell average (`SD:eq3.6#cell-average`) -/

/-- Antiderivative of `ϕ`. -/
def aPhi (y : ℝ) : ℝ := y ^ 2 / 2 - y ^ 3 / 3

lemma integral_phiAtom (u v : ℝ) : ∫ y in u..v, phiAtom y = aPhi v - aPhi u := by
  have h : (fun y => phiAtom y) = fun y => y - y ^ 2 := by funext y; unfold phiAtom; ring
  rw [h, intervalIntegral.integral_sub (f := fun y : ℝ => y) (g := fun y : ℝ => y ^ 2)
    (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _), integral_id, integral_pow]
  unfold aPhi; ring

lemma integral_phiAtom_lin {c : ℝ} (hc : c ≠ 0) (m a b : ℝ) :
    ∫ t in a..b, phiAtom (c * t - m) = c⁻¹ * (aPhi (c * b - m) - aPhi (c * a - m)) := by
  rw [intervalIntegral.integral_comp_mul_sub (fun y => phiAtom y) hc, integral_phiAtom, smul_eq_mul]

/-- Positive part of `W_k` (the terms with a plus sign). -/
def cPos (k : ℕ) : ℕ :=
  5 * (6 * 4096 * k + 3 * 4096) + 20 * (16 * (6 * (k % 256) ^ 2 + 6 * (k % 256) + 2)
    + 256 * (6 * (k % 16) ^ 2 + 6 * (k % 16) + 2) + 4096 * 2)

/-- Negative part of `W_k` (the terms with a minus sign). -/
def cNeg (k : ℕ) : ℕ :=
  5 * (6 * k ^ 2 + 6 * k + 2) + 2 * 4096 + 20 * (16 * (6 * 256 * (k % 256) + 3 * 256)
    + 256 * (6 * 16 * (k % 16) + 3 * 16) + 4096 * 3)

/-- `[W_k]₊` (truncated subtraction). -/
def cTerm (k : ℕ) : ℕ := cPos k - cNeg k

/-- `Σ_{k < n} [W_k]₊`, by structural recursion (kernel-reducible). -/
def cSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => cSum n + cTerm n

/-- `SD:eq3.6#cell-average`: the exact integral of `qLow k` over the `k`-th cell. -/
lemma integral_qLow (k : ℕ) :
    ∫ t in (k : ℝ) / 4096..((k : ℝ) + 1) / 4096, qLow k t
      = (((cPos k : ℕ) : ℝ) - ((cNeg k : ℕ) : ℝ)) / (30 * 4096 ^ 3) := by
  have hc := continuous_phiAtom_lin
  have hk1 : (k : ℝ) = 256 * ((k / 256 : ℕ) : ℝ) + ((k % 256 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 256).symm
  have hk2 : (k : ℝ) = 16 * ((k / 16 : ℕ) : ℝ) + ((k % 16 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 16).symm
  unfold qLow
  rw [intervalIntegral.integral_sub _ (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_phiAtom.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_phiAtom, integral_phiAtom_lin (by norm_num),
    integral_phiAtom_lin (by norm_num), integral_phiAtom_lin (by norm_num), intervalIntegral.integral_const]
  · rw [show ((k / 256 : ℕ) : ℝ) = ((k : ℝ) - ((k % 256 : ℕ) : ℝ)) / 256 by linarith,
      show ((k / 16 : ℕ) : ℝ) = ((k : ℝ) - ((k % 16 : ℕ) : ℝ)) / 16 by linarith]
    unfold cPos cNeg aPhi
    push_cast
    ring
  all_goals first
    | exact (continuous_const.mul (hc _ _)).intervalIntegrable _ _
    | exact ((continuous_const.mul (hc _ _)).add (continuous_const.mul (hc _ _))).intervalIntegrable _ _
    | exact (continuous_const.mul (((continuous_const.mul (hc _ _)).add (continuous_const.mul (hc _ _))).add
        (continuous_const.mul (hc _ _)))).intervalIntegrable _ _
    | exact (continuous_phiAtom.sub (continuous_const.mul (((continuous_const.mul (hc _ _)).add
        (continuous_const.mul (hc _ _))).add (continuous_const.mul (hc _ _))))).intervalIntegrable _ _

/-! ### Jensen on a cell (`SD:eq3.6#jensen-cell`) and the cell estimate (`SD:eq3.6`) -/

/-- `SD:eq3.6#jensen-cell`: `∫ [q]₊ ≥ [∫ q]₊` on an interval, for a continuous `q`. -/
lemma max_zero_integral_le {q : ℝ → ℝ} (hq : Continuous q) {a b : ℝ} (hab : a ≤ b) :
    max 0 (∫ t in a..b, q t) ≤ ∫ t in a..b, max 0 (q t) :=
  max_le (intervalIntegral.integral_nonneg hab fun _ _ => le_max_left _ _)
    (intervalIntegral.integral_mono_on hab (hq.intervalIntegrable _ _)
      ((continuous_const.max hq).intervalIntegrable _ _) fun _ _ => le_max_right _ _)

lemma cast_cTerm (k : ℕ) : ((cTerm k : ℕ) : ℝ) = max 0 (((cPos k : ℕ) : ℝ) - ((cNeg k : ℕ) : ℝ)) := by
  unfold cTerm
  rcases le_total (cNeg k) (cPos k) with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
    simp

/-- The estimate on one cell. -/
lemma cell_le (k : ℕ) (hk : k < 4096) :
    ((cTerm k : ℕ) : ℝ) / (30 * 4096 ^ 3) ≤ ∫ t in (k : ℝ) / 4096..((k : ℝ) + 1) / 4096, gInt t := by
  have hab : (k : ℝ) / 4096 ≤ ((k : ℝ) + 1) / 4096 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); linarith
  have hsub : uIcc ((k : ℝ) / 4096) (((k : ℝ) + 1) / 4096) ⊆ uIcc 0 1 := by
    have hk' : (k : ℝ) + 1 ≤ 4096 := by exact_mod_cast hk
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by positivity) (by rw [div_le_one (by norm_num)]; exact hk')
  calc ((cTerm k : ℕ) : ℝ) / (30 * 4096 ^ 3)
      = max 0 (∫ t in (k : ℝ) / 4096..((k : ℝ) + 1) / 4096, qLow k t) := by
        rw [integral_qLow, cast_cTerm, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 30 * 4096 ^ 3), zero_div]
    _ ≤ ∫ t in (k : ℝ) / 4096..((k : ℝ) + 1) / 4096, max 0 (qLow k t) :=
        max_zero_integral_le (continuous_qLow k) hab
    _ ≤ _ := intervalIntegral.integral_mono_on hab
        ((continuous_const.max (continuous_qLow k)).intervalIntegrable _ _)
        (intervalIntegrable_gInt.mono_set hsub) fun t ht => max_le_max le_rfl (qLow_le k ht)

/-- `SD:eq3.6` at `(R, B, H₀, K) = (4, 16, 3, 1)`: `∫₀¹ [ϕ − 4S_ϕ]₊ ≥ Σ_{k<N} [W_k]₊ / (30 N³)`, `N = 4096`. -/
theorem cellEstimate : ((cSum 4096 : ℕ) : ℝ) / (30 * 4096 ^ 3) ≤ ∫ t in (0 : ℝ)..1, gInt t := by
  have hsum : ∀ n, ((cSum n : ℕ) : ℝ) = ∑ k ∈ Finset.range n, ((cTerm k : ℕ) : ℝ) := by
    intro n; induction n with
    | zero => show ((0 : ℕ) : ℝ) = _; rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    | succ n ih => rw [cSum, Nat.cast_add, ih, Finset.sum_range_succ]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := gInt) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) / 4096) (n := 4096) (fun k hk => by
      refine intervalIntegrable_gInt.mono_set ?_
      have hk' : (k : ℝ) + 1 ≤ 4096 := by exact_mod_cast hk
      have hab : (k : ℝ) / 4096 ≤ ((k + 1 : ℕ) : ℝ) / 4096 := by
        apply div_le_div_of_nonneg_right _ (by norm_num); push_cast; linarith
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by positivity) (by rw [div_le_one (by norm_num)]; push_cast; exact hk'))
  simp only [Nat.cast_add, Nat.cast_one] at hadj
  rw [show ((0 : ℕ) : ℝ) / 4096 = 0 by simp, show ((4096 : ℕ) : ℝ) / 4096 = 1 by norm_num] at hadj
  rw [← hadj, hsum, Finset.sum_div]
  exact Finset.sum_le_sum fun k hk => cell_le k (Finset.mem_range.mp hk)

/-! ### The integer certificate (`SD:eq3.7`) -/

set_option maxRecDepth 100000 in
/-- `SD:eq3.7` (integer half): `Σ_{k < 4096} [W_k]₊ = 257186162688`, checked by the kernel. -/
theorem cSum_eq : cSum 4096 = 257186162688 := by decide +kernel

end CellCert

open CellCert in
/-- **LC** (SD (3.6) cell estimate and (3.7), the integer certificate; kernel `decide` only). -/
theorem P_LC_cGeo_cert : (376737543 / 637534208 : ℝ) ≤ cGeoPhi := by
  have h := cellEstimate
  rw [cSum_eq] at h
  have hI : (∫ t in (0 : ℝ)..1, max 0 (phiAtom t - 4 * SphiAtom t)) = ∫ t in (0 : ℝ)..1, gInt t := rfl
  unfold cGeoPhi
  rw [hI, le_div_iff₀ (by norm_num)]
  refine le_trans ?_ h
  norm_num

end LFPPSmallDisorder
