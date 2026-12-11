import PositiveQMetric.S10.B2_Theorem103
import PositiveQMetric.S06.Network
import PositiveQMetric.S06.BridgedArms

/-!
# Auxiliary results for SV-10.6 at the actual field

Packet PR-SV-10-B2.
* `s10b2_log_recordRatio_div`: the paper's "the common exponent gives `s = o(n)`" (text line
  2026): if `log A_n / n` and `log C_n / n` have the same limit, then `log R_n / n → 0` for the
  running record ratio `R_n = max(1, max_{j ≤ n} A_j/C_j)` of (7.1);
* `s10b2_log_recordRatio_linear`: hence `log R_n ≤ a + n` for one constant `a ≥ 0`;
* `s10b2PairFamily`: the compact buffered family of center pairs within `δ/2` of `0, e₁` in the
  reference cube (one segment, clearance `1/4`), on which (7.4) is applied.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- A linear bound on the record ratio's logarithm from a bound past a cutoff. -/
theorem s10b2_log_recordRatio_le {A C : ℕ → ℝ} (hA : ∀ n, 0 < A n) (hC : ∀ n, 0 < C n)
    {J : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hJ : ∀ j, J ≤ j → Real.log (A j) - Real.log (C j) ≤ e * j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, Real.log (recordRatio A C n) ≤ M + e * n := by
  set a : ℕ → ℝ := fun j => Real.log (A j) - Real.log (C j) with ha
  have hratio : ∀ j, A j / C j = Real.exp (a j) := fun j => by
    rw [ha, Real.exp_sub, Real.exp_log (hA j), Real.exp_log (hC j)]
  set M : ℝ := ∑ j ∈ Finset.range J, |a j| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨M, hM0, fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (one_le_recordRatio A C n))]
  unfold recordRatio
  apply max_le
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  · apply Finset.sup'_le
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    rw [hratio j]
    apply Real.exp_le_exp.mpr
    by_cases hjJ : j < J
    · have h1 : a j ≤ |a j| := le_abs_self _
      have h2 : |a j| ≤ M := Finset.single_le_sum (f := fun j => |a j|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hjJ)
      nlinarith
    · have h := hJ j (not_lt.mp hjJ)
      nlinarith

/-- **`s = o(n)`** (text line 2026): equal logarithmic rates of `A_n` and `C_n` make the
record ratio of (7.1) subexponential. -/
theorem s10b2_log_recordRatio_div {A C : ℕ → ℝ} (hA : ∀ n, 0 < A n) (hC : ∀ n, 0 < C n)
    {L : ℝ} (hAr : Tendsto (fun n : ℕ => Real.log (A n) / n) atTop (𝓝 L))
    (hCr : Tendsto (fun n : ℕ => Real.log (C n) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log (recordRatio A C n) / n) atTop (𝓝 0) := by
  have harate : Tendsto (fun j : ℕ => (Real.log (A j) - Real.log (C j)) / j) atTop (𝓝 0) := by
    have := hAr.sub hCr
    rw [sub_self] at this
    refine this.congr fun j => ?_
    simp only [sub_div]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_atTop.mp harate) (ε / 2) (by positivity)
  obtain ⟨M, hM0, hbound⟩ := s10b2_log_recordRatio_le hA hC (J := J₀ + 1) (e := ε / 2)
    (by positivity) (fun j hj => by
      have h := hJ₀ j (by omega)
      rw [Real.dist_eq, sub_zero] at h
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have h3 := (abs_lt.mp h).2
      rw [div_lt_iff₀ hjpos] at h3
      linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnN : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hR0 : 0 ≤ Real.log (recordRatio A C n) := Real.log_nonneg (one_le_recordRatio A C n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hR0 hnpos.le), div_lt_iff₀ hnpos]
  have h1 := hbound n
  have h2 : 2 * M / ε < n := by linarith
  rw [div_lt_iff₀ hε] at h2
  nlinarith

/-- **Linear bound** `log R_n ≤ a + n` from `log R_n = o(n)`. -/
theorem s10b2_log_recordRatio_linear {A C : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => Real.log (recordRatio A C n) / n) atTop (𝓝 0)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ n, Real.log (recordRatio A C n) ≤ a + n := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) 1 one_pos
  set a : ℝ := ∑ n ∈ Finset.range (N + 1), Real.log (recordRatio A C n) with ha
  have hR0 : ∀ n, 0 ≤ Real.log (recordRatio A C n) := fun n =>
    Real.log_nonneg (one_le_recordRatio A C n)
  refine ⟨a, Finset.sum_nonneg fun n _ => hR0 n, fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hnN : n ≤ N
  · have : Real.log (recordRatio A C n) ≤ a :=
      Finset.single_le_sum (f := fun n => Real.log (recordRatio A C n)) (fun i _ => hR0 i)
        (Finset.mem_range.mpr (by omega))
    linarith
  · replace hnN : N < n := not_le.mp hnN
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 := hN n hnN.le
    rw [Real.dist_eq, sub_zero, abs_lt, div_lt_iff₀ hnpos] at h1
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun n _ => hR0 n
    linarith [h1.2]

/-! ### The center-pair family -/

/-- Network geometries in the reference cube with centers within `δ/2` of `0` and `e₁`. -/
def s10b2Theta (d : ℕ) (δ : ℝ) : Type :=
  {T : NetworkGeometry d // T.ambient = HigherDimLFPP.cube d ∧ ‖T.center 0‖ ≤ δ / 2 ∧
    ‖T.center 1 - HigherDimLFPP.e₁ d‖ ≤ δ / 2}

theorem s10b2_abs_le_of_norm {x c : Space d} {r : ℝ} (hc : ∀ i, |c i| ≤ 1)
    (hx : ‖x - c‖ ≤ r) (i : Fin d) : |x i| ≤ 1 + r := by
  have h1 : |x i - c i| ≤ ‖x - c‖ := by
    have h := PiLp.norm_apply_le (x - c) i
    rwa [Real.norm_eq_abs, PiLp.sub_apply] at h
  calc |x i| = |(x i - c i) + c i| := by ring_nf
    _ ≤ |x i - c i| + |c i| := abs_add_le _ _
    _ ≤ r + 1 := add_le_add (h1.trans hx) (hc i)
    _ = 1 + r := by ring

theorem s10b2_abs_zero_le (i : Fin d) : |(0 : Space d) i| ≤ 1 := by simp

/-- **The compact buffered family of center pairs** `(c₀, c₁; B₂)`, `‖c₀‖, ‖c₁ - e₁‖ ≤ δ/2`
(`δ ≤ 1/2`): one segment, clearance `1/4`, separation `1/2`. -/
def s10b2PairFamily (d : ℕ) (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    E22BufferedFamily d (s10b2Theta d δ) where
  x := fun T => T.1.center 0
  y := fun T => T.1.center 1
  domain := fun _ => HigherDimLFPP.cube d
  isOpen := fun _ => HigherDimLFPP.isOpen_cube d
  R := d * 2
  R_pos := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  bounded := by
    intro T z hz
    have hbox : z ∈ HigherDimLFPP.Osc.box (0 : Space d) 2 := by
      intro k
      rw [HigherDimLFPP.DGZ.cube_eq_obox] at hz
      exact (HigherDimLFPP.DGZ.obox_subset_cbox _ _ hz) k
    have := s06_norm_sub_le_of_box (by norm_num) hbox
    rwa [sub_zero] at this
  separation := 1 / 2
  separation_pos := by norm_num
  separated := by
    intro T
    obtain ⟨-, h0, h1⟩ := T.2
    have he : ‖HigherDimLFPP.e₁ d‖ = 1 := HigherDimLFPP.Lower.norm_e₁ hd
    have : ‖HigherDimLFPP.e₁ d‖ ≤ ‖T.1.center 1 - T.1.center 0‖ + ‖T.1.center 0‖ +
        ‖T.1.center 1 - HigherDimLFPP.e₁ d‖ := by
      calc ‖HigherDimLFPP.e₁ d‖ = ‖(T.1.center 1 - T.1.center 0) + T.1.center 0 -
            (T.1.center 1 - HigherDimLFPP.e₁ d)‖ := by congr 1; abel
        _ ≤ ‖(T.1.center 1 - T.1.center 0) + T.1.center 0‖ +
            ‖T.1.center 1 - HigherDimLFPP.e₁ d‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith
  clearance := 1 / 4
  clearance_pos := by norm_num
  segments := 1
  segments_pos := one_pos
  vertex := fun T k => if k = 0 then T.1.center 0 else T.1.center 1
  start := fun T => by simp
  finish := fun T => by simp
  buffer := by
    intro T j hj t ht w hw
    have hj0 : j = 0 := by omega
    subst hj0
    obtain ⟨-, h0, h1⟩ := T.2
    have hc0 : ∀ i, |T.1.center 0 i| ≤ 1 + δ / 2 := fun i =>
      s10b2_abs_le_of_norm (c := 0) s10b2_abs_zero_le (by rw [sub_zero]; exact h0) i
    have hc1 : ∀ i, |T.1.center 1 i| ≤ 1 + δ / 2 := fun i =>
      s10b2_abs_le_of_norm (s10b2_abs_e₁_le hd) h1 i
    rw [HigherDimLFPP.DGZ.cube_eq_obox]
    intro i
    simp only [PiLp.zero_apply, sub_zero]
    set c := AffineMap.lineMap (T.1.center 0) (T.1.center 1) t with hcdef
    have hci : |c i| ≤ 1 + δ / 2 := by
      rw [hcdef, AffineMap.lineMap_apply_module]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      calc |(1 - t) * T.1.center 0 i + t * T.1.center 1 i|
          ≤ |(1 - t) * T.1.center 0 i| + |t * T.1.center 1 i| := abs_add_le _ _
        _ = (1 - t) * |T.1.center 0 i| + t * |T.1.center 1 i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * (1 + δ / 2) + t * (1 + δ / 2) := by
          have ht1' : 0 ≤ 1 - t := by linarith
          gcongr <;> first | exact hc0 i | exact hc1 i
        _ = 1 + δ / 2 := by ring
    have hwi : |w i - c i| < 1 / 4 := by
      have h := PiLp.norm_apply_le (w - c) i
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact h.trans_lt hw
    calc |w i| = |(w i - c i) + c i| := by ring_nf
      _ ≤ |w i - c i| + |c i| := abs_add_le _ _
      _ < 1 / 4 + (1 + δ / 2) := by linarith
      _ ≤ 2 := by linarith

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_log_recordRatio_div
#print axioms PositiveQMetric.s10b2_log_recordRatio_linear
