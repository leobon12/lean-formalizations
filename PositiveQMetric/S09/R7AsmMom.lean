import PositiveQMetric.S09.R7AsmDefs
import PositiveQMetric.S09.R7Coef

/-!
# Round 7 (item 4): the moments of the assembly's budgets and coefficients

* `r7_Yb_moments`: `∫ (Y_g + 2 Y_m + 1)^q ≤ e^{CYf(q) L}` from the moments of the two budgets.
* `r7Yl`, `r7_Yl_clause`: the core-budget term of the coefficient at the moved centres.
* `r7_Pc_moments`: measurability, `1 ≤ Pc`, `M = max Pc` and `E M² ≤ (Aco (K + s + L + 1))²`, with `Aco`
  chosen before the depth `K` (via `r7_coefficient_clauses_unif`).
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

theorem r7_rpow_sum_le (a b : ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    (a + 2 * b + 1) ^ q ≤ 4 ^ q * (a ^ q + b ^ q + 1) := by
  have h2 : (max (max a b) 1) ^ q ≤ a ^ q + b ^ q + 1 := by
    rcases max_choice (max a b) 1 with h | h <;> rw [h]
    · rcases max_choice a b with h' | h' <;> rw [h']
      · exact le_add_right (le_add_right le_rfl)
      · exact le_add_right le_add_self
    · rw [ENNReal.one_rpow]; exact le_add_self
  have ha : a ≤ max (max a b) 1 := le_trans (le_max_left a b) (le_max_left _ 1)
  have hb : b ≤ max (max a b) 1 := le_trans (le_max_right a b) (le_max_left _ 1)
  have h1' : (1 : ℝ≥0∞) ≤ max (max a b) 1 := le_max_right _ 1
  have h1 : a + 2 * b + 1 ≤ 4 * max (max a b) 1 := by
    calc a + 2 * b + 1 ≤ max (max a b) 1 + 2 * max (max a b) 1 + max (max a b) 1 := by gcongr
      _ = 4 * max (max a b) 1 := by ring
  calc (a + 2 * b + 1) ^ q ≤ (4 * max (max a b) 1) ^ q := ENNReal.rpow_le_rpow h1 hq
    _ = 4 ^ q * (max (max a b) 1) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq
    _ ≤ 4 ^ q * (a ^ q + b ^ q + 1) := by gcongr

omit [NeZero d] in
/-- **Moments of the assembly's core budget** `Y_g + 2 Y_m + 1`. -/
theorem r7_Yb_moments {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Yg Ym : ℕ → ℕ → Coord → ℝ≥0∞}
    (hYgm : ∀ N L, Measurable (Yg N L)) (hYmm : ∀ N L, Measurable (Ym N L))
    (hmomg : ∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
      ∫⁻ ω, cellBudget K Mb z (Yg N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
        ENNReal.ofReal (Real.exp (Cq * L)))
    (hmomm : ∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
      ∫⁻ ω, cellBudget K Mb z (Ym N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
        ENNReal.ofReal (Real.exp (Cq * L))) :
    ∃ CYf : ℝ → ℝ, (∀ q, 0 ≤ CYf q) ∧ ∀ q : ℝ, 1 < q → ∀ (K Mb N L : ℕ)
      (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d) z, L₀ ≤ L →
      ∫⁻ ω, r7Yb K Mb (Yg N L) (Ym N L) vc z ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
        ENNReal.ofReal (Real.exp (CYf q * L)) := by
  have key : ∀ q : ℝ, ∃ C : ℝ, 0 ≤ C ∧ (1 < q → ∀ (K Mb N L : ℕ)
      (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d) z, L₀ ≤ L →
      ∫⁻ ω, r7Yb K Mb (Yg N L) (Ym N L) vc z ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
        ENNReal.ofReal (Real.exp (C * L))) := by
    intro q
    by_cases hq : 1 < q
    swap
    · exact ⟨0, le_rfl, fun h => absurd h hq⟩
    obtain ⟨Cg, hCg, hg⟩ := hmomg q hq
    obtain ⟨Cm, hCm, hm⟩ := hmomm q hq
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hq0 : 0 ≤ q := by linarith
    refine ⟨q * Real.log 4 + 2 + Cg + Cm, by positivity, fun _ K Mb N L vc z hL => ?_⟩
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans hL₀ hL
    have hA := measurable_cellBudget K Mb (vc z) (hYgm N L)
    have hB := measurable_cellBudget K Mb (vc z) (hYmm N L)
    have hpt : ∀ ω, r7Yb K Mb (Yg N L) (Ym N L) vc z ω ^ q ≤
        4 ^ q * (cellBudget K Mb (vc z) (Yg N L) ω ^ q +
          cellBudget K Mb (vc z) (Ym N L) ω ^ q + 1) := fun ω => r7_rpow_sum_le _ _ hq0
    have hint : ∫⁻ ω, 4 ^ q * (cellBudget K Mb (vc z) (Yg N L) ω ^ q +
          cellBudget K Mb (vc z) (Ym N L) ω ^ q + 1)
          ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) =
        4 ^ q * (∫⁻ ω, cellBudget K Mb (vc z) (Yg N L) ω ^ q
            ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) +
          ∫⁻ ω, cellBudget K Mb (vc z) (Ym N L) ω ^ q
            ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) + 1) := by
      rw [lintegral_const_mul _ (show Measurable (fun ω => cellBudget K Mb (vc z) (Yg N L) ω ^ q +
          cellBudget K Mb (vc z) (Ym N L) ω ^ q + 1) from
          ((hA.pow_const q).add (hB.pow_const q)).add measurable_const)]
      congr 1
      rw [lintegral_add_right _ measurable_const, lintegral_add_left (hA.pow_const q), lintegral_one,
        measure_univ]
    have e4 : (4 : ℝ≥0∞) ^ q = ENNReal.ofReal ((4 : ℝ) ^ q) := by
      rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    have hreal : (4 : ℝ) ^ q * (Real.exp (Cg * L) + Real.exp (Cm * L) + 1) ≤
        Real.exp ((q * Real.log 4 + 2 + Cg + Cm) * L) := by
      have e4' : (4 : ℝ) ^ q = Real.exp (q * Real.log 4) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hA' : Real.exp (q * Real.log 4) ≤ Real.exp (q * Real.log 4 * L) :=
        Real.exp_le_exp.mpr (le_mul_of_one_le_right (by positivity) hL1)
      have hg' : Real.exp (Cg * L) ≤ Real.exp ((Cg + Cm) * L) := Real.exp_le_exp.mpr (by nlinarith)
      have hm' : Real.exp (Cm * L) ≤ Real.exp ((Cg + Cm) * L) := Real.exp_le_exp.mpr (by nlinarith)
      have h1 : (1 : ℝ) ≤ Real.exp ((Cg + Cm) * L) := Real.one_le_exp (by positivity)
      have h3 : (3 : ℝ) ≤ Real.exp (2 * L) := by
        have := Real.add_one_le_exp (2 * (L : ℝ)); linarith
      have h3' := mul_le_mul_of_nonneg_right h3 (Real.exp_pos ((Cg + Cm) * L)).le
      calc (4 : ℝ) ^ q * (Real.exp (Cg * L) + Real.exp (Cm * L) + 1)
          ≤ Real.exp (q * Real.log 4 * L) * (Real.exp (2 * L) * Real.exp ((Cg + Cm) * L)) := by
            rw [e4']
            exact mul_le_mul hA' (by linarith) (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((q * Real.log 4 + 2 + Cg + Cm) * L) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc ∫⁻ ω, r7Yb K Mb (Yg N L) (Ym N L) vc z ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))
        ≤ ∫⁻ ω, 4 ^ q * (cellBudget K Mb (vc z) (Yg N L) ω ^ q +
            cellBudget K Mb (vc z) (Ym N L) ω ^ q + 1)
            ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) := lintegral_mono hpt
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ q) * (ENNReal.ofReal (Real.exp (Cg * L)) +
            ENNReal.ofReal (Real.exp (Cm * L)) + 1) := by
          rw [hint, e4]
          gcongr
          · exact hg K Mb N L (vc z) hL
          · exact hm K Mb N L (vc z) hL
      _ = ENNReal.ofReal ((4 : ℝ) ^ q * (Real.exp (Cg * L) + Real.exp (Cm * L) + 1)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_add (by positivity) zero_le_one,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  choose CYf hCYf0 hCYf using key
  exact ⟨CYf, hCYf0, hCYf⟩

/-- The core-budget term of the coefficient at the moved centres. -/
def r7Yl (K Mb : ℕ) (Yf : Coord → ℝ≥0∞) (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d) :
    CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ
  | none => fun _ => 0
  | some z => fun p => Real.posLog (cellBudget K Mb (vc z) Yf p.2).toReal

omit [NeZero d] in
theorem measurable_r7Yl (K Mb : ℕ) {Yf : Coord → ℝ≥0∞} (hY : Measurable Yf) (vc)
    (S : CellIdx d K Mb) : Measurable (r7Yl K Mb Yf vc S) := by
  cases S with
  | none => exact measurable_const
  | some z =>
    exact measurable_const.max (Real.measurable_log.comp
      ((measurable_cellBudget K Mb _ hY).ennreal_toReal.comp measurable_snd))

omit [NeZero d] in
theorem r7Yl_nonneg (K Mb : ℕ) (Yf : Coord → ℝ≥0∞) (vc) (S : CellIdx d K Mb) (p) :
    0 ≤ r7Yl K Mb Yf vc S p := by
  cases S with
  | none => exact le_rfl
  | some z => exact Real.posLog_nonneg

omit [NeZero d] in
/-- Copy of `cellYl_clause` at the moved centres. -/
theorem r7_Yl_clause (K Mb : ℕ) {Yf : Coord → ℝ≥0∞} (hY : Measurable Yf) (vc) {a L : ℝ}
    (hL : 1 ≤ L) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hmom : ∀ z : Space d, ∫⁻ ω, cellBudget K Mb z Yf ω ^ (max a 2)
      ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤ ENNReal.ofReal (Real.exp (Cq * L)))
    (S : CellIdx d K Mb) :
    Integrable (fun p => Real.exp (a * r7Yl K Mb Yf vc S p))
        (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      ∫ p, Real.exp (a * r7Yl K Mb Yf vc S p) ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤
        Real.exp ((Cq + 1) * L) := by
  cases S with
  | none =>
    have h0 : (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        Real.exp (a * r7Yl K Mb Yf vc none p)) = fun _ => 1 := by
      funext p; simp [r7Yl]
    rw [h0]
    refine ⟨integrable_const 1, ?_⟩
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact Real.one_le_exp (by positivity)
  | some z =>
    have hB := measurable_cellBudget K Mb (vc z) hY
    have hq : 0 < max a 2 := lt_of_lt_of_le two_pos (le_max_right _ _)
    obtain ⟨hi, hb⟩ := exp_posLog_toReal_moment (P := copyLaw (fun _ : CellIdx d K Mb => stdP))
      (a := a) hB (le_max_left a 2) hq hL hCq (hmom _)
    have hf : Measurable (fun ω => Real.exp (a * Real.posLog
        (cellBudget K Mb (vc z) Yf ω).toReal)) :=
      (measurable_const.mul (measurable_const.max (Real.measurable_log.comp hB.ennreal_toReal))).exp
    refine ⟨(integrable_comp_snd_iff (μ := stdP) hf).2 hi, ?_⟩
    have := integral_comp_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP)) hf
    simp only [r7Yl]
    rw [this]
    exact hb

/-- The template of a cell (`0` for the outer cell). -/
def r7kzo {K Mb : ℕ} (kz : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Fin (d + 1)) :
    CellIdx d K Mb → Fin (d + 1) := fun S => S.elim 0 kz

/-- **The moments of the assembly's coefficients**, `Aco` uniform in the depth and the selection. -/
theorem r7_Pc_moments (Kn : NoiseKernel d) (ρ : Mollifier d) (RK Rρ : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (p : ℝ) {R : ℕ} (hR : 0 < R) (η₇ : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {Mdep : Fin (d + 1) → ℕ → Coord → ℕ} {C0 : Fin (d + 1) → ℝ} (hC0 : ∀ t, 1 ≤ C0 t)
    (hZm : ∀ t N, Measurable (t092iiRefZ Kn (Mdep t) (r7r1 RK Rρ t + (1 + r7S RK Rρ t)) N))
    (hZmom : ∀ t, ∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
      Integrable (fun y => Real.exp (q * t092iiRefZ Kn (Mdep t)
        (r7r1 RK Rρ t + (1 + r7S RK Rρ t)) N y)) stdP ∧
      (∫ y, Real.exp (q * t092iiRefZ Kn (Mdep t) (r7r1 RK Rρ t + (1 + r7S RK Rρ t)) N y)
        ∂stdP) ≤ Dq)
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ym : ℕ → ℕ → Coord → ℝ≥0∞} (hYmm : ∀ N L, Measurable (Ym N L))
    (hmomm : ∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
      ∫⁻ ω, cellBudget K Mb z (Ym N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
        ENNReal.ofReal (Real.exp (Cq * L)))
    (Mb : ℕ) {Sbox Rosc : ℝ} (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc) :
    ∃ Aco : ℝ, 1 ≤ Aco ∧ ∀ (K n L : ℕ), K ≤ n → L₀ ≤ L →
      ∀ (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d)
        (kz : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Fin (d + 1)) (s : ℝ), 0 ≤ s →
        Real.posLog (refRR Kn ρ ξ p R η₇ p₀ (n - K)) ≤ s →
        (∀ i S, Measurable (r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n (Ym (n - K) L) Sbox Rosc 2
          vc kz i S)) ∧
        (∀ q i S, 1 ≤ r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n (Ym (n - K) L) Sbox Rosc 2
          vc kz i S q) ∧
        Integrable (fun q => (Finset.univ.sup' Finset.univ_nonempty
          (fun x : Fin 2 × CellIdx d K Mb => r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n
            (Ym (n - K) L) Sbox Rosc 2 vc kz x.1 x.2 q)) ^ 2)
          (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
        (∫ q, (Finset.univ.sup' Finset.univ_nonempty
          (fun x : Fin 2 × CellIdx d K Mb => r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n
            (Ym (n - K) L) Sbox Rosc 2 vc kz x.1 x.2 q)) ^ 2
            ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤
          (Aco * ((K : ℝ) + s + L + 1)) ^ 2 := by
  classical
  -- constants
  set C0m : ℝ := ∑ t, C0 t with hC0m
  have hC0le : ∀ t, C0 t ≤ C0m := fun t =>
    Finset.single_le_sum (fun t _ => le_trans zero_le_one (hC0 t)) (Finset.mem_univ t)
  have hC0m1 : 1 ≤ C0m := le_trans (hC0 0) (hC0le 0)
  set c₁ : ℝ := 2 * (C0m + ξ + 3) with hc₁
  have hc₁1 : 1 ≤ c₁ := by rw [hc₁]; linarith
  set a : ℝ := 3 * (1 * c₁) with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  obtain ⟨Cy, hCy, hy⟩ := hmomm (max a 2) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hZt := fun t => t092ii_cellZ_moments Kn (hZm t) (hZmom t) ha
  choose DZt hDZt hZt' using hZt
  set DZ : ℝ := ∑ t, DZt t with hDZ
  have hDZle : ∀ t, DZt t ≤ DZ := fun t =>
    Finset.single_le_sum (fun t _ => hDZt t) (Finset.mem_univ t)
  have hDZ0 : 0 ≤ DZ := Finset.sum_nonneg fun t _ => hDZt t
  obtain ⟨CB, hCB, hBm⟩ := t092ii_cellB_moments Kn (xi := ξ) (Sb := 2) hξ.le hSbox hRosc
    zero_le_two ha
  set Cb : ℝ := 1 + (2 * Mb + 3 : ℝ) ^ d with hCb
  have hCb1 : 1 ≤ Cb := by rw [hCb]; have : (0 : ℝ) ≤ (2 * Mb + 3 : ℝ) ^ d := by positivity
                           linarith
  obtain ⟨Aco, hAco, hcoef⟩ := r7_coefficient_clauses_unif.{0, 0} (q := 1) (c₁ := c₁) (CY := Cy + 1)
    (CB := CB) (DZ := DZ) (Cb := Cb) one_pos (by linarith) hDZ0 hCb1 d
  obtain ⟨H₀, -, hosc⟩ := cell_oscillation_clauses Kn hRosc hSbox (C := 1) one_pos
  refine ⟨Aco, hAco, fun K n L hKn hL vc kz s hs hsr => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans hL₀ hL
  set Pc := r7Pc Kn ρ RK Rρ Mdep C0 ξ ξ p R η₇ p₀ K Mb n (Ym (n - K) L) Sbox Rosc 2 vc kz with hPc
  set Yl := r7Yl K Mb (Ym (n - K) L) vc with hYl
  set Zs : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ :=
    fun S => t092iiCellZ Kn (Mdep (r7kzo kz S)) (r7r1 RK Rρ (r7kzo kz S) + (1 + r7S RK Rρ (r7kzo kz S)))
      K Mb n S with hZs
  set B : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ :=
    fun _ => t092iiCellB Kn K Mb n ξ 0 Sbox Rosc 2 with hB
  have hGm := (hosc K Mb 0).1
  have hdsm := measurable_t092iiOldH_sup Kn K Mb 2 n K
  -- measurability
  have hPm : ∀ i S, Measurable (Pc i S) := by
    intro i S
    cases S with
    | none => exact measurable_const
    | some z =>
      have hY : Measurable (fun q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
          (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal) :=
        ((measurable_cellBudget K Mb (vc z) (hYmm (n - K) L)).ennreal_toReal.comp measurable_snd)
      have hlog : Measurable (fun q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
          Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) * (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal /
            t092iiEnv Kn ρ ξ p₀ R η₇ (n - K))) :=
        measurable_const.max (Real.measurable_log.comp ((hY.const_mul _).div_const _))
      have hZ : Measurable (fun q => t092iiRefZ Kn (Mdep (kz z))
          (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
          (cellPoint K Mb (cellCenter K z.1) q)) :=
        (hZm _ _).comp (measurable_cellPoint K Mb _)
      exact measurable_const.mul (((measurable_const.add hlog).add hZ).add
        ((measurable_const.mul (measurable_const.mul (hGm.comp measurable_fst))).add
          (measurable_const.mul hdsm)))
  -- `1 ≤ Pc` and the comparison with `c₁ (1 + s + Yl + Zs + B)`
  have hG0 : ∀ q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord),
      0 ≤ coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1 := fun q =>
    coarseBufferOsc_nonneg _ _ _ _ _ _
  have hD0 : ∀ q, 0 ≤ depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q := fun q =>
    t092ii_depthSupMax_nonneg _ _ _ _ _ _
  have hP1 : ∀ q i S, 1 ≤ Pc i S q := by
    intro q i S
    cases S with
    | none => exact le_rfl
    | some z =>
      show 1 ≤ (C0 (kz z) + ξ + 3) *
        (1 + Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) *
            (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) +
          t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
            (cellPoint K Mb (cellCenter K z.1) q) +
          (2 * ξ * (2 * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1) +
            2 * depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q))
      have h1 := hC0 (kz z)
      have h2 : 0 ≤ Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) *
          (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) :=
        Real.posLog_nonneg
      have h3 := t092iiRefZ_nonneg Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z)))
        (n - K) (cellPoint K Mb (cellCenter K z.1) q)
      have h4 := hG0 q
      have h5 := hD0 q
      have hX : 1 ≤ 1 + Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) *
            (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) +
          t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
            (cellPoint K Mb (cellCenter K z.1) q) +
          (2 * ξ * (2 * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1) +
            2 * depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q) := by
        have : 0 ≤ 2 * ξ * (2 * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1) := by
          positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le (by linarith) hX
  have hle : ∀ q i S, Pc i S q ≤ c₁ * (1 + s + Yl S q + Zs S q + B S q) := by
    intro q i S
    have hBq : 0 ≤ B S q := t092iiCellB_nonneg Kn K Mb n hξ.le 0 Sbox Rosc 2 q
    cases S with
    | none =>
      show (1 : ℝ) ≤ c₁ * (1 + s + 0 + 0 + B none q)
      exact one_le_mul_of_one_le_of_one_le hc₁1 (by linarith)
    | some z =>
      show (C0 (kz z) + ξ + 3) *
        (1 + Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) *
            (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) +
          t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
            (cellPoint K Mb (cellCenter K z.1) q) +
          (2 * ξ * (2 * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1) +
            2 * depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q)) ≤
        c₁ * (1 + s + Real.posLog (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal +
          t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
            (cellPoint K Mb (cellCenter K z.1) q) +
          (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1 +
            2 * depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q))
      have hpl := t092ii_posLog_refB_le Kn ρ (xi := ξ) p hR η₇ hp₀ hp₁ (n - K)
        ((cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal)
      have h2 : 0 ≤ Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) *
          (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) :=
        Real.posLog_nonneg
      have h2' : 0 ≤ Real.posLog (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal :=
        Real.posLog_nonneg
      have h3 := t092iiRefZ_nonneg Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z)))
        (n - K) (cellPoint K Mb (cellCenter K z.1) q)
      have h4 := hG0 q
      have h5 := hD0 q
      have hξG : 0 ≤ ξ * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1 :=
        mul_nonneg hξ.le h4
      set X := 1 + Real.posLog (refB Kn ρ ξ p R η₇ p₀ (n - K) *
            (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal / t092iiEnv Kn ρ ξ p₀ R η₇ (n - K)) +
          t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
            (cellPoint K Mb (cellCenter K z.1) q) +
          (2 * ξ * (2 * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1) +
            2 * depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q) with hX
      set Y' := 1 + s + Real.posLog (cellBudget K Mb (vc z) (Ym (n - K) L) q.2).toReal +
          t092iiRefZ Kn (Mdep (kz z)) (r7r1 RK Rρ (kz z) + (1 + r7S RK Rρ (kz z))) (n - K)
            (cellPoint K Mb (cellCenter K z.1) q) +
          (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) 0 Sbox Rosc K q.1 +
            2 * depthSupMax (t092iiOldH Kn K Mb) 0 2 n K q) with hY'
      have hX0 : 0 ≤ X := by rw [hX]; nlinarith
      have hXY : X ≤ 2 * Y' := by rw [hX, hY']; nlinarith
      have hC : C0 (kz z) + ξ + 3 ≤ C0m + ξ + 3 := by linarith [hC0le (kz z)]
      calc (C0 (kz z) + ξ + 3) * X ≤ (C0m + ξ + 3) * X := mul_le_mul_of_nonneg_right hC hX0
        _ ≤ (C0m + ξ + 3) * (2 * Y') := mul_le_mul_of_nonneg_left hXY (by linarith)
        _ = c₁ * Y' := by rw [hc₁]; ring
  -- the moment clauses
  have hYcl : ∀ S, Integrable (fun ω => Real.exp (3 * (1 * c₁) * Yl S ω))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      (∫ ω, Real.exp (3 * (1 * c₁) * Yl S ω) ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))))
        ≤ Real.exp ((Cy + 1) * L) := fun S =>
    r7_Yl_clause K Mb (hYmm (n - K) L) vc hL1 hCy.le (fun z => hy K Mb (n - K) L z hL) S
  have hZcl : ∀ S, Integrable (fun ω => Real.exp (3 * (1 * c₁) * Zs S ω))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      (∫ ω, Real.exp (3 * (1 * c₁) * Zs S ω) ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))))
        ≤ DZ := fun S =>
    ⟨(hZt' (r7kzo kz S) K Mb n S).2.1, ((hZt' (r7kzo kz S) K Mb n S).2.2).trans (hDZle _)⟩
  have hBcl : ∀ S, Integrable (fun ω => Real.exp (3 * (1 * c₁) * B S ω))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      (∫ ω, Real.exp (3 * (1 * c₁) * B S ω) ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))))
        ≤ Real.exp (CB * ((K : ℝ) + 1)) := fun S =>
    ⟨(hBm K Mb n 0 hKn).2.1, (hBm K Mb n 0 hKn).2.2⟩
  have hcard : (Fintype.card (CellIdx d K Mb) : ℝ) ≤ Cb * 2 ^ (d * K) := by
    have h := cellIdx_card_le d K Mb
    have h3 : Real.exp ((d * Real.log 2) * K) = (2 : ℝ) ^ (d * K) := by
      rw [← Real.exp_log (pow_pos two_pos (d * K)), Real.log_pow]
      push_cast
      ring_nf
    rw [h3] at h
    exact h
  obtain ⟨hI, hbd, -⟩ := hcoef (P := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) Pc Yl Zs B
    K L s hs hcard hPm (fun ω i S => hP1 ω i S) (measurable_r7Yl K Mb (hYmm (n - K) L) vc)
    (fun S => (hZt' (r7kzo kz S) K Mb n S).1) (fun S => (hBm K Mb n 0 hKn).1) hle hYcl hZcl hBcl
  exact ⟨hPm, hP1, hI, hbd⟩

end PositiveQMetric

#print axioms PositiveQMetric.r7_Yb_moments
#print axioms PositiveQMetric.r7_Pc_moments
