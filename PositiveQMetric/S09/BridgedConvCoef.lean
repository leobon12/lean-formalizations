import PositiveQMetric.S09.BridgedConvPenaltySel

/-!
# The core-budget term of the penalty coefficient (bridged)

`coefficient_clauses` (SV-09.10) needs three exponential moments for `Pc ≤ c₁(1 + s + Yl + Z* + B)`.
This file supplies the core-budget term on the copy space of the convolution objective:
`cellYl S p = log⁺ Y_S(p)` with `Y_S` the cell budget of `s08_cell_nets` (no new input), and
`cellYl_clause` is exactly `coefficient_clauses`' hypothesis on `Yl`.

* `exp_posLog_le`: `e^{a log⁺ y} ≤ 1 + y^q` for `0 ≤ a ≤ q`;
* `exp_posLog_toReal_moment`: `∫ e^{a log⁺ Y} ≤ e^{(C+1)L}` from `∫ Y^q ≤ e^{CL}`, `L ≥ 1`;
* `integrable_comp_snd_iff`, `integral_comp_snd`: functions of the copies on the product space.
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- `e^{a log⁺ y} ≤ 1 + y^q` for `0 ≤ a ≤ q`, `y ≥ 0`. -/
theorem exp_posLog_le {a q y : ℝ} (haq : a ≤ q) (hy : 0 ≤ y) :
    Real.exp (a * Real.posLog y) ≤ 1 + y ^ q := by
  rw [Real.posLog_eq_log_max_one hy]
  have h1 : (1 : ℝ) ≤ max 1 y := le_max_left _ _
  have hpos : 0 < max 1 y := lt_of_lt_of_le one_pos h1
  have he : Real.exp (a * Real.log (max 1 y)) = (max 1 y) ^ a := by
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [he]
  have h2 : (max 1 y) ^ a ≤ (max 1 y) ^ q := Real.rpow_le_rpow_of_exponent_le h1 haq
  have hyq : 0 ≤ y ^ q := Real.rpow_nonneg hy q
  rcases le_total y 1 with hy1 | hy1
  · rw [max_eq_left hy1, Real.one_rpow]
    linarith
  · rw [max_eq_right hy1] at h2 ⊢
    linarith

/-- **Exponential moments of `log⁺ Y` from power moments of `Y`.** -/
theorem exp_posLog_toReal_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ≥0∞} (hY : Measurable Y) {a q C L : ℝ} (haq : a ≤ q)
    (hq : 0 < q) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hmom : ∫⁻ ω, Y ω ^ q ∂P ≤ ENNReal.ofReal (Real.exp (C * L))) :
    Integrable (fun ω => Real.exp (a * Real.posLog (Y ω).toReal)) P ∧
      ∫ ω, Real.exp (a * Real.posLog (Y ω).toReal) ∂P ≤ Real.exp ((C + 1) * L) := by
  have hYr : Measurable (fun ω => (Y ω).toReal) := hY.ennreal_toReal
  have hpow_m : Measurable (fun ω => (Y ω).toReal ^ q) := hYr.pow_const q
  have hnn : ∀ ω, 0 ≤ (Y ω).toReal ^ q := fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg q
  have hle : ∀ ω, ENNReal.ofReal ((Y ω).toReal ^ q) ≤ Y ω ^ q := by
    intro ω
    by_cases htop : Y ω = ⊤
    · rw [htop, ENNReal.toReal_top, Real.zero_rpow hq.ne', ENNReal.ofReal_zero]
      exact bot_le
    · rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le, ENNReal.ofReal_toReal htop]
  have hlin : ∫⁻ ω, ENNReal.ofReal ((Y ω).toReal ^ q) ∂P ≤ ENNReal.ofReal (Real.exp (C * L)) :=
    (lintegral_mono hle).trans hmom
  have hpow_i : Integrable (fun ω => (Y ω).toReal ^ q) P := by
    refine ⟨hpow_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hint_pow : ∫ ω, (Y ω).toReal ^ q ∂P ≤ Real.exp (C * L) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hpow_m.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hlin
  have hlog_m : Measurable (fun ω => Real.posLog (Y ω).toReal) :=
    measurable_const.max (Real.measurable_log.comp hYr)
  have hexp_m : Measurable (fun ω => Real.exp (a * Real.posLog (Y ω).toReal)) :=
    (measurable_const.mul hlog_m).exp
  have hbound : ∀ ω, Real.exp (a * Real.posLog (Y ω).toReal) ≤ 1 + (Y ω).toReal ^ q :=
    fun ω => exp_posLog_le haq ENNReal.toReal_nonneg
  have hint : Integrable (fun ω => Real.exp (a * Real.posLog (Y ω).toReal)) P :=
    ((integrable_const (1 : ℝ)).add hpow_i).mono' hexp_m.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hbound ω)
  refine ⟨hint, ?_⟩
  have h1 : 1 ≤ Real.exp (C * L) := Real.one_le_exp (by positivity)
  have h2 : Real.exp ((C + 1) * L) = Real.exp (C * L) * Real.exp L := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 2 ≤ Real.exp L := by have := Real.add_one_le_exp L; linarith
  calc ∫ ω, Real.exp (a * Real.posLog (Y ω).toReal) ∂P ≤ ∫ ω, (1 + (Y ω).toReal ^ q) ∂P :=
        integral_mono hint ((integrable_const 1).add hpow_i) hbound
    _ = 1 + ∫ ω, (Y ω).toReal ^ q ∂P := by
        rw [integral_add (integrable_const 1) hpow_i]; simp
    _ ≤ 1 + Real.exp (C * L) := by linarith
    _ ≤ Real.exp ((C + 1) * L) := by rw [h2]; nlinarith

/-- Functions of the second coordinate on a product with a probability first factor. -/
theorem integrable_comp_snd_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν] {f : β → ℝ}
    (hf : Measurable f) : Integrable (fun p : α × β => f p.2) (μ.prod ν) ↔ Integrable f ν :=
  (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp hf.aestronglyMeasurable

theorem integral_comp_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν] {f : β → ℝ}
    (hf : Measurable f) : ∫ p, f p.2 ∂(μ.prod ν) = ∫ y, f y ∂ν := by
  have hmp := measurePreserving_snd (μ := μ) (ν := ν)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

variable {d : ℕ} [NeZero d]

/-- The core-budget term of the penalty coefficient at cell `S`. -/
def cellYl (K Mb : ℕ) (Yf : Coord → ℝ≥0∞) :
    CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ
  | none => fun _ => 0
  | some z => fun p => Real.posLog (cellBudget K Mb (cellCenter K z.1) Yf p.2).toReal

omit [NeZero d] in
theorem measurable_cellYl (K Mb : ℕ) {Yf : Coord → ℝ≥0∞} (hY : Measurable Yf)
    (S : CellIdx d K Mb) : Measurable (cellYl K Mb Yf S) := by
  cases S with
  | none => exact measurable_const
  | some z =>
    exact measurable_const.max (Real.measurable_log.comp
      ((measurable_cellBudget K Mb _ hY).ennreal_toReal.comp measurable_snd))

omit [NeZero d] in
theorem cellYl_nonneg (K Mb : ℕ) (Yf : Coord → ℝ≥0∞) (S : CellIdx d K Mb) (p) :
    0 ≤ cellYl K Mb Yf S p := by
  cases S with
  | none => exact le_rfl
  | some z => exact Real.posLog_nonneg

omit [NeZero d] in
/-- **`coefficient_clauses`' hypothesis on the core-budget term**, from the cell-budget moments of
`s08_cell_nets` / `conv_active_increment_cross` (`∫ Y_S^q ≤ e^{C_q L}` for every `q > 1`). -/
theorem cellYl_clause (K Mb : ℕ) {Yf : Coord → ℝ≥0∞} (hY : Measurable Yf) {a L : ℝ}
    (hL : 1 ≤ L) {Cq : ℝ} (hCq : 0 ≤ Cq)
    (hmom : ∀ z : Space d, ∫⁻ ω, cellBudget K Mb z Yf ω ^ (max a 2)
      ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤ ENNReal.ofReal (Real.exp (Cq * L)))
    (S : CellIdx d K Mb) :
    Integrable (fun p => Real.exp (a * cellYl K Mb Yf S p))
        (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      ∫ p, Real.exp (a * cellYl K Mb Yf S p) ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤
        Real.exp ((Cq + 1) * L) := by
  cases S with
  | none =>
    have h0 : (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        Real.exp (a * cellYl K Mb Yf none p)) = fun _ => 1 := by
      funext p; simp [cellYl]
    rw [h0]
    refine ⟨integrable_const 1, ?_⟩
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact Real.one_le_exp (by positivity)
  | some z =>
    have hB := measurable_cellBudget K Mb (cellCenter K z.1) hY
    have hq : 0 < max a 2 := lt_of_lt_of_le two_pos (le_max_right _ _)
    obtain ⟨hi, hb⟩ := exp_posLog_toReal_moment (P := copyLaw (fun _ : CellIdx d K Mb => stdP))
      (a := a) hB (le_max_left a 2) hq hL hCq (hmom _)
    have hf : Measurable (fun ω => Real.exp (a * Real.posLog
        (cellBudget K Mb (cellCenter K z.1) Yf ω).toReal)) :=
      (measurable_const.mul (measurable_const.max (Real.measurable_log.comp hB.ennreal_toReal))).exp
    refine ⟨(integrable_comp_snd_iff (μ := stdP) hf).2 hi, ?_⟩
    have := integral_comp_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP)) hf
    simp only [cellYl]
    rw [this]
    exact hb

end PositiveQMetric

#print axioms PositiveQMetric.exp_posLog_toReal_moment
#print axioms PositiveQMetric.cellYl_clause
