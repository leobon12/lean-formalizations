import PositiveQMetric.S09.BridgedConvCanonical

/-!
# The deterministic bound on `log(F/Cₙ)` with a general terminal field (bridged)

`abs_s06_logRatioF_le_boxX` is `abs_s06_logRatioF_le_box` with the terminal field `X` separate from the
barrier fields `H`: `|log(F/Cₙ)| ≤ c₀ + λ (|ξ| sup|X| + 2 Σ_{j ≤ m+n} sup|H_j| + |α| n log 2)`.
-/

noncomputable section

open MeasureTheory Set
open HigherDimLFPP

namespace PositiveQMetric

variable {d : ℕ}

/-- **The deterministic bound on `log(F/Cₙ)`** by compact suprema of the fields. -/
theorem abs_s06_logRatioF_le_boxX (T : NetworkGeometry d) (ξ α : ℝ) (m n : ℕ) (C : Scale)
    (lam : NetworkPenaltyParameter) :
    ∃ R₀ c₀ : ℝ, 0 ≤ R₀ ∧ 0 ≤ c₀ ∧ ∀ {Ω : Type*} (H : ℕ → Ω → C(Space d, ℝ)) (X : Ω → C(Space d, ℝ)) (ω : Ω),
      |s06_logRatioF T ξ α m n C lam ((fun k => H k ω), X ω)| ≤
        c₀ + lam.val * (|ξ| * (⨆ z : Osc.box (0 : Space d) R₀, |X ω z|) +
          (2 * ∑ j ∈ Finset.range (m + n + 1), (⨆ z : Osc.box (0 : Space d) R₀, |H j ω z|) +
            |α| * n * Real.log 2)) := by
  obtain ⟨G⟩ := exists_markedPolygonalNetwork T
  -- a box containing the network and both centers
  obtain ⟨r, hr⟩ := ((G.graph.isCompact_trace.union (isCompact_singleton (x := T.center 0))).union
    (isCompact_singleton (x := T.center 1))).isBounded.subset_closedBall 0
  set R₀ := max r 0 with hR₀
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  have hbox : ∀ x, x ∈ G.graph.trace ∨ x = T.center 0 ∨ x = T.center 1 → x ∈ Osc.box 0 R₀ := by
    intro x hx
    have hxr : x ∈ Metric.closedBall (0 : Space d) r := by
      apply hr
      rcases hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    intro i
    have h1 := PiLp.norm_apply_le x i
    rw [mem_closedBall_zero_iff] at hxr
    rw [Real.norm_eq_abs] at h1
    simp only [PiLp.zero_apply, sub_zero]
    exact h1.trans (hxr.trans (le_max_left _ _))
  set D : ℝ := (Measure.hausdorffMeasure 1).real G.graph.trace + 2 * C.val with hD
  have hDpos : 0 < D := add_pos_of_nonneg_of_pos measureReal_nonneg (by linarith [C.property])
  refine ⟨R₀, |Real.log 2| + |Real.log D - Real.log C.val|, hR₀0, by positivity, ?_⟩
  intro Ω H X ω
  set S : ℕ → Ω → ℝ := fun j ω => ⨆ z : Osc.box (0 : Space d) R₀, |H j ω z| with hSdef
  have hS0 : ∀ j ω, 0 ≤ S j ω := fun j ω => iSup_box_abs_nonneg _ _ _
  set SX : Ω → ℝ := fun ω => ⨆ z : Osc.box (0 : Space d) R₀, |X ω z| with hSXdef
  have hSX0 : ∀ ω, 0 ≤ SX ω := fun ω => iSup_box_abs_nonneg _ _ _
  set V : Ω → ℝ := fun ω => |ξ| * SX ω +
    (2 * ∑ j ∈ Finset.range (m + n + 1), S j ω + |α| * n * Real.log 2) with hVdef
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hV0 : ∀ ω, 0 ≤ V ω := by
    intro ω
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m + n + 1)) => hS0 j ω
    have := hSX0 ω
    simp only [hVdef]
    positivity
  have hSle : ∀ ω j, j ≤ m + n → S j ω ≤ ∑ j ∈ Finset.range (m + n + 1), S j ω := fun ω j hj =>
    Finset.single_le_sum (fun k _ => hS0 k ω) (Finset.mem_range.mpr (by omega))
  have hw : ∀ x ∈ G.graph.trace, (s06_fieldDensity ξ (X ω)).val x ≤ Real.exp (V ω) := by
    intro x hx
    change Real.exp (ξ * X ω x) ≤ Real.exp (V ω)
    apply Real.exp_le_exp.mpr
    have h1 : |X ω x| ≤ SX ω := abs_le_iSup_box (hbox x (Or.inl hx))
    have h2 : ξ * X ω x ≤ |ξ| * SX ω := by
      calc ξ * X ω x ≤ |ξ * X ω x| := le_abs_self _
        _ = |ξ| * |X ω x| := abs_mul _ _
        _ ≤ |ξ| * SX ω := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have : 0 ≤ 2 * ∑ j ∈ Finset.range (m + n + 1), S j ω + |α| * n * Real.log 2 := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m + n + 1)) => hS0 j ω
      positivity
    simp only [hVdef]
    linarith
  have hZ : ∀ i, ∀ x ∈ (G.mark i).trace,
      (s06_fieldBarrier (fun k => H k ω) m n (T.center i) α).val x ≤ V ω := by
    intro i x hx
    have hxb := hbox x (Or.inl (G.mark_subset_graph i hx))
    have hzb : T.center i ∈ Osc.box 0 R₀ := by
      apply hbox
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    change s06_barrier (fun k => ⇑(H k ω)) m n (T.center i) α x ≤ V ω
    apply Finset.sup'_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hA := abs_le_iSup_box (f := H (m + j) ω) hxb
    have hB := abs_le_iSup_box (f := H m ω) hzb
    have hmj : S (m + j) ω ≤ ∑ j ∈ Finset.range (m + n + 1), S j ω := hSle ω _ (by omega)
    have hm : S m ω ≤ ∑ j ∈ Finset.range (m + n + 1), S j ω := hSle ω _ (by omega)
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    have hdrift : -(α * (j : ℝ) * Real.log 2) ≤ |α| * n * Real.log 2 := by
      have h1 : -(α * (j : ℝ) * Real.log 2) ≤ |α| * (j : ℝ) * Real.log 2 := by
        have := neg_abs_le α
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith [mul_nonneg hj0 hl2]
      have h2 : |α| * (j : ℝ) * Real.log 2 ≤ |α| * n * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hl2
        exact mul_le_mul_of_nonneg_left hjn (abs_nonneg _)
      linarith
    have hnn : 0 ≤ |ξ| * SX ω := mul_nonneg (abs_nonneg _) (hSX0 ω)
    apply max_le _ (hV0 ω)
    have e1 := le_abs_self (H (m + j) ω x)
    have e2 := neg_abs_le (H m ω (T.center i))
    simp only [hVdef]
    linarith
  have hF := networkF_le_compact_exponential G (s06_fieldDensity ξ (X ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam (hV0 ω) hw hZ
  have hFlo := networkF_ge_two T (s06_fieldDensity ξ (X ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam
  have hFpos := networkF_pos T (s06_fieldDensity ξ (X ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam
  set Fv := networkF T (s06_fieldDensity ξ (X ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam with hFv
  have hC : 0 < C.val := C.property
  have heq : s06_logRatioF T ξ α m n C lam ((fun k => H k ω), X ω) =
      Real.log Fv - Real.log C.val := Real.log_div hFpos.ne' hC.ne'
  have hlo : Real.log 2 ≤ Real.log Fv - Real.log C.val := by
    have := Real.log_le_log (by positivity) hFlo
    rw [Real.log_mul (by norm_num) hC.ne'] at this
    linarith
  have hhi : Real.log Fv ≤ Real.log D + lam.val * V ω := by
    have := Real.log_le_log hFpos hF
    rwa [Real.log_mul hDpos.ne' (Real.exp_ne_zero _), Real.log_exp] at this
  have hlamV : 0 ≤ lam.val * V ω := mul_nonneg (le_trans zero_le_one lam.property) (hV0 ω)
  rw [heq, abs_le]
  constructor
  · linarith [abs_nonneg (Real.log 2), le_abs_self (Real.log 2),
      abs_nonneg (Real.log D - Real.log C.val)]
  · linarith [abs_nonneg (Real.log 2), le_abs_self (Real.log D - Real.log C.val)]

end PositiveQMetric

#print axioms PositiveQMetric.abs_s06_logRatioF_le_boxX
