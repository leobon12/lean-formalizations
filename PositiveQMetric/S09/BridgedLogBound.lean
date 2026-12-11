import PositiveQMetric.S09.BridgedIntegrability
import PositiveQMetric.S09.BridgedConsumers

/-!
# The deterministic bound on `log(F/Cₙ)` and its `L²` integrability (bridged, SV-09.6)

`abs_s06_logRatioF_le_box`: for every network datum there are a box `Osc.box 0 R₀` and a constant
`c₀` such that for **every** family of continuous fields,
`|log(F/Cₙ)| ≤ c₀ + λ (|ξ| sup|Hₙ| + 2 Σ_{j ≤ m+n} sup|H_j| + |α| n log 2)` (suprema over the box).
This is the bound inside `integrable_s06_logRatioF_sharp`, made deterministic and reusable.
`memLp_two_s06_logRatioF_sharp`: for the sharp fields of a white noise, `log(F/Cₙ) ∈ L²`.
-/

noncomputable section

open MeasureTheory Set
open HigherDimLFPP

namespace PositiveQMetric

variable {d : ℕ}

/-- **The deterministic bound on `log(F/Cₙ)`** by compact suprema of the fields. -/
theorem abs_s06_logRatioF_le_box (T : NetworkGeometry d) (ξ α : ℝ) (m n : ℕ) (C : Scale)
    (lam : NetworkPenaltyParameter) :
    ∃ R₀ c₀ : ℝ, 0 ≤ R₀ ∧ 0 ≤ c₀ ∧ ∀ {Ω : Type*} (H : ℕ → Ω → C(Space d, ℝ)) (ω : Ω),
      |s06_logRatioF T ξ α m n C lam ((fun k => H k ω), H n ω)| ≤
        c₀ + lam.val * (|ξ| * (⨆ z : Osc.box (0 : Space d) R₀, |H n ω z|) +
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
  intro Ω H ω
  set S : ℕ → Ω → ℝ := fun j ω => ⨆ z : Osc.box (0 : Space d) R₀, |H j ω z| with hSdef
  have hS0 : ∀ j ω, 0 ≤ S j ω := fun j ω => iSup_box_abs_nonneg _ _ _
  set V : Ω → ℝ := fun ω => |ξ| * S n ω +
    (2 * ∑ j ∈ Finset.range (m + n + 1), S j ω + |α| * n * Real.log 2) with hVdef
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hV0 : ∀ ω, 0 ≤ V ω := by
    intro ω
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m + n + 1)) => hS0 j ω
    have := hS0 n ω
    simp only [hVdef]
    positivity
  have hSle : ∀ ω j, j ≤ m + n → S j ω ≤ ∑ j ∈ Finset.range (m + n + 1), S j ω := fun ω j hj =>
    Finset.single_le_sum (fun k _ => hS0 k ω) (Finset.mem_range.mpr (by omega))
  have hw : ∀ x ∈ G.graph.trace, (s06_fieldDensity ξ (H n ω)).val x ≤ Real.exp (V ω) := by
    intro x hx
    change Real.exp (ξ * H n ω x) ≤ Real.exp (V ω)
    apply Real.exp_le_exp.mpr
    have h1 : |H n ω x| ≤ S n ω := abs_le_iSup_box (hbox x (Or.inl hx))
    have h2 : ξ * H n ω x ≤ |ξ| * S n ω := by
      calc ξ * H n ω x ≤ |ξ * H n ω x| := le_abs_self _
        _ = |ξ| * |H n ω x| := abs_mul _ _
        _ ≤ |ξ| * S n ω := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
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
    have hnn : 0 ≤ |ξ| * S n ω := mul_nonneg (abs_nonneg _) (hS0 n ω)
    apply max_le _ (hV0 ω)
    have e1 := le_abs_self (H (m + j) ω x)
    have e2 := neg_abs_le (H m ω (T.center i))
    simp only [hVdef]
    linarith
  have hF := networkF_le_compact_exponential G (s06_fieldDensity ξ (H n ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam (hV0 ω) hw hZ
  have hFlo := networkF_ge_two T (s06_fieldDensity ξ (H n ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam
  have hFpos := networkF_pos T (s06_fieldDensity ξ (H n ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam
  set Fv := networkF T (s06_fieldDensity ξ (H n ω))
    (fun i => s06_fieldBarrier (fun k => H k ω) m n (T.center i) α) C lam with hFv
  have hC : 0 < C.val := C.property
  have heq : s06_logRatioF T ξ α m n C lam ((fun k => H k ω), H n ω) =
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

/-- Compact suprema of a sharp band version are in `L²` (Lemma 2.5(1), E-21). -/
theorem memLp_two_sharp_box_sup [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {H : Rd d → Ω → ℝ} (hH : IsBandVersion P W κ a 1 H)
    (x₀ : Rd d) {R : ℝ} (hR : 0 ≤ R) :
    MemLp (fun ω => ⨆ z : Osc.box x₀ R, |H z ω|) 2 P := by
  obtain ⟨C, _, hmom⟩ := sharp_field_exp_sup_abs hκ hR one_pos
  have hint := (hmom hW ha ha1 hH x₀).1
  simp only [one_mul] at hint
  have hm : Measurable (fun ω => ⨆ z : Osc.box x₀ R, |H z ω|) :=
    measurable_iSup_abs_of_continuous hH.measurable hH.continuous _
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hint.const_mul 2).mono' (hm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have h0 : 0 ≤ ⨆ z : Osc.box x₀ R, |H z ω| := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := Real.quadratic_le_exp_of_nonneg h0
  nlinarith

/-- **SV-09.6 in `L²` for the sharp fields.** -/
theorem memLp_two_s06_logRatioF_sharp [NeZero d] (Kn : NoiseKernel d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {H : ℕ → Ω → C(Space d, ℝ)}
    (hband : ∀ j : ℕ, IsBandVersion P W Kn.1 ((2 : ℝ) ^ (-(j : ℝ))) 1 (fun x ω => H j ω x))
    (T : NetworkGeometry d) (ξ α : ℝ) (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter)
    (hmeas : AEStronglyMeasurable
      (fun ω => s06_logRatioF T ξ α m n C lam ((fun k => H k ω), H n ω)) P) :
    MemLp (fun ω => s06_logRatioF T ξ α m n C lam ((fun k => H k ω), H n ω)) 2 P := by
  have := hW.isProbabilityMeasure
  obtain ⟨R₀, c₀, hR₀, hc₀, hb⟩ := abs_s06_logRatioF_le_box T ξ α m n C lam
  set S : ℕ → Ω → ℝ := fun j ω => ⨆ z : Osc.box (0 : Space d) R₀, |H j ω z| with hSdef
  have hS0 : ∀ j ω, 0 ≤ S j ω := fun j ω => Real.iSup_nonneg fun _ => abs_nonneg _
  have hS2 : ∀ j, MemLp (S j) 2 P := fun j =>
    memLp_two_sharp_box_sup Kn.2 hW (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)) (hband j) 0 hR₀
  set V : Ω → ℝ := fun ω => |ξ| * S n ω +
    (2 * ∑ j ∈ Finset.range (m + n + 1), S j ω + |α| * n * Real.log 2) with hVdef
  have hsum : MemLp (fun ω => ∑ j ∈ Finset.range (m + n + 1), S j ω) 2 P :=
    memLp_finsetSum _ fun j _ => hS2 j
  have h2 : MemLp (fun ω => 2 * ∑ j ∈ Finset.range (m + n + 1), S j ω +
      |α| * n * Real.log 2) 2 P := (hsum.const_mul 2).add (memLp_const _)
  have h3 : MemLp (fun ω => |ξ| * S n ω) 2 P := (hS2 n).const_mul _
  have hV2 : MemLp V 2 P := h3.add h2
  have h4 : MemLp (fun ω => lam.val * V ω) 2 P := hV2.const_mul _
  have hB2 : MemLp (fun ω => c₀ + lam.val * V ω) 2 P := (memLp_const c₀).add h4
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine hB2.of_le hmeas (ae_of_all _ fun ω => ?_)
  have hV0 : 0 ≤ V ω := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m + n + 1)) => hS0 j ω
    have := hS0 n ω
    simp only [hVdef]
    positivity
  have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
  have hBnn : 0 ≤ c₀ + lam.val * V ω := add_nonneg hc₀ (mul_nonneg hlam hV0)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hBnn]
  exact hb H ω

end PositiveQMetric

#print axioms PositiveQMetric.abs_s06_logRatioF_le_box
#print axioms PositiveQMetric.memLp_two_s06_logRatioF_sharp
