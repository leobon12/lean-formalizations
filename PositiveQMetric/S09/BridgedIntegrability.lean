import PositiveQMetric.S09.NetworkRegularity
import PositiveQMetric.S06.Concentration
import PositiveQMetric.Prelim.E21SharpMoment

/-!
# Integrability of `log F` for the sharp fields (SV-09.6, bridged)

Blueprint step SV-09.6 ("`log F` is measurable and belongs to `L²` … Lemma 2.5 supplies every
needed finite moment"); paper Proposition 9.3, text lines 1875–1896.

For the sharp model (`Xₙ = Hₙ`, each `H_j` a continuous band version of the white noise on
`(2^{-j}, 1)`), the literal `log(Fₙ,ₘ,λ/Cₙ)` (`s06_logRatioF`) is integrable on the noise space:
one deterministic marked network bounds `F` by `D e^{λV}` with
`V = |ξ| sup|Hₙ| + 2 Σ_{j ≤ m+n} sup|H_j| + |α| n log 2` (compact suprema on a box containing the
network and both centers), while `F ≥ 2Cₙ`; every compact supremum is integrable by E-21's
Lemma 2.5(1) (`sharp_field_exp_sup_abs`). Measurability is a hypothesis (it holds along the
coordinate realization; see `network_bernstein_bridged_sharp`).
-/

noncomputable section

open MeasureTheory Set
open HigherDimLFPP

namespace PositiveQMetric

variable {d : ℕ}

theorem abs_le_iSup_box {f : C(Space d, ℝ)} {x₀ : Space d} {R : ℝ} {x : Space d}
    (hx : x ∈ Osc.box x₀ R) : |f x| ≤ ⨆ z : Osc.box x₀ R, |f z| := by
  obtain ⟨M, hM⟩ := (Osc.isCompact_box x₀ R).bddAbove_image
    (continuous_abs.comp f.continuous).continuousOn
  exact le_ciSup (f := fun z : Osc.box x₀ R => |f z|)
    ⟨M, by rintro _ ⟨z, rfl⟩; exact hM ⟨z, z.2, rfl⟩⟩ ⟨x, hx⟩

theorem iSup_box_abs_nonneg (f : C(Space d, ℝ)) (x₀ : Space d) (R : ℝ) :
    0 ≤ ⨆ z : Osc.box x₀ R, |f z| :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- Compact suprema of a sharp band version are integrable (Lemma 2.5(1), E-21). -/
theorem integrable_sharp_box_sup [NeZero d] {κ : Rd d → ℝ} (hκ : IsLFPPKernel κ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {H : Rd d → Ω → ℝ} (hH : IsBandVersion P W κ a 1 H)
    (x₀ : Rd d) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun ω => ⨆ z : Osc.box x₀ R, |H z ω|) P := by
  obtain ⟨C, _, hmom⟩ := sharp_field_exp_sup_abs hκ hR one_pos
  have hint := (hmom hW ha ha1 hH x₀).1
  simp only [one_mul] at hint
  have hm : AEStronglyMeasurable (fun ω => ⨆ z : Osc.box x₀ R, |H z ω|) P := by
    have := hint.aestronglyMeasurable.aemeasurable.log
    simpa only [Real.log_exp] using this.aestronglyMeasurable
  refine hint.mono' hm (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  linarith [Real.add_one_le_exp (⨆ z : Osc.box x₀ R, |H z ω|)]

/-- **SV-09.6 for the sharp fields:** the literal `log(F/Cₙ)` is integrable. -/
theorem integrable_s06_logRatioF_sharp [NeZero d] (Kn : NoiseKernel d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {H : ℕ → Ω → C(Space d, ℝ)}
    (hband : ∀ j : ℕ, IsBandVersion P W Kn.1 ((2 : ℝ) ^ (-(j : ℝ))) 1 (fun x ω => H j ω x))
    (T : NetworkGeometry d) (ξ α : ℝ) (m n : ℕ) (C : Scale) (lam : NetworkPenaltyParameter)
    (hmeas : AEStronglyMeasurable
      (fun ω => s06_logRatioF T ξ α m n C lam ((fun k => H k ω), H n ω)) P) :
    Integrable (fun ω => s06_logRatioF T ξ α m n C lam ((fun k => H k ω), H n ω)) P := by
  have := hW.isProbabilityMeasure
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
  set S : ℕ → Ω → ℝ := fun j ω => ⨆ z : Osc.box (0 : Space d) R₀, |H j ω z| with hSdef
  have hS0 : ∀ j ω, 0 ≤ S j ω := fun j ω => iSup_box_abs_nonneg _ _ _
  have hSi : ∀ j, Integrable (S j) P := fun j =>
    integrable_sharp_box_sup Kn.2 hW (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)) (hband j) 0 hR₀0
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
  set D : ℝ := (Measure.hausdorffMeasure 1).real G.graph.trace + 2 * C.val with hD
  have hDpos : 0 < D := add_pos_of_nonneg_of_pos measureReal_nonneg (by linarith [C.property])
  have hbound : ∀ ω, |s06_logRatioF T ξ α m n C lam ((fun k => H k ω), H n ω)| ≤
      |Real.log 2| + |Real.log D - Real.log C.val| + lam.val * V ω := by
    intro ω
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
  have hVi : Integrable V P := by
    simp only [hVdef]
    exact ((hSi n).const_mul _).add
      (((integrable_finsetSum _ fun j _ => hSi j).const_mul 2).add (integrable_const _))
  have hB : Integrable (fun ω => (|Real.log 2| + |Real.log D - Real.log C.val|) +
      lam.val * V ω) P := (integrable_const _).add (hVi.const_mul lam.val)
  refine Integrable.mono' hB hmeas (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact hbound ω

end PositiveQMetric

#print axioms PositiveQMetric.integrable_sharp_box_sup
#print axioms PositiveQMetric.integrable_s06_logRatioF_sharp
