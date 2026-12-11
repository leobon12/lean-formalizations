import GMCTilings.Cone.LevelAverage

/-!
# The pathwise level offset (block F)

For a family `Z_y` jointly measurable in `(y, ω)`, and **any** real function `N` of `ω`, the laws of `Z_{y + N(ω)}` and of `Z_y`, averaged over `y ∈ (a, a + L]`, differ in total variation
by at most `E[min(L, |N|)]/L`. For each `ω` this is the change of variable `y ↦ y + N(ω)` in the Lebesgue integral: no independence between `N` and `Z` enters. This is what replaces Lemma 5.6 in
Corollary 5.7(d) (Input 4.H), where `N = H_1(z)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Rerooting

open Cone

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

/-- The Lebesgue measure of `I₁ \ I₂`, for two intervals of length `L` at offset `n`. -/
theorem volume_Ioc_shift_diff_le (a n : ℝ) (L : ℝ) :
    volume (Ioc (a + n) (a + n + L) \ Ioc a (a + L)) ≤ ENNReal.ofReal (min L |n|) := by
  have h1 : volume (Ioc (a + n) (a + n + L) \ Ioc a (a + L)) ≤ ENNReal.ofReal L := by
    refine (measure_mono sdiff_subset).trans ?_
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : volume (Ioc (a + n) (a + n + L) \ Ioc a (a + L)) ≤ ENNReal.ofReal |n| := by
    refine (volume_Ioc_diff_le _ _ _ _).trans ?_
    rcases le_total 0 n with hn | hn
    · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add, abs_of_nonneg hn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [ENNReal.ofReal_of_nonpos (show a + n + L - (a + L) ≤ 0 by linarith), add_zero, abs_of_nonpos hn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rcases le_total L |n| with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem volume_Ioc_diff_shift_le (a n : ℝ) (L : ℝ) :
    volume (Ioc a (a + L) \ Ioc (a + n) (a + n + L)) ≤ ENNReal.ofReal (min L |n|) := by
  have h := volume_Ioc_shift_diff_le (a + n) (-n) L
  rw [abs_neg] at h
  have e : a + n + -n = a := by ring
  rwa [e] at h

variable {P : Measure Ω} [SFinite P] {Z : ℝ → Ω → T} {N : Ω → ℝ} {E : Set T}

/-- The averaged mass of `Z_y ∈ E`, with the offset `N`. -/
noncomputable def offsetMass (P : Measure Ω) (Z : ℝ → Ω → T) (N : Ω → ℝ) (E : Set T) (a L : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioc a (a + L), P {ω | Z (y + N ω) ω ∈ E}

omit [MeasurableSpace T] in
/-- The sections in `y`. -/
theorem measurableSet_offset_preimage [MeasurableSpace T] (hZ : Measurable (Function.uncurry Z)) (hE : MeasurableSet E) :
    MeasurableSet {p : ℝ × Ω | Z p.1 p.2 ∈ E} := hZ hE

theorem offsetMass_eq (hZ : Measurable (Function.uncurry Z)) (hN : Measurable N) (hE : MeasurableSet E) (a L : ℝ) :
    offsetMass P Z N E a L = ∫⁻ ω, volume (Ioc (a + N ω) (a + N ω + L) ∩ {y | Z y ω ∈ E}) ∂P := by
  have hm : Measurable fun p : ℝ × Ω => Z (p.1 + N p.2) p.2 :=
    hZ.comp ((measurable_fst.add (hN.comp measurable_snd)).prodMk measurable_snd)
  have hS : MeasurableSet {p : ℝ × Ω | Z (p.1 + N p.2) p.2 ∈ E} := hm hE
  have hsec : ∀ ω, MeasurableSet {y : ℝ | Z y ω ∈ E} := fun ω =>
    (hZ.comp (measurable_id.prodMk measurable_const) : Measurable fun y : ℝ => Z y ω) hE
  unfold offsetMass
  have e1 : ∀ y : ℝ, P {ω | Z (y + N ω) ω ∈ E} = P (Prod.mk y ⁻¹' {p : ℝ × Ω | Z (p.1 + N p.2) p.2 ∈ E}) := fun _ => rfl
  simp_rw [e1]
  rw [← Measure.prod_apply hS, Measure.prod_apply_symm hS]
  refine lintegral_congr fun ω => ?_
  have hsec' : MeasurableSet ((fun y : ℝ => (y, ω)) ⁻¹' {p : ℝ × Ω | Z (p.1 + N p.2) p.2 ∈ E}) :=
    measurable_prodMk_right hS
  rw [Measure.restrict_apply hsec']
  have hset : (fun y : ℝ => (y, ω)) ⁻¹' {p : ℝ × Ω | Z (p.1 + N p.2) p.2 ∈ E} ∩ Ioc a (a + L) =
      (fun y => y + N ω) ⁻¹' (Ioc (a + N ω) (a + N ω + L) ∩ {y | Z y ω ∈ E}) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h1⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨h1, by linarith, by linarith⟩
  rw [hset, measure_preimage_add_right]

theorem offsetMass_zero (hZ : Measurable (Function.uncurry Z)) (hE : MeasurableSet E) (a L : ℝ) :
    offsetMass P Z (fun _ => 0) E a L = ∫⁻ ω, volume (Ioc a (a + L) ∩ {y | Z y ω ∈ E}) ∂P := by
  rw [offsetMass_eq hZ measurable_const hE]
  simp

/-- The window comparison, in one direction. -/
theorem volume_inter_le_add (U V A : Set ℝ) : volume (U ∩ A) ≤ volume (V ∩ A) + volume (U \ V) := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro y ⟨hU, hA⟩
  by_cases hV : y ∈ V
  · exact Or.inl ⟨hV, hA⟩
  · exact Or.inr ⟨hU, hV⟩

/-- **The offset**, first direction. -/
theorem offsetMass_le (hZ : Measurable (Function.uncurry Z)) (hN : Measurable N) (hE : MeasurableSet E) (a L : ℝ) :
    offsetMass P Z N E a L ≤ offsetMass P Z (fun _ => 0) E a L + ∫⁻ ω, ENNReal.ofReal (min L |N ω|) ∂P := by
  rw [offsetMass_eq hZ hN hE, offsetMass_zero hZ hE, ← lintegral_add_right _ (by fun_prop)]
  refine lintegral_mono fun ω => (volume_inter_le_add _ (Ioc a (a + L)) _).trans ?_
  exact add_le_add le_rfl (volume_Ioc_shift_diff_le a (N ω) L)

/-- **The offset**, second direction. -/
theorem offsetMass_zero_le (hZ : Measurable (Function.uncurry Z)) (hN : Measurable N) (hE : MeasurableSet E) (a L : ℝ) :
    offsetMass P Z (fun _ => 0) E a L ≤ offsetMass P Z N E a L + ∫⁻ ω, ENNReal.ofReal (min L |N ω|) ∂P := by
  rw [offsetMass_eq hZ hN hE, offsetMass_zero hZ hE, ← lintegral_add_right _ (by fun_prop)]
  refine lintegral_mono fun ω => (volume_inter_le_add _ (Ioc (a + N ω) (a + N ω + L)) _).trans ?_
  exact add_le_add le_rfl (volume_Ioc_diff_shift_le a (N ω) L)

/-- The error, per unit length, tends to `0`, with no moment assumption on `N`. -/
theorem tendsto_lintegral_min_div {P : Measure Ω} [IsFiniteMeasure P] (hN : Measurable N) :
    Tendsto (fun L : ℝ => (ENNReal.ofReal L)⁻¹ * ∫⁻ ω, ENNReal.ofReal (min L |N ω|) ∂P) atTop (𝓝 0) := by
  have hrw : ∀ᶠ L : ℝ in atTop, (ENNReal.ofReal L)⁻¹ * ∫⁻ ω, ENNReal.ofReal (min L |N ω|) ∂P =
      ∫⁻ ω, ENNReal.ofReal (min 1 (|N ω| / L)) ∂P := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (inv_pos.2 hL).le]
    congr 1
    rcases le_total L |N ω| with h | h
    · rw [min_eq_left h, min_eq_left ((one_le_div hL).2 h), inv_mul_cancel₀ hL.ne']
    · rw [min_eq_right h, min_eq_right ((div_le_one hL).2 h)]
      field_simp
  refine Tendsto.congr' (hrw.mono fun _ h => h.symm) ?_
  have hlim : Tendsto (fun L : ℝ => ∫⁻ ω, ENNReal.ofReal (min 1 (|N ω| / L)) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun L => by fun_prop)
      (Eventually.of_forall fun L => ae_of_all _ fun ω => ?_) ?_ ?_
    · exact ENNReal.ofReal_le_one.2 (min_le_left _ _)
    · simp
    · refine ae_of_all _ fun ω => ?_
      have h1 : Tendsto (fun L : ℝ => |N ω| / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun L : ℝ => min 1 (|N ω| / L)) atTop (𝓝 (min 1 0)) := tendsto_const_nhds.min h1
      rw [min_eq_right zero_le_one] at h2
      simpa using ENNReal.tendsto_ofReal h2
  simpa using hlim

end Rerooting
end GMCTilings
