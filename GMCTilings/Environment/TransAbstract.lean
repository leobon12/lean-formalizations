import GMCTilings.Environment.Tail

/-!
# The skeleton of T5 Theorem 6.5 (Steps 3, 5 and 6), as pure measure theory

On `(Ω × W, P ⊗ μ_W)`, with decreasing σ-algebras `𝒜_R` on `Ω` with a trivial tail (`TailTrivial`):

* `lintegral_sub_integral_le_of_averages`: let `F` be integrable on `Ω`, and let `A_n` be averages on `Ω × W` which converge in `L¹`,
  stay within `η` of `F` in `L¹` (Step 3), and are, for every `R ≥ 1`, asymptotically `L¹`-close to `𝒜_R ⊗ σ(W)`-measurable variables
  (Step 5). Then `E|F - E F| ≤ 2η` (Step 6, through `lintegral_sub_integral_le_of_tail`).
* `ae_eq_integral_of_forall_lintegral_le`: if `E|F - E F| ≤ 2η` for every `η > 0`, then `F = E F` almost surely.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings.Environment

section Abstract

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → MeasurableSpace Ω}
variable {W : Type*} [mW : MeasurableSpace W] {μW : Measure W} [IsProbabilityMeasure μW]

/-- The triangle inequality for `∫⁻ ‖f - h‖ₑ`, with `g - h` measurable. -/
lemma lintegral_enorm_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X} (f g h : X → ℝ) (hgh : Measurable fun x => g x - h x) :
    ∫⁻ x, ‖f x - h x‖ₑ ∂μ ≤ ∫⁻ x, ‖f x - g x‖ₑ ∂μ + ∫⁻ x, ‖g x - h x‖ₑ ∂μ := by
  rw [← lintegral_add_right _ hgh.enorm]
  refine lintegral_mono fun x => ?_
  calc ‖f x - h x‖ₑ = ‖(f x - g x) + (g x - h x)‖ₑ := by ring_nf
    _ ≤ ‖f x - g x‖ₑ + ‖g x - h x‖ₑ := enorm_add_le _ _

/-- A sequence converging in `L¹` (as `∫⁻ ‖·‖ₑ`) has an almost everywhere convergent subsequence. -/
lemma exists_seq_tendsto_ae_of_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (h : Tendsto (fun n => ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) := by
  have h' : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0) := by
    simpa only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply] using h
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (hf n).aestronglyMeasurable)
    hg.aestronglyMeasurable h').exists_seq_tendsto_ae

/-- **Theorem 6.5, Steps 3, 5 and 6.** -/
theorem lintegral_sub_integral_le_of_averages (hA : ∀ R, A R ≤ mΩ) (htail : TailTrivial A P) {F : Ω → ℝ} (hF : Integrable F P)
    {η : ℝ≥0∞} {Av : ℕ → Ω × W → ℝ} (hAv : ∀ n, Measurable (Av n)) {Z : Ω × W → ℝ} (hZ : Measurable Z)
    (hconv : Tendsto (fun n => ∫⁻ x, ‖Av n x - Z x‖ₑ ∂(P.prod μW)) atTop (𝓝 0))
    (hclose : ∀ᶠ n in atTop, ∫⁻ x, ‖F x.1 - Av n x‖ₑ ∂(P.prod μW) ≤ η)
    (hext : ∀ R : ℕ, 1 ≤ R → ∃ B : ℕ → Ω × W → ℝ, (∀ n, Measurable[(A R).prod mW] (B n)) ∧
      Tendsto (fun n => ∫⁻ x, ‖Av n x - B n x‖ₑ ∂(P.prod μW)) atTop (𝓝 0)) :
    ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ 2 * η := by
  -- Step 3: `E|F - Z| ≤ η`
  have hFZ : ∫⁻ x, ‖F x.1 - Z x‖ₑ ∂(P.prod μW) ≤ η := by
    have hle : ∀ᶠ n in atTop, ∫⁻ x, ‖F x.1 - Z x‖ₑ ∂(P.prod μW) ≤ η + ∫⁻ x, ‖Av n x - Z x‖ₑ ∂(P.prod μW) :=
      hclose.mono fun n hn =>
        (lintegral_enorm_sub_le (fun x => F x.1) (Av n) Z ((hAv n).sub hZ)).trans (by gcongr)
    have hlim : Tendsto (fun n => η + ∫⁻ x, ‖Av n x - Z x‖ₑ ∂(P.prod μW)) atTop (𝓝 (η + 0)) :=
      tendsto_const_nhds.add hconv
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim hle
  -- Step 5: `Z` is measurable for every `𝒜_R ⊗ σ(W)`, up to a null set
  have hZR : ∀ R : ℕ, 1 ≤ R → ∃ Z' : Ω × W → ℝ, Measurable[(A R).prod mW] Z' ∧ Z =ᵐ[P.prod μW] Z' := by
    intro R hR
    obtain ⟨B, hBm, hB⟩ := hext R hR
    have hBm' : ∀ n, Measurable (B n) := fun n =>
      (hBm n).mono (sup_le_sup (MeasurableSpace.comap_mono (hA R)) le_rfl) le_rfl
    have hBZ : Tendsto (fun n => ∫⁻ x, ‖B n x - Z x‖ₑ ∂(P.prod μW)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n => ∫⁻ x, ‖B n x - Av n x‖ₑ ∂(P.prod μW) + ∫⁻ x, ‖Av n x - Z x‖ₑ ∂(P.prod μW)) atTop
          (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ hconv
        refine hB.congr fun n => lintegral_congr fun x => ?_
        rw [← enorm_neg, neg_sub]
      rw [add_zero] at hsum
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le)
        fun n => lintegral_enorm_sub_le (B n) (Av n) Z ((hAv n).sub hZ)
    obtain ⟨ns, -, hns⟩ := exists_seq_tendsto_ae_of_lintegral (fun n => hBm' n) hZ hBZ
    refine ⟨fun x => limsup (fun i => B (ns i) x) atTop, ?_, ?_⟩
    · exact Measurable.limsup (mδ := (A R).prod mW) (f := fun i => B (ns i)) fun i => hBm (ns i)
    · filter_upwards [hns] with x hx
      exact hx.limsup_eq.symm
  calc ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ 2 * ∫⁻ x, ‖F x.1 - Z x‖ₑ ∂(P.prod μW) :=
        lintegral_sub_integral_le_of_tail hA htail hF hZ hZR
    _ ≤ 2 * η := by gcongr

/-- If `E|F - E F| ≤ 2η` for every `η > 0`, then `F = E F` almost surely. -/
lemma ae_eq_integral_of_forall_lintegral_le {F : Ω → ℝ} (hF : AEMeasurable F P)
    (h : ∀ η : ℝ≥0∞, 0 < η → ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ 2 * η) : ∀ᵐ ω ∂P, F ω = ∫ x, F x ∂P := by
  have h0 : ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
    calc ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ 2 * ((ε : ℝ≥0∞) / 2) := h _ hε2
      _ = 0 + ε := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, zero_add]
  have hm : AEMeasurable (fun ω => ‖F ω - ∫ x, F x ∂P‖ₑ) P := (hF.sub aemeasurable_const).enorm
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h0] with ω hω
  simpa [sub_eq_zero] using hω

end Abstract

end GMCTilings.Environment
