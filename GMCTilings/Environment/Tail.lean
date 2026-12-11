import Mathlib

/-!
# Step 6 of T5 Theorem 6.5: the tail, through sections (replaces Lemma 6.L)

On a product `(Ω × W, P ⊗ μ_W)`, with `W` the Brownian randomness and `𝒜_R` decreasing σ-algebras on `Ω` with a trivial tail (in the form
of `ExteriorTailInput`: an event agreeing up to a null set with an `𝒜_R`-event for every `R ≥ 1` has probability `0` or `1`):

* `exists_ae_eq_const_of_tail`: a real variable that agrees almost surely with an `𝒜_R`-measurable one for every `R ≥ 1` is almost
  surely constant;
* `lintegral_sub_integral_le_of_tail`: if `Z` on `Ω × W` agrees almost surely with an `𝒜_R ⊗ σ(W)`-measurable variable for every
  `R ≥ 1`, then `E|F - E F| ≤ 2 E|F - Z|` for every integrable `F` on `Ω`. For almost every Brownian path the section `Z(·, w)` is
  measurable for the tail, hence constant, and `E|F - c| ≥ E|F - E F| / 2` for every constant `c`.

This replaces T5 Lemma 6.L (the join of `σ(W)` with the decreasing `𝒜_R`): no conditional expectation given `σ(W) ∨ 𝒜_R` is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings.Environment

section Tail

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → MeasurableSpace Ω}

/-- The tail triviality hypothesis, in the form of `ExteriorTailInput`. -/
def TailTrivial (A : ℕ → MeasurableSpace Ω) (P : Measure Ω) : Prop :=
  ∀ S : Set Ω, (∀ R : ℕ, 1 ≤ R → ∃ S', MeasurableSet[A R] S' ∧ S =ᵐ[P] S') → P S = 0 ∨ P S = 1

/-- A variable which is almost surely `𝒜_R`-measurable for every `R ≥ 1` is almost surely constant, when the tail is trivial. -/
theorem exists_ae_eq_const_of_tail (hA : ∀ R, A R ≤ mΩ) (htail : TailTrivial A P) {Y : Ω → ℝ}
    (hY : ∀ R : ℕ, 1 ≤ R → ∃ Y' : Ω → ℝ, Measurable[A R] Y' ∧ Y =ᵐ[P] Y') : ∃ c : ℝ, Y =ᵐ[P] fun _ => c := by
  obtain ⟨Y₁, hY₁m, hYY₁⟩ := hY 1 le_rfl
  have hY₁ : Measurable Y₁ := hY₁m.mono (hA 1) le_rfl
  have h01 : ∀ q : ℝ, P {ω | Y₁ ω ≤ q} = 0 ∨ P {ω | Y₁ ω ≤ q} = 1 := by
    intro q
    refine htail _ fun R hR => ?_
    obtain ⟨Y', hY'm, hYY'⟩ := hY R hR
    refine ⟨{ω | Y' ω ≤ q}, hY'm measurableSet_Iic, ?_⟩
    filter_upwards [hYY', hYY₁] with ω hω hω1
    show (Y₁ ω ≤ q) = (Y' ω ≤ q)
    rw [← hω1, hω]
  have hmono : ∀ {a b : ℝ}, a ≤ b → P {ω | Y₁ ω ≤ a} ≤ P {ω | Y₁ ω ≤ b} := fun hab =>
    measure_mono fun ω hω => le_trans hω hab
  -- eventually `1` at `+∞`
  have hup : Tendsto (fun n : ℕ => P {ω | Y₁ ω ≤ n}) atTop (𝓝 (P univ)) := by
    have : (⋃ n : ℕ, {ω | Y₁ ω ≤ n}) = univ := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (Y₁ ω)
      exact ⟨n, hn⟩
    rw [← this]
    exact tendsto_measure_iUnion_atTop fun m n hmn ω hω => by
      simp only [mem_ofPred_eq] at hω ⊢
      exact le_trans hω (by exact_mod_cast hmn)
  rw [measure_univ] at hup
  obtain ⟨n₁, hn₁⟩ := (hup.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
  have hn₁' : P {ω | Y₁ ω ≤ n₁} = 1 := by
    rcases h01 n₁ with h | h
    · rw [h] at hn₁; exact absurd hn₁ (by simp)
    · exact h
  -- eventually `0` at `-∞`
  have hdown : Tendsto (fun n : ℕ => P {ω | Y₁ ω ≤ -(n : ℝ)}) atTop (𝓝 (P ∅)) := by
    have : (⋂ n : ℕ, {ω | Y₁ ω ≤ -(n : ℝ)}) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-Y₁ ω)
      exact ⟨n, by linarith⟩
    rw [← this]
    refine tendsto_measure_iInter_atTop (fun n => (measurableSet_le hY₁ measurable_const).nullMeasurableSet)
      (fun m n hmn ω hω => by
        simp only [mem_ofPred_eq] at hω ⊢
        exact le_trans hω (neg_le_neg (by exact_mod_cast hmn : (m : ℝ) ≤ n))) ⟨0, measure_ne_top _ _⟩
  rw [measure_empty] at hdown
  obtain ⟨n₀, hn₀⟩ := (hdown.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))).exists
  have hn₀' : P {ω | Y₁ ω ≤ -(n₀ : ℝ)} = 0 := by
    rcases h01 (-(n₀ : ℝ)) with h | h
    · exact h
    · rw [h] at hn₀; exact absurd hn₀ (by norm_num)
  set T : Set ℝ := {q | P {ω | Y₁ ω ≤ q} = 1} with hTdef
  have hTne : T.Nonempty := ⟨n₁, hn₁'⟩
  have hTbdd : BddBelow T := by
    refine ⟨-(n₀ : ℝ), fun q hq => ?_⟩
    by_contra hlt
    have := hmono (not_le.1 hlt).le
    rw [hn₀', show P {ω | Y₁ ω ≤ q} = 1 from hq] at this
    exact absurd this (by norm_num)
  have hlt : P {ω | Y₁ ω < sInf T} = 0 := by
    refine measure_mono_null (t := ⋃ q : ℚ, {ω | (q : ℝ) < sInf T ∧ Y₁ ω ≤ q}) (fun ω hω => ?_)
      (measure_iUnion_null fun q => ?_)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Y₁ ω < sInf T from hω)
      exact mem_iUnion.2 ⟨q, hq2, hq1.le⟩
    · by_cases hq : (q : ℝ) < sInf T
      · have hqT : (q : ℝ) ∉ T := fun h => absurd (csInf_le hTbdd h) (not_le.2 hq)
        have h0 : P {ω | Y₁ ω ≤ q} = 0 := (h01 q).resolve_right hqT
        exact measure_mono_null (fun ω hω => hω.2) h0
      · exact measure_mono_null (fun ω hω => absurd hω.1 hq) measure_empty
  have hgt : P {ω | sInf T < Y₁ ω} = 0 := by
    refine measure_mono_null (t := ⋃ q : ℚ, {ω | sInf T < (q : ℝ) ∧ (q : ℝ) < Y₁ ω}) (fun ω hω => ?_)
      (measure_iUnion_null fun q => ?_)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show sInf T < Y₁ ω from hω)
      exact mem_iUnion.2 ⟨q, hq1, hq2⟩
    · by_cases hq : sInf T < (q : ℝ)
      · obtain ⟨t, htT, htq⟩ := exists_lt_of_csInf_lt hTne hq
        have h1 : P {ω | Y₁ ω ≤ q} = 1 := le_antisymm prob_le_one
          (le_trans (le_of_eq (show P {ω | Y₁ ω ≤ t} = 1 from htT).symm) (hmono htq.le))
        have h0 : P {ω | Y₁ ω ≤ q}ᶜ = 0 := by
          rw [prob_compl_eq_zero_iff (measurableSet_le hY₁ measurable_const)]
          exact h1
        exact measure_mono_null (fun ω hω => by simpa using hω.2) h0
      · exact measure_mono_null (fun ω hω => absurd hω.1 hq) measure_empty
  refine ⟨sInf T, ?_⟩
  filter_upwards [hYY₁, measure_eq_zero_iff_ae_notMem.1 hlt, measure_eq_zero_iff_ae_notMem.1 hgt] with ω h1 h2 h3
  rw [h1]
  exact le_antisymm (not_lt.1 h3) (not_lt.1 h2)

variable {W : Type*} [mW : MeasurableSpace W] {μW : Measure W} [IsProbabilityMeasure μW]

/-- `E|F - E F| ≤ 2 E|F - c|` for every constant `c`. -/
lemma lintegral_sub_integral_le (F : Ω → ℝ) (hF : Integrable F P) (c : ℝ) :
    ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ 2 * ∫⁻ ω, ‖F ω - c‖ₑ ∂P := by
  have h1 : ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ ∫⁻ ω, ‖F ω - c‖ₑ ∂P + ‖c - ∫ x, F x ∂P‖ₑ := by
    calc ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ ∫⁻ ω, (‖F ω - c‖ₑ + ‖c - ∫ x, F x ∂P‖ₑ) ∂P :=
          lintegral_mono fun ω => by
            calc ‖F ω - ∫ x, F x ∂P‖ₑ = ‖(F ω - c) + (c - ∫ x, F x ∂P)‖ₑ := by ring_nf
              _ ≤ ‖F ω - c‖ₑ + ‖c - ∫ x, F x ∂P‖ₑ := enorm_add_le _ _
      _ = ∫⁻ ω, ‖F ω - c‖ₑ ∂P + ‖c - ∫ x, F x ∂P‖ₑ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h2 : ‖c - ∫ x, F x ∂P‖ₑ ≤ ∫⁻ ω, ‖F ω - c‖ₑ ∂P := by
    have e : c - ∫ x, F x ∂P = ∫ x, (c - F x) ∂P := by
      rw [integral_sub (integrable_const c) hF]
      simp
    rw [e]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun ω => ?_
    rw [← enorm_neg, neg_sub]
  calc ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ ∫⁻ ω, ‖F ω - c‖ₑ ∂P + ∫⁻ ω, ‖F ω - c‖ₑ ∂P := h1.trans (by gcongr)
    _ = 2 * ∫⁻ ω, ‖F ω - c‖ₑ ∂P := by rw [two_mul]

/-- **Step 6 of Theorem 6.5.** If `Z` on `Ω × W` is, for every `R ≥ 1`, almost surely equal to an `𝒜_R ⊗ σ(W)`-measurable variable,
then `E|F - E F| ≤ 2 E|F - Z|`. -/
theorem lintegral_sub_integral_le_of_tail (hA : ∀ R, A R ≤ mΩ) (htail : TailTrivial A P) {F : Ω → ℝ} (hF : Integrable F P)
    {Z : Ω × W → ℝ} (hZ : Measurable Z)
    (hZR : ∀ R : ℕ, 1 ≤ R → ∃ Z' : Ω × W → ℝ, Measurable[(A R).prod mW] Z' ∧ Z =ᵐ[P.prod μW] Z') :
    ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ≤ 2 * ∫⁻ x, ‖F x.1 - Z x‖ₑ ∂(P.prod μW) := by
  choose! Z' hZ'm hZZ' using hZR
  have hZ'm' : ∀ R, 1 ≤ R → Measurable (Z' R) := fun R hR =>
    (hZ'm R hR).mono (sup_le_sup (MeasurableSpace.comap_mono (hA R)) le_rfl) le_rfl
  -- almost every section agrees with the measurable versions, for all `R`
  have hsec : ∀ᵐ w ∂μW, ∀ R : ℕ, 1 ≤ R → ∀ᵐ ω ∂P, Z (ω, w) = Z' R (ω, w) := by
    rw [ae_all_iff]
    intro R
    by_cases hR : 1 ≤ R
    · have hset : MeasurableSet {x : Ω × W | Z x = Z' R x} := measurableSet_eq_fun hZ (hZ'm' R hR)
      have h := (Measure.ae_prod_mem_iff_ae_ae_mem hset).1 (hZZ' R hR)
      have h' := (Measure.ae_ae_comm (p := fun ω w => Z (ω, w) = Z' R (ω, w)) hset).1 h
      filter_upwards [h'] with w hw _
      exact hw
    · exact Filter.Eventually.of_forall fun w h => absurd h hR
  have hconst : ∀ᵐ w ∂μW, ∃ c : ℝ, (fun ω => Z (ω, w)) =ᵐ[P] fun _ => c := by
    filter_upwards [hsec] with w hw
    refine exists_ae_eq_const_of_tail hA htail fun R hR => ⟨fun ω => Z' R (ω, w), ?_, hw R hR⟩
    exact (hZ'm R hR).comp (@measurable_prodMk_right Ω W (A R) mW w)
  have hFm : AEMeasurable F P := hF.aemeasurable
  have hmeas : AEMeasurable (fun x : Ω × W => ‖F x.1 - Z x‖ₑ) (P.prod μW) :=
    ((hFm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub hZ.aemeasurable).enorm
  have hmeas' : AEMeasurable (Function.uncurry fun (w : W) (ω : Ω) => ‖F ω - Z (ω, w)‖ₑ) (μW.prod P) :=
    ((hFm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hZ.comp measurable_swap).aemeasurable).enorm
  calc ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P = ∫⁻ _w, ∫⁻ ω, ‖F ω - ∫ x, F x ∂P‖ₑ ∂P ∂μW := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ w, 2 * ∫⁻ ω, ‖F ω - Z (ω, w)‖ₑ ∂P ∂μW := by
        refine lintegral_mono_ae ?_
        filter_upwards [hconst] with w ⟨c, hc⟩
        have hc' : ∀ᵐ ω ∂P, ‖F ω - Z (ω, w)‖ₑ = ‖F ω - c‖ₑ := hc.mono fun ω hω => by
          simp only at hω; rw [hω]
        rw [lintegral_congr_ae hc']
        exact lintegral_sub_integral_le F hF c
    _ = 2 * ∫⁻ w, ∫⁻ ω, ‖F ω - Z (ω, w)‖ₑ ∂P ∂μW := lintegral_const_mul' _ _ ENNReal.ofNat_ne_top
    _ = 2 * ∫⁻ ω, ∫⁻ w, ‖F ω - Z (ω, w)‖ₑ ∂μW ∂P := by rw [lintegral_lintegral_swap hmeas']
    _ = 2 * ∫⁻ x, ‖F x.1 - Z x‖ₑ ∂(P.prod μW) := by rw [lintegral_prod _ hmeas]

end Tail

end GMCTilings.Environment
