import PositiveQMetric.S04.FunctionalQuantileTransfer
import PositiveQMetric.S04.CutoffQuantiles
import PositiveQMetric.S04.Inputs
import PositiveQMetric.Prelim.E22ApproximationInput
import PositiveQMetric.Prelim.E22Levels

/-!
# SV-04.4: convolution cutoffs and bounded real shifts

Paper Lemma 4.2, (4.6)–(4.7), text lines 990–1002. The only field-error
input is precisely Lemma 2.6. Comparing to sharp depth `n+1` includes depth
zero without assuming a nondegenerate Gaussian concentration at sharp zero.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open scoped ENNReal NNReal

namespace PositiveQMetric

theorem stationary_bounded_shift_approximation {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (ρ : Mollifier d)
    {Hfine : Ω → Distribution d} {H : ℕ → Space d → Ω → ℝ}
    (hH : ∀ n : ℕ, IsSharpVersion P W K n (H n))
    (hcouple : E21RegularizationCouplingInput P ρ Hfine H) {R : ℝ} (hR : 0 ≤ R) :
    E22ApproximationInput P (fun n => H (n + 1))
      (fun u : Icc (0 : ℝ≥0) 1 => fun n z ω =>
        stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z) R := by
  intro δ hδ0 hδ1
  let ε := δ.toReal / 2
  have hδfin : δ ≠ ∞ := (lt_trans hδ1 ENNReal.one_lt_top).ne
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (ENNReal.toReal_pos hδ0.ne' hδfin) (by norm_num)
  let V := Osc.box (0 : Space d) R
  have hV : IsCompact V := Osc.isCompact_box _ _
  obtain ⟨A, hA, hcouple⟩ := hcouple V hV.isBounded ε hε
  obtain ⟨B, hB, hband⟩ := sharp_cutoff_difference_prob K V hV.isBounded hε
  refine ⟨A + B * Real.sqrt 2, by positivity, ?_⟩
  intro u n
  have hs : Real.sqrt (((n + 1 - n : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) ≤
      Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := by
    have he : n + 1 - n = 1 := by omega
    rw [he]
    simp only [Nat.cast_one, one_mul, Nat.cast_add]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have hbudget : ENNReal.ofReal ε + ENNReal.ofReal ε = δ := by
    rw [← ENNReal.ofReal_add hε.le hε.le]
    dsimp [ε]
    rw [show δ.toReal / 2 + δ.toReal / 2 = δ.toReal by ring, ENNReal.ofReal_toReal hδfin]
  apply (measure_mono (t :=
    {ω | ∃ z ∈ V, A * Real.sqrt ((n : ℝ) + 1) <
      |stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z - H n z ω|} ∪
    {ω | ∃ z ∈ V, B * Real.sqrt (((n + 1 - n : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) <
      |H (n + 1) z ω - H n z ω|}) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (hcouple n u u.property.2)
        (hband hW H hH n (n + 1) (by omega))).trans hbudget.le))
  intro ω hω
  obtain ⟨z, hz, he⟩ := hω
  by_cases ha : A * Real.sqrt ((n : ℝ) + 1) <
      |stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z - H n z ω|
  · exact Or.inl ⟨z, hz, ha⟩
  · right
    refine ⟨z, hz, ?_⟩
    have ha' := not_lt.mp ha
    have htri := abs_sub_le (stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z)
      (H n z ω) (H (n + 1) z ω)
    rw [abs_sub_comm (H n z ω) (H (n + 1) z ω)] at htri
    have hb := mul_le_mul_of_nonneg_left hs hB.le
    change (A + B * Real.sqrt 2) * Real.sqrt ((n : ℝ) + 1) <
      |stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z - H (n + 1) z ω| at he
    nlinarith

/-- A source §2 compact approximation transfers any positive log-Lipschitz
functional's fixed quantile, uniformly in its bounded-shift/model tag. -/
theorem approximated_functional_quantile_comparison {d : ℕ} [NeZero d]
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : ∀ n : ℕ, IsSharpVersion P W K n (H n))
    (field : α → ℕ → Space d → Ω → ℝ)
    (hc : ∀ tag n ω, Continuous fun z => field tag n z ω)
    (hm : ∀ tag n z, Measurable (field tag n z)) {R : ℝ}
    (happrox : E22ApproximationInput P (fun n => H (n + 1)) field R)
    {V : Set (Space d)} (hV : IsCompact V) (hVR : V ⊆ Osc.box (0 : Space d) R)
    {ξ : ℝ} (hξ : 0 < ξ) (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ tag n,
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => field tag n z ω) (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => H (n + 1) z ω) (ENNReal.ofReal q))| ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨δ, lo, hi, hδ0, hδ1, hlo0, hlo1, hhi0, hhi1, hup, hlow⟩ :=
    e22_probability_margins (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
  obtain ⟨A, hA, herror⟩ := happrox δ hδ0 hδ1
  let F := quantileConst lo.toReal + quantileConst hi.toReal + 2 * quantileConst q
  have hF : 0 ≤ F := by
    have h1 := quantileConst_nonneg lo.toReal
    have h2 := quantileConst_nonneg hi.toReal
    have h3 := quantileConst_nonneg q
    dsimp [F]
    positivity
  refine ⟨ξ * A + ξ * Real.sqrt (Real.log 2) * F, by positivity, fun tag n => ?_⟩
  have hbase : IsBandVersion P W K.1 ((2 : ℝ) ^ (n + 1))⁻¹ 1 (H (n + 1)) := by
    simpa only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] using hH (n + 1)
  have ha1 : ((2 : ℝ) ^ (n + 1))⁻¹ < 1 :=
    (inv_lt_one₀ (by positivity)).mpr (one_lt_pow₀ one_lt_two (by omega))
  have herr : P {ω | ∃ z ∈ V, A * Real.sqrt ((n : ℝ) + 1) <
      |field tag n z ω - H (n + 1) z ω|} ≤ δ :=
    (measure_mono (fun ω hω => by
      obtain ⟨z, hz, he⟩ := hω; exact ⟨z, hVR hz, he⟩)).trans (herror tag n)
  have hh := functional_quantile_of_field_error hW K (by positivity) ha1 hbase
    (hc tag n) (hm tag n) hV hξ Φ hΦ hpos (by positivity : 0 ≤ A * Real.sqrt ((n : ℝ) + 1)) herr
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1)
    hlo0 hlo1 hhi0 hhi1
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans hup)
    ((add_le_add le_rfl (show δ ≤ δ + δ from le_add_self)).trans_lt hlow)
  have he : Real.sqrt (Real.log (1 / (((2 : ℝ) ^ (n + 1))⁻¹))) =
      Real.sqrt (Real.log 2) * Real.sqrt ((n : ℝ) + 1) := by
    rw [one_div, inv_inv, Real.log_pow, Nat.cast_add, Nat.cast_one,
      mul_comm, Real.sqrt_mul (Real.log_nonneg (by norm_num))]
  simpa only [ENNReal.toReal_ofReal hq0.le, he, F, mul_add, add_mul, mul_assoc,
    mul_left_comm, mul_comm] using hh

theorem approximated_functional_quantile_short_shift {d : ℕ} [NeZero d]
    {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : ℕ → Space d → Ω → ℝ} (hH : ∀ n : ℕ, IsSharpVersion P W K n (H n))
    (field : α → ℕ → Space d → Ω → ℝ)
    (hc : ∀ tag n ω, Continuous fun z => field tag n z ω)
    (hm : ∀ tag n z, Measurable (field tag n z)) {R : ℝ}
    (happrox : E22ApproximationInput P (fun n => H (n + 1)) field R)
    {V : Set (Space d)} (hV : IsCompact V) (hVR : V ⊆ Osc.box (0 : Space d) R)
    {ξ : ℝ} (hξ : 0 < ξ) (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ tag, ∀ j n : ℕ, j < n →
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => field tag n z ω) (ENNReal.ofReal q)) -
        Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => field tag j z ω) (ENNReal.ofReal q))| ≤
        C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1)) := by
  obtain ⟨A, hA, ha⟩ := approximated_functional_quantile_comparison hW K hH field hc hm
    happrox hV hVR hξ Φ hΦ hpos hq0 hq1
  obtain ⟨B, hB, hb⟩ := sharp_functional_quantile_short_shift K hV hξ Φ hΦ hpos hq0 hq1
  refine ⟨2 * A + B * Real.sqrt 2, by positivity, fun tag j n hjn => ?_⟩
  let f := fun k => Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => Φ fun z => field tag k z ω) (ENNReal.ofReal q))
  let g := fun k => Real.log (LQGMetric.lowerQuantile
    (P.map fun ω => Φ fun z => H (k + 1) z ω) (ENNReal.ofReal q))
  let r := Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1))
  have hg := hb hW H hH (j + 1) (n + 1) (by omega)
  have he : n + 1 - (j + 1) = n - j := by omega
  rw [he] at hg
  have hs : Real.sqrt (((n - j : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) ≤ Real.sqrt 2 * r := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    simp only [Nat.cast_add, Nat.cast_one]
    have := Nat.cast_nonneg (α := ℝ) (n - j)
    have := Nat.cast_nonneg (α := ℝ) n
    nlinarith
  have hgap : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - j by omega)
  have hn : Real.sqrt ((n : ℝ) + 1) ≤ r := Real.sqrt_le_sqrt (by
    have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have hj : Real.sqrt ((j : ℝ) + 1) ≤ r :=
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hjn.le 1)).trans hn
  have htri : |f n - f j| ≤ |f n - g n| + |g n - g j| + |f j - g j| := by
    calc
      _ ≤ |f n - g n| + |g n - f j| := abs_sub_le _ _ _
      _ ≤ |f n - g n| + (|g n - g j| + |g j - f j|) := by
        gcongr
        exact abs_sub_le _ _ _
      _ = _ := by rw [abs_sub_comm (g j) (f j)]; ring
  have h₁ := ha tag n
  have h₂ := ha tag j
  change |f n - f j| ≤ (2 * A + B * Real.sqrt 2) * r
  change |f n - g n| ≤ _ at h₁
  change |f j - g j| ≤ _ at h₂
  change |g n - g j| ≤ _ at hg
  nlinarith [mul_le_mul_of_nonneg_left hs hB.le,
    mul_le_mul_of_nonneg_left hn hA.le, mul_le_mul_of_nonneg_left hj hA.le]

/-- Both assertions of (4.6)–(4.7) for the shared stationary convolution
field, including integer zero. The only outstanding input is §2 Lemma 2.6. -/
theorem stationary_functional_quantile_cutoff_shifts {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (ρ : Mollifier d) {Hfine : Ω → Distribution d} (hmFine : Measurable Hfine)
    {H : ℕ → Space d → Ω → ℝ} (hH : ∀ n : ℕ, IsSharpVersion P W K n (H n))
    (hcouple : E21RegularizationCouplingInput P ρ Hfine H)
    {V : Set (Space d)} (hV : IsCompact V) {ξ : ℝ} (hξ : 0 < ξ)
    (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j n : ℕ, j < n →
        |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))) (ENNReal.ofReal q)) -
          Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (j : ℝ≥0) (Hfine ω))) (ENNReal.ofReal q))| ≤
          C * Real.sqrt (((n - j : ℕ) : ℝ) * ((n : ℝ) + 1))) ∧
      (∀ n : ℕ, ∀ u : ℝ≥0, u ≤ 1 →
        |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω))) (ENNReal.ofReal q)) -
          Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))) (ENNReal.ofReal q))| ≤
          C * Real.sqrt ((n : ℝ) + 1)) := by
  obtain ⟨R, hR, hbound⟩ := hV.isBounded.exists_pos_norm_le
  have hVR : V ⊆ Osc.box (0 : Space d) R := fun z hz i => by
    simpa using (HigherDimLFPP.DGZ.abs_apply_le_norm z i).trans (hbound z hz)
  have happ := stationary_bounded_shift_approximation hW K ρ hH hcouple hR.le
  have hc : ∀ (u : Icc (0 : ℝ≥0) 1) (n : ℕ) ω,
      Continuous fun z => stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z :=
    fun u n ω => continuous_stationaryField ρ _ _
  have hm : ∀ (u : Icc (0 : ℝ≥0) 1) (n : ℕ) z,
      Measurable fun ω => stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z :=
    fun u n z => (measurable_stationaryField ρ _).comp (hmFine.prodMk measurable_const)
  obtain ⟨A, hA, ha⟩ := approximated_functional_quantile_short_shift hW K hH _ hc hm
    happ hV hVR hξ Φ hΦ hpos hq0 hq1
  obtain ⟨B, hB, hb⟩ := approximated_functional_quantile_comparison hW K hH _ hc hm
    happ hV hVR hξ Φ hΦ hpos hq0 hq1
  let u₀ : Icc (0 : ℝ≥0) 1 := ⟨0, by simp⟩
  refine ⟨A + 2 * B, by positivity, ?_, ?_⟩
  · intro j n hjn
    have hh := ha u₀ j n hjn
    simp only [u₀, add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · intro n u hu
    have h₁ := hb (⟨u, ⟨bot_le, hu⟩⟩ : Icc (0 : ℝ≥0) 1) n
    have h₂ := hb u₀ n
    simp only [u₀, add_zero] at h₁ h₂
    have htri := abs_sub_le
      (Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => Φ (stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω))) (ENNReal.ofReal q)))
      (Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => Φ fun z => H (n + 1) z ω) (ENNReal.ofReal q)))
      (Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => Φ (stationaryField ρ (n : ℝ≥0) (Hfine ω))) (ENNReal.ofReal q)))
    rw [abs_sub_comm (Real.log (LQGMetric.lowerQuantile
      (P.map fun ω => Φ fun z => H (n + 1) z ω) (ENNReal.ofReal q)))] at htri
    nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]

end PositiveQMetric

#print axioms PositiveQMetric.stationary_bounded_shift_approximation
#print axioms PositiveQMetric.approximated_functional_quantile_comparison
#print axioms PositiveQMetric.approximated_functional_quantile_short_shift
#print axioms PositiveQMetric.stationary_functional_quantile_cutoff_shifts
