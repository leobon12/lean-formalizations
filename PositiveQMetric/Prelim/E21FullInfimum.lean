import PositiveQMetric.Prelim.E21StationaryVariance
import PositiveQMetric.Prelim.E21StationaryIncrement
import PositiveQMetric.Prelim.E21LinearMean
import PositiveQMetric.S05.B_Inputs
import PositiveQMetric.S05.FieldSplit
import HigherDimLQGMetric.KernelIndep.GenericSup
import HigherDimLFPP.Exist.Discretize

/-! The full-field infimum tail of §5 (`FullInfimumTailInput`, paper text lines 1245–1250)
for the actual stationary convolution field `X_n = H_{0,∞} * ρ_(2^-n)` (`convField`):
on a bounded set `V`, `inf_V X_n` has mean at least `-K(n+1)` and a Gaussian lower tail
with variance parameter `K(n+1)`, uniformly in `n` (including `n = 0`).

This is Lemma 2.4 applied to the supremum, with the mean bound of Lemma 2.5(1), and it
uses only the two proved kernel estimates of the convolution integrand:
* P1 `convolutionVector_norm_sq_le`: point variance `≤ n log 2 + C`;
* P2 `convolutionVector_sub_norm_sq_le`: increments `≤ L|z−w|²/2^(-2n)`.

The isonormal chaining tail `HigherDimLQGMetric.vecSup_tail` applies to `sup_V |X_n|`;
its mean `supMean = O(n+1)` comes from `supMean_le_linear`. No kernel derivative
estimate and no comparison with the sharp field is used. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric

/-- `FullInfimumTailInput` for the stationary convolution field, on every bounded set. -/
theorem fullInfimumTailInput_holds {d : ℕ} [NeZero d] (K : NoiseKernel d) (ρ : Mollifier d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) {V : Set (Space d)}
    (hV : Bornology.IsBounded V) :
    FullInfimumTailInput P (convField ρ Fd) V := by
  have := hW.isProbabilityMeasure
  obtain ⟨Cv, hCv, hvar0⟩ := convolutionVector_norm_sq_le K ρ
  obtain ⟨L, hL, hinc0⟩ := convolutionVector_sub_norm_sq_le K ρ
  obtain ⟨r, hr⟩ := hV.subset_closedBall (0 : Space d)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hVbox : V ⊆ HigherDimLFPP.Osc.box 0 R := by
    intro z hz i
    have h1 := hr hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at h2
    simp only [PiLp.zero_apply, sub_zero]
    exact h2.trans (h1.trans (le_max_left _ _))
  let c := (d : ℝ) * Real.log (2 * R + 1)
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by linarith))
  obtain ⟨C₀, hC₀, hmean⟩ := supMean_le_linear d L hc
  let W₁ := max Cv 1
  have hW₁ : 1 ≤ W₁ := le_max_right _ _
  have hCW : Cv ≤ W₁ := le_max_left _ _
  let Kc := C₀ * W₁ + W₁
  have hKc : 0 < Kc := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨Kc, hKc, fun n u hu => ?_⟩
  let t : ℝ≥0 := n
  let a := (dyadicScale t).1
  have ha : 0 < a := (dyadicScale t).2
  have ha1 : a ≤ 1 := dyadicScale_le_one t
  have hloga : Real.log (1 / a) = (n : ℝ) * Real.log 2 := by
    simpa [t] using log_inv_dyadicScale t
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnlog : (n : ℝ) * Real.log 2 ≤ n := by
    have := mul_le_mul_of_nonneg_left hlog2 hn0
    rwa [mul_one] at this
  -- the variance parameter `Vn = W₁ (n+1)`
  let Vn := W₁ * ((n : ℝ) + 1)
  have hVn1 : 1 ≤ Vn := one_le_mul_of_one_le_of_one_le hW₁ (by linarith)
  have hVn : 0 < Vn := by linarith
  let cv := convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t)
  have hvV : ∀ z, ‖cv z‖ ^ 2 ≤ Vn := by
    intro z
    have h := hvar0 ⟨1, zero_lt_one⟩ (dyadicScale t) ha1 z
    change ‖cv z‖ ^ 2 ≤ Real.log (1 / a) + Cv at h
    rw [hloga] at h
    have h1 : (n : ℝ) * Real.log 2 + Cv ≤ W₁ * ((n : ℝ) + 1) := by
      have : W₁ * ((n : ℝ) + 1) = W₁ * n + W₁ := by ring
      rw [this]
      have h2 : (n : ℝ) ≤ W₁ * n := le_mul_of_one_le_left hn0 hW₁
      linarith
    exact h.trans h1
  have hvL : ∀ z w, ‖cv z - cv w‖ ^ 2 ≤ L * ‖z - w‖ ^ 2 / a ^ 2 := fun z w =>
    hinc0 (dyadicScale t) ha1 z w
  -- the field
  let X : Space d → Ω → ℝ := fun z ω => stationaryField ρ t (Fd ω) z
  have hXc : ∀ ω, Continuous fun z => X z ω := fun ω => continuous_stationaryField ρ t (Fd ω)
  have hXm : ∀ z, Measurable (X z) := fun z =>
    (measurable_stationaryField ρ t).comp (hF.measurable.prodMk measurable_const)
  have hp : ∀ φ : Test d, (fun ω => Fd ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    have h := hF.ae_pairing φ
    rwa [fineVector_eq_wnsFine] at h
  have hXrep : ∀ z, X z =ᵐ[P] W (cv z) := fun z => stationaryField_ae_eq_integral K ρ t hp z
  -- the mean of the supremum
  let Mn := HigherDimLFPP.SupB.supMean d L Vn (d * Real.log (2 * R / a + 1))
  have hMn : Mn ≤ C₀ * W₁ * ((n : ℝ) + 1) := by
    have hℓ : (d : ℝ) * Real.log (2 * R / a + 1) ≤ d * Vn + c := by
      have h := HigherDimLQGMetric.DGZ.log_two_mul_div_add_one_le ha ha1 hR
      simp only [mul_one] at h
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hw : Real.log (1 / a) + 1 ≤ Vn := by
        rw [hloga]
        have : (n : ℝ) + 1 ≤ Vn := le_mul_of_one_le_left (by linarith) hW₁
        linarith
      dsimp only [c]
      nlinarith [mul_le_mul_of_nonneg_left h hd, mul_le_mul_of_nonneg_left hw hd]
    have hmono := HigherDimLFPP.SupB.supMean_mono d (L := L) (le_refl Vn) hℓ
    have hlin := hmean (v := Vn - 1) (by linarith)
    simp only [sub_add_cancel] at hlin
    calc Mn ≤ _ := hmono
      _ ≤ C₀ * Vn := hlin
      _ = C₀ * W₁ * ((n : ℝ) + 1) := by dsimp only [Vn]; ring
  have htail := HigherDimLQGMetric.vecSup_tail hW cv ha hL hVn hvV hvL hXc hXm hXrep 0 hR hu
  -- the infimum event lies in the supremum event
  have hbdd : ∀ ω, BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) R =>
      |X z ω|) := by
    intro ω
    have : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box 0 R)
    exact (isCompact_range ((hXc ω).comp continuous_subtype_val).abs).bddAbove
  have hsub : {ω | ∃ x ∈ V, convField ρ Fd n ω x < -Kc * ((n : ℝ) + 1) - u} ⊆
      {ω | Mn + u ≤ ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |X z ω|} := by
    rintro ω ⟨x, hx, hlt⟩
    change X x ω < -Kc * ((n : ℝ) + 1) - u at hlt
    have hle := le_ciSup (hbdd ω) ⟨x, hVbox hx⟩
    change |X x ω| ≤ _ at hle
    have habs : Kc * ((n : ℝ) + 1) + u < |X x ω| := by
      rw [lt_abs]; right; linarith
    have hK : Mn ≤ Kc * ((n : ℝ) + 1) := by
      have : C₀ * W₁ * ((n : ℝ) + 1) ≤ Kc * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by dsimp only [Kc]; linarith) (by linarith)
      linarith
    show Mn + u ≤ _
    linarith
  have hfinal : 2 * Real.exp (-u ^ 2 / (2 * Vn)) ≤
      2 * Real.exp (-u ^ 2 / (2 * Kc * ((n : ℝ) + 1))) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
    have : Vn ≤ Kc * ((n : ℝ) + 1) := by
      dsimp only [Vn, Kc]
      have : 0 ≤ C₀ * W₁ * ((n : ℝ) + 1) := by positivity
      nlinarith
    linarith
  calc P.real {ω | ∃ x ∈ V, convField ρ Fd n ω x < -Kc * ((n : ℝ) + 1) - u}
      ≤ P.real {ω | Mn + u ≤ ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |X z ω|} :=
        measureReal_mono hsub
    _ ≤ 2 * Real.exp (-u ^ 2 / (2 * Vn)) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) htail
    _ ≤ _ := hfinal

/-- The form used by `lemma54_conv` (`S05/B_ConvLemma54.lean`): the working box `obox 0 M`. -/
theorem fullInfimumTailInput_obox {d : ℕ} [NeZero d] (K : NoiseKernel d) (ρ : Mollifier d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (M : ℝ) :
    FullInfimumTailInput P (convField ρ Fd) (HigherDimLFPP.DGZ.obox (0 : Space d) M) :=
  fullInfimumTailInput_holds K ρ hW hF
    ((HigherDimLFPP.Osc.isCompact_box (0 : Space d) M).isBounded.subset
      fun _ hz i => (hz i).le)

end PositiveQMetric

#print axioms PositiveQMetric.fullInfimumTailInput_holds
#print axioms PositiveQMetric.fullInfimumTailInput_obox
