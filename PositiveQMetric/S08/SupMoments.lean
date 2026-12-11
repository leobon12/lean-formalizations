import PositiveQMetric.S08.Inputs
import PositiveQMetric.S08.MomentSelection
import PositiveQMetric.Prelim.E21SharpMoment
import ConformalDimension.Field.DecoupleModulus
import Mathlib.Tactic

/-!
# Globally defined good-depth envelopes and their moments

SV-08.7, proof of Proposition 8.2, paper text lines 1711–1719;
Lemma 2.5(1), lines 421–425. The envelope is defined on every outcome
at each deterministic depth before evaluating it at a random depth.
For moments it is dominated by a containing cube; its definition reads
only the actual permitted compact buffer, preserving noise locality.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The §2 absolute-supremum input is already proved for the actual sharp
white-noise field; this adapter records the dyadic time convention. -/
theorem sharp_absoluteSupMomentInput {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise μ W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hH : ∀ n : ℕ, IsSharpVersion μ W K (n : ℝ≥0) (fun x ω => H n ω x)) :
    S08AbsoluteSupMomentInput μ H := by
  intro u R hu hR
  obtain ⟨C, hC, hbound⟩ := sharp_field_exp_sup_abs K.2 hR.le hu
  let C' := C * (Real.log 2 + 1) + 1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC', fun n => ?_⟩
  obtain ⟨hi, hb⟩ := hbound hW (dyadicScale (n : ℝ≥0)).2
    (dyadicScale_le_one (n : ℝ≥0)) (hH n) 0
  have hlogscale := log_inv_dyadicScale (n : ℝ≥0)
  simp only [NNReal.coe_natCast] at hlogscale
  rw [hlogscale] at hb
  calc
    _ = ENNReal.ofReal (∫ ω, Real.exp (u *
        (⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |H n ω z|)) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (C * ((n : ℝ) * Real.log 2 + 1))) :=
      ENNReal.ofReal_le_ofReal hb
    _ ≤ ENNReal.ofReal (Real.exp (C' * ((n : ℝ) + 1))) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp [C']
      nlinarith

/-- The explicit globally defined good-depth envelope. -/
def armGoodDepthEnvelope {d : ℕ} {Ω : Type*} (A ξ : ℝ)
    (buffer : Set (Space d)) (H : ℕ → Ω → C(Space d, ℝ)) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (A * ((m : ℝ) + 1) +
    ξ * ConformalDimension.Field.supAbs buffer (H m ω)))

theorem measurable_armGoodDepthEnvelope {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A ξ : ℝ) {buffer : Set (Space d)} (hb : IsCompact buffer)
    (H : ℕ → Ω → C(Space d, ℝ)) (hH : ∀ m, Measurable (H m)) (m : ℕ) :
    Measurable (armGoodDepthEnvelope A ξ buffer H m) := by
  exact (measurable_const.add
    (((ConformalDimension.Field.measurable_supAbs hb).comp (hH m)).const_mul ξ)).exp.ennreal_ofReal

/-- Every positive real moment has an exponential deterministic-depth bound,
uniform in the terminal cutoff (which does not enter this envelope). -/
theorem goodDepth_envelope_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : ℕ → Ω → C(Space d, ℝ))
    (hMoment : S08AbsoluteSupMomentInput μ H) (A ξ : ℝ) (hξ : 0 < ξ)
    {buffer : Set (Space d)} {R : ℝ} (hR : 0 < R)
    (hfit : buffer ⊆ HigherDimLFPP.Osc.box (0 : Space d) R)
    (q : ℝ) (hq : 0 < q) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ m : ℕ,
      (∫⁻ ω, armGoodDepthEnvelope A ξ buffer H m ω ^ q ∂μ) ≤
        ENNReal.ofReal (Real.exp (Cq * ((m : ℝ) + 1))) := by
  obtain ⟨C, hC, hb⟩ := hMoment (q * ξ) R (mul_pos hq hξ) hR
  let Cq := |q * A| + C + 1
  have hCq : 0 < Cq := by dsimp [Cq]; positivity
  refine ⟨Cq, hCq, fun m => ?_⟩
  let T : Ω → ℝ := fun ω => ConformalDimension.Field.supAbs
    (HigherDimLFPP.Osc.box (0 : Space d) R) (H m ω)
  have hpoint (ω : Ω) : armGoodDepthEnvelope A ξ buffer H m ω ^ q ≤
      ENNReal.ofReal (Real.exp (q * A * ((m : ℝ) + 1))) *
        ENNReal.ofReal (Real.exp ((q * ξ) * T ω)) := by
    rw [armGoodDepthEnvelope, ofReal_exp_rpow,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hs := ConformalDimension.Field.supAbs_mono
      (HigherDimLFPP.Osc.isCompact_box _ _) hfit (H m ω)
    have hm := mul_le_mul_of_nonneg_left hs (mul_pos hq hξ).le
    dsimp [T] at *
    nlinarith
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (q * A * ((m : ℝ) + 1))) *
        ENNReal.ofReal (Real.exp ((q * ξ) * T ω)) ∂μ := lintegral_mono hpoint
    _ = ENNReal.ofReal (Real.exp (q * A * ((m : ℝ) + 1))) *
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((q * ξ) * T ω)) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (q * A * ((m : ℝ) + 1))) *
        ENNReal.ofReal (Real.exp (C * ((m : ℝ) + 1))) :=
      mul_le_mul' le_rfl (hb m)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hn : 0 ≤ (m : ℝ) + 1 := by positivity
      have ha := mul_le_mul_of_nonneg_right (le_abs_self (q * A)) hn
      dsimp [Cq]
      nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.sharp_absoluteSupMomentInput
#print axioms PositiveQMetric.goodDepth_envelope_moment
