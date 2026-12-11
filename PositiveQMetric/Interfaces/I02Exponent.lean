import PositiveQMetric.Interfaces.I02Inputs
import PositiveQMetric.S06.PointLimits
import HigherDimLFPP.Exist.Prop31

/-!
# I02: transfer of the proved sharp exponent to the pinned normalizer

The only input is the reference specialization of SV-02.12; it is proved as
`i02_referenceComparison` in `I02Reference.lean`, which also exports the unconditional
`i02_exponent`.
`HigherDimLFPP.prop31` supplies the sharp point exponent for every positive
ξ. The scalar estimates of SV-04.3 and SV-06.17 then transfer it through
all real cutoffs. Finally the literal limsup defining `Assembly.Q` identifies
the limit; no annular exponent or §6 network theorem is assumed.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The same physical-scale formula as `dyadicScale`, valid at every real
logarithmic depth since the physical scale stays positive. -/
private def physicalScale (t : ℝ) : Scale :=
  ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩

private theorem nnreal_mk_nat (n : ℕ) (hn : 0 ≤ (n : ℝ)) :
    NNReal.mk (n : ℝ) hn = (n : ℝ≥0) := by
  apply NNReal.eq
  exact (NNReal.coe_natCast n).symm

/-- Identification with the literal limsup is separate from existence of
the real-cutoff limit. This also checks the sign and base conversions. -/
private theorem exponent_of_realCutoffLimit (p : Parameters) {L : ℝ}
    (hL : Tendsto (fun t : ℝ =>
      Real.log (a p (physicalScale t)) / (Real.log 2 * t)) atTop (𝓝 L)) :
    ExponentStatement p := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hval : Tendsto (fun ε : Scale => ε.1) smallScales (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_comap, Eventually.of_forall fun ε => ε.2⟩
  have htime : Tendsto (fun ε : Scale => -Real.log ε.1 / Real.log 2)
      smallScales atTop :=
    (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hval)).atTop_div_const hlog2
  have hseq : Tendsto (fun n : ℕ =>
      (⟨1 / ((n : ℝ) + 1), div_pos zero_lt_one (by positivity)⟩ : Scale))
      atTop smallScales :=
    tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have : NeBot smallScales := hseq.neBot
  have hratio : Tendsto (fun ε : Scale =>
      Real.log (a p ε) / Real.log (1 / ε.1)) smallScales (𝓝 L) := by
    convert hL.comp htime using 1
    funext ε
    dsimp only [Function.comp_def]
    have hscale : physicalScale (-Real.log ε.1 / Real.log 2) = ε := by
      apply Subtype.ext
      dsimp [physicalScale]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      convert Real.exp_log ε.2 using 1
      field_simp
    rw [hscale, one_div, Real.log_inv]
    congr 1
    field_simp
  have hχ : χ p = -L := by
    dsimp [χ, Q]
    rw [hratio.limsup_eq]
    have hξ : p.ξ.1 ≠ 0 := p.ξ.2.ne'
    field_simp
    ring
  rw [ExponentStatement, hχ]
  convert hratio.neg using 1
  funext ε
  simp only [one_div, Real.log_inv, div_neg, neg_neg]

/-- I02, conditional only on SV-02.12's reference comparison. The pinned
library's all-positive-ξ sharp exponent replaces the §6 network route, so
this proof requires neither positive Q nor I04 as an additional premise. -/
theorem i02_holds (p : Parameters)
    (referenceComparison : I02ReferenceQuantileComparisonInput p) :
    ExponentStatement p := by
  let K : NoiseKernel p.d :=
    ⟨HigherDimLFPP.bumpKernel p.d, HigherDimLFPP.isLFPPKernel_bumpKernel p.d⟩
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  choose H hH using fun t : ℝ≥0 => exists_sharpVersion hW K t
  let P := LQGDimension.ExistAsm.stdP
  let sharp : ℝ≥0 → ℝ := fun t => LQGMetric.lowerQuantile
    (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1 (fun z => H t z ω))
    (2⁻¹ : ℝ≥0∞)
  let breal : ℝ → ℝ := fun t => a p (physicalScale t)
  obtain ⟨C, hC, hcompare⟩ := referenceComparison K
  have hcomp := hcompare hW H hH
  change ∀ (t : ℝ≥0) (v : ℝ) (_hv : |v| ≤ 1) (htv : 0 ≤ (t : ℝ) + v),
    |Real.log (sharp (NNReal.mk ((t : ℝ) + v) htv)) - Real.log (breal t)| ≤
      C * Real.sqrt ((t : ℝ) + 1) at hcomp
  obtain ⟨L, hsharp⟩ := HigherDimLFPP.prop31 (by have := p.dimension; omega) K.2 p.ξ.2
  have hversions (n : ℕ) (_hn : 1 ≤ n) :
      HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ n)⁻¹ 1 (H n) := by
    simpa only [IsSharpVersion, dyadicScale, NNReal.coe_natCast,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      using hH (n : ℝ≥0)
  have hsharpLimit : Tendsto (fun n : ℕ => Real.log (sharp n) / Real.log 2 / n)
      atTop (𝓝 (L / Real.log 2)) := by
    have hs : Tendsto (fun n : ℕ => Real.log (sharp n) / n) atTop (𝓝 L) :=
      hsharp hW (H := fun n => H n) hversions
    convert hs.div_const (Real.log 2) using 1
    funext n
    ring
  have hfrac : S04FractionalCutoffInput (fun n => sharp n) breal := by
    refine ⟨2 * C, by positivity, ?_⟩
    intro n u hu hu1
    have hshift := hcomp (NNReal.mk ((n : ℝ) + u) (by positivity)) (-u)
      (by simpa only [abs_neg, abs_of_nonneg hu] using hu1)
      (by simpa only [NNReal.coe_mk, add_neg_cancel_right] using Nat.cast_nonneg n)
    have hshift' : |Real.log (sharp n) - Real.log (breal ((n : ℝ) + u))| ≤
        C * Real.sqrt ((n : ℝ) + u + 1) := by
      simpa only [NNReal.coe_mk, add_neg_cancel_right, nnreal_mk_nat] using hshift
    have hroot : Real.sqrt ((n : ℝ) + u + 1) ≤
        2 * Real.sqrt ((n : ℝ) + 1) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)]
    calc
      |Real.log (breal ((n : ℝ) + u)) - Real.log (sharp n)| ≤
          C * Real.sqrt ((n : ℝ) + u + 1) := by
        simpa only [abs_sub_comm] using hshift'
      _ ≤ (2 * C) * Real.sqrt ((n : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hroot hC.le]
  apply exponent_of_realCutoffLimit p
  apply s06_realPointLimit_of_integerLimit (b := fun n => sharp n) (breal := breal)
    (L := L / Real.log 2) _ hfrac
  simpa only [div_div] using hsharpLimit

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i02_holds
