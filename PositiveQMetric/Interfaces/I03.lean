import PositiveQMetric.Interfaces.I03Inputs
import PositiveQMetric.Interfaces.I03FiniteCutoff
import PositiveQMetric.Interfaces.I03Fractional
import PositiveQMetric.Interfaces.I03Annular
import PositiveQMetric.Interfaces.I03LargeRatio
import PositiveQMetric.S06.PointLimits
import HigherDimLFPP.Field.Exists

/-!
# I03 from the raw annular exponent and its source adapters

The sharp integer-cutoff exponent is identified using §6, then transferred to
the pinned convolution at every real cutoff. The final change of variables
is the literal `ε = 2⁻ᵗ`; in particular the physical-scale slope has the
opposite sign from the positive-cutoff-time slope.

The generic assembly `i03_holds` takes five intermediate statements. Two are
proved with no inputs (`I03FiniteCutoff`, `I03Fractional`); two are derived
from PR-SV-04's proved annular exponent `annularQ` (`I03Annular`), whose
large-ratio and identification premises are in turn derived in
`I03LargeRatio`. The final export `i03_holds_of_section_inputs` keeps exactly
three named section inputs: `S06AnnularPointExponentInput` (SV-06.16,
Proposition 6.2), `S04PointExponentIdentificationInput` (SV-04.12, `Qp = Q`)
and `S02PinnedAnnularComparisonInput` (SV-02.9/SV-04.11 pinning and
regularization). `i03_holds_of_annular_inputs` is an alternative export for a
producer that supplies SV-04.11's large ratios and the composed identification
instead. Module `I03Pinned` proves the last two inputs from IF-02's field
comparison and exports `i03_holds_of_prop62`, conditional on Proposition 6.2
alone. This file does not prove an unconditional Proposition 4.4 or 6.2.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Combine the source's two square-root log errors before using the
existing numerical fractional-cutoff theorem. -/
private theorem i03_fractional_input (p : Parameters)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Space p.d → Ω → ℝ) (A : Annulus p.d) (q : ℝ≥0∞)
    (Cpin Cfrac : ℝ) (hCpin : 0 ≤ Cpin) (hCfrac : 0 ≤ Cfrac)
    (hpin : ∀ t : ℝ≥0,
      |Real.log (Assembly.crossingQuantile p (i03Scale t) A q).toReal -
        Real.log (i03SharpQuantile P p.ξ.1 H A q t)| ≤
          Cpin * Real.sqrt ((t : ℝ) + 1))
    (hfrac : ∀ (n : ℕ) (u : ℝ≥0), u ≤ 1 →
      |Real.log (i03SharpQuantile P p.ξ.1 H A q (n + u)) -
        Real.log (i03SharpQuantile P p.ξ.1 H A q n)| ≤
          Cfrac * Real.sqrt ((n : ℝ) + 1)) :
    S04FractionalCutoffInput
      (fun n : ℕ => i03SharpQuantile P p.ξ.1 H A q n)
      (fun t : ℝ => (Assembly.crossingQuantile p (i03Scale t) A q).toReal) := by
  refine ⟨2 * Cpin + Cfrac, by positivity, ?_⟩
  intro n u hu hu1
  let v : ℝ≥0 := ⟨u, hu⟩
  have hp := hpin (n + v)
  have hf := hfrac n v (show v ≤ 1 from hu1)
  have hs : Real.sqrt ((n : ℝ) + u + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [hu1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htri := abs_sub_le
    (Real.log (Assembly.crossingQuantile p (i03Scale ((n : ℝ) + u)) A q).toReal)
    (Real.log (i03SharpQuantile P p.ξ.1 H A q (n + v)))
    (Real.log (i03SharpQuantile P p.ξ.1 H A q n))
  change |Real.log (Assembly.crossingQuantile p (i03Scale ((n : ℝ) + u)) A q).toReal -
    Real.log (i03SharpQuantile P p.ξ.1 H A q (n + v))| ≤
      Cpin * Real.sqrt ((n : ℝ) + u + 1) at hp
  exact htri.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hCpin])

/-- The logarithmic cutoff tends to infinity along all positive physical
scales approaching zero. -/
private theorem i03_depth_tendsto :
    Tendsto (fun ε : Scale => -Real.log ε.1 / Real.log 2) smallScales atTop := by
  have hv : Tendsto (fun ε : Scale => ε.1) smallScales (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_comap, Eventually.of_forall fun ε => ε.2⟩
  exact (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hv)).atTop_div_const
    (Real.log_pos (by norm_num))

/-- The inverse logarithmic change of variables on the actual scale carrier. -/
private theorem i03_scale_depth (ε : Scale) :
    i03Scale (-Real.log ε.1 / Real.log 2) = ε := by
  apply Subtype.ext
  change (2 : ℝ) ^ (-(-Real.log ε.1 / Real.log 2)) = ε.1
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show Real.log 2 * -(-Real.log ε.1 / Real.log 2) = Real.log ε.1 by
    field_simp [hlog]]
  exact Real.exp_log ε.2

/-- Conditional I03. The only parameter restriction beyond `Parameters`
is the standing positive-Q hypothesis allowed in ASSEMBLY's I03 row.
The identified I03 is never used to prove its own §6 predecessor. -/
theorem i03_holds (p : Parameters) (hQ : 0 < Q p)
    (annular : S04AnnularExponentInput p)
    (identification : S06AnnularIdentificationInput p)
    (fractional : S04AnnularFractionalInput p)
    (pinning : S02PinnedAnnularComparisonInput p)
    (finiteCutoff : S04AnnularFiniteCutoffInput p) :
    AnnularExponentStatement p := by
  obtain ⟨κ, hκ⟩ := HigherDimLFPP.exists_isLFPPKernel p.d
  let K : NoiseKernel p.d := ⟨κ, hκ⟩
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  choose H hH using fun t : ℝ≥0 => exists_sharpVersion hW K t
  let P := LQGDimension.ExistAsm.stdP
  obtain ⟨Qa, hQa⟩ := annular P W K H hW hH
  have hident : Qa = Q p := identification P W K H hW hH Qa
    (hQa (i03ReferenceAnnulus p.d) (1 / 2) (by norm_num) (by norm_num)) hQ
  intro A q hq0 hq1
  refine ⟨finiteCutoff A q hq0 hq1, ?_⟩
  obtain ⟨Cpin, hCpin, hpin⟩ := pinning P W K H hW hH A q hq0 hq1
  obtain ⟨Cfrac, hCfrac, hfrac⟩ := fractional P W K H hW hH A q hq0 hq1
  have hint := hQa A q hq0 hq1
  rw [hident] at hint
  have hreal := s06_realPointLimit_of_integerLimit hint
    (i03_fractional_input p P H A q Cpin Cfrac hCpin hCfrac hpin hfrac)
  have hphysical := (hreal.comp i03_depth_tendsto).neg
  change Tendsto _ smallScales (𝓝 (-(-(1 - p.ξ.1 * Q p)))) at hphysical
  simp only [neg_neg] at hphysical
  change Tendsto _ smallScales (𝓝 (1 - p.ξ.1 * Q p))
  convert hphysical using 1
  ext ε
  simp only [Function.comp_def, i03_scale_depth]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show Real.log 2 * (-Real.log ε.1 / Real.log 2) = -Real.log ε.1 by
    field_simp [hlog]]
  simp only [div_neg, neg_neg]

/-- I03 from the annular-side inputs: SV-04.11's large-ratio annuli, the
composed identification `annularQ = Q`, and the pinned comparison. The
finite-cutoff, fractional-cutoff, raw-exponent and uniqueness steps are proved
(`i03_finiteCutoff_holds`, `i03_fractional_holds`, `i03_annularExponent_holds`,
`i03_identification_holds`). -/
theorem i03_holds_of_annular_inputs (p : Parameters) (hQ : 0 < Q p)
    (largeRatio : S04LargeRatioAnnulusInput p)
    (identification : S06AnnularQIdentificationInput p)
    (pinning : S02PinnedAnnularComparisonInput p) :
    AnnularExponentStatement p :=
  i03_holds p hQ (i03_annularExponent_holds p largeRatio)
    (i03_identification_holds p identification) (i03_fractional_holds p) pinning
    (i03_finiteCutoff_holds p)

/-- **I03, final export.** Proposition 4.4 after the identification of
Proposition 6.2, for the pinned compact-convolution crossings of every fixed
cubical annulus at every interior level. Conditional on exactly three named
section inputs: Proposition 6.2 (`Qa = Qp`, sharp), SV-04.12 (`Qp = Q`) and
the pinned annular comparison (Lemma 2.6 with pinning). The large-ratio annuli
and `annularQ = Q` are derived (`i03_largeRatio_holds`,
`i03_annularQIdentification_holds`). The only parameter restriction beyond
`Parameters` is the standing `0 < Q p` of ASSEMBLY's I01–I05 paragraph. -/
theorem i03_holds_of_section_inputs (p : Parameters) (hQ : 0 < Q p)
    (pointExponent : S06AnnularPointExponentInput p)
    (pointIdent : S04PointExponentIdentificationInput p)
    (pinning : S02PinnedAnnularComparisonInput p) :
    AnnularExponentStatement p :=
  i03_holds_of_annular_inputs p hQ (i03_largeRatio_holds p hQ pointExponent pointIdent)
    (i03_annularQIdentification_holds p pointExponent pointIdent) pinning

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i03_holds
#print axioms PositiveQMetric.Interfaces.i03_holds_of_section_inputs
#print axioms PositiveQMetric.Interfaces.i03_holds_of_annular_inputs
