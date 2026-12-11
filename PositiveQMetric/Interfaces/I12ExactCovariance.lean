import PositiveQMetric.Interfaces.I12Inputs
import PositiveQMetric.S19.ProfileCharacter
import MinkowskiContent.Field.Coupling

/-!
# I12: exact covariance from the canonical rescaling character

The missing section inputs are SV-13.3's raw profile comparison, SV-19.4's
metric character construction and SV-19.5's translation predecessor.
The proved scalar part of SV-19.5 identifies the character. Constant Weyl
scaling, affine field transport and the final coordinate identity are proved
here for the full field-plus-continuous input class.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The constant specialization of the simultaneous Weyl rule is scalar
multiplication of the original length metric, including infinite distances. -/
theorem i12_constant_weyl (p : Parameters) (D : Rule p) (hD : PreStrong p D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d) (hg : HigherDimLQGMetric.IsLGFPlusCont g P) :
    ∀ᵐ ω ∂P, ∀ (b : ℝ) x y,
      D (HigherDimLQGMetric.addConst (g ω) b) (x, y) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * b)) * D (g ω) (x, y) := by
  filter_upwards [hD.weyl P g hg, hD.length P g hg] with ω hw hlength b x y
  have hweyl := hw (ContinuousMap.const (Space p.d) b) x y
  change D (HigherDimLQGMetric.addConst (g ω) b) (x, y) =
    (D (g ω)).toExtMetric.weightedDistOn (fun _ => Real.exp (p.ξ.1 * b))
      univ (x, y) at hweyl
  rw [hweyl]
  exact ((D (g ω)).toExtMetric.weightedDistOn_const univ (Real.exp_pos _)
    ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩).trans
      (congrArg (fun t => ENNReal.ofReal (Real.exp (p.ξ.1 * b)) * t)
        ((D (g ω)).toExtMetric.internal_univ hlength x y))

/-- I12, conditional on the three named section inputs. The same explicit
raw profile is used in both SV-13.3 and SV-19.4. The architecture's I06 and
I11 predecessors remain the arguments of `ExactCovarianceStatement`.

The section producers must discharge these inputs in the paper's positive-Q
range; the implication proved here does not require an additional Q premise.
No regular-variation conclusion, normalized median, or later uniqueness
theorem is used. -/
theorem i12_holds (p : Parameters) (raw : Rule p → ℝ → ℝ)
    (hRaw : I12RawScaleComparisonInput p raw)
    (hCharacter : I12RescalingCharacterInput p raw)
    (hTranslation : I12TranslationInput p) : ExactCovarianceStatement p := by
  intro estimates rigidity D hD hPre
  obtain ⟨k, hkpos, hkmul, hcompare, hscale⟩ :=
    hCharacter estimates rigidity D hD hPre
  have hk := s19_character_eq_rpow_of_raw_profile k (raw D) p.ξ.1 (Q p)
    hkpos hkmul (hRaw estimates D hD hPre) hcompare
  intro Ω _ P _ g hg r z
  let translated : Ω → Distribution p.d := fun ω =>
    HigherDimLQGMetric.affineComp 1 z (g ω)
  have htranslated : HigherDimLQGMetric.IsLGFPlusCont translated P :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hg zero_lt_one z
  let dilated : Ω → Distribution p.d := fun ω =>
    HigherDimLQGMetric.affineComp r.1 0 (translated ω)
  have hdilated : HigherDimLQGMetric.IsLGFPlusCont dilated P :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp htranslated r.2 0
  filter_upwards [hTranslation D hD hPre P g hg z,
    hscale P dilated hdilated r, i12_constant_weyl p D hPre P dilated hdilated]
      with ω ht hs hw x y
  have hs' : D (translated ω) (r.1 • x, r.1 • y) =
      ENNReal.ofReal (k r.1) * D (dilated ω) (x, y) := by
    simpa only [dilated, HigherDimLQGMetric.affineComp_affineComp,
      mul_inv_cancel₀ r.2.ne', smul_zero, zero_add,
      HigherDimLQGMetric.affineComp_one_zero]
      using hs x y
  have hpower : k r.1 = Real.exp (p.ξ.1 * (Q p * Real.log r.1)) := by
    rw [hk r.1 r.2, Real.rpow_def_of_pos r.2]
    congr 1
    ring
  calc
    D (g ω) (r.1 • x + z, r.1 • y + z) =
        D (translated ω) (r.1 • x, r.1 • y) := ht _ _
    _ = ENNReal.ofReal (k r.1) * D (dilated ω) (x, y) := hs'
    _ = D (HigherDimLQGMetric.addConst (dilated ω) (Q p * Real.log r.1)) (x, y) := by
      rw [hw, hpower]
    _ = D (HigherDimLQGMetric.addConst
        (HigherDimLQGMetric.affineComp r.1 z (g ω)) (Q p * Real.log r.1)) (x, y) := by
      simp only [dilated, translated, HigherDimLQGMetric.affineComp_affineComp,
        one_mul, one_smul, zero_add]

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i12_constant_weyl
#print axioms PositiveQMetric.Interfaces.i12_holds
