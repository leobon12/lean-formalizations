import PositiveQMetric.Interfaces.I12CloseCharacter
import PositiveQMetric.S19.Translation

/-!
# IF-12-c: translation covariance from the dilation identity, and I12 closed

Proposition 13.33, paper p. 86, text line 4553: "Translation covariance and the
simultaneous Weyl rule finish the proof." The translation predecessor
`I12TranslationInput` was proved by PR-SV-19 (`s19_translation_input`) from the
recentering case of Proposition 13.11 (`S19TranslatedWeakClassInput`) and
uniform centered crossing quantiles (`S19CenteredCrossingQuantileInput`, U4).

Here the quantile input is removed (SIMPLER): the recentering scalar `k(z)`
satisfies `k(2z) = k(z)` because the dilation identity at radius `2` (any
deterministic scalar, it cancels) conjugates the translation by `2z` into the
translation by `z`; with `k(2z) = k(z)²` (`s19_translation_scalar_add`) this
forces `k ≡ 1`. No bound on `k` and no law of `h_1(z)` is needed.

`i12_holds_closed` then restates IF-12's `i12_holds` with every input discharged
except the two forms of Proposition 13.11 in the assembly vocabulary.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- **`k(2z) = k(z)`.** The recentering scalar at `z + z` equals the one at `z`,
given a dilation identity at radius `2` with any positive deterministic scalar. -/
theorem i12c_translation_scalar_double (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    {z : Space p.d} {k₁ k₂ kd : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (H₁ : S19TranslationIdentity p D z k₁) (H₂ : S19TranslationIdentity p D (z + z) k₂)
    (Hd : S19TransformIdentity p D 2 kd) : k₂ = k₁ := by
  have _ := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  have hg2 : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp 2 0 h) μ :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid two_pos 0
  have hG : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp 1 (-(z + z)) h) μ :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid one_pos (-(z + z))
  have hg' : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d =>
        HigherDimLQGMetric.affineComp 2 0 (HigherDimLQGMetric.affineComp 1 (-(z + z)) h)) μ :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hG two_pos 0
  apply s19_scalar_cancel p D hPre hk₂ hk₁
  filter_upwards [H₂ μ id hid, Hd μ _ hg', H₁ μ _ hg2, Hd μ _ hg2] with h hT1 hT2 hT3 hT4 x y
  simp only [id] at hT1
  -- the field identities
  have hinv : ∀ g : Distribution p.d,
      HigherDimLQGMetric.affineComp 2⁻¹ 0 (HigherDimLQGMetric.affineComp 2 0 g) = g := by
    intro g
    rw [HigherDimLQGMetric.affineComp_affineComp, smul_zero, zero_add,
      mul_inv_cancel₀ (two_ne_zero), HigherDimLQGMetric.affineComp_one_zero]
  have hcomp1 : HigherDimLQGMetric.affineComp 2 0 (HigherDimLQGMetric.affineComp 1 (-(z + z)) h) =
      HigherDimLQGMetric.affineComp 2 (-(z + z)) h := by
    rw [HigherDimLQGMetric.affineComp_affineComp, one_mul, one_smul, zero_add]
  have hcomp2 : HigherDimLQGMetric.affineComp 1 (-z) (HigherDimLQGMetric.affineComp 2 0 h) =
      HigherDimLQGMetric.affineComp 2 (-(z + z)) h := by
    rw [HigherDimLQGMetric.affineComp_affineComp, mul_one, add_zero, smul_neg, two_smul]
  -- the points
  have hpt : ∀ w : Space p.d, (2 : ℝ) • ((2 : ℝ)⁻¹ • w + z) = w + (z + z) := by
    intro w
    rw [smul_add, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul]
  have hpt' : ∀ w : Space p.d, (2 : ℝ) • ((2 : ℝ)⁻¹ • w) = w := by
    intro w
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have e1 := hT1 x y
  have e2 := hT2 ((2 : ℝ)⁻¹ • x + z) ((2 : ℝ)⁻¹ • y + z)
  rw [hinv, hpt, hpt, hcomp1] at e2
  have e3 := hT3 ((2 : ℝ)⁻¹ • x) ((2 : ℝ)⁻¹ • y)
  rw [hcomp2] at e3
  have e4 := hT4 ((2 : ℝ)⁻¹ • x) ((2 : ℝ)⁻¹ • y)
  rw [hinv, hpt', hpt'] at e4
  rw [← e1, e2, e3, e4]
  ring

/-- **`I12TranslationInput`, proved** from the two assembly forms of
Proposition 13.11 (recenterings and rescalings), with Proposition 13.31
(`CanonicalRigidityStatement`, I11) and Theorem 11.1 (`UniformEstimates`, I06,
a premise of `S19RescaledWeakClassInput`) as explicit arguments. No crossing
quantile input is used. -/
theorem I12TranslationInput_holds (p : Parameters) (hClass : S19RescaledWeakClassInput p)
    (hT : S19TranslatedWeakClassInput p) (est : UniformEstimates p)
    (rig : CanonicalRigidityStatement p) : I12TranslationInput p := by
  intro D hD hPre
  have key := s19_exists_translation_scalar p hT rig D hD hPre
  choose k hkpos hk using key
  obtain ⟨kd, _hkd, hd⟩ := s19_exists_transform_scalar p hClass est rig D hD hPre ⟨2, two_pos⟩
  have hone : ∀ z, k z = 1 := by
    intro z
    have hadd := s19_translation_scalar_add p D hPre (hkpos z) (hkpos z) (hkpos (z + z))
      (hk z) (hk z) (hk (z + z))
    have hdbl := i12c_translation_scalar_double p D hPre (hkpos z) (hkpos (z + z))
      (hk z) (hk (z + z)) hd
    exact s19_character_one (hkpos z) (hdbl.symm.trans hadd)
  intro Ω _ P _ g hg z
  have hg' : HigherDimLQGMetric.IsLGFPlusCont
      (fun ω => HigherDimLQGMetric.affineComp 1 z (g ω)) P :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hg one_pos z
  filter_upwards [hk z P _ hg'] with ω hω x y
  have e := hω x y
  rw [hone z, ENNReal.ofReal_one, one_mul, HigherDimLQGMetric.affineComp_affineComp, one_mul,
    one_smul, neg_add_cancel, HigherDimLQGMetric.affineComp_one_zero] at e
  exact e

/-- **I12 with its three inputs discharged** (`ExactCovarianceStatement`, the
conclusion of IF-12's `i12_holds`). Remaining inputs: Proposition 13.11 in the
assembly vocabulary for rescalings (`S19RescaledWeakClassInput`) and for
recenterings (`S19TranslatedWeakClassInput`). Theorem 11.1 (`UniformEstimates`)
and Proposition 13.31 (`CanonicalRigidityStatement`) stay the architecture's
premises inside `ExactCovarianceStatement`. The raw profile is the exact power
`i12PowerProfile`; neither (13.2) nor any crossing-quantile input is used. -/
theorem i12_holds_closed (p : Parameters) (hClass : S19RescaledWeakClassInput p)
    (hT : S19TranslatedWeakClassInput p) : ExactCovarianceStatement p := by
  intro est rig
  exact i12_holds p (i12PowerProfile p) (I12RawScaleComparisonInput_holds p)
    (I12RescalingCharacterInput_holds p hClass) (I12TranslationInput_holds p hClass hT est rig)
    est rig

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i12c_translation_scalar_double
#print axioms PositiveQMetric.Interfaces.I12TranslationInput_holds
#print axioms PositiveQMetric.Interfaces.i12_holds_closed
