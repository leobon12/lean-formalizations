import PositiveQMetric.S19.Covariance

/-!
# Translation covariance (the predecessor of SV-19.5)

Proposition 13.33, paper p. 86, text line 4553: "Translation covariance and the
simultaneous Weyl rule finish the proof." Blueprint `SV-19.5` lists
"translation covariance" among its inputs. IF-12 names PR-SV-19 as the producer
of `Interfaces.I12TranslationInput`. This module proves that input, with the
SV-19.4 route applied to recenterings instead of dilations:

* 13.11 (`S19TranslatedWeakClassInput`) and 13.31 (`CanonicalRigidityStatement`)
  give a deterministic positive `k(z)` with `E^{(z)} = k(z)E` on the whole source
  input class (`s19_exists_translation_scalar`);
* composition of literal translations gives `k(z₁+z₂)=k(z₁)k(z₂)`
  (`s19_translation_scalar_add`);
* the exact law of `h(·+z)−h_1(z)` (Lemma 2.1) and uniform centered crossing
  quantiles (`S19CenteredCrossingQuantileInput`) bound `k` above and below,
  uniformly in `z` (`s19_translation_scalar_bounds`);
* a bounded multiplicative character of `(ℝ^d,+)` is identically one
  (`s19_bounded_character_eq_one`); hence `k ≡ 1`, i.e.
  `E_g(x+z,y+z)=E_{g(·+z)}(x,y)` a.s. on all pairs (`s19_translation_input`).

`s19_exact_covariance_of_inputs` then gives `ExactCovarianceStatement` (I12) with
no translation input left.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly

/-- The literal recentering identity with a deterministic scalar `k`. -/
def S19TranslationIdentity (p : Parameters) (D : Rule p) (z : Space p.d) (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d), HigherDimLQGMetric.IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, ∀ x y : Space p.d,
        D (HigherDimLQGMetric.affineComp 1 (-z) (g ω)) (x + z, y + z) =
          ENNReal.ofReal k * D (g ω) (x, y)

/-- 13.11 and 13.31 give a deterministic positive recentering scalar. -/
theorem s19_exists_translation_scalar (p : Parameters)
    (hT : S19TranslatedWeakClassInput p) (rig : CanonicalRigidityStatement p)
    (D : Rule p) (hD : Canonical p D) (hPre : PreStrong p D) (z : Space p.d) :
    ∃ k : ℝ, 0 < k ∧ S19TranslationIdentity p D z k := by
  obtain ⟨b, E, hb, hEc, hEp, hEq⟩ := hT D hD hPre z
  obtain ⟨c, hc, hcE⟩ := rig D E hD hPre hEc hEp
  refine ⟨b * c, mul_pos hb hc, ?_⟩
  intro Ω _ P _ g hg
  filter_upwards [hEq P g hg, s19_scalar_extend p D E hPre hEp hc hcE P g hg]
    with ω h1 h2 x y
  rw [h1, h2, ← mul_assoc, ENNReal.ofReal_mul hb.le]

theorem s19_affineComp_one_neg_comp {d : ℕ} (z₁ z₂ : Space d) (h : Distribution d) :
    HigherDimLQGMetric.affineComp 1 (-z₂) (HigherDimLQGMetric.affineComp 1 (-z₁) h) =
      HigherDimLQGMetric.affineComp 1 (-(z₁ + z₂)) h := by
  rw [HigherDimLQGMetric.affineComp_affineComp, one_mul, one_smul, neg_add_rev]

/-- Additivity of the recentering scalar. -/
theorem s19_translation_scalar_add (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    {z₁ z₂ : Space p.d} {k₁ k₂ k₁₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₁₂ : 0 < k₁₂)
    (H₁ : S19TranslationIdentity p D z₁ k₁) (H₂ : S19TranslationIdentity p D z₂ k₂)
    (H₁₂ : S19TranslationIdentity p D (z₁ + z₂) k₁₂) : k₁₂ = k₁ * k₂ := by
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have hg' : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp 1 (-z₁) h)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid one_pos (-z₁)
  apply s19_scalar_cancel p D hPre hk₁₂ (mul_pos hk₁ hk₂)
  filter_upwards [H₂ _ _ hg', H₁ _ id hid, H₁₂ _ id hid] with h h2 h1 h12 x y
  have e2 := h2 (x + z₁) (y + z₁)
  rw [s19_affineComp_one_neg_comp, add_assoc, add_assoc] at e2
  simp only [id] at h1 h12
  rw [← h12 x y, e2, h1 x y, ← mul_assoc, ← ENNReal.ofReal_mul hk₂.le, mul_comm k₂]

/-- The normalized translated field `h(·+z) − h_1(z)`. -/
def s19NormalizedTranslation (p : Parameters) (z : Space p.d) (h : Distribution p.d) :
    Distribution p.d :=
  HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp 1 z h)
    (-HigherDimLQGMetric.sphereAvg h 1 z)

theorem s19_measurable_normalizedTranslation (p : Parameters) (z : Space p.d) :
    Measurable (s19NormalizedTranslation p z) :=
  HigherDimLQGMetric.Measurable.addConst
    (HigherDimLQGMetric.Measurable.affineComp measurable_id 1 z)
    ((HigherDimLQGMetric.measurable_sphereAvg_left 1 z).neg)

/-- Lemma 2.1: `h(·+z) − h_1(z)` has the original pinned law. -/
theorem s19_map_normalizedTranslation (p : Parameters) (z : Space p.d) :
    (HigherDimLQGMetric.normLGFLaw p.d).map (s19NormalizedTranslation p z) =
      HigherDimLQGMetric.normLGFLaw p.d := by
  have := (s19_isNormalizedLGF_id p).map_affineComp_sub_sphereAvg (s19_two_le_dim p) one_pos z
  rw [Measure.map_id] at this
  exact this

/-- The pinned recentering identity `E_h(x+z,y+z)=k(z)e^{ξh_1(z)}E_{T^zh}(x,y)`. -/
theorem s19_pinned_translation_identity (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    {z : Space p.d} {k : ℝ} (H : S19TranslationIdentity p D z k) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y : Space p.d,
      D h (x + z, y + z) = ENNReal.ofReal k *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z)) *
          D (s19NormalizedTranslation p z h) (x, y)) := by
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have htr : HigherDimLQGMetric.IsLGFPlusCont
      (fun h : Distribution p.d => HigherDimLQGMetric.affineComp 1 z h)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hid one_pos z
  have hT : HigherDimLQGMetric.IsLGFPlusCont (s19NormalizedTranslation p z)
      (HigherDimLQGMetric.normLGFLaw p.d) :=
    htr.addConst (HigherDimLQGMetric.measurable_sphereAvg_left 1 z).neg
  filter_upwards [H _ _ htr, Interfaces.i12_constant_weyl p D hPre _ _ hT] with h h1 h2 x y
  have hinv : HigherDimLQGMetric.affineComp 1 (-z) (HigherDimLQGMetric.affineComp 1 z h) = h := by
    rw [HigherDimLQGMetric.affineComp_affineComp, one_mul, one_smul, neg_add_cancel,
      HigherDimLQGMetric.affineComp_one_zero]
  have e1 := h1 x y
  rw [hinv] at e1
  have hback : HigherDimLQGMetric.addConst (s19NormalizedTranslation p z h)
      (HigherDimLQGMetric.sphereAvg h 1 z) = HigherDimLQGMetric.affineComp 1 z h := by
    rw [s19NormalizedTranslation, HigherDimLQGMetric.addConst_addConst, neg_add_cancel,
      HigherDimLQGMetric.addConst_zero]
  have e2 := h2 (HigherDimLQGMetric.sphereAvg h 1 z) x y
  rw [hback] at e2
  rw [e1, e2]

theorem s19CrossingSets_translate {d : ℕ} (D : Space d × Space d → ℝ≥0∞)
    (K₁ K₂ : Set (Space d)) (z : Space d) :
    s19CrossingSets D ((· + z) '' K₁) ((· + z) '' K₂) =
      ⨅ x ∈ K₁, ⨅ y ∈ K₂, D (x + z, y + z) := by
  unfold s19CrossingSets
  rw [iInf_image]
  refine iInf_congr fun x => iInf_congr fun _ => ?_
  rw [iInf_image]

/-- The quantile of the normalized centered crossing is exactly `k(z)` times the
centered-at-zero crossing quantile. -/
theorem s19_lowerQuantile_centeredCrossing (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    {z : Space p.d} {k : ℝ} (hk : 0 < k) (H : S19TranslationIdentity p D z k)
    (K₁ K₂ : Set (Space p.d))
    (hY : Measurable (fun h : Distribution p.d => s19CrossingSets (D h) K₁ K₂)) (q : ℝ≥0∞) :
    s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
        (fun h => ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z))) *
          s19CrossingSets (D h) ((· + z) '' K₁) ((· + z) '' K₂)) q =
      ENNReal.ofReal k * s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
        (fun h => s19CrossingSets (D h) K₁ K₂) q := by
  rw [← s19_lowerQuantile_const_mul _ _ _ (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top]
  have hae : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z))) *
          s19CrossingSets (D h) ((· + z) '' K₁) ((· + z) '' K₂) =
        ENNReal.ofReal k * s19CrossingSets (D (s19NormalizedTranslation p z h)) K₁ K₂ := by
    filter_upwards [s19_pinned_translation_identity p D hPre H] with h hh
    set b := HigherDimLQGMetric.sphereAvg h 1 z
    have hk0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr hk).ne'
    have he0 : ENNReal.ofReal (Real.exp (p.ξ.1 * b)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [s19CrossingSets_translate]
    simp_rw [hh]
    unfold s19CrossingSets
    simp_rw [← ENNReal.mul_iInf_of_ne hk0 ENNReal.ofReal_ne_top,
      ← ENNReal.mul_iInf_of_ne he0 ENNReal.ofReal_ne_top]
    have hprod : ENNReal.ofReal (Real.exp (-(p.ξ.1 * b))) *
        ENNReal.ofReal (Real.exp (p.ξ.1 * b)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    calc ENNReal.ofReal (Real.exp (-(p.ξ.1 * b))) * (ENNReal.ofReal k *
          (ENNReal.ofReal (Real.exp (p.ξ.1 * b)) *
            ⨅ x ∈ K₁, ⨅ y ∈ K₂, D (s19NormalizedTranslation p z h) (x, y)))
        = ENNReal.ofReal k * ((ENNReal.ofReal (Real.exp (-(p.ξ.1 * b))) *
            ENNReal.ofReal (Real.exp (p.ξ.1 * b))) *
            ⨅ x ∈ K₁, ⨅ y ∈ K₂, D (s19NormalizedTranslation p z h) (x, y)) := by ring
      _ = _ := by rw [hprod, one_mul]
  unfold s19LowerQuantile
  congr 1
  ext m
  simp only [mem_setOf_eq]
  have hcongr : HigherDimLQGMetric.normLGFLaw p.d
      {h | ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z))) *
          s19CrossingSets (D h) ((· + z) '' K₁) ((· + z) '' K₂) ≤ m} =
        HigherDimLQGMetric.normLGFLaw p.d
          (s19NormalizedTranslation p z ⁻¹'
            {u | ENNReal.ofReal k * s19CrossingSets (D u) K₁ K₂ ≤ m}) := by
    apply measure_congr
    filter_upwards [hae] with h hh
    simp only [eq_iff_iff, mem_setOf_eq, mem_preimage]
    rw [hh]
  have hmeas : MeasurableSet {u : Distribution p.d |
      ENNReal.ofReal k * s19CrossingSets (D u) K₁ K₂ ≤ m} :=
    measurableSet_le (hY.const_mul _) measurable_const
  rw [hcongr, ← Measure.map_apply (s19_measurable_normalizedTranslation p z) hmeas,
    s19_map_normalizedTranslation p z]

/-- A positive multiplicative character of `(ℝ^d,+)` bounded above and below is
identically one. -/
theorem s19_bounded_character_eq_one {V : Type*} [AddCommMonoid V] {k : V → ℝ}
    (hpos : ∀ z, 0 < k z) (hadd : ∀ z₁ z₂, k (z₁ + z₂) = k z₁ * k z₂)
    {m M : ℝ} (hm : 0 < m) (hbd : ∀ z, m ≤ k z ∧ k z ≤ M) (z : V) : k z = 1 := by
  have hpow : ∀ n : ℕ, k (n • z) = k z ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 := hadd 0 0
      rw [add_zero] at h0
      have : k 0 = 1 := by
        have hk0 := hpos 0
        have : k 0 * (k 0 - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hk0.ne'
        · linarith
      simpa using this
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  rcases lt_trichotomy (k z) 1 with h | h | h
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm h
    have := (hbd (n • z)).1
    rw [hpow] at this
    linarith
  · exact h
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    have := (hbd (n • z)).2
    rw [hpow] at this
    linarith

/-- **Translation covariance** (`Interfaces.I12TranslationInput`): for every
canonical `PreStrong` rule, every source input and every fixed `z`, almost
surely `E_g(x+z,y+z) = E_{g(·+z)}(x,y)` on all pairs. -/
theorem s19_translation_input (p : Parameters) (raw : Rule p → ℝ → ℝ)
    (rig : CanonicalRigidityStatement p) (hT : S19TranslatedWeakClassInput p)
    (hCross : S19CenteredCrossingQuantileInput p raw) :
    Interfaces.I12TranslationInput p := by
  intro D hD hPre
  have key := s19_exists_translation_scalar p hT rig D hD hPre
  choose k hkpos hk using key
  have hadd : ∀ z₁ z₂, k (z₁ + z₂) = k z₁ * k z₂ := fun z₁ z₂ =>
    s19_translation_scalar_add p D hPre (hkpos z₁) (hkpos z₂) (hkpos _) (hk z₁) (hk z₂)
      (hk (z₁ + z₂))
  -- uniform bounds from centered crossing quantiles
  obtain ⟨hraw1, htempl⟩ := hCross D hD hPre
  obtain ⟨hY, hq⟩ := htempl 1 2 one_pos one_lt_two
  obtain ⟨m, M, hm, hmM, hbd⟩ := hq 2⁻¹ (by norm_num) ENNReal.one_half_lt_one
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  set K₁ := frontier (Assembly.box (1 : ℝ) (0 : Space p.d))
  set K₂ := frontier (Assembly.box (2 : ℝ) (0 : Space p.d))
  set y := s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
    (fun h => s19CrossingSets (D h) K₁ K₂) 2⁻¹
  have hquant : ∀ z, s19LowerQuantile (HigherDimLQGMetric.normLGFLaw p.d)
      (fun h => ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z))) *
        s19CrossingSets (D h) ((· + z) '' K₁) ((· + z) '' K₂)) 2⁻¹ = ENNReal.ofReal (k z) * y :=
    fun z => s19_lowerQuantile_centeredCrossing p D hPre (hkpos z) (hk z) K₁ K₂ hY 2⁻¹
  have hk0 : k 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact s19_character_one (hkpos 0) this
  have h0 := hbd 0
  rw [hquant 0, hk0, ENNReal.ofReal_one, one_mul] at h0
  have hy0 : 0 < y := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hm hraw1)) h0.1
  have hytop : y < ∞ := lt_of_le_of_lt h0.2 ENNReal.ofReal_lt_top
  set Y := y.toReal
  have hYpos : 0 < Y := ENNReal.toReal_pos hy0.ne' hytop.ne
  have hyY : y = ENNReal.ofReal Y := (ENNReal.ofReal_toReal hytop.ne).symm
  have hlow0 : m * raw D 1 ≤ Y := by
    have := h0.1; rw [hyY] at this
    exact (ENNReal.ofReal_le_ofReal_iff hYpos.le).mp this
  have hup0 : Y ≤ M * raw D 1 := by
    have := h0.2; rw [hyY] at this
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hM hraw1).le).mp this
  have hbounds : ∀ z, m / M ≤ k z ∧ k z ≤ M / m := by
    intro z
    have hz := hbd z
    rw [hquant z, hyY, ← ENNReal.ofReal_mul (hkpos z).le] at hz
    have hkY : 0 < k z * Y := mul_pos (hkpos z) hYpos
    have hlow : m * raw D 1 ≤ k z * Y := by
      rcases (ENNReal.ofReal_le_ofReal_iff' (p := m * raw D 1) (q := k z * Y)).mp hz.1 with
        h | h
      · exact h
      · exact le_trans h hkY.le
    have hup : k z * Y ≤ M * raw D 1 := by
      rcases (ENNReal.ofReal_le_ofReal_iff' (p := k z * Y) (q := M * raw D 1)).mp hz.2 with
        h | h
      · exact h
      · exact absurd h (not_le.mpr hkY)
    constructor
    · rw [div_le_iff₀ hM]
      have : m * raw D 1 * M ≤ k z * Y * M := mul_le_mul_of_nonneg_right hlow hM.le
      have h2 : k z * Y * M ≤ k z * (M * raw D 1) * M := by
        apply mul_le_mul_of_nonneg_right _ hM.le
        exact mul_le_mul_of_nonneg_left hup0 (hkpos z).le
      nlinarith [hraw1, hkpos z]
    · rw [le_div_iff₀ hm]
      have : k z * (m * raw D 1) ≤ k z * Y := mul_le_mul_of_nonneg_left hlow0 (hkpos z).le
      nlinarith [hraw1, hkpos z]
  have hone : ∀ z, k z = 1 := s19_bounded_character_eq_one hkpos hadd
    (div_pos hm hM) hbounds
  intro Ω _ P _ g hg z
  have hg' : HigherDimLQGMetric.IsLGFPlusCont
      (fun ω => HigherDimLQGMetric.affineComp 1 z (g ω)) P :=
    MinkowskiContent.Field.isLGFPlusCont_affineComp hg one_pos z
  filter_upwards [hk z P _ hg'] with ω hω x y
  have e := hω x y
  rw [hone z, ENNReal.ofReal_one, one_mul, HigherDimLQGMetric.affineComp_affineComp, one_mul,
    one_smul, neg_add_cancel, HigherDimLQGMetric.affineComp_one_zero] at e
  exact e

/-- **SV-19.5 / Proposition 13.33 with the translation predecessor proved.**
Exact covariance from (13.2) and the 13.11/U4 inputs for dilations and
translations; 13.31 and Theorem 11.1 remain the architecture's arguments. -/
theorem s19_exact_covariance_of_inputs (p : Parameters) (raw : Rule p → ℝ → ℝ)
    (hRaw : Interfaces.I12RawScaleComparisonInput p raw)
    (hClass : S19RescaledWeakClassInput p)
    (hCross : S19UniformCrossingQuantileInput p raw)
    (hT : S19TranslatedWeakClassInput p)
    (hTCross : S19CenteredCrossingQuantileInput p raw) :
    ExactCovarianceStatement p := by
  intro est rig
  exact s19_exact_covariance p raw hRaw hClass hCross
    (s19_translation_input p raw rig hT hTCross) est rig

end PositiveQMetric

#print axioms PositiveQMetric.s19_exists_translation_scalar
#print axioms PositiveQMetric.s19_translation_scalar_add
#print axioms PositiveQMetric.s19_pinned_translation_identity
#print axioms PositiveQMetric.s19_lowerQuantile_centeredCrossing
#print axioms PositiveQMetric.s19_bounded_character_eq_one
#print axioms PositiveQMetric.s19_translation_input
#print axioms PositiveQMetric.s19_exact_covariance_of_inputs
