import PositiveQMetric.Interfaces.I02FieldError
import PositiveQMetric.Interfaces.I02Exponent
import PositiveQMetric.Prelim.E22FamilyApproximation
import PositiveQMetric.Prelim.E22ReferenceFamily

/-!
# I02: the reference comparison of SV-02.12 is a theorem; I02 holds unconditionally

`I02FieldError` gives the field-supremum estimate of Lemma 2.6 with (2.3) on the reference box
for the actual pinned convolution `h*ρ_{2^{-t}}` (all real `t`) and the sharp fields at bounded
real cutoff shifts. That is exactly E-22's `E22ApproximationInput` for the tagged family
`i02TagField`, so E-22's transfer `e22_buffered_family_of_approximation` (Lemma 2.7 on the
reference geometry `(0,e₁;B₂(0))`) bounds every tag's log-median against the sharp reference
median by `C√(n+1)`. The pinned tag's median is `a_{2^{-t}}` by F-0's law bridge, so
`I02ReferenceQuantileComparisonInput p` holds; with the conditional `i02_holds`, I02 holds for
every parameter. Uniformity of the constant over all white-noise spaces comes from the law
invariance of the sharp-field quantile (`IsBandVersion.lowerQuantile_lfppDistance_eq`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Tags of the approximations handed to E-22: `inl u` is the pinned convolution at cutoff
`n+u` (`0 ≤ u ≤ 1`); `inr w` is the sharp field at cutoff `max(n+w,0)` (`-1 ≤ w ≤ 2`). -/
abbrev I02Tag := Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (-1 : ℝ) 2

/-- The tagged approximating fields, at integer level `n`. -/
def i02TagField {d : ℕ} {Ω : Type*} (ρ : Mollifier d) (h : Ω → Distribution d)
    (H : ℝ≥0 → Space d → Ω → ℝ) : I02Tag → ℕ → Space d → Ω → ℝ
  | .inl u, n => fun z ω => mollify ρ (dyadicScale (Real.toNNReal ((n : ℝ) + u.1))) (h ω) z
  | .inr w, n => fun z ω => H (Real.toNNReal ((n : ℝ) + w.1)) z ω

/-- Lemma 2.6 with (2.3), in the exact form of E-22's input: every tagged field is within
`A√(n+1)` of the sharp field at time `n+1` on the box, outside probability `δ`. -/
theorem i02_tag_approximation {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (ρ : Mollifier d) {F : Ω → Distribution d} {g : Ω → C(Space d, ℝ)}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    (hp : IsPrePinnedVersion P W K (fineCoarseSum F g))
    (H : ℝ≥0 → Space d → Ω → ℝ) (hH : ∀ t, IsSharpVersion P W K t (H t))
    {R : ℝ} (hR : 0 ≤ R) :
    E22ApproximationInput P (fun n => H ((n : ℝ≥0) + 1))
      (i02TagField ρ (spherePinnedField F g) H) R := by
  obtain ⟨B, K₀, l, c, hB, hK₀, hl, hc, hpin, hsharp⟩ :=
    i02_field_error hd hW K ρ hF hg hp H hH hR
  intro δ hδ0 hδ1
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ0.ne' hδ1.ne_top
  obtain ⟨A, hA, hlev⟩ := i02_choose_level hK₀ hl hc hδr
  refine ⟨B + 5 * A, by positivity, fun tag n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : 0 ≤ A * Real.sqrt ((n : ℝ) + 1) := by positivity
  have hlevn : ENNReal.ofReal (K₀ * Real.exp (l * ((n : ℝ) + 1)) *
      Real.exp (-c * (A * Real.sqrt ((n : ℝ) + 1)) ^ 2)) ≤ δ :=
    (ENNReal.ofReal_le_ofReal (hlev n)).trans_eq (ENNReal.ofReal_toReal hδ1.ne_top)
  have hthr : (B + 5 * A) * Real.sqrt ((n : ℝ) + 1) =
      B * Real.sqrt ((n : ℝ) + 1) + 5 * (A * Real.sqrt ((n : ℝ) + 1)) := by ring
  rcases tag with u | w
  · have hu0 : (0 : ℝ) ≤ (n : ℝ) + u.1 := add_nonneg hn0 u.2.1
    have hcoe : ((Real.toNNReal ((n : ℝ) + u.1) : ℝ≥0) : ℝ) = (n : ℝ) + u.1 :=
      Real.coe_toNNReal _ hu0
    have h := hpin n (Real.toNNReal ((n : ℝ) + u.1)) (by rw [hcoe]; linarith [u.2.1])
      (by rw [hcoe]; linarith [u.2.2]) _ hs
    refine le_trans (measure_mono ?_) (h.trans hlevn)
    rintro ω ⟨z, hz, hzs⟩
    refine ⟨z, hz, ?_⟩
    rw [hthr] at hzs
    exact hzs
  · have hmax : ((Real.toNNReal ((n : ℝ) + w.1) : ℝ≥0) : ℝ) = max ((n : ℝ) + w.1) 0 :=
      Real.coe_toNNReal' _
    have h1 : (n : ℝ) + w.1 ≤ max ((n : ℝ) + w.1) 0 := le_max_left _ _
    have h2 : max ((n : ℝ) + w.1) 0 ≤ n + 2 := max_le (by linarith [w.2.2]) (by linarith)
    have h := hsharp n (Real.toNNReal ((n : ℝ) + w.1)) (by rw [hmax]; exact h2)
      (by rw [hmax, abs_le]; constructor <;> linarith [w.2.1]) _ hs
    refine le_trans (measure_mono ?_) (h.trans hlevn)
    rintro ω ⟨z, hz, hzs⟩
    refine ⟨z, hz, ?_⟩
    rw [hthr] at hzs
    exact hzs

/-- On any white-noise space with continuous sharp versions at every real cutoff, the
reference comparison (SV-02.12 at the reference geometry, median level, `V₀ = 1`). -/
theorem i02_reference_bound_on (p : Parameters) (K : NoiseKernel p.d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex p.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (H : ℝ≥0 → Space p.d → Ω → ℝ)
    (hH : ∀ t, IsSharpVersion P W K t (H t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ≥0) (v : ℝ) (_hv : |v| ≤ 1) (htv : 0 ≤ (t : ℝ) + v),
      |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
            (fun z => H ⟨(t : ℝ) + v, htv⟩ z ω)) (2⁻¹ : ℝ≥0∞)) -
        Real.log (a p (dyadicScale t))| ≤ C * Real.sqrt ((t : ℝ) + 1) := by
  have hd3 := p.dimension
  have : NeZero p.d := ⟨by omega⟩
  have hd2 : 2 ≤ p.d := by omega
  have := hW.isProbabilityMeasure
  obtain ⟨F, g, hF, -, hg, hp, hh⟩ := exists_source_field hd2 hW K
  have hlaw : P.map (spherePinnedField F g) = wholeSpaceLaw ⟨p.d, p.dimension⟩ :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  have hR : (0 : ℝ) ≤ max (e22ReferenceFamily p.d (by omega)).R 2 :=
    le_max_of_le_right (by norm_num)
  have happrox := i02_tag_approximation hd2 hW K p.ρ hF hg hp H hH hR
  have hbase : ∀ n : ℕ, HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ)⁻¹ ^ (n + 1)) 1
      (H ((n : ℝ≥0) + 1)) := by
    intro n
    have he : (dyadicScale ((n : ℝ≥0) + 1)).1 = (2 : ℝ)⁻¹ ^ (n + 1) := by
      change (2 : ℝ) ^ (-((((n : ℝ≥0) + 1 : ℝ≥0)) : ℝ)) = _
      rw [Real.rpow_neg (by norm_num), inv_pow, ← Real.rpow_natCast]
      push_cast
      rfl
    exact he ▸ hH _
  have hc : ∀ tag n ω, Continuous fun z =>
      i02TagField p.ρ (spherePinnedField F g) H tag n z ω := by
    rintro (u | w) n ω
    · exact continuous_mollify _ _ _
    · exact (hH _).continuous ω
  have hm : ∀ tag n z, Measurable (i02TagField p.ρ (spherePinnedField F g) H tag n z) := by
    rintro (u | w) n z
    · exact (HigherDimLQGMetric.measurable_distOn_apply _).comp hh.1.measurable
    · exact (hH _).measurable z
  obtain ⟨C, hC, hE⟩ := e22_buffered_family_of_approximation hd2
    (e22ReferenceFamily p.d (by omega)) K.2 hW p.ξ.2 (fun n => H ((n : ℝ≥0) + 1)) hbase
    (i02TagField p.ρ (spherePinnedField F g) H) (.inr ⟨0, by norm_num, by norm_num⟩) hc hm
    happrox (p := 2⁻¹) (q := 2⁻¹) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, fun t v hv htv => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(t : ℝ)⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ t := hn ▸ Nat.floor_le t.2
  have hn2 : (t : ℝ) < n + 1 := hn ▸ Nat.lt_floor_add_one _
  have hu : (t : ℝ) - n ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw : (t : ℝ) - n + v ∈ Set.Icc (-1 : ℝ) 2 := by
    have := abs_le.mp hv
    constructor <;> linarith
  have h1 := hE n (.inl ⟨_, hu⟩) ()
  have h2 := hE n (.inr ⟨_, hw⟩) ()
  simp only [e22ReferenceFamily, ← HigherDimLFPP.lfppDistance_eq_lfppDistOn] at h1 h2
  have hq1 : LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
      (fun z => i02TagField p.ρ (spherePinnedField F g) H (.inl ⟨_, hu⟩) n z ω)) 2⁻¹ =
      a p (dyadicScale t) := by
    have hfun : (fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
        (fun z => i02TagField p.ρ (spherePinnedField F g) H (.inl ⟨_, hu⟩) n z ω)) =
        fun ω => internalPointDistance p.ξ.1 p.ρ (dyadicScale t) (spherePinnedField F g ω) := by
      funext ω
      simp only [i02TagField, add_sub_cancel, Real.toNNReal_coe]
      rfl
    have hpin := measurable_internalPointDistance p.ξ.1 p.ρ (dyadicScale t)
    rw [hfun, a, HigherDimLQGMetric.l6a_lowerMedian_eq_lowerQuantile_map _ _ hpin.aemeasurable,
      ← hlaw, Measure.map_map hpin hh.1.measurable]
    rfl
  have heqt : Real.toNNReal ((n : ℝ) + ((t : ℝ) - n + v)) = ⟨(t : ℝ) + v, htv⟩ :=
    NNReal.eq (by rw [Real.coe_toNNReal _ (by linarith)]; change _ = (t : ℝ) + v; ring)
  have hq2 : LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
      (fun z => i02TagField p.ρ (spherePinnedField F g) H (.inr ⟨_, hw⟩) n z ω)) 2⁻¹ =
      LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
        (fun z => H ⟨(t : ℝ) + v, htv⟩ z ω)) 2⁻¹ := by
    simp only [i02TagField, heqt]
  rw [hq1] at h1
  rw [hq2] at h2
  have hroot : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((t : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have htri := abs_sub_le
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
      (fun z => H ⟨(t : ℝ) + v, htv⟩ z ω)) 2⁻¹))
    (Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance p.d p.ξ.1
      (fun z => i02TagField p.ρ (spherePinnedField F g) H
        (.inr ⟨0, by norm_num, by norm_num⟩) n z ω)) 2⁻¹))
    (Real.log (a p (dyadicScale t)))
  have hC0 := mul_le_mul_of_nonneg_left hroot hC.le
  rw [abs_sub_comm] at h1
  linarith

/-- **SV-02.12 at the reference geometry, proved.** The named predecessor of `i02_holds` holds
for every parameter, with a constant uniform over all white-noise spaces. -/
theorem i02_referenceComparison (p : Parameters) : I02ReferenceQuantileComparisonInput p := by
  intro K
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  choose H₀ hH₀ using fun t : ℝ≥0 => exists_sharpVersion hW₀ K t
  obtain ⟨C, hC, hbound⟩ := i02_reference_bound_on p K hW₀ H₀ hH₀
  refine ⟨C, hC, fun {Ω} _ {P} {W} hW H hH t v hv htv => ?_⟩
  rw [HigherDimLFPP.IsBandVersion.lowerQuantile_lfppDistance_eq (hH ⟨_, htv⟩) (hH₀ ⟨_, htv⟩)
    hW hW₀ p.ξ.1 2⁻¹]
  exact hbound t v hv htv

/-- **Interface I02, unconditional.** For every parameter, `log a_ε / log ε → χ = 1 - ξ Q`. -/
theorem i02_exponent (p : Parameters) : ExponentStatement p :=
  i02_holds p (i02_referenceComparison p)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i02_referenceComparison
#print axioms PositiveQMetric.Interfaces.i02_exponent
