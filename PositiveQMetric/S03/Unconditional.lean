import PositiveQMetric.S03.Source
import PositiveQMetric.Prelim.E21PointExponents
import PositiveQMetric.Interfaces.I02Reference

/-!
# §3 with no inputs

Paper §3, text lines 662–853 (PDF pp. 13–16): (3.1), (3.2), (3.3), (3.4) and
Proposition 3.3 / (3.5), for the actual F-0 fields on the given white-noise space,
with **no** named input.

The last input of the packet, `BufferedPointComparisonInput` (Lemma 2.7 / (2.16) at the
reference geometry, uniformly for fractional cutoffs `t ∈ [n,n+1)`), is discharged here
(`bufferedPointComparisonInput_source`) from three landed results:

* IF-02, `Interfaces.i02_reference_bound_on` (Lemma 2.7 with Lemma 2.6 and (2.3)): the sharp
  field at cutoff `t+v`, `|v| ≤ 1`, has log-median within `C√(t+1)` of `log a_{2^{-t}}`, for
  every real `t ≥ 0`;
* E-21, `point_quantiles_sharp_stationary_pinned` (Lemma 2.6, last assertion, via E-22's
  `e22_reference_point_quantiles`): at integer `n`, the stationary and the sharp reference
  quantiles (any levels) are within `C√(n+1)` of the pinned median;
* the law of the stationary field does not depend on the chosen fine version
  (`map_sourceStationary_eq`, proved here), so `b_n(q)` may be computed on F-0's joint
  fine/coarse/pinned realization `exists_source_field`.

Everything else was already input-free in `S03/Source.lean`; the main results are restated
below under `…_unconditional` names. The hypotheses are only the defining properties of the
data (white noise, kernel and mollifier supports, field versions) and `0 < ξ`, `0 < q < 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ (lsph SmallClusters)
open scoped NNReal ENNReal

namespace PositiveQMetric

section Discharge

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The law of the continuous stationary field `X_t` is the same for any two fine versions on
the same white noise. -/
theorem map_sourceStationary_eq (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {F F' : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (hF' : IsFineVersion P W K ⟨1, zero_lt_one⟩ F') (ρ : Mollifier d) (t : ℝ≥0) :
    P.map (sourceStationary ρ F t) = P.map (sourceStationary ρ F' t) := by
  have := hW.isProbabilityMeasure
  have hp : ∀ {G : Ω → Distribution d}, IsFineVersion P W K ⟨1, zero_lt_one⟩ G →
      ∀ φ : Test d, (fun ω => G ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro G hG φ
    simpa only [fineVector_eq_wnsFine] using hG.ae_pairing φ
  have hmx : ∀ {G : Ω → Distribution d}, IsFineVersion P W K ⟨1, zero_lt_one⟩ G →
      ∀ x, Measurable fun ω => sourceStationary ρ G t ω x := fun hG x =>
    (ContinuousMap.measurable_eval x).comp (measurable_sourceStationary ρ hG.measurable t)
  have hpi : P.map (fun ω x => sourceStationary ρ F t ω x) =
      P.map (fun ω x => sourceStationary ρ F' t ω x) := by
    refine map_eq_of_forall_ae_eq (X := fun x ω => sourceStationary ρ F t ω x)
      (Y := fun x ω => sourceStationary ρ F' t ω x)
      (measurable_pi_iff.mpr (hmx hF)).aemeasurable
      (measurable_pi_iff.mpr (hmx hF')).aemeasurable fun x => ?_
    exact (stationaryField_ae_eq_integral K ρ t (hp hF) x).trans
      (stationaryField_ae_eq_integral K ρ t (hp hF') x).symm
  exact HigherDimLFPP.map_contField_eq_of_map_eq
    (H := fun x ω => sourceStationary ρ F t ω x) (H' := fun x ω => sourceStationary ρ F' t ω x)
    (fun ω => (sourceStationary ρ F t ω).continuous) (hmx hF)
    (fun ω => (sourceStationary ρ F' t ω).continuous) (hmx hF') hpi

/-- The reference quantile `b_n(q)` of §3 computed on another fine version. -/
theorem pointQuantile_source_eq (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {F F' : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F)
    (hF' : IsFineVersion P W K ⟨1, zero_lt_one⟩ F') (ρ : Mollifier d) (ξ q : ℝ) (n : ℕ) :
    pointQuantile P (fun k => sourceStationary ρ F k) ξ q n =
      LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
        (fun z => stationaryField ρ (n : ℝ≥0) (F' ω) z)) (ENNReal.ofReal q) := by
  unfold pointQuantile
  congr 1
  let Φ : C(Space d, ℝ) → ℝ := fun f =>
    HigherDimLFPP.lfppDistOn ξ f (HigherDimLFPP.cube d) 0 (HigherDimLFPP.e₁ d)
  have hΦ : Measurable Φ := HigherDimLFPP.measurable_lfppDistOn_continuousMap
    (HigherDimLFPP.isOpen_cube d) ξ 0 (HigherDimLFPP.e₁ d)
  have h1 : pointDistance ξ (fun k => sourceStationary ρ F k) n =
      Φ ∘ sourceStationary ρ F (n : ℝ≥0) := rfl
  have h2 : (fun ω => HigherDimLFPP.lfppDistance d ξ
      (fun z => stationaryField ρ (n : ℝ≥0) (F' ω) z)) = Φ ∘ sourceStationary ρ F' (n : ℝ≥0) := by
    funext ω
    exact HigherDimLFPP.lfppDistance_eq_lfppDistOn d ξ _
  rw [h1, h2, ← Measure.map_map hΦ (measurable_sourceStationary ρ hF.measurable _),
    ← Measure.map_map hΦ (measurable_sourceStationary ρ hF'.measurable _),
    map_sourceStationary_eq hW K hF hF' ρ]

private theorem sqrt_succ_le (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x + 1) ≤ Real.sqrt x + 1 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

private theorem sqrt_add_two_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x + 2) ≤ 2 * (Real.sqrt x + 1) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

/-- **Lemma 2.7 / (2.16) for §3, proved.** For the actual stationary convolution field, the
reference quantile `b_n(q)` and the pinned median `a_{2^{-t}}` of (2.8) satisfy
`|log b_n − log a_{2^{-t}}| ≤ C(√n+1)` uniformly for `t ∈ [n,n+1)`. -/
theorem bufferedPointComparisonInput_source (hd : 3 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) {ξ : ℝ} (hξ : 0 < ξ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    BufferedPointComparisonInput (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q)
      (internalPointMedian ⟨d, hd⟩ ξ ρ) := by
  have := hW.isProbabilityMeasure
  choose H hH using fun t : ℝ≥0 => exists_sharpVersion hW K t
  let p : Assembly.Parameters := ⟨d, hd, ⟨ξ, hξ⟩, ρ⟩
  obtain ⟨C₁, hC₁, h₁⟩ := Interfaces.i02_reference_bound_on p K hW H hH
  obtain ⟨F, g, hF', -, hg, hpre, hh⟩ := exists_source_field (by omega) hW K
  have hmeas : Measurable (spherePinnedField F g) := hh.1.measurable
  obtain ⟨C₂, hC₂, h₂⟩ := point_quantiles_sharp_stationary_pinned hd K ρ hW hF' hg hpre hmeas
    (H := fun n : ℕ => H (n : ℝ≥0)) (fun n => hH _) hξ (p := ENNReal.ofReal q) (q := 2⁻¹)
    (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_lt_one.mpr hq1) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := point_quantiles_sharp_stationary_pinned hd K ρ hW hF' hg hpre hmeas
    (H := fun n : ℕ => H (n : ℝ≥0)) (fun n => hH _) hξ (p := 2⁻¹) (q := 2⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₂ + C₃ + 2 * C₁, by positivity, fun n t hnt htn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the pinned median at integer cutoff `n`
  set m := Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
    (fun z => mollify ρ (dyadicScale (n : ℝ≥0)) (spherePinnedField F g ω) z)) 2⁻¹) with hm
  -- the sharp median at integer cutoff `n`
  set s := Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
    (fun z => H (n : ℝ≥0) z ω)) 2⁻¹) with hs
  have hA : |Real.log (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n) - m| ≤
      C₂ * Real.sqrt ((n : ℝ) + 1) := by
    have h := (h₂ n).2 0 zero_le_one
    simp only [add_zero] at h
    rw [pointQuantile_source_eq hW K hF hF' ρ ξ q n]
    exact h
  have hB : |s - m| ≤ C₃ * Real.sqrt ((n : ℝ) + 1) := (h₃ n).1
  -- the sharp field at `t + (n - t) = n` against `a_{2^{-t}}`
  have ht0 : (0 : ℝ) ≤ t := hn0.trans hnt
  have hv : |(n : ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have htv : (0 : ℝ) ≤ ((⟨t, ht0⟩ : ℝ≥0) : ℝ) + ((n : ℝ) - t) := by
    change 0 ≤ t + ((n : ℝ) - t); linarith
  have hC := h₁ ⟨t, ht0⟩ ((n : ℝ) - t) hv htv
  have key : ∀ T : ℝ≥0, (T : ℝ) = n →
      |Real.log (LQGMetric.lowerQuantile (P.map fun ω => HigherDimLFPP.lfppDistance d ξ
          (fun z => H T z ω)) 2⁻¹) - Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
          ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤ C₁ * Real.sqrt (t + 1) →
      |s - Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
          ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤ C₁ * Real.sqrt (t + 1) := by
    intro T hT hb
    have hTn : T = (n : ℝ≥0) := NNReal.eq (by rw [hT]; rfl)
    subst hTn
    exact hb
  have hC' : |s - Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
      ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤
      C₁ * Real.sqrt (t + 1) := by
    refine key _ ?_ hC
    show t + ((n : ℝ) - t) = n
    ring
  -- square-root bookkeeping
  have hr1 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (n : ℝ) + 1 := sqrt_succ_le _ hn0
  have hr2 : Real.sqrt (t + 1) ≤ 2 * (Real.sqrt (n : ℝ) + 1) :=
    (Real.sqrt_le_sqrt (by linarith)).trans (sqrt_add_two_le _ hn0)
  have e1 := mul_le_mul_of_nonneg_left hr1 hC₂.le
  have e2 := mul_le_mul_of_nonneg_left hr1 hC₃.le
  have e3 := mul_le_mul_of_nonneg_left hr2 hC₁.le
  have htri : |Real.log (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n) -
      Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
        ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| ≤
      |Real.log (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n) - m| +
        |s - m| + |s - Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
          ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩)| := by
    have := abs_sub_le (Real.log (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n)) m
      (Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
        ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩))
    have := abs_sub_le m s (Real.log (internalPointMedian ⟨d, hd⟩ ξ ρ
        ⟨(2 : ℝ) ^ (-t), Real.rpow_pos_of_pos (by norm_num) _⟩))
    rw [abs_sub_comm m s] at this
    linarith
  calc _ ≤ _ := htri
    _ ≤ C₂ * (Real.sqrt (n : ℝ) + 1) + C₃ * (Real.sqrt (n : ℝ) + 1) +
        C₁ * (2 * (Real.sqrt (n : ℝ) + 1)) := by linarith
    _ = (C₂ + C₃ + 2 * C₁) * (Real.sqrt (n : ℝ) + 1) := by ring

end Discharge

/-! ### §3 for the actual field, with no inputs -/

section Unconditional

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ} {Fd : Ω → Distribution d}
  {Hs : ℝ≥0 → Space d → Ω → ℝ}

/-- **(3.2), raw form, no inputs**: `limsup log₂ b_n(q)/n` equals the upper limit of
`log a_ε / log(1/ε)` for the shared internal point median (2.8). -/
theorem upper_point_exponent_eq_unconditional (hd : 3 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q =
      Filter.limsup (normalizerLogRatio ⟨d, hd⟩ ξ ρ) smallScale :=
  upper_point_exponent_eq_shared ⟨d, hd⟩ ξ ρ P _ q
    (bufferedPointComparisonInput_source hd hW K hF ρ hξ hq0 hq1)

/-- **(3.2), no inputs**: `(1 + limsup log₂ b_n(q)/n)/ξ = Q(ξ)`, with the literal (2.9). -/
theorem point_exponent_eq_unconditional (hd : 3 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ =
      upperExponent ⟨d, hd⟩ ⟨ξ, hξ⟩ ρ :=
  point_exponent_eq_source ⟨d, hd⟩ P Fd ρ ξ q
    (bufferedPointComparisonInput_source hd hW K hF ρ hξ hq0 hq1)

/-- **(3.2), no inputs, in the vocabulary of the frozen statement surface**:
`(1 + limsup log₂ b_n(q)/n)/ξ = Q` for the parameters `p`. -/
theorem point_exponent_Q_unconditional (pp : Assembly.Parameters) [NeZero pp.d]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pp.d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel pp.d) {Fd : Ω → Distribution pp.d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 + upperPointExponent P (fun k => sourceStationary pp.ρ Fd k) pp.ξ.1 q) / pp.ξ.1 =
      Assembly.Q pp :=
  point_exponent_Q_eq pp P _ q
    (bufferedPointComparisonInput_source pp.dimension hW K hF pp.ρ pp.ξ.2 hq0 hq1)
    (elementaryPointGrowth_sharedMedian ⟨pp.d, pp.dimension⟩ pp.ξ.1 pp.ρ)

omit [NeZero d] in
/-- **(3.1), no inputs**: the split holds for every outcome, all `m ≤ n`, all points.
(Only the continuity of the sharp versions is used; the split is an identity.) -/
theorem fine_convolution_split_unconditional (ρ : Mollifier d) {K : NoiseKernel d}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ω : Ω) (m n : ℕ)
    (hmn : m ≤ n) (x : Space d) :
    sourceStationary ρ Fd n ω x =
      coarseConvolution ρ (fun t => sourceSharp Hs (fun k => (hH k).continuous) t ω) m n x +
        sourceFine ρ Fd Hs (fun k => (hH k).continuous) (natCutoffs m n hmn) ω x :=
  fine_convolution_split_source ρ (fun k => (hH k).continuous) ω m n hmn x

/-- **(3.1), no inputs**: the fine process at `z + r_m ·` has the law of `X_{n-m}`. -/
theorem fine_convolution_scaling_unconditional (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {m n : ℕ} (hmn : m ≤ n) (z : Space d) :
    IdentDistrib (fun ω => fieldPullback (rscale m) z
        (sourceFine ρ Fd Hs (fun k => (hH k).continuous) (natCutoffs m n hmn) ω))
      (sourceStationary ρ Fd ((n - m : ℕ) : ℝ≥0)) P P :=
  fine_convolution_scaling_source hW K hF ρ hH hmn z

/-- **(3.1), no inputs**: coarse and fine summands are independent. -/
theorem fine_convolution_independent_unconditional (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {m n : ℕ} (hmn : m ≤ n) :
    IndepFun (fun ω => coarseConvolution ρ
        (fun t => sourceSharp Hs (fun k => (hH k).continuous) t ω) m n)
      (sourceFine ρ Fd Hs (fun k => (hH k).continuous) (natCutoffs m n hmn)) P :=
  fine_convolution_independent_source hW K hF ρ hH hmn

/-- **SV-03.1, no inputs**: stationarity and orthogonal (signed-permutation) invariance. -/
theorem fine_convolution_stationary_isometry_unconditional (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {m n : ℕ} (hmn : m ≤ n)
    (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IdentDistrib (fun ω => (sourceFine ρ Fd Hs (fun k => (hH k).continuous)
        (natCutoffs m n hmn) ω).comp ⟨fun x => z + O x, continuous_const.add O.continuous⟩)
      (sourceFine ρ Fd Hs (fun k => (hH k).continuous) (natCutoffs m n hmn)) P P :=
  fine_convolution_stationary_isometry_source hW K hF ρ hH hmn z O

/-- **SV-03.2, no inputs**: `b_n(q)` is positive and `P[D_n(0,e₁;B₂) ≤ b_n(q)] ≥ q`. -/
theorem point_quantile_unconditional (hd : 3 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d) (ξ q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n ∧
      ENNReal.ofReal q ≤ P {ω | pointDistance ξ (fun k => sourceStationary ρ Fd k) n ω ≤
        pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q n} :=
  ⟨point_quantile_pos_source hd hW K hF ρ ξ q hq0 hq1 n,
    point_quantile_cdf_source hW K hF ρ ξ q hq0 hq1 n⟩

/-- **(3.3), no inputs**: a level-`m` site is bad with probability at most `2d(1-q)`. -/
theorem meshGood_failure_unconditional (hd : 3 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd) (ρ : Mollifier d)
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) (ξ q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {m n : ℕ} (hmn : m ≤ n) (Wplus : Set (Space d)) (v : HigherDimLFPP.Perc.Zd d) :
    P (fineGoodLabel P (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
      ξ q Wplus m n hmn v)ᶜ ≤ 2 * d * (1 - ENNReal.ofReal q) :=
  meshGood_failure_source hd hW K hF ρ hH ξ q hq0 hq1 hmn Wplus v

/-- **(3.4), no inputs**: one measurable event per terminal cutoff with the summable tail,
on which the modified good and nice configurations have small clusters. -/
theorem good_mesh_event_unconditional (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (z : Space d) (R : ℝ) :
    ∃ q₀ c C : ℝ, ∃ B : ℕ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ B ∧
      ∀ ξ q : ℝ, q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n) ∧
        (P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n,
          ω ∈ regularSplitEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
            (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous) ∧
          ∀ m ∈ Finset.Ico (M - 1) n,
            SmallClusters {v | ω ∈ cutoffGoodLabels P (sourceStationary ρ Fd)
              (sourceFine ρ Fd Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) ∧
            SmallClusters {v | ω ∈ cutoffNiceLabels P (sourceStationary ρ Fd)
              (sourceFine ρ Fd Hs fun k => (hH k).continuous) ξ q (cbox z R) n m v}
              (B * (1 + m) ^ 2) :=
  good_mesh_event_source hd hW K hF ρ hH hK hRρ hρ z R

/-- **Proposition 3.3, no inputs**: (3.4), and on the same event the raw successive-mesh
bound (3.5), simultaneously for every `r ∈ [M,n]`, bounded nonempty `S`, open `U`, working
set `W' ⊆ W⁺` whose tubes fit, and every endpoint pair, with the cube-boundary clause. -/
theorem proposition_3_3_unconditional (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (z : Space d) (R : ℝ) :
    ∃ q₀ c C : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ ξ q : ℝ, 0 < ξ → q₀ < q → q < 1 → ∀ M n : ℕ, M ≤ n →
        MeasurableSet (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n) ∧
        (P (sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n)ᶜ).toReal ≤
          C * (∑' m : ℕ, if M - 1 ≤ m then
            (2 : ℝ) ^ (d * m) * Real.exp (-c * (1 + (m : ℝ)) ^ 2) else 0) ∧
        ∀ ω ∈ sourceGoodMeshEvent P ρ (sourceSharp Hs fun k => (hH k).continuous)
          (sourceStationary ρ Fd) (sourceFine ρ Fd Hs fun k => (hH k).continuous)
          ξ q (cbox z R) M n,
          (∀ r : ℕ, M ≤ r → r ≤ n → ∀ S U W' : Set (Space d), IsOpen U → S.Nonempty →
            Bornology.IsBounded S → W' ⊆ cbox z R →
            (∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j S ⊆ U ∩ W') →
            ∀ x ∈ S, ∀ y ∈ S, maxDistance x y ≤ rscale r →
              weightedDistanceIn ξ (sourceStationary ρ Fd n ω) U x y ≤ ENNReal.ofReal
                (rawChainConstant d * rawChainBudget ξ
                  (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                  (fun j => sourceStationary ρ Fd j ω)
                  (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q)
                  (rawTubeConstant Rρ) S r n)) ∧
          (∀ r : ℕ, M ≤ r → r ≤ n → ∀ (c' : Space d) (a C₀ : ℝ), 0 ≤ a → 0 < C₀ →
            2 * a ≤ C₀ * rscale r → ∀ U W' : Set (Space d), IsOpen U → W' ⊆ cbox z R →
            (∀ j ∈ Finset.Icc r n, tube (rawTubeConstant Rρ) j (lsph c' a) ⊆ U ∩ W') →
              (⨆ x : lsph c' a, ⨆ y : lsph c' a,
                weightedDistanceIn ξ (sourceStationary ρ Fd n ω) U x y) ≤
              ENNReal.ofReal (rawBoundaryConstant d C₀ * rawChainBudget ξ
                (fun j => sourceSharp Hs (fun k => (hH k).continuous) j ω)
                (fun j => sourceStationary ρ Fd j ω)
                (pointQuantile P (fun k => sourceStationary ρ Fd k) ξ q)
                (rawTubeConstant Rρ) (lsph c' a) r n)) :=
  proposition_3_3_source hd hW K hF ρ hH hK hRρ hρ z R

end Unconditional

end PositiveQMetric

#print axioms PositiveQMetric.map_sourceStationary_eq
#print axioms PositiveQMetric.pointQuantile_source_eq
#print axioms PositiveQMetric.bufferedPointComparisonInput_source
#print axioms PositiveQMetric.upper_point_exponent_eq_unconditional
#print axioms PositiveQMetric.point_exponent_eq_unconditional
#print axioms PositiveQMetric.point_exponent_Q_unconditional
#print axioms PositiveQMetric.fine_convolution_split_unconditional
#print axioms PositiveQMetric.fine_convolution_scaling_unconditional
#print axioms PositiveQMetric.fine_convolution_independent_unconditional
#print axioms PositiveQMetric.fine_convolution_stationary_isometry_unconditional
#print axioms PositiveQMetric.point_quantile_unconditional
#print axioms PositiveQMetric.meshGood_failure_unconditional
#print axioms PositiveQMetric.good_mesh_event_unconditional
#print axioms PositiveQMetric.proposition_3_3_unconditional
