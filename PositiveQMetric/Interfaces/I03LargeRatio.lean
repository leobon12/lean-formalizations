import PositiveQMetric.Interfaces.I03Annular
import PositiveQMetric.Prelim.E22SharpFamily

/-!
# Annuli of every ratio after the identification (I03)

Once `Qa = Qp` (Proposition 6.2) and `Qp = Q` (SV-04.12) are available, the
annular exponent of a cube annulus `B̄_R(z) \ B_r(z)` with `R > 2r` needs no
compact-set argument (the SV-04.11 route):

* lower bound: the crossing dominates the ratio-two crossing of
  `B̄_{2r}(z) \ B_r(z)` (`acrossDist_mono_outer`), whose exponent is `Qa`
  (PR-SV-04's `annulusQuantile_annularQ_limit`);
* upper bound: the crossing is at most the internal distance from `z` to
  `z + R e₁` in the ball `B(z,R+1)`; E-22's unconditional sharp Lemma 2.7
  (`e22_sharp_buffered_family`) compares it with the sharp reference point
  median at cost `O(√(n+1))`, whose exponent is `Qp`
  (`sharp_point_quantile_tendsto`).

Both exponents equal `Q`, which yields `S04LargeRatioAnnulusInput` and the
`annularQ` identification from the two identification inputs.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric.Interfaces

open Assembly

/-- Lower quantiles are monotone under pointwise domination. -/
theorem i03_lowerQuantile_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : ∀ ω, X ω ≤ Y ω) {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) :
    LQGMetric.lowerQuantile (P.map X) p ≤ LQGMetric.lowerQuantile (P.map Y) p := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  refine HigherDimLFPP.L33.lowerQuantile_le_of_le_on hX hp0 hp1
    (G := {ω | Y ω ≤ LQGMetric.lowerQuantile (P.map Y) p}) (fun ω hω => (hXY ω).trans hω) ?_
  have hh := (LQGMetric.le_measure_Iic_iff_lowerQuantile_le (μ := P.map Y) hp0 hp1).mpr le_rfl
  rw [Measure.map_apply hY measurableSet_Iic] at hh
  exact hh

/-- The one-segment buffered point geometry `(z, z + R e₁; B(z, R+1))`. -/
def i03SegmentFamily {d : ℕ} (hd : 0 < d) (z : Space d) {R : ℝ} (hR : 0 < R) :
    E22BufferedFamily d Unit where
  x := fun _ => z
  y := fun _ => z + R • e₁ d
  domain := fun _ => Metric.ball z (R + 1)
  isOpen := fun _ => Metric.isOpen_ball
  R := ‖z‖ + R + 1
  R_pos := by positivity
  bounded := by
    intro _ w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + R + 1 := by linarith
  separation := R
  separation_pos := hR
  separated := fun _ => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      HigherDimLFPP.norm_e₁ hd, mul_one]
  clearance := 1
  clearance_pos := one_pos
  segments := 1
  segments_pos := one_pos
  vertex := fun _ j => if j = 0 then z else z + R • e₁ d
  start := fun _ => by simp
  finish := fun _ => by simp
  buffer := by
    intro _ j hj t ht w hw
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [zero_add, one_ne_zero, ↓reduceIte] at hw
    rw [Metric.mem_ball] at hw ⊢
    have h1 : dist (AffineMap.lineMap z (z + R • e₁ d) t) z = t * R := by
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_self_add_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos hR, HigherDimLFPP.norm_e₁ hd, mul_one]
    calc dist w z ≤ dist w (AffineMap.lineMap z (z + R • e₁ d) t) +
          dist (AffineMap.lineMap z (z + R • e₁ d) t) z := dist_triangle _ _ _
      _ < 1 + t * R := by rw [h1]; linarith
      _ ≤ R + 1 := by nlinarith [ht.2]

/-- The large-ratio annular limit, with the exponent of the sharp reference
point median as the upper exponent. Both bounds are proved; the conclusion
needs only `γ = -(1-ξ Qa)`. -/
theorem i03_largeRatio_of_point_exponent {d : ℕ} (hd : 3 ≤ d) (K : NoiseKernel d)
    {ξ : ℝ} (hξ : 0 < ξ) (z : Space d) {r R : ℝ} (hr : 0 < r) (hR2 : 2 * r < R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y)
    {γ : ℝ} (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun x => Y n x ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    (hγQ : γ = -(1 - ξ * annularQ K ξ)) :
    Tendsto (fun n : ℕ => Real.log (generalAnnulusMedian P ξ Y z r R n) / Real.log 2 / n)
      atTop (𝓝 (-(1 - ξ * annularQ K ξ))) := by
  have hd0 : 0 < d := by omega
  have hrR : r < R := by linarith
  have hR : 0 < R := by linarith
  have hW := hY.whiteNoise
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hvers := bandVersion_of_dyadicRealization hY
  have hc : ∀ n ω, Continuous fun x => Y n x ω := fun n ω => (hvers n).continuous ω
  have hm : ∀ n x, Measurable (Y n x) := fun n x => (hvers n).measurable x
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hhalf0 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hhalf1 : ENNReal.ofReal (1 / 2) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  -- the three random variables
  let Dlow : ℕ → Ω → ℝ := fun n ω => acrossDist ξ (fun x => Y n x ω) z (2 * r) r
  let Dmid : ℕ → Ω → ℝ := fun n ω => acrossDist ξ (fun x => Y n x ω) z R r
  let U : Set (Space d) := Metric.ball z (R + 1)
  let y : Space d := z + R • e₁ d
  let Dup : ℕ → Ω → ℝ := fun n ω => lfppDistOn ξ (fun x => Y n x ω) U z y
  have hmlow : ∀ n, Measurable (Dlow n) := fun n =>
    measurable_acrossDist (hc n) (hm n) ξ z (2 * r) r
  have hmmid : ∀ n, Measurable (Dmid n) := fun n => measurable_acrossDist (hc n) (hm n) ξ z R r
  have hmup : ∀ n, Measurable (Dup n) := fun n =>
    HigherDimLFPP.measurable_lfppDistOn (hc n) (hm n) Metric.isOpen_ball ξ z y
  have hposlow : ∀ n ω, 0 < Dlow n ω := fun n ω =>
    acrossDist_pos hd0 (hc n ω) hr.le (by linarith)
  have hjoin : PcwJoined U z y := PcwJoined.of_convex (convex_ball z (R + 1))
    (Metric.mem_ball_self (by linarith))
    (by
      rw [Metric.mem_ball, dist_comm, dist_self_add_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, HigherDimLFPP.norm_e₁ hd0, mul_one]
      linarith)
  have hle1 : ∀ n ω, Dlow n ω ≤ Dmid n ω := fun n ω =>
    acrossDist_mono_outer hd0 (hc n ω) z hr.le (by linarith) hR2.le
  have hle2 : ∀ n ω, Dmid n ω ≤ Dup n ω := fun n ω =>
    acrossDist_le_lfppDistOn (hc n ω) hrR (fun i => by simp [hr.le])
      (add_smul_e₁_mem_lsph hd0 z hR.le).2 hjoin
  let qlow : ℕ → ℝ := fun n => LQGMetric.lowerQuantile (P.map (Dlow n)) (ENNReal.ofReal (1 / 2))
  let qmid : ℕ → ℝ := fun n => LQGMetric.lowerQuantile (P.map (Dmid n)) (ENNReal.ofReal (1 / 2))
  let qup : ℕ → ℝ := fun n => LQGMetric.lowerQuantile (P.map (Dup n)) (ENNReal.ofReal (1 / 2))
  have hqlow : ∀ n, 0 < qlow n := fun n =>
    lowerQuantile_map_pos (hmlow n).aemeasurable (ae_of_all _ (hposlow n)) hhalf0 hhalf1
  have hq1 : ∀ n, qlow n ≤ qmid n := fun n =>
    i03_lowerQuantile_mono (hmlow n) (hmmid n) (hle1 n) hhalf0 hhalf1
  have hq2 : ∀ n, qmid n ≤ qup n := fun n =>
    i03_lowerQuantile_mono (hmmid n) (hmup n) (hle2 n) hhalf0 hhalf1
  -- lower limit: the ratio-two annulus
  have hlow : Tendsto (fun n : ℕ => Real.log (qlow n) / Real.log 2 / n) atTop
      (𝓝 (-(1 - ξ * annularQ K ξ))) :=
    annulusQuantile_annularQ_limit hd K hξ hr z (q := 1 / 2) (by norm_num) (by norm_num) hY
  -- upper limit: E-22's sharp Lemma 2.7 for the segment geometry
  let G := i03SegmentFamily hd0 z hR
  obtain ⟨C, hC, hfam⟩ := e22_sharp_buffered_family (by omega : 2 ≤ d) G K.2 hξ
    hhalf0 hhalf1 (q := 2⁻¹) (by norm_num) (by norm_num)
  let ref : ℕ → ℝ := fun n => LQGMetric.lowerQuantile
    (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun x => Y n x ω)) 2⁻¹
  let e₀ := |Real.log (qup 0) - Real.log (ref 0)|
  have herr : ∀ n : ℕ, |Real.log (qup n) - Real.log (ref n)| ≤
      (C + e₀) * Real.sqrt ((n : ℝ) + 1) := by
    intro n
    have he₀ : 0 ≤ e₀ := abs_nonneg _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
      change e₀ ≤ _
      linarith
    · have ha1 : ((2 : ℝ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hn.ne')
      have h := hfam hW (by positivity) ha1 (hvers n) ()
      have hlog : Real.log (1 / ((2 : ℝ) ^ n)⁻¹) = n * Real.log 2 := by
        rw [one_div, inv_inv, Real.log_pow]
      rw [hlog] at h
      have hs : Real.sqrt (n * Real.log 2 + 1) ≤ Real.sqrt ((n : ℝ) + 1) := by
        apply Real.sqrt_le_sqrt
        have : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      change |Real.log (qup n) - Real.log (ref n)| ≤ _ at h
      calc |Real.log (qup n) - Real.log (ref n)| ≤ C * Real.sqrt (n * Real.log 2 + 1) := h
        _ ≤ C * Real.sqrt ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hs hC.le
        _ ≤ (C + e₀) * Real.sqrt ((n : ℝ) + 1) := by
            nlinarith [mul_nonneg he₀ (Real.sqrt_nonneg ((n : ℝ) + 1))]
  have hup : Tendsto (fun n : ℕ => Real.log (qup n) / Real.log 2 / n) atTop
      (𝓝 (-(1 - ξ * annularQ K ξ))) := by
    rw [← hγQ]
    exact normalized_limit_of_sqrt_log_error herr hγ
  -- the squeeze
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := Real.log_le_log (hqlow n) (hq1 n)
    change Real.log (qlow n) / Real.log 2 / n ≤ Real.log (qmid n) / Real.log 2 / n
    gcongr
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := Real.log_le_log ((hqlow n).trans_le (hq1 n)) (hq2 n)
    change Real.log (qmid n) / Real.log 2 / n ≤ Real.log (qup n) / Real.log 2 / n
    gcongr

/-- Derivation of `S04LargeRatioAnnulusInput` under the standing `0 < Q p`
from Proposition 6.2 and SV-04.12. -/
theorem i03_largeRatio_holds (p : Parameters) (hQ : 0 < Q p)
    (pointExponent : S06AnnularPointExponentInput p)
    (pointIdent : S04PointExponentIdentificationInput p) :
    S04LargeRatioAnnulusInput p := by
  intro K z r R hr hR2 Ω _ P W Y hY
  have hξ := p.ξ.2
  obtain ⟨γ, hγ⟩ := sharp_point_quantile_tendsto p.dimension K hξ
  have hγlim := (hγ (q := 1 / 2) (by norm_num) (by norm_num) hY).2
  have hid : (1 + γ) / p.ξ.1 = Q p := pointIdent K hY γ hγlim
  have hQa : annularQ K p.ξ.1 = (1 + γ) / p.ξ.1 := pointExponent K hY γ hγlim (hid ▸ hQ)
  refine i03_largeRatio_of_point_exponent p.dimension K hξ z hr hR2 hY hγlim ?_
  rw [hQa]
  field_simp
  ring

/-- Derivation of `S06AnnularQIdentificationInput` from Proposition 6.2 and
SV-04.12. -/
theorem i03_annularQIdentification_holds (p : Parameters)
    (pointExponent : S06AnnularPointExponentInput p)
    (pointIdent : S04PointExponentIdentificationInput p) :
    S06AnnularQIdentificationInput p := by
  intro K hQ
  have hξ := p.ξ.2
  obtain ⟨Ω, _, P, W, Y, hY⟩ := exists_dyadicRealization (by have := p.dimension; omega) K
  obtain ⟨γ, hγ⟩ := sharp_point_quantile_tendsto p.dimension K hξ
  have hγlim := (hγ (q := 1 / 2) (by norm_num) (by norm_num) hY).2
  have hid : (1 + γ) / p.ξ.1 = Q p := pointIdent K hY γ hγlim
  rw [pointExponent K hY γ hγlim (hid ▸ hQ), hid]

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i03_largeRatio_of_point_exponent
#print axioms PositiveQMetric.Interfaces.i03_largeRatio_holds
#print axioms PositiveQMetric.Interfaces.i03_annularQIdentification_holds
