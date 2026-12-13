import SmallParameterAllDim.F.SegPairing.Bump
import HigherDimLFPP.Field.LogEnergy

/-!
# F §2 (PG-SP): growth, coupling and transport bounds for the mollified segment laws

The analytic input of F's Lemma 2.1 (variance bounds of pairing differences from the log kernel (1.1)), as for
HigherDimLQGMetric's sphere laws (`Sphere/Law.lean`: `growthBound_sphLaw`, `coupledWithin_sphLaw`,
`exists_abs_logCov_sphLaw_le`), with the uniform measure on the segment in place of the uniform measure on the
sphere:

* `growthBound_segLaw`: `segLaw x y ε (B̄(c, s)) ≤ 2 min(1, s/|y - x|)` (HigherDimLFPP's `segMeasure_growthBound`
  after conditioning on `V`);
* `ae_segLaw_norm_le`: `segLaw x y ε` is carried by `B̄(0, |x| + |y - x| + |ε|)`;
* `coupledWithin_segLaw`: same `U, V`, displacement `≤ |x - x'| + |(y - x) - (y' - x')| + |ε - ε'|`;
* `exists_abs_logCov_segLaw_le`: `|logCov(μ_q, μ_q', μ_q, μ_q')| ≤ C u / min(r, r')` (`u` the coupling size,
  `r = |y - x|`, `r' = |y' - x'|`), from HigherDimLFPP's `transport_logCov_bound_of_support`;
* `exists_abs_logCov_segLaw_ref_le`: against the fixed reference law `ν = sphLaw 1 0 1`,
  `|logCov(μ_q, ν, μ_q, ν)| ≤ C (|x| + |y - x| + |ε| + 2) / min(r, 1)` (`d ≥ 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal unitInterval

namespace SmallParameterAllDim.F.SegPair

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open HigherDimLFPP.Upper (segMeasure)

variable {d : ℕ}

theorem volume_I_preimage_closedBall (x y v : Rd d) (ε : ℝ) (c : Rd d) (s : ℝ) :
    (volume : Measure I) {t | x + (t : ℝ) • (y - x) + ε • v ∈ closedBall c s} =
      segMeasure x y (closedBall (c - ε • v) s) := by
  rw [segMeasure_eq_map_I, Measure.map_apply (continuous_segPt x y).measurable
    measurableSet_closedBall]
  congr 1
  ext t
  simp only [mem_ofPred_eq, mem_preimage, mem_closedBall, dist_eq_norm]
  rw [show x + (t : ℝ) • (y - x) + ε • v - c = x + (t : ℝ) • (y - x) - (c - ε • v) by abel]

/-- **Growth bound** of `segLaw x y ε` at scale `|y - x|` (`x ≠ y`). -/
theorem growthBound_segLaw {x y : Rd d} (hxy : x ≠ y) (ε : ℝ) :
    HigherDimLFPP.GrowthBound (segLaw x y ε) 2 ‖y - x‖ := by
  intro c s hs
  have hm : 0 ≤ 2 * min 1 (s / ‖y - x‖) :=
    mul_nonneg zero_le_two (le_min zero_le_one (div_nonneg hs.le (norm_nonneg _)))
  have hb : ∀ v : Rd d, (volume : Measure I) {t | x + (t : ℝ) • (y - x) + ε • v ∈ closedBall c s} ≤
      ENNReal.ofReal (2 * min 1 (s / ‖y - x‖)) := by
    intro v
    rw [volume_I_preimage_closedBall, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (HigherDimLFPP.Upper.segMeasure_growthBound hxy _ s hs)
  have hle : segLaw x y ε (closedBall c s) ≤ ENNReal.ofReal (2 * min 1 (s / ‖y - x‖)) := by
    rw [segLaw_apply x y ε measurableSet_closedBall]
    calc _ ≤ ∫⁻ _v, ENNReal.ofReal (2 * min 1 (s / ‖y - x‖)) ∂(bumpLaw d) := lintegral_mono hb
      _ = ENNReal.ofReal (2 * min 1 (s / ‖y - x‖)) := by
          rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal hm hle

/-- Almost surely `‖V‖ ≤ 1` under `volume ⊗ bumpLaw d`. -/
theorem ae_prod_norm_le (d : ℕ) : ∀ᵐ p ∂((volume : Measure I).prod (bumpLaw d)), ‖p.2‖ ≤ 1 :=
  (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))
    (ν := bumpLaw d)).ae (ae_bumpLaw_norm_le (d := d))

theorem norm_segLawFun_le (t : I) {v : Rd d} (hv : ‖v‖ ≤ 1) (a b : Rd d) (ε : ℝ) :
    ‖a + (t : ℝ) • b + ε • v‖ ≤ ‖a‖ + ‖b‖ + |ε| := by
  calc ‖a + (t : ℝ) • b + ε • v‖ ≤ ‖a‖ + ‖(t : ℝ) • b‖ + ‖ε • v‖ := norm_add₃_le
    _ ≤ ‖a‖ + ‖b‖ + |ε| := by
        have h1 := norm_smul_I_le t b
        rw [norm_smul ε v, Real.norm_eq_abs]
        have : |ε| * ‖v‖ ≤ |ε| := mul_le_of_le_one_right (abs_nonneg _) hv
        linarith

/-- `segLaw x y ε` is carried by `B̄(0, |x| + |y - x| + |ε|)`. -/
theorem ae_segLaw_norm_le (x y : Rd d) (ε : ℝ) :
    ∀ᵐ z ∂(segLaw x y ε), ‖z‖ ≤ ‖x‖ + ‖y - x‖ + |ε| := by
  unfold segLaw
  rw [ae_map_iff (measurable_segLawFun x y ε).aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  filter_upwards [ae_prod_norm_le d] with p hp
  exact norm_segLawFun_le p.1 hp x (y - x) ε

/-- The coupling size of two segment laws. -/
def segCpl (x y : Rd d) (ε : ℝ) (x' y' : Rd d) (ε' : ℝ) : ℝ :=
  ‖x - x'‖ + ‖(y - x) - (y' - x')‖ + |ε - ε'|

theorem segCpl_nonneg (x y : Rd d) (ε : ℝ) (x' y' : Rd d) (ε' : ℝ) :
    0 ≤ segCpl x y ε x' y' ε' := by unfold segCpl; positivity

/-- **Coupling**: `segLaw x y ε` and `segLaw x' y' ε'` are coupled within `segCpl` (same `U, V`). -/
theorem coupledWithin_segLaw (x y : Rd d) (ε : ℝ) (x' y' : Rd d) (ε' : ℝ) :
    HigherDimLFPP.CoupledWithin (segLaw x y ε) (segLaw x' y' ε') (segCpl x y ε x' y' ε') := by
  set F : I × Rd d → Rd d × Rd d := fun p =>
    (x + (p.1 : ℝ) • (y - x) + ε • p.2, x' + (p.1 : ℝ) • (y' - x') + ε' • p.2) with hF
  have hFm : Measurable F := (measurable_segLawFun x y ε).prodMk (measurable_segLawFun x' y' ε')
  refine ⟨((volume : Measure I).prod (bumpLaw d)).map F, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hFm]; rfl
  · rw [Measure.map_map measurable_snd hFm]; rfl
  · rw [ae_map_iff hFm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
    filter_upwards [ae_prod_norm_le d] with p hp
    simp only [hF]
    have e : x + (p.1 : ℝ) • (y - x) + ε • p.2 - (x' + (p.1 : ℝ) • (y' - x') + ε' • p.2) =
        (x - x') + (p.1 : ℝ) • ((y - x) - (y' - x')) + (ε - ε') • p.2 := by
      rw [smul_sub (p.1 : ℝ) (y - x), sub_smul]; abel
    rw [e]
    exact norm_segLawFun_le p.1 hp _ _ _

/-- Two probability measures carried by `B̄(0, A)` and `B̄(0, B)` are coupled within `A + B`. -/
theorem coupledWithin_of_support {μ ν : Measure (Rd d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A B : ℝ} (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ A) (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ B) :
    HigherDimLFPP.CoupledWithin μ ν (A + B) := by
  refine ⟨μ.prod ν, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hμ,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hν] with q h1 h2
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- `|r - r'| ≤ segCpl` for the lengths `r = |y - x|`, `r' = |y' - x'|`. -/
theorem abs_norm_sub_norm_le_segCpl (x y : Rd d) (ε : ℝ) (x' y' : Rd d) (ε' : ℝ) :
    |‖y - x‖ - ‖y' - x'‖| ≤ segCpl x y ε x' y' ε' := by
  unfold segCpl
  have := abs_norm_sub_norm_le (y - x) (y' - x')
  have h1 : 0 ≤ ‖x - x'‖ := norm_nonneg _
  have h2 : 0 ≤ |ε - ε'| := abs_nonneg _
  linarith

/-- **The transport bound for two mollified segment laws**: there is `C = C(d)` with
`|logCov(μ_q, μ_q', μ_q, μ_q')| ≤ C u / min(r, r')`, `u = segCpl`, `r = |y - x| > 0`, `r' = |y' - x'| > 0`. -/
theorem exists_abs_logCov_segLaw_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Rd d) (ε : ℝ) (x' y' : Rd d) (ε' : ℝ), x ≠ y → x' ≠ y' →
      |HigherDimLFPP.logCov (segLaw x y ε) (segLaw x' y' ε') (segLaw x y ε) (segLaw x' y' ε')| ≤
        C * segCpl x y ε x' y' ε' / min ‖y - x‖ ‖y' - x'‖ := by
  obtain ⟨C, hC0, hC⟩ := HigherDimLFPP.transport_logCov_bound_of_support d 2
  refine ⟨C, hC0, fun x y ε x' y' ε' hxy hxy' => ?_⟩
  have hr : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
  have hr' : 0 < ‖y' - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy'))
  set m := min ‖y - x‖ ‖y' - x'‖ with hm
  have hm0 : 0 < m := lt_min hr hr'
  set u := segCpl x y ε x' y' ε' with hu
  have hu0 : 0 ≤ u := segCpl_nonneg _ _ _ _ _ _
  set D := (‖x‖ + ‖y - x‖ + |ε|) + (‖x'‖ + ‖y' - x'‖ + |ε'|) with hD
  have hs : ∀ (a b : Rd d) (e : ℝ), ‖a‖ + ‖b - a‖ + |e| ≤ D → ∀ᵐ z ∂(segLaw a b e), ‖z‖ ≤ D :=
    fun a b e hle => by
      filter_upwards [ae_segLaw_norm_le a b e] with z hz
      exact hz.trans hle
  have n1 : 0 ≤ ‖x‖ + ‖y - x‖ + |ε| := by positivity
  have n2 : 0 ≤ ‖x'‖ + ‖y' - x'‖ + |ε'| := by positivity
  have g1 := growthBound_mono_scale (growthBound_segLaw hxy ε) zero_le_two hm0 (min_le_left _ _)
  have g2 := growthBound_mono_scale (growthBound_segLaw hxy' ε') zero_le_two hm0 (min_le_right _ _)
  have hb := hC _ _ _ _ m m u u D hm0 hm0 hu0 hu0 g1 g2 g1 g2
    (coupledWithin_segLaw _ _ _ _ _ _) (coupledWithin_segLaw _ _ _ _ _ _)
    (hs _ _ _ (by linarith)) (hs _ _ _ (by linarith)) (hs _ _ _ (by linarith))
    (hs _ _ _ (by linarith))
  rwa [Real.sqrt_mul_self hu0] at hb

theorem growthBound_mono_const' {μ : Measure (Rd d)} {B B' R : ℝ}
    (h : HigherDimLFPP.GrowthBound μ B R) (hBB : B ≤ B') (hR : 0 < R) :
    HigherDimLFPP.GrowthBound μ B' R := by
  intro z t ht
  exact (h z t ht).trans (mul_le_mul_of_nonneg_right hBB
    (le_min zero_le_one (div_nonneg ht.le hR.le)))

/-- The reference law `ν = sphLaw 1 0 1` (density `sphMol 1 0 1`). -/
abbrev refLaw (d : ℕ) : Measure (Rd d) := sphLaw 1 (0 : Rd d) 1

/-- **The transport bound against the reference law** (`d ≥ 2`): there is `C = C(d)` with
`|logCov(μ_q, ν, μ_q, ν)| ≤ C (|x| + |y - x| + |ε| + 2) / min(r, 1)` for `x ≠ y`. -/
theorem exists_abs_logCov_segLaw_ref_le (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Rd d) (ε : ℝ), x ≠ y →
      |HigherDimLFPP.logCov (segLaw x y ε) (refLaw d) (segLaw x y ε) (refLaw d)| ≤
        C * (‖x‖ + ‖y - x‖ + |ε| + 2) / min ‖y - x‖ 1 := by
  obtain ⟨C, hC0, hC⟩ := HigherDimLFPP.transport_logCov_bound_of_support d (2 ^ d)
  refine ⟨C, hC0, fun x y ε hxy => ?_⟩
  have := isProbabilityMeasure_sphLaw (show 1 ≤ d by omega) 1 (0 : Rd d) 1
  have hr : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
  set m := min ‖y - x‖ 1 with hm
  have hm0 : 0 < m := lt_min hr one_pos
  set u := ‖x‖ + ‖y - x‖ + |ε| + 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have h2d : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := pow_le_pow_right₀ one_le_two (by omega)
  have g1 : HigherDimLFPP.GrowthBound (segLaw x y ε) (2 ^ d) m :=
    growthBound_mono_scale (growthBound_mono_const' (growthBound_segLaw hxy ε) h2d hr)
      (by positivity) hm0 (min_le_left _ _)
  have g2 : HigherDimLFPP.GrowthBound (refLaw d) (2 ^ d) m :=
    growthBound_mono_scale (growthBound_sphLaw hd one_pos 0 1) (by positivity) hm0
      (min_le_right _ _)
  have sν : ∀ᵐ z ∂(refLaw d), ‖z‖ ≤ 2 := by
    filter_upwards [ae_sphLaw_norm_le 1 (0 : Rd d) 1] with z hz
    simp only [norm_zero, abs_one, zero_add] at hz
    linarith
  have sμ := ae_segLaw_norm_le x y ε
  have cpl : HigherDimLFPP.CoupledWithin (segLaw x y ε) (refLaw d) u := by
    have := coupledWithin_of_support sμ sν
    simpa [hu, add_assoc] using this
  have sμ' : ∀ᵐ z ∂(segLaw x y ε), ‖z‖ ≤ u := by
    filter_upwards [sμ] with z hz; linarith
  have sν' : ∀ᵐ z ∂(refLaw d), ‖z‖ ≤ u := by
    filter_upwards [sν] with z hz
    have : 0 ≤ ‖x‖ + ‖y - x‖ + |ε| := by positivity
    linarith
  have hb := hC _ _ _ _ m m u u u hm0 hm0 hu0 hu0 g1 g2 g1 g2 cpl cpl sμ' sν' sμ' sν'
  rwa [Real.sqrt_mul_self hu0] at hb

end SmallParameterAllDim.F.SegPair
