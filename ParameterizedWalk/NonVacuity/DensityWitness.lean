import ParameterizedWalk.NonVacuity.DensityPCAF
import ParameterizedWalk.NonVacuity.Hypotheses

/-!
# Non-vacuity: the hypothesis sets of the frozen statements hold for a measure that is no multiple of Lebesgue measure

For every `d ≥ 2`: `U` the unit ball, `D` the ball of radius `2`, `G` the finite cube grids of `D`, and `μ = b · λ|_D` with
`b(x) = 1 + ‖x‖` (`radialDensity`), a continuous positive non-constant density, and its explicit PCAF `densityPCAF D b`
(`ParameterizedWalk/NonVacuity/DensityPCAF.lean`). The `*_applies` theorems apply each frozen statement that allows a
general `μ` (Theorems 1.8, 1.13, 1.14) to these witnesses: since the applications typecheck, no hypothesis is contradictory
for this `μ`. They are not results about the walks: they assume the statement.

`hasBoundedDensity_densityMeasure` and `hasBoundedSignedDensity_densityMeasure` place every density measure in the branches
(1), (2) of Theorem 1.13 and (1) of Theorem 1.14.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-- The bounded density `b` extended by `0` outside `D`, as a real function. -/
noncomputable def realDensity (D : Set (Euc d)) (b : Euc d → ℝ≥0) : Euc d → ℝ :=
  D.indicator fun x => (b x : ℝ)

/-- A bounded density has `HasBoundedDensity` (Theorems 1.13(1),(2), 1.14(1)). -/
theorem hasBoundedDensity_densityMeasure {D : Set (Euc d)} (hD : IsOpen D) {b : Euc d → ℝ≥0} (hb : Measurable b)
    {C : ℝ≥0} (hC : ∀ x ∈ D, b x ≤ C) : HasBoundedDensity D (densityMeasure D b) := by
  refine ⟨realDensity D b, hb.coe_nnreal_real.indicator hD.measurableSet, fun x => ?_, ⟨C, fun x => ?_⟩, ?_⟩
  · exact indicator_nonneg (fun _ _ => NNReal.coe_nonneg _) x
  · by_cases hx : x ∈ D
    · simpa [realDensity, hx] using hC x hx
    · simp [realDensity, hx]
  · refine withDensity_congr_ae ((ae_restrict_iff' hD.measurableSet).mpr (Eventually.of_forall fun x hx => ?_))
    simp [realDensity, hx]

/-- `ν₁ = b · λ|_D`, `ν₂ = 0` has a bounded signed density (Theorem 1.13(1),(2)). -/
theorem hasBoundedSignedDensity_densityMeasure {D : Set (Euc d)} (hD : IsOpen D) {b : Euc d → ℝ≥0}
    (hb : Measurable b) {C : ℝ≥0} (hC : ∀ x ∈ D, b x ≤ C) : HasBoundedSignedDensity D (densityMeasure D b) 0 := by
  refine ⟨realDensity D b, hb.coe_nnreal_real.indicator hD.measurableSet, ⟨C, fun x => ?_⟩, fun s hs _ => ?_⟩
  · by_cases hx : x ∈ D
    · simpa [realDensity, hx] using hC x hx
    · simp [realDensity, hx]
  · have hm : MeasurableSet (s ∩ D) := hs.inter hD.measurableSet
    have h1 : ∫ x in s ∩ D, realDensity D b x = ∫ x in s ∩ D, ((b x : ℝ≥0∞)).toReal :=
      setIntegral_congr_fun hm fun x hx => by simp [realDensity, hx.2]
    rw [h1, integral_toReal hb.coe_nnreal_ennreal.aemeasurable (Eventually.of_forall fun _ => ENNReal.coe_lt_top),
      densityMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]
    simp

/-- `b(x) = 1 + ‖x‖`. -/
noncomputable def radialDensity (x : Euc d) : ℝ≥0 := 1 + ‖x‖₊

lemma coe_radialDensity (x : Euc d) : (radialDensity x : ℝ) = 1 + ‖x‖ := by
  simp [radialDensity]

lemma continuous_radialDensity : Continuous (radialDensity (d := d)) :=
  continuous_const.add continuous_nnnorm

lemma radialDensity_pos (x : Euc d) : 0 < radialDensity x :=
  add_pos_of_pos_of_nonneg one_pos zero_le

lemma radialDensity_le_of_mem_ball {x : Euc d} {r : ℝ≥0} (hx : x ∈ Metric.ball (0 : Euc d) r) :
    radialDensity x ≤ 1 + r := by
  rw [← NNReal.coe_le_coe, coe_radialDensity]
  push_cast
  have := mem_ball_zero_iff.mp hx
  linarith

/-- The density measure of `b(x) = 1 + ‖x‖` on the ball of radius `2` is no multiple of Lebesgue measure. -/
theorem radialDensityMeasure_ne_smul_volume (hd : 1 ≤ d) (k : ℝ≥0∞) :
    densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity ≠ k • volume.restrict (Metric.ball (0 : Euc d) 2) := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  set p : Euc d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) with hp
  have hpn : ‖p‖ = 1 := by simp [hp]
  refine densityMeasure_ne_smul_volume (E₁ := Metric.ball 0 (1 / 4)) (E₂ := Metric.ball p (1 / 4))
    (a₁ := 5 / 4) (a₂ := 7 / 4) measurableSet_ball measurableSet_ball ?_ ?_
    (Metric.measure_ball_pos volume _ h4).ne' measure_ball_lt_top.ne
    (Metric.measure_ball_pos volume _ h4).ne' measure_ball_lt_top.ne ?_ ?_ ?_ k
  · exact Metric.ball_subset_ball (by norm_num)
  · intro x hx
    have h1 := mem_ball_iff_norm.mp hx
    have h2 : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by simpa using norm_add_le (x - p) p
    exact mem_ball_zero_iff.mpr (by linarith)
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · intro x hx
    have h1 := mem_ball_zero_iff.mp hx
    rw [← NNReal.coe_le_coe, coe_radialDensity]
    push_cast
    linarith
  · intro x hx
    have h1 := mem_ball_iff_norm.mp hx
    have h2 : ‖p‖ ≤ ‖p - x‖ + ‖x‖ := by simpa using norm_add_le (p - x) x
    rw [norm_sub_rev] at h2
    rw [← NNReal.coe_le_coe, coe_radialDensity]
    push_cast
    linarith

/-- `b ≤ 3` on the ball of radius `2`. -/
lemma radialDensity_le_three (x : Euc d) (hx : x ∈ Metric.ball (0 : Euc d) 2) : radialDensity x ≤ 3 := by
  have h1 := mem_ball_zero_iff.mp hx
  rw [← NNReal.coe_le_coe, coe_radialDensity]
  push_cast
  linarith

/-- `b · λ|_D` for `b = 1 + ‖x‖` is admissible, with PCAF `densityPCAF`. -/
theorem radialDensityMeasure_properties :
    IsAdmissible (Metric.ball (0 : Euc d) 2) (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity) ∧
    IsRevuzPCAF (Metric.ball (0 : Euc d) 2) (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity)
      (densityPCAF (Metric.ball (0 : Euc d) 2) radialDensity) ∧
    HasFullSupport (Metric.ball (0 : Euc d) 2) (densityPCAF (Metric.ball (0 : Euc d) 2) radialDensity) :=
  ⟨isAdmissible_densityMeasure Metric.isOpen_ball continuous_radialDensity.measurable
      (fun x _ => radialDensity_pos x) radialDensity_le_three,
    isRevuzPCAF_densityPCAF Metric.isOpen_ball continuous_radialDensity.measurable radialDensity_le_three,
    hasFullSupport_densityPCAF Metric.isOpen_ball continuous_radialDensity.measurable
      (fun x _ => radialDensity_pos x) radialDensity_le_three⟩

/-- **All hypotheses of Theorem 1.8, case (3), for a measure that is no multiple of Lebesgue measure**: the balls, the
finite cube grids (with the shape condition), and `μ = (1 + ‖x‖) · λ|_D` with its PCAF. -/
theorem exists_density_walk_witness (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (s : (n : ℕ) → Euc d →
        closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      StandingDomains d (Metric.ball (0 : Euc d) 1) (Metric.ball (0 : Euc d) 2) ∧
      IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2) ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      IsStartSelection G (Metric.ball (0 : Euc d) 1) s ∧
      IsAdmissible (Metric.ball (0 : Euc d) 2) (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity) ∧
      IsRevuzPCAF (Metric.ball (0 : Euc d) 2) (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity)
        (densityPCAF (Metric.ball (0 : Euc d) 2) radialDensity) ∧
      HasFullSupport (Metric.ball (0 : Euc d) 2) (densityPCAF (Metric.ball (0 : Euc d) 2) radialDensity) ∧
      ∀ k : ℝ≥0∞, densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity ≠
        k • volume.restrict (Metric.ball (0 : Euc d) 2) := by
  obtain ⟨G, s, hG, hfin, hshape, -, -, hs⟩ := exists_walk_witness (d := d) hd
  obtain ⟨hadm, hA, hF⟩ := radialDensityMeasure_properties (d := d)
  exact ⟨G, s, standingDomains_ball hd, hG, hfin, hshape, hs, hadm, hA, hF,
    radialDensityMeasure_ne_smul_volume (by omega)⟩

/-- **Theorem 1.8 applies** in its case (3) to a measure that is no multiple of Lebesgue measure. -/
theorem theorem18_density_applies (hd : 2 ≤ d) (h : Theorem18Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (Metric.ball (0 : Euc d) 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      UniformWalkConvergence G hG.locallyFinite (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity)
        (Metric.ball (0 : Euc d) 1) (Metric.ball (0 : Euc d) 2)
        (densityPCAF (Metric.ball (0 : Euc d) 2) radialDensity) s := by
  obtain ⟨G, s, hS, hG, hfin, hshape, hs, hadm, hA, hF, -⟩ := exists_density_walk_witness (d := d) hd
  exact ⟨G, hG, s, h d _ _ hS _ hadm G hG hfin (Or.inr (Or.inr hshape)) s hs _ hA hF⟩

/-- The decay condition with `δ = 1/2` for the radial density (Theorems 1.13, 1.14 need `δ > 0`). -/
lemma radialDensity_decay :
    ∃ C, DecayCondition (Metric.ball (0 : Euc d) 2) (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity)
      (1 / 2) C :=
  ⟨_, (decayCondition_densityMeasure Metric.isOpen_ball radialDensity_le_three).mono_delta
    (by norm_num) (by norm_num)⟩

/-- **Theorem 1.13 applies** in its shape case: `-Δ1 + 1·μ = μ` on the cube grids, with `μ = (1 + ‖x‖) · λ|_D`. -/
theorem theorem113_density_applies (hd : 2 ≤ d) (h : Theorem113Statement) :
    ∃ G : ℕ → OrthogonalTiling d, ∀ᶠ n in atTop, ∃ u,
      SolvesDiscretePDE (G n) (Metric.ball (0 : Euc d) 1)
        (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity)
        (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity) 0 (fun _ => 1) u := by
  obtain ⟨G, -, hS, hG, hfin, hshape, -⟩ := exists_density_walk_witness (d := d) hd
  obtain ⟨C, hdec⟩ := radialDensity_decay (d := d)
  have hzero := densityMeasure_compl (d := d) (D := Metric.ball 0 2) Metric.isOpen_ball radialDensity
  refine ⟨G, (h d _ _ hS G hG hfin _ _ 0 (1 / 2) C (by norm_num) hzero hzero (by simp) hdec hdec
    (decayCondition_zero _ (by norm_num) (by norm_num) hdec.2.2.1) (fun _ => 1)
    (isC1HolderOn_const _ _ _) ?_ (Or.inr (Or.inr hshape))).1⟩
  intro φ _ _ _
  simp [gradient_const']

/-- **Theorem 1.14 applies** in its shape case: `-Δ0 + 0·μ = 0` on the cube grids, with `μ = (1 + ‖x‖) · λ|_D`. -/
theorem theorem114_density_applies (hd : 2 ≤ d) (h : Theorem114Statement) :
    ∃ G : ℕ → OrthogonalTiling d, ∀ᶠ n in atTop, ∃ u,
      IsDiscreteEnergyMinimizer (G n) (Metric.ball (0 : Euc d) 1)
        (densityMeasure (Metric.ball (0 : Euc d) 2) radialDensity) (fun _ => 0) u := by
  obtain ⟨G, -, hS, hG, -, hshape, -⟩ := exists_density_walk_witness (d := d) hd
  obtain ⟨C, hdec⟩ := radialDensity_decay (d := d)
  have hzero := densityMeasure_compl (d := d) (D := Metric.ball 0 2) Metric.isOpen_ball radialDensity
  refine ⟨G, (h d _ _ hS G hG _ (1 / 2) C (by norm_num) hzero hdec (fun _ => 0)
    (isC1HolderOn_const _ _ _) ?_ (Or.inr hshape)).1⟩
  intro φ _ _ _
  simp [gradient_const']

end ParameterizedWalk
