import GMCTilings.Cone.LevelAverage

/-!
# Faithfulness: any first-passage limit is `P^rec` (Lemma T2C.5, ruling G10)

Forms proved here. `eq_palmLaw_of_tendsto_real`: convergence of `Q_y(B)` on a π-system generating the Borel sets.
`eq_palmLaw_of_isFirstPassageLimit`: the total-variation form on `[T, ∞)` of [1, Thm C], [2, Thm B] (`IsFirstPassageLimit`). The weak form (2C.b),
T2C.5 as stated, is in `GMCTilings/Cone/FaithfulWeak.lean`. The tools are the Cesàro mean of a convergent bounded function and (2.c).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

/-- Cesàro means over `(0, N]` of a bounded measurable function that converges at infinity converge to the same limit. -/
theorem tendsto_cesaro_of_tendsto {g : ℝ → ℝ} {L C : ℝ} (hgm : Measurable g) (hgb : ∀ y, |g y| ≤ C)
    (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun N : ℝ => N⁻¹ * ∫ y in Ioc 0 N, g y) atTop (𝓝 L) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgb 0)
  have hLC : |L| ≤ C := le_of_tendsto hg.abs (Eventually.of_forall hgb)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ y in atTop, dist (g y) L < ε / 2 := (Metric.tendsto_nhds.1 hg) _ (by positivity)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 h1
  set Y' := max Y 0 with hY'
  have hY'0 : 0 ≤ Y' := le_max_right _ _
  have hbdd : ∀ y, ‖g y - L‖ ≤ 2 * C := fun y => by
    have := abs_sub (g y) L
    rw [Real.norm_eq_abs]
    linarith [hgb y]
  have hmh : Measurable fun y => g y - L := hgm.sub_const L
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun y => g y - L) volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := 2 * C) (by simp) hmh.aestronglyMeasurable
      (Eventually.of_forall hbdd)
  have hbound : ∀ᶠ N : ℝ in atTop, (2 * C * Y') * N⁻¹ < ε / 2 := by
    have : Tendsto (fun N : ℝ => (2 * C * Y') * N⁻¹) atTop (𝓝 ((2 * C * Y') * 0)) :=
      tendsto_inv_atTop_zero.const_mul _
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hbound, eventually_gt_atTop Y', eventually_gt_atTop (0 : ℝ)] with N hNb hNY hN0
  have hval : N⁻¹ * (∫ y in Ioc 0 N, g y) - L = N⁻¹ * ∫ y in (0 : ℝ)..N, (g y - L) := by
    have hig : IntervalIntegrable g volume 0 N := by
      have := (hii 0 N).add (intervalIntegrable_const (c := L))
      simpa using this
    rw [intervalIntegral.integral_sub hig intervalIntegrable_const,
      intervalIntegral.integral_of_le hN0.le]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have h2 : ‖∫ y in (0 : ℝ)..Y', (g y - L)‖ ≤ 2 * C * Y' := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Y')
      (f := fun y => g y - L) (C := 2 * C) (fun y _ => hbdd y)
    simpa [abs_of_nonneg hY'0] using this
  have h3 : ‖∫ y in Y'..N, (g y - L)‖ ≤ ε / 2 * N := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y') (b := N)
      (f := fun y => g y - L) (C := ε / 2) (fun y hy => by
        rw [uIoc_of_le hNY.le] at hy
        have hyY : Y ≤ y := (le_max_left _ _).trans hy.1.le
        have h := hY y hyY
        rw [Real.dist_eq] at h
        rw [Real.norm_eq_abs]
        exact h.le)
    rw [abs_of_pos (sub_pos.2 hNY)] at this
    have hp : ε / 2 * (N - Y') ≤ ε / 2 * N := by
      have : 0 ≤ ε / 2 * Y' := by positivity
      nlinarith
    exact this.trans hp
  rw [Real.dist_eq, hval, abs_mul, abs_of_pos (inv_pos.2 hN0)]
  have hsum : |∫ y in (0 : ℝ)..N, (g y - L)| ≤ 2 * C * Y' + ε / 2 * N := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 Y') (hii Y' N)]
    exact (abs_add_le _ _).trans (add_le_add h2 h3)
  have hNinv : 0 < N⁻¹ := inv_pos.2 hN0
  calc N⁻¹ * |∫ y in (0 : ℝ)..N, (g y - L)| ≤ N⁻¹ * (2 * C * Y' + ε / 2 * N) :=
        mul_le_mul_of_nonneg_left hsum hNinv.le
    _ = (2 * C * Y') * N⁻¹ + ε / 2 := by field_simp
    _ < ε := by linarith

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

theorem aemeasurable_recenter (hP : RecordLaw P κ) (y : ℝ) : AEMeasurable (recenter κ y) P := by
  refine ⟨fun S => recenterM κ (y, S), (measurable_recenterM hP.pos).comp measurable_prodMk_left, ?_⟩
  filter_upwards [hP.sublinear] with S hS
  exact (recenterM_of_sublinear hS).symm

theorem isProbabilityMeasure_levelLaw (hP : RecordLaw P κ) (y : ℝ) : IsProbabilityMeasure (levelLaw P κ y) := by
  have := hP.prob
  exact (Measure.isProbabilityMeasure_map_iff (hP.aemeasurable_recenter y)).2 inferInstance

/-- The real form of `levelAvg` at `a = 0`. -/
theorem levelAvg_real (hP : RecordLaw P κ) {N : ℝ} (hN : 0 < N) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    (levelAvg P κ 0 N).real B = N⁻¹ * ∫ y in Ioc 0 N, (levelLaw P κ y).real B := by
  have := hP.prob
  have hprob := hP.isProbabilityMeasure_levelLaw
  have hm : Measurable fun y => levelLaw P κ y B :=
    (Measure.measurable_coe hB).comp (measurable_levelLaw hP.pos hP.sublinear)
  rw [levelAvg, measureReal_def, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply hB (measurable_levelLaw hP.pos hP.sublinear).aemeasurable, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hN.le, zero_add]
  congr 1
  rw [← integral_toReal hm.aemeasurable (Eventually.of_forall fun y => measure_lt_top _ _)]
  rfl

/-- **Faithfulness, set form.** If `Q_y(B)` converges to `Q(B)` on a π-system generating the Borel sets, then `Q = P^rec`. -/
theorem eq_palmLaw_of_tendsto_real (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS)
    {Q : Measure C(ℝ, ℝ)} [IsProbabilityMeasure Q] {𝓒 : Set (Set C(ℝ, ℝ))} (hpi : IsPiSystem 𝓒)
    (hgen : (inferInstance : MeasurableSpace C(ℝ, ℝ)) = MeasurableSpace.generateFrom 𝓒)
    (hmeas : ∀ B ∈ 𝓒, MeasurableSet B)
    (hlim : ∀ B ∈ 𝓒, Tendsto (fun y => (levelLaw P κ y).real B) atTop (𝓝 (Q.real B))) : Q = palmLaw P κ := by
  have := hP.prob
  have hprob := hP.isProbabilityMeasure_palmLaw
  have hprobL := hP.isProbabilityMeasure_levelLaw
  have hκ := hP.pos
  refine ext_of_generate_finite 𝓒 hgen hpi (fun B hB => ?_) (by simp)
  have hmB := hmeas B hB
  -- the Cesàro limit
  have hgm : Measurable fun y => (levelLaw P κ y).real B := by
    have hm : Measurable fun y => levelLaw P κ y B :=
      (Measure.measurable_coe hmB).comp (measurable_levelLaw hκ hP.sublinear)
    exact hm.ennreal_toReal
  have hgb : ∀ y, |(levelLaw P κ y).real B| ≤ 1 := fun y => by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h1 := tendsto_cesaro_of_tendsto hgm hgb (hlim B hB)
  -- (2.c)
  have h2 : Tendsto (fun N : ℝ => (levelAvg P κ 0 N).real B) atTop (𝓝 ((palmLaw P κ).real B)) := by
    set c₀ := 2 * ∫ S, drawdown κ S 0 ∂P + cS with hc₀
    have hb := tendsto_levelBound (|(0 : ℝ)| + c₀) hκ
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [Real.dist_eq]
    exact hP.abs_levelAvg_sub_palmLaw_le hc 0 hN hmB
  have h3 : Tendsto (fun N : ℝ => N⁻¹ * ∫ y in Ioc 0 N, (levelLaw P κ y).real B) atTop (𝓝 ((palmLaw P κ).real B)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact hP.levelAvg_real hN hmB
  have heq := tendsto_nhds_unique h1 h3
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 heq

end RecordLaw

/-! ### The total-variation form -/

/-- The σ-algebra of the path seen on `[T, ∞)`, as in `tvOn`. -/
abbrev tailSigma (T : ℝ) : MeasurableSpace C(ℝ, ℝ) :=
  MeasurableSpace.comap (fun (S : C(ℝ, ℝ)) (t : Set.Ici T) => S t) MeasurableSpace.pi

theorem tailSigma_le_borel (T : ℝ) : tailSigma T ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) := by
  apply Measurable.comap_le
  exact measurable_pi_iff.2 fun t => measurable_eval_real _

theorem measurable_eval_tailSigma {T t : ℝ} (ht : T ≤ t) : Measurable[tailSigma T] fun S : C(ℝ, ℝ) => S t :=
  fun s hs => ⟨(fun f : Set.Ici T → ℝ => f ⟨t, ht⟩) ⁻¹' s, measurable_pi_apply _ hs, rfl⟩

theorem tailSigma_anti {T T' : ℝ} (h : T ≤ T') : tailSigma T' ≤ tailSigma T := by
  rintro s ⟨s', hs', rfl⟩
  have hres : Measurable fun (f : Set.Ici T → ℝ) (t : Set.Ici T') => f ⟨t, h.trans t.2⟩ :=
    measurable_pi_iff.2 fun t => measurable_pi_apply _
  exact ⟨_, hres hs', rfl⟩

/-- The π-system of the tail events `σ(ω(t), t ≥ -k)`. -/
def tailEvents : Set (Set C(ℝ, ℝ)) := ⋃ k : ℕ, {B | MeasurableSet[tailSigma (-(k : ℝ))] B}

theorem isPiSystem_tailEvents : IsPiSystem tailEvents := by
  rintro s hs t ht -
  obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hs
  obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 ht
  have h1 : -(((max k₁ k₂ : ℕ) : ℝ)) ≤ -(k₁ : ℝ) := by
    have : (k₁ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    linarith
  have h2 : -(((max k₁ k₂ : ℕ) : ℝ)) ≤ -(k₂ : ℝ) := by
    have : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  exact mem_iUnion.2 ⟨max k₁ k₂, MeasurableSet.inter (tailSigma_anti h1 _ hk₁) (tailSigma_anti h2 _ hk₂)⟩

theorem generateFrom_tailEvents : (inferInstance : MeasurableSpace C(ℝ, ℝ)) = MeasurableSpace.generateFrom tailEvents := by
  apply le_antisymm
  · show borel C(ℝ, ℝ) ≤ _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    refine iSup_le fun x => ?_
    rw [← measurable_iff_comap_le]
    obtain ⟨k, hk⟩ := exists_nat_ge (-x)
    intro B hB
    apply MeasurableSpace.measurableSet_generateFrom
    refine mem_iUnion.2 ⟨k, ?_⟩
    exact measurable_eval_tailSigma (by linarith) (by rwa [← (BorelSpace.measurable_eq (α := ℝ))] at hB)
  · refine MeasurableSpace.generateFrom_le fun B hB => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hB
    exact tailSigma_le_borel _ _ hk

theorem measurableSet_of_mem_tailEvents {B : Set C(ℝ, ℝ)} (hB : B ∈ tailEvents) : MeasurableSet B := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hB
  exact tailSigma_le_borel _ _ hk

/-- Each event of the tail σ-algebra is seen by `tvOn`. -/
theorem abs_real_sub_le_tvOn {μ ν : Measure C(ℝ, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : ℝ}
    {B : Set C(ℝ, ℝ)} (hB : MeasurableSet[tailSigma T] B) : |μ.real B - ν.real B| ≤ tvOn T μ ν := by
  have hbd : ∀ A : Set C(ℝ, ℝ), ‖μ.real A - ν.real A‖ ≤ 1 := fun A => by
    rw [Real.norm_eq_abs, abs_le]
    have h1 : μ.real A ≤ 1 := measureReal_le_one
    have h2 : ν.real A ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ μ.real A := measureReal_nonneg
    have h4 : 0 ≤ ν.real A := measureReal_nonneg
    constructor <;> linarith
  have hb1 : BddAbove (range fun A : Set C(ℝ, ℝ) =>
      ⨆ _ : MeasurableSet[tailSigma T] A, ‖μ.real A - ν.real A‖) := ⟨1, by
    rintro _ ⟨A, rfl⟩
    exact Real.iSup_le (fun _ => hbd A) zero_le_one⟩
  have hb2 : BddAbove (range fun _ : MeasurableSet[tailSigma T] B => ‖μ.real B - ν.real B‖) := ⟨1, by
    rintro _ ⟨_, rfl⟩
    exact hbd B⟩
  calc |μ.real B - ν.real B| = ‖μ.real B - ν.real B‖ := (Real.norm_eq_abs _).symm
    _ ≤ ⨆ _ : MeasurableSet[tailSigma T] B, ‖μ.real B - ν.real B‖ := le_ciSup hb2 hB
    _ ≤ tvOn T μ ν := le_ciSup hb1 B

namespace RecordLaw

variable {P : Measure C(ℝ, ℝ)} {κ : ℝ}

/-- **Faithfulness (ruling G10), total-variation form.** If the first-passage laws converge in total variation on every `[T, ∞)` to `Q`, then
`Q = P^rec`. -/
theorem eq_palmLaw_of_tvOn (hP : RecordLaw P κ) {cS : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂P ≤ √T + cS)
    {Q : Measure C(ℝ, ℝ)} [IsProbabilityMeasure Q]
    (hQ : ∀ T : ℝ, Tendsto (fun y => tvOn T (levelLaw P κ y) Q) atTop (𝓝 0)) : Q = palmLaw P κ := by
  refine hP.eq_palmLaw_of_tendsto_real hc isPiSystem_tailEvents generateFrom_tailEvents
    (fun B hB => measurableSet_of_mem_tailEvents hB) fun B hB => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hB
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) (hQ (-(k : ℝ)))
  have := hP.isProbabilityMeasure_levelLaw y
  rw [Real.dist_eq]
  exact abs_real_sub_le_tvOn hk

end RecordLaw

end Cone
end GMCTilings
