import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import HigherDimLQGMetric.Sphere.Avg
import HigherDimLQGMetric.Field.TestIntegral
import HigherDimLFPP.Upper.PolygonMeasure

/-!
# Mollified segment measures as test functions and laws (packet PF-LAW)

F: source/first-order-every-dimension-2026-10-26.pdf, p. 2 (1.2)–(1.3), p. 5 (Lemma 2.1, `L²` limit of smooth pairings).

For the segment `[a, b]` and `n : ℕ`:
* `segBump n a b : TestRd d`, `y ↦ ∫ ψ_{n,x}(y) dμ_[a,b](x)` (`segBump_apply`), is a test function, and every
  distribution satisfies `g (segBump n a b) = ∫ g(ψ_{n,x}) dμ_[a,b](x)` (`apply_segBump`): the mollified segment
  pairing of the frozen `segPairing` is the pairing with ONE test function. Proof: HigherDimLQGMetric's
  `TestIntegral.exists_testIntegral` for the continuous family `t ↦ ψ_{n, a + t(b - a)}` in `𝓓_K` over `[0, 1]`
  (the pattern of `HigherDimLQGMetric.sphBump`).
* `segBump n a b ≥ 0`, unit mass, and `posM (segBump n a b) = mollLaw μ_[a,b] 2^{-n}` where
  `mollLaw μ ε` is the law of `X + εV`, `X ∼ μ`, `V ∼ bumpLaw d` independent (`posM_segBump`).
* `mollLaw` keeps growth bounds and bounded supports, two of them are coupled within `|ε - ε'|`, and the sphere laws
  are `sphLaw 1 0 ε = mollLaw σ_d ε` (`sphLaw_one_zero`).
* `exists_abs_logCov_le`: HigherDimLFPP's transport bound (`transport_logCov_bound`, the source's Lemma 3.1 for the
  log kernel) at scale one for probability measures with a common growth constant and a common support radius.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal Distributions
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Upper (segMeasure)

namespace SmallParameterAllDim.FLaw

variable {d : ℕ}

/-! ### The parameter space `[0, 1]` -/

/-- Lebesgue measure on `[0, 1]`, as a measure on the subtype. -/
def muI : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume

instance isFiniteMeasure_muI : IsFiniteMeasure muI := by
  refine ⟨?_⟩
  rw [muI, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
    Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem integral_segMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : Rd d)
    {g : Rd d → E} (hg : Continuous g) :
    ∫ x, g x ∂(segMeasure a b) = ∫ t : Icc (0 : ℝ) 1, g (a + (t : ℝ) • (b - a)) ∂muI := by
  rw [segMeasure, integral_map (by fun_prop : Measurable fun s : ℝ => a + s • (b - a)).aemeasurable
    hg.aestronglyMeasurable, muI,
    integral_subtype_comap measurableSet_Icc (fun s : ℝ => g (a + s • (b - a)))]

theorem integrable_segMeasure {g : Rd d → ℝ} (hg : Continuous g) (a b : Rd d) :
    Integrable g (segMeasure a b) := by
  rw [segMeasure, integrable_map_measure hg.aestronglyMeasurable
    (by fun_prop : Measurable fun s : ℝ => a + s • (b - a)).aemeasurable]
  exact (hg.comp (by fun_prop : Continuous fun s : ℝ => a + s • (b - a))).continuousOn.integrableOn_compact
    isCompact_Icc

/-! ### The family `t ↦ ψ_{n, a + t(b-a)}` in `𝓓_K` -/

theorem continuous_bumpTest_apply (n : ℕ) (y : Rd d) : Continuous fun x : Rd d => bumpTest n x y :=
  (continuous_eval_const y).comp (continuous_bumpTest n)

/-- the compact `B̄(a, ‖b - a‖ + 1)` -/
def segK (a b : Rd d) : Compacts (Rd d) := ⟨closedBall a (‖b - a‖ + 1), isCompact_closedBall _ _⟩

theorem bumpTest_seg_eq_zero (n : ℕ) (a b : Rd d) (t : Icc (0 : ℝ) 1) {y : Rd d}
    (hy : y ∉ (segK a b : Set (Rd d))) : bumpTest n (a + (t : ℝ) • (b - a)) y = 0 := by
  apply bumpTest_eq_zero
  have h1 : ‖b - a‖ + 1 < dist y a := by
    simpa [segK] using hy
  have h2 : dist (a + (t : ℝ) • (b - a)) a ≤ ‖b - a‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  have h3 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [← dist_eq_norm]
  linarith [dist_triangle y (a + (t : ℝ) • (b - a)) a]

/-- `t ↦ ψ_{n, a + t(b - a)}` as a family in `𝓓_{B̄(a, ‖b-a‖+1)}`. -/
def segFam (n : ℕ) (a b : Rd d) (t : Icc (0 : ℝ) 1) : 𝓓^{⊤}_{segK a b}(Rd d, ℝ) :=
  ContDiffMapSupportedIn.of_support_subset (bumpTest n (a + (t : ℝ) • (b - a))).contDiff
    (fun _y hy => by_contra fun hK => hy (bumpTest_seg_eq_zero n a b t hK))

@[simp]
theorem segFam_apply (n : ℕ) (a b : Rd d) (t : Icc (0 : ℝ) 1) (y : Rd d) :
    segFam n a b t y = bumpTest n (a + (t : ℝ) • (b - a)) y := rfl

theorem continuous_segFam (n : ℕ) (a b : Rd d) : Continuous (segFam n a b) := by
  let g := bumpTest (d := d) n 0
  let Ψ : Icc (0 : ℝ) 1 → Rd d → ℝ := fun t y => g (y + -(a + (t : ℝ) • (b - a)))
  have hΨ : ∀ t y, Ψ t y = bumpTest n (a + (t : ℝ) • (b - a)) y := fun t y => by
    simp only [Ψ, g]; rw [bumpTest_apply_sub n (a + (t : ℝ) • (b - a)) y, sub_eq_add_neg y]
  have hs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ t) :=
    fun t => g.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ t, ∀ y ∉ (segK a b : Set (Rd d)), Ψ t y = 0 := fun t y hy => by
    rw [hΨ]; exact bumpTest_seg_eq_zero n a b t hy
  have hD : ∀ i : ℕ, Continuous fun p : Icc (0 : ℝ) 1 × Rd d =>
      iteratedFDeriv ℝ i (Ψ p.1) p.2 := by
    intro i
    simp only [Ψ]
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (g.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add (continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).neg)
  have hc := continuous_testFamK (segK a b) Ψ hs hK hD
  have e : segFam n a b = testFamK (segK a b) Ψ hs hK := by
    funext t
    ext y
    exact (hΨ t y).symm
  rw [e]
  exact hc

/-! ### The test function `μ_[a,b] * ψ_n` -/

theorem exists_segBump (n : ℕ) (a b : Rd d) :
    ∃ I : 𝓓^{⊤}_{segK a b}(Rd d, ℝ), (∀ y, I y = ∫ t, segFam n a b t y ∂muI) ∧
      ∀ T : 𝓓^{⊤}_{segK a b}(Rd d, ℝ) →L[ℝ] ℝ, T I = ∫ t, T (segFam n a b t) ∂muI :=
  TestIntegral.exists_testIntegral muI (continuous_segFam n a b)

/-- `μ_[a,b] * ψ_n`: `y ↦ ∫ ψ_{n,x}(y) dμ_[a,b](x)`, as a test function. -/
def segBump (n : ℕ) (a b : Rd d) : TestRd d :=
  TestFunction.ofSupportedIn (subset_univ _) (exists_segBump n a b).choose

theorem segBump_apply (n : ℕ) (a b : Rd d) (y : Rd d) :
    segBump n a b y = ∫ x, bumpTest n x y ∂(segMeasure a b) := by
  change (exists_segBump n a b).choose y = _
  rw [(exists_segBump n a b).choose_spec.1 y,
    integral_segMeasure_eq a b (continuous_bumpTest_apply n y)]
  rfl

/-- **Mollified segment pairings are pairings with one test function.** -/
theorem apply_segBump (g : DistRd d) (n : ℕ) (a b : Rd d) :
    g (segBump n a b) = ∫ x, g (bumpTest n x) ∂(segMeasure a b) := by
  have := (exists_segBump n a b).choose_spec.2 (g.comp (TestFunction.ofSupportedInCLM ℝ
    (subset_univ ((segK a b : Set (Rd d))))))
  rw [integral_segMeasure_eq a b (continuous_apply_bumpTest g n)]
  change g (TestFunction.ofSupportedIn (subset_univ _) (exists_segBump n a b).choose) = _ at this
  rw [segBump, this]
  rfl

theorem segBump_nonneg (n : ℕ) (a b : Rd d) (y : Rd d) : 0 ≤ segBump n a b y := by
  rw [segBump_apply]
  exact integral_nonneg fun x => bumpTest_nonneg n x y

theorem integral_segBump (n : ℕ) (a b : Rd d) : ∫ y, segBump n a b y = 1 := by
  have h := apply_segBump (ofCont (ContinuousMap.const (Rd d) 1)) n a b
  rw [ofCont_const_apply, one_mul] at h
  rw [h]
  simp_rw [ofCont_const_apply, one_mul, integral_bumpTest]
  simp

/-! ### The laws `mollLaw μ ε` of `X + εV` -/

/-- The law of `X + εV`, `X ∼ μ`, `V ∼ bumpLaw d` independent. -/
def mollLaw (μ : Measure (Rd d)) (ε : ℝ) : Measure (Rd d) :=
  (μ.prod (bumpLaw d)).map fun p => p.1 + ε • p.2

theorem measurable_mollFun (ε : ℝ) : Measurable fun p : Rd d × Rd d => p.1 + ε • p.2 := by
  fun_prop

instance isProbabilityMeasure_mollLaw (μ : Measure (Rd d)) [IsProbabilityMeasure μ] (ε : ℝ) :
    IsProbabilityMeasure (mollLaw μ ε) := by
  unfold mollLaw; infer_instance

/-- `mollLaw μ ε A = ∫ μ{y | y + εv ∈ A} dbumpLaw(v)`. -/
theorem mollLaw_apply (μ : Measure (Rd d)) [SFinite μ] (ε : ℝ) {A : Set (Rd d)}
    (hA : MeasurableSet A) : mollLaw μ ε A = ∫⁻ v, μ {y | y + ε • v ∈ A} ∂(bumpLaw d) := by
  rw [mollLaw, Measure.map_apply (measurable_mollFun ε) hA,
    Measure.prod_apply_symm (measurable_mollFun ε hA)]
  rfl

/-- `mollLaw μ ε A = ∫ bumpLaw{v | x + εv ∈ A} dμ(x)`. -/
theorem mollLaw_apply' (μ : Measure (Rd d)) [SFinite μ] (ε : ℝ) {A : Set (Rd d)}
    (hA : MeasurableSet A) : mollLaw μ ε A = ∫⁻ x, bumpLaw d {v | x + ε • v ∈ A} ∂μ := by
  rw [mollLaw, Measure.map_apply (measurable_mollFun ε) hA,
    Measure.prod_apply (measurable_mollFun ε hA)]
  rfl

theorem mollLaw_zero (μ : Measure (Rd d)) [IsProbabilityMeasure μ] : mollLaw μ 0 = μ := by
  unfold mollLaw
  have e : (fun p : Rd d × Rd d => p.1 + (0 : ℝ) • p.2) = Prod.fst := by funext p; simp
  rw [e, Measure.map_fst_prod, measure_univ, one_smul]

theorem ae_mollLaw_norm_le (μ : Measure (Rd d)) [IsFiniteMeasure μ] (ε : ℝ) {D : ℝ}
    (hD : ∀ᵐ x ∂μ, ‖x‖ ≤ D) : ∀ᵐ x ∂(mollLaw μ ε), ‖x‖ ≤ D + |ε| := by
  unfold mollLaw
  rw [ae_map_iff (measurable_mollFun ε).aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := bumpLaw d)).ae hD
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := bumpLaw d)).ae
    (ae_bumpLaw_norm_le (d := d))
  filter_upwards [h1, h2] with p hp1 hp2
  calc ‖p.1 + ε • p.2‖ ≤ ‖p.1‖ + ‖ε • p.2‖ := norm_add_le _ _
    _ ≤ D + |ε| := by
      rw [norm_smul, Real.norm_eq_abs]
      have : |ε| * ‖p.2‖ ≤ |ε| := mul_le_of_le_one_right (abs_nonneg _) hp2
      linarith

theorem growthBound_mollLaw {μ : Measure (Rd d)} [IsFiniteMeasure μ] {B R : ℝ} (hB : 0 ≤ B)
    (hR : 0 < R) (h : HigherDimLFPP.GrowthBound μ B R) (ε : ℝ) :
    HigherDimLFPP.GrowthBound (mollLaw μ ε) B R := by
  intro x s hs
  have hc : 0 ≤ B * min 1 (s / R) := mul_nonneg hB (le_min zero_le_one (div_nonneg hs.le hR.le))
  have hb : ∀ v : Rd d, μ {y | y + ε • v ∈ closedBall x s} ≤ ENNReal.ofReal (B * min 1 (s / R)) := by
    intro v
    have e : {y | y + ε • v ∈ closedBall x s} = closedBall (x - ε • v) s := by
      ext y
      simp only [mem_setOf_eq, mem_closedBall, dist_eq_norm]
      rw [show y + ε • v - x = y - (x - ε • v) by abel]
    rw [e, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (h _ s hs)
  have hle : mollLaw μ ε (closedBall x s) ≤ ENNReal.ofReal (B * min 1 (s / R)) := by
    rw [mollLaw_apply μ ε measurableSet_closedBall]
    calc ∫⁻ v, μ {y | y + ε • v ∈ closedBall x s} ∂(bumpLaw d)
        ≤ ∫⁻ _v, ENNReal.ofReal (B * min 1 (s / R)) ∂(bumpLaw d) := lintegral_mono hb
      _ = ENNReal.ofReal (B * min 1 (s / R)) := by rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal hc hle

theorem coupledWithin_mollLaw (μ : Measure (Rd d)) [IsFiniteMeasure μ] (ε ε' : ℝ) :
    HigherDimLFPP.CoupledWithin (mollLaw μ ε) (mollLaw μ ε') |ε - ε'| := by
  set F : Rd d × Rd d → Rd d × Rd d := fun p => (p.1 + ε • p.2, p.1 + ε' • p.2) with hF
  have hFm : Measurable F := by fun_prop
  refine ⟨(μ.prod (bumpLaw d)).map F, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hFm]; rfl
  · rw [Measure.map_map measurable_snd hFm]; rfl
  · rw [ae_map_iff hFm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := bumpLaw d)).ae
      (ae_bumpLaw_norm_le (d := d))
    filter_upwards [h2] with p hp
    simp only [hF]
    have e : p.1 + ε • p.2 - (p.1 + ε' • p.2) = (ε - ε') • p.2 := by rw [sub_smul]; abel
    rw [e, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hp

/-- Two probability measures carried by `B̄(0, D)` are coupled within `2D` (product coupling). -/
theorem coupledWithin_of_bdd (μ ν : Measure (Rd d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ D) :
    HigherDimLFPP.CoupledWithin μ ν (2 * D) := by
  refine ⟨μ.prod ν, by rw [Measure.map_fst_prod, measure_univ, one_smul],
    by rw [Measure.map_snd_prod, measure_univ, one_smul], ?_⟩
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hμ
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hν
  filter_upwards [h1, h2] with q hq1 hq2
  calc ‖q.1 - q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := norm_sub_le _ _
    _ ≤ 2 * D := by linarith

/-! ### `posM (segBump n a b) = mollLaw μ_[a,b] 2^{-n}` -/

theorem bumpTest_eq_scaled (n : ℕ) (x y : Rd d) :
    bumpTest n x y = ((((2 : ℝ) ^ n)⁻¹) ^ d)⁻¹ * bumpTest 0 0 ((((2 : ℝ) ^ n)⁻¹)⁻¹ • (y - x)) := by
  rw [bumpTest_eq_pow_mul, inv_pow, inv_inv, inv_inv]

/-- **The density of `X + 2^{-n} V`** (`X ∼ μ_[a,b]`) is `segBump n a b`. -/
theorem posM_segBump (n : ℕ) (a b : Rd d) :
    posM (segBump n a b) = mollLaw (segMeasure a b) ((2 : ℝ) ^ n)⁻¹ := by
  have hε : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  ext A hA
  rw [mollLaw_apply' _ _ hA, posM, withDensity_apply _ hA]
  have hint : ∀ y, ENNReal.ofReal (segBump n a b y) = ∫⁻ x, ENNReal.ofReal
      (((((2 : ℝ) ^ n)⁻¹) ^ d)⁻¹ * bumpTest 0 0 ((((2 : ℝ) ^ n)⁻¹)⁻¹ • (y - x)))
        ∂(segMeasure a b) := by
    intro y
    rw [segBump_apply, ofReal_integral_eq_lintegral_ofReal
      (integrable_segMeasure (continuous_bumpTest_apply n y) a b)
      (ae_of_all _ fun x => bumpTest_nonneg n x y)]
    simp_rw [bumpTest_eq_scaled n]
  simp_rw [hint]
  have hGc : Continuous fun p : Rd d × Rd d =>
      ((((2 : ℝ) ^ n)⁻¹) ^ d)⁻¹ * bumpTest 0 0 ((((2 : ℝ) ^ n)⁻¹)⁻¹ • (p.1 - p.2)) := by
    refine continuous_const.mul ((bumpTest 0 (0 : Rd d)).continuous.comp ?_)
    fun_prop
  rw [lintegral_lintegral_swap (hGc.measurable.ennreal_ofReal.aemeasurable)]
  refine lintegral_congr fun x => ?_
  exact setLIntegral_ofReal_scaledBump hε x hA

/-- `sphLaw 1 0 ε = mollLaw σ_d ε`. -/
theorem sphLaw_one_zero (ε : ℝ) : sphLaw 1 (0 : Rd d) ε = mollLaw (unitSphereProb d) ε := by
  unfold sphLaw mollLaw
  congr 1
  funext p
  simp

/-! ### The transport bound at scale one -/

/-- HigherDimLFPP's transport bound, at scale one, for probability measures with growth constant `B` and
support radius `D`. -/
theorem exists_abs_logCov_le (d : ℕ) (B D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ₁ μ₂ μ₃ μ₄ : Measure (Rd d)) [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] (u v : ℝ),
      0 ≤ u → 0 ≤ v →
      HigherDimLFPP.GrowthBound μ₁ B 1 → HigherDimLFPP.GrowthBound μ₂ B 1 →
      HigherDimLFPP.GrowthBound μ₃ B 1 → HigherDimLFPP.GrowthBound μ₄ B 1 →
      (∀ᵐ x ∂μ₁, ‖x‖ ≤ D) → (∀ᵐ x ∂μ₂, ‖x‖ ≤ D) → (∀ᵐ x ∂μ₃, ‖x‖ ≤ D) → (∀ᵐ x ∂μ₄, ‖x‖ ≤ D) →
      HigherDimLFPP.CoupledWithin μ₁ μ₂ u → HigherDimLFPP.CoupledWithin μ₃ μ₄ v →
      |HigherDimLFPP.logCov μ₁ μ₂ μ₃ μ₄| ≤ C * Real.sqrt (u * v) := by
  obtain ⟨C, hC0, hC⟩ := HigherDimLFPP.transport_logCov_bound d B
  refine ⟨C, hC0, fun μ₁ μ₂ μ₃ μ₄ _ _ _ _ u v hu hv g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄ c₁ c₂ => ?_⟩
  have hP := HigherDimLFPP.logPairable_of_growthBound one_pos one_pos g₁ g₂ g₃ g₄ s₁ s₂ s₃ s₄
  have := hC μ₁ μ₂ μ₃ μ₄ 1 1 u v one_pos one_pos hu hv g₁ g₂ g₃ g₄ c₁ c₂ hP
  rwa [div_one] at this

end SmallParameterAllDim.FLaw
