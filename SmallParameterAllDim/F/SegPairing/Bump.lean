import HigherDimLQGMetric.Sphere.Conv
import HigherDimLFPP.Upper.PolygonMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# F §2 (PG-SP): mollified segment pairings are pairings with one test function

Packet PG-SP (F's companion target `segPairing_spec`, F Lemma 2.1 for the mollifier `bumpTest`). Port of
HigherDimLQGMetric's sphere layer (`Field/SphereBump.lean`: `bumpFam`, `sphBump`,
`sphereAvgSeq_eq_apply_sphBump`; `Sphere/Mol.lean`: `sphMol`, `posM_sphMol`) from the unit sphere to the unit
interval `I = [0, 1]` parametrizing the segment `[a, b]`.

* `segBump n a b = μ_[a,b] * ψ_n`, `y ↦ ∫₀¹ ψ_{n, a + t(b - a)}(y) dt`, as a test function (HigherDimLQGMetric's
  `TestIntegral.exists_testIntegral` for the continuous family `t ↦ ψ_{n, a + t(b-a)}` in `𝓓_K`), and
  `apply_segBump`: `⟨h, segBump n a b⟩ = ∫ ⟨h, ψ_{n,z}⟩ μ_[a,b](dz)` for every distribution `h` — this is the
  sequence whose limit is the frozen `segPairing`;
* `segMol ε x y = ε^{-d} (segBump 0 0 ((y - x)/ε))((· - x)/ε)`, the mollified segment measure at a continuous
  scale `ε > 0`; `segMol_two_pow_inv : segMol 2^{-n} x y = segBump n x y`;
* `segLaw x y ε`, the law of `x + U(y - x) + εV` (`U` uniform on `I`, `V ∼ bumpLaw d` independent), and
  `posM_segMol : posM (segMol ε x y) = segLaw x y ε` (`ε > 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped Distributions ENNReal unitInterval

namespace SmallParameterAllDim.F.SegPair

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open HigherDimLFPP.Upper (segMeasure)

variable {d : ℕ}

/-! ### The segment measure as an image of Lebesgue measure on `I` -/

theorem continuous_segPt (a b : Rd d) : Continuous fun t : I => a + (t : ℝ) • (b - a) :=
  continuous_const.add (continuous_subtype_val.smul continuous_const)

theorem segMeasure_eq_map_I (a b : Rd d) :
    segMeasure a b = (volume : Measure I).map fun t : I => a + (t : ℝ) • (b - a) := by
  rw [HigherDimLFPP.Upper.segMeasure_eq, ← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map (HigherDimLFPP.Upper.measurable_lin a b) measurable_subtype_coe]
  rfl

theorem integral_segMeasure_eq_I {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Rd d → E} (hg : Continuous g) (a b : Rd d) :
    ∫ z, g z ∂(segMeasure a b) = ∫ t : I, g (a + (t : ℝ) • (b - a)) := by
  rw [segMeasure_eq_map_I, integral_map (continuous_segPt a b).measurable.aemeasurable
    hg.aestronglyMeasurable]

theorem integrable_I_of_continuous {E : Type*} [NormedAddCommGroup E] {g : I → E}
    (hg : Continuous g) : Integrable g (volume : Measure I) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-! ### The family `t ↦ ψ_{n, a + t(b - a)}` in `𝓓_K` -/

/-- the compact `B̄(a, ‖b - a‖ + 1)` -/
def segK (a b : Rd d) : Compacts (Rd d) :=
  ⟨closedBall a (‖b - a‖ + 1), isCompact_closedBall _ _⟩

theorem norm_smul_I_le (t : I) (v : Rd d) : ‖(t : ℝ) • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

theorem bumpTest_seg_eq_zero (n : ℕ) (a b : Rd d) (t : I) {y : Rd d}
    (hy : y ∉ (segK a b : Set (Rd d))) : bumpTest n (a + (t : ℝ) • (b - a)) y = 0 := by
  apply bumpTest_eq_zero
  have h1 : ‖b - a‖ + 1 < dist y a := by simpa [segK] using hy
  have h2 : dist (a + (t : ℝ) • (b - a)) a ≤ ‖b - a‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]; exact norm_smul_I_le t _
  have h3 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [← dist_eq_norm]
  linarith [dist_triangle y (a + (t : ℝ) • (b - a)) a]

theorem support_segFam (n : ℕ) (a b : Rd d) (t : I) :
    Function.support (⇑(bumpTest n (a + (t : ℝ) • (b - a)))) ⊆ (segK a b : Set (Rd d)) := by
  intro y hy
  by_contra hK
  exact hy (bumpTest_seg_eq_zero n a b t hK)

/-- `t ↦ ψ_{n, a + t(b - a)}` as a family in `𝓓_{segK a b}`. -/
def segFam (n : ℕ) (a b : Rd d) (t : I) : 𝓓^{⊤}_{segK a b}(Rd d, ℝ) :=
  ContDiffMapSupportedIn.of_support_subset (bumpTest n (a + (t : ℝ) • (b - a))).contDiff
    (support_segFam n a b t)

theorem continuous_segFam (n : ℕ) (a b : Rd d) : Continuous (segFam n a b) := by
  let g := bumpTest (d := d) n 0
  let Ψ : I → Rd d → ℝ := fun t y => g (y + -(a + (t : ℝ) • (b - a)))
  have hΨ : ∀ t y, Ψ t y = bumpTest n (a + (t : ℝ) • (b - a)) y := fun t y => by
    simp only [Ψ, g]; rw [bumpTest_apply_sub n (a + (t : ℝ) • (b - a)) y, ← sub_eq_add_neg]
  have hs : ∀ t, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ t) :=
    fun t => g.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ t, ∀ y ∉ (segK a b : Set (Rd d)), Ψ t y = 0 := fun t y hy => by
    rw [hΨ]; exact bumpTest_seg_eq_zero n a b t hy
  have hD : ∀ i : ℕ, Continuous fun p : I × Rd d => iteratedFDeriv ℝ i (Ψ p.1) p.2 := by
    intro i
    simp only [Ψ]
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (g.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add ((continuous_segPt a b).comp continuous_fst).neg)
  have hc := continuous_testFamK (segK a b) Ψ hs hK hD
  have e : segFam n a b = testFamK (segK a b) Ψ hs hK := by
    funext t
    ext y
    exact (hΨ t y).symm
  rw [e]
  exact hc

/-! ### The test function `μ_[a,b] * ψ_n` -/

theorem exists_segBump (n : ℕ) (a b : Rd d) :
    ∃ J : 𝓓^{⊤}_{segK a b}(Rd d, ℝ), (∀ y, J y = ∫ t, segFam n a b t y ∂(volume : Measure I)) ∧
      ∀ T : 𝓓^{⊤}_{segK a b}(Rd d, ℝ) →L[ℝ] ℝ,
        T J = ∫ t, T (segFam n a b t) ∂(volume : Measure I) :=
  TestIntegral.exists_testIntegral (volume : Measure I) (continuous_segFam n a b)

/-- `μ_[a,b] * ψ_n`: `y ↦ ∫₀¹ ψ_{n, a + t(b - a)}(y) dt`, as a test function. -/
def segBump (n : ℕ) (a b : Rd d) : TestRd d :=
  TestFunction.ofSupportedIn (subset_univ _) (exists_segBump n a b).choose

theorem segBump_apply (n : ℕ) (a b y : Rd d) :
    segBump n a b y = ∫ t : I, bumpTest n (a + (t : ℝ) • (b - a)) y := by
  change (exists_segBump n a b).choose y = _
  rw [(exists_segBump n a b).choose_spec.1 y]
  rfl

/-- **Mollified segment pairings are pairings**: `⟨h, segBump n a b⟩ = ∫ ⟨h, ψ_{n,z}⟩ μ_[a,b](dz)`. -/
theorem apply_segBump (h : DistRd d) (n : ℕ) (a b : Rd d) :
    h (segBump n a b) = ∫ z, h (bumpTest n z) ∂(segMeasure a b) := by
  have := (exists_segBump n a b).choose_spec.2 (h.comp (TestFunction.ofSupportedInCLM ℝ
    (subset_univ ((segK a b : Set (Rd d))))))
  rw [integral_segMeasure_eq_I (continuous_apply_bumpTest h n)]
  change h (TestFunction.ofSupportedIn (subset_univ _) (exists_segBump n a b).choose) = _ at this
  rw [segBump, this]
  rfl

/-- The mollified segment pairing is continuous in the endpoints. -/
theorem continuous_integral_segMeasure (h : DistRd d) (n : ℕ) :
    Continuous fun p : Rd d × Rd d => ∫ z, h (bumpTest n z) ∂(segMeasure p.1 p.2) := by
  have e : (fun p : Rd d × Rd d => ∫ z, h (bumpTest n z) ∂(segMeasure p.1 p.2)) =
      fun p => ∫ t in (univ : Set I), h (bumpTest n (p.1 + (t : ℝ) • (p.2 - p.1))) := by
    funext p
    rw [Measure.restrict_univ, integral_segMeasure_eq_I (continuous_apply_bumpTest h n)]
  rw [e]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
  exact (continuous_apply_bumpTest h n).comp (continuous_fst.fst.add
    ((continuous_subtype_val.comp continuous_snd).smul (continuous_fst.snd.sub continuous_fst.fst)))

/-! ### Mollified segment measures at a continuous scale -/

/-- `μ_[x,y] * ψ_ε` with `ψ_ε = ε^{-d} ψ_{0,0}(·/ε)`, as a test function. -/
def segMol (ε : ℝ) (x y : Rd d) : TestRd d :=
  ((ε ^ d)⁻¹) • testAffinePull ε x (segBump 0 0 (ε⁻¹ • (y - x)))

theorem segMol_apply {ε : ℝ} (hε : ε ≠ 0) (x y w : Rd d) :
    segMol ε x y w =
      ∫ t : I, (ε ^ d)⁻¹ * bumpTest 0 0 (ε⁻¹ • (w - (x + (t : ℝ) • (y - x)))) := by
  rw [segMol, smul_apply, smul_eq_mul, testAffinePull_apply hε, segBump_apply,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [bumpTest_apply_sub, zero_add, sub_zero]
  congr 2
  rw [smul_comm (t : ℝ) ε⁻¹ (y - x), ← smul_sub, sub_sub]

theorem segMol_two_pow_inv (n : ℕ) (x y : Rd d) :
    segMol ((2 : ℝ) ^ n)⁻¹ x y = segBump n x y := by
  ext w
  rw [segMol_apply (inv_ne_zero (by positivity)), segBump_apply]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [inv_inv, inv_pow, inv_inv, bumpTest_eq_pow_mul n (x + (t : ℝ) • (y - x)) w]

theorem continuous_segMol_integrand {ε : ℝ} (x y : Rd d) :
    Continuous fun p : Rd d × I =>
      (ε ^ d)⁻¹ * bumpTest 0 0 (ε⁻¹ • (p.1 - (x + (p.2 : ℝ) • (y - x)))) :=
  continuous_const.mul ((bumpTest 0 (0 : Rd d)).continuous.comp (by fun_prop))

theorem segMol_nonneg {ε : ℝ} (hε : 0 < ε) (x y w : Rd d) : 0 ≤ segMol ε x y w := by
  rw [segMol_apply hε.ne']
  exact integral_nonneg fun t => mul_nonneg (by positivity) (bumpTest_nonneg 0 0 _)

/-! ### The law of `x + U (y - x) + ε V` -/

/-- The law of `x + U (y - x) + ε V` (`U` uniform on `I`, `V ∼ bumpLaw d`, independent). -/
def segLaw (x y : Rd d) (ε : ℝ) : Measure (Rd d) :=
  ((volume : Measure I).prod (bumpLaw d)).map fun p => x + (p.1 : ℝ) • (y - x) + ε • p.2

theorem measurable_segLawFun (x y : Rd d) (ε : ℝ) :
    Measurable fun p : I × Rd d => x + (p.1 : ℝ) • (y - x) + ε • p.2 :=
  (((continuous_segPt x y).comp continuous_fst).add (continuous_snd.const_smul ε)).measurable

instance isProbabilityMeasure_segLaw (x y : Rd d) (ε : ℝ) :
    IsProbabilityMeasure (segLaw x y ε) :=
  by unfold segLaw; infer_instance

/-- `segLaw x y ε A = ∫ dt (bumpLaw d){v | x + t(y - x) + ε v ∈ A}`. -/
theorem segLaw_apply' (x y : Rd d) (ε : ℝ) {A : Set (Rd d)} (hA : MeasurableSet A) :
    segLaw x y ε A = ∫⁻ t, bumpLaw d {v | x + (t : ℝ) • (y - x) + ε • v ∈ A} ∂(volume : Measure I) := by
  rw [segLaw, Measure.map_apply (measurable_segLawFun x y ε) hA,
    Measure.prod_apply (measurable_segLawFun x y ε hA)]
  rfl

/-- `segLaw x y ε A = ∫ (bumpLaw d)(dv) |{t | x + t(y - x) + ε v ∈ A}|`. -/
theorem segLaw_apply (x y : Rd d) (ε : ℝ) {A : Set (Rd d)} (hA : MeasurableSet A) :
    segLaw x y ε A = ∫⁻ v, (volume : Measure I) {t | x + (t : ℝ) • (y - x) + ε • v ∈ A} ∂(bumpLaw d) := by
  rw [segLaw, Measure.map_apply (measurable_segLawFun x y ε) hA,
    Measure.prod_apply_symm (measurable_segLawFun x y ε hA)]
  rfl

/-- **The density of `x + U (y - x) + ε V`** is `segMol ε x y` (`ε > 0`). -/
theorem posM_segMol {ε : ℝ} (hε : 0 < ε) (x y : Rd d) : posM (segMol ε x y) = segLaw x y ε := by
  ext A hA
  rw [segLaw_apply' x y ε hA, posM, withDensity_apply _ hA]
  have hint : ∀ w, ENNReal.ofReal (segMol ε x y w) = ∫⁻ t : I,
      ENNReal.ofReal ((ε ^ d)⁻¹ * bumpTest 0 0 (ε⁻¹ • (w - (x + (t : ℝ) • (y - x))))) := by
    intro w
    have hcu : Continuous fun t : I =>
        (ε ^ d)⁻¹ * bumpTest 0 0 (ε⁻¹ • (w - (x + (t : ℝ) • (y - x)))) :=
      continuous_const.mul ((bumpTest 0 (0 : Rd d)).continuous.comp (by fun_prop))
    rw [segMol_apply hε.ne', ofReal_integral_eq_lintegral_ofReal (integrable_I_of_continuous hcu)
      (ae_of_all _ fun t => mul_nonneg (by positivity) (bumpTest_nonneg 0 0 _))]
  simp_rw [hint]
  rw [lintegral_lintegral_swap
    ((continuous_segMol_integrand (ε := ε) x y).measurable.ennreal_ofReal.aemeasurable)]
  refine lintegral_congr fun t => ?_
  exact setLIntegral_ofReal_scaledBump hε (x + (t : ℝ) • (y - x)) hA

/-- Unit mass of `segMol ε x y` (`ε > 0`). -/
theorem integral_segMol {ε : ℝ} (hε : 0 < ε) (x y : Rd d) : ∫ w, segMol ε x y w = 1 := by
  have h1 := posM_univ (fun w => segMol ε x y w)
  rw [posM_segMol hε, measure_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => segMol_nonneg hε x y w)
    (integrable_testOn _).aestronglyMeasurable, ← h1, ENNReal.toReal_one]

end SmallParameterAllDim.F.SegPair
