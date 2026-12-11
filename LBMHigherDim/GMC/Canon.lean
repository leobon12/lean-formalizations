import LBMHigherDim.GMC.VagueSeq
import HigherDimLQGMetric.Field.SphereAvgBasic
import HigherDimLQGMetric.Field.Measurable
import HigherDimLQGMetric.Field.Basic

/-!
# The canonical GMC map is measurable; covariance under constants (blueprint L1, Definition L1.21, Theorem L1.22(a),(c))

* `measurable_sphLog`, `measurable_kernelPot`, `measurable_gsField_uncurry'`: the Gram–Schmidt data are measurable (every `d`);
* `wickDensity_le`: `e^{γ g^{(n)}(x) − γ² v_n(x)/2} ≤ e^{Σ_{i<n} (g,ψ_i)²/2}` (since `γ c u − γ² u²/2 ≤ c²/2`), so every Wick
  measure `gsWick γ n g` is locally finite (`isLocallyFiniteMeasure_gsWick`), for every `d` and `γ`;
* `measurable_wickGMC`, **`measurable_canonGMC'`** (prototype `measurable_canonGMC`), `measurable_gmcAddFun`, `measurable_gmcLog`;
* **`canonGMC_addConst'`** (prototype `canonGMC_addConst`): `Ψ_α(g + c) = e^{αc} Ψ_α(g)` when `(g + c)_1(0) = g_1(0) + c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Measurability of the data -/

theorem measurable_sphLog (d : ℕ) : Measurable (sphLog d) := by
  have h : Measurable fun p : Rd d × Rd d => Real.log ‖p.1 - p.2‖ := (measurable_fst.sub measurable_snd).norm.log
  exact (h.stronglyMeasurable.integral_prod_right' (ν := unitSphereProb d)).measurable

theorem measurable_lgfKernel (d : ℕ) : Measurable fun p : Rd d × Rd d => lgfKernel d p.1 p.2 := by
  unfold lgfKernel
  have h1 := measurable_sphLog d
  exact (((measurable_fst.sub measurable_snd).norm.log.neg.add (h1.comp measurable_fst)).add
    (h1.comp measurable_snd)).add_const _

theorem measurable_kernelPot (ψ : TestRd d) : Measurable (kernelPot ψ) := by
  have h : Measurable fun p : Rd d × Rd d => lgfKernel d p.1 p.2 * ψ p.2 :=
    (measurable_lgfKernel d).mul (ψ.continuous.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

theorem measurable_gsField_uncurry' (n : ℕ) : Measurable fun p : DistRd d × Rd d => gsField n p.1 p.2 := by
  unfold gsField
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_distOn_apply _).comp measurable_fst).mul ((measurable_kernelPot _).comp measurable_snd)

theorem measurable_gsVar (d n : ℕ) : Measurable (gsVar d n) := by
  unfold gsVar
  exact Finset.measurable_sum _ fun i _ => (measurable_kernelPot _).pow_const 2

theorem measurable_gmcWeight (d : ℕ) (α : ℝ) : Measurable (gmcWeight d α) := by
  unfold gmcWeight
  exact (((measurable_sphLog d).const_add _).const_mul _).exp

/-- The Wick density. -/
noncomputable def wickDensity (γ : ℝ) (n : ℕ) (g : DistRd d) (x : Rd d) : ℝ :=
  Real.exp (γ * gsField n g x - γ ^ 2 / 2 * gsVar d n x)

theorem wickDensity_pos (γ : ℝ) (n : ℕ) (g : DistRd d) (x : Rd d) : 0 < wickDensity γ n g x := Real.exp_pos _

theorem measurable_wickDensity_uncurry (γ : ℝ) (n : ℕ) :
    Measurable fun p : DistRd d × Rd d => wickDensity γ n p.1 p.2 := by
  unfold wickDensity
  exact (((measurable_gsField_uncurry' n).const_mul γ).sub
    (((measurable_gsVar d n).comp measurable_snd).const_mul _)).exp

/-- `e^{γ g^{(n)} − γ² v_n/2} ≤ e^{Σ_{i<n} (g,ψ_i)²/2}`. -/
theorem wickDensity_le (γ : ℝ) (n : ℕ) (g : DistRd d) (x : Rd d) :
    wickDensity γ n g x ≤ Real.exp (∑ i ∈ Finset.range n, g (gsTest d i) ^ 2 / 2) := by
  unfold wickDensity gsField gsVar
  refine Real.exp_le_exp.2 ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (g (gsTest d i) - γ * kernelPot (gsTest d i) x)]

theorem gsWick_eq (γ : ℝ) (n : ℕ) (g : DistRd d) :
    gsWick γ n g = volume.withDensity fun x => ENNReal.ofReal (wickDensity γ n g x) := rfl

instance isLocallyFiniteMeasure_gsWick (γ : ℝ) (n : ℕ) (g : DistRd d) : IsLocallyFiniteMeasure (gsWick γ n g) := by
  set C : ℝ := Real.exp (∑ i ∈ Finset.range n, g (gsTest d i) ^ 2 / 2)
  refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  rw [gsWick_eq, withDensity_apply _ measurableSet_ball]
  calc ∫⁻ y in Metric.ball x 1, ENNReal.ofReal (wickDensity γ n g y) ≤ ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal C :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (wickDensity_le γ n g y)
    _ = ENNReal.ofReal C * volume (Metric.ball x 1) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem measurable_wickDensity (γ : ℝ) (n : ℕ) (g : DistRd d) : Measurable (wickDensity γ n g) := by
  unfold wickDensity gsField
  exact ((Finset.measurable_sum _ fun i _ => (measurable_kernelPot _).const_mul _).const_mul γ |>.sub
    ((measurable_gsVar d n).const_mul _)).exp

theorem integral_gsWick (γ : ℝ) (n : ℕ) (g : DistRd d) (f : Rd d → ℝ) :
    ∫ x, f x ∂(gsWick γ n g) = ∫ x, wickDensity γ n g x * f x := by
  have hm : Measurable fun x => ENNReal.ofReal (wickDensity γ n g x) :=
    (measurable_wickDensity γ n g).ennreal_ofReal
  rw [gsWick_eq, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (wickDensity_pos γ n g x).le, smul_eq_mul]

theorem measurable_integral_gsWick (γ : ℝ) (n : ℕ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable fun g : DistRd d => ∫ x, f x ∂(gsWick γ n g) := by
  simp_rw [integral_gsWick]
  have h : Measurable fun p : DistRd d × Rd d => wickDensity γ n p.1 p.2 * f p.2 :=
    (measurable_wickDensity_uncurry γ n).mul (hf.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

/-! ### The maps -/

/-- `𝔐_γ` is measurable (Theorem L1.22(a)). -/
theorem measurable_wickGMC (γ : ℝ) : Measurable (wickGMC (d := d) γ) := by
  have e : wickGMC (d := d) γ = fun g => vagueLim fun n => gsWick γ n g := rfl
  rw [e]
  exact measurable_vagueLim (μs := fun n g => gsWick γ n g) (fun k x => inferInstance)
    fun k f hf _ => measurable_integral_gsWick γ k hf.measurable

theorem measurable_measure_withDensity {w : Rd d → ℝ≥0∞} (hw : Measurable w) :
    Measurable fun μ : Measure (Rd d) => μ.withDensity w := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  exact Measure.measurable_lintegral (hw.indicator hs)

theorem measurable_smul_measure {X : Type*} [MeasurableSpace X] {c : X → ℝ≥0∞} {ν : X → Measure (Rd d)}
    (hc : Measurable c) (hν : Measurable ν) : Measurable fun x => c x • ν x := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hc.mul ((Measure.measurable_coe hs).comp hν)

theorem measurable_sphereAvg_one_zero (d : ℕ) : Measurable fun g : DistRd d => sphereAvg g 1 0 :=
  measurable_sphereAvg_left 1 0

/-- **The canonical map is measurable** (Theorem L1.22(a); prototype `measurable_canonGMC`). -/
theorem measurable_canonGMC' (α : ℝ) : Measurable (canonGMC (d := d) α) := by
  have hs := measurable_sphereAvg_one_zero d
  have hA : Measurable fun g : DistRd d => addConst g (-sphereAvg g 1 0) :=
    measurable_addConst.comp (measurable_id.prodMk hs.neg)
  have hW := (measurable_wickGMC (d := d) α).comp hA
  have hD := (measurable_measure_withDensity ((measurable_gmcWeight d α).ennreal_ofReal)).comp hW
  exact measurable_smul_measure ((hs.const_mul α).exp.ennreal_ofReal) hD

theorem measurable_gmcAddFun (α : ℝ) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable fun g : DistRd d => gmcAddFun α g f :=
  (measurable_measure_withDensity ((hf.const_mul α).exp.ennreal_ofReal)).comp (measurable_canonGMC' α)

theorem measurable_gmcLog (α β : ℝ) (x₀ : Rd d) : Measurable (gmcLog (d := d) α β x₀) :=
  (measurable_measure_withDensity (Measurable.indicator
    ((measurable_id.sub_const x₀).norm.pow_const _).ennreal_ofReal (measurableSet_singleton x₀).compl)).comp
    (measurable_canonGMC' α)

/-- **Constants** (Theorem L1.22(c); prototype `canonGMC_addConst`): `Ψ_α(g + c) = e^{αc} Ψ_α(g)` whenever
`(g + c)_1(0) = g_1(0) + c`. -/
theorem canonGMC_addConst' (α : ℝ) (g : DistRd d) (hg : ∀ c, sphereAvg (addConst g c) 1 0 = sphereAvg g 1 0 + c)
    (c : ℝ) : canonGMC α (addConst g c) = ENNReal.ofReal (Real.exp (α * c)) • canonGMC α g := by
  unfold canonGMC
  rw [hg c, addConst_addConst, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show c + -(sphereAvg g 1 0 + c) = -sphereAvg g 1 0 by ring, show α * c + α * sphereAvg g 1 0 =
      α * (sphereAvg g 1 0 + c) by ring]

end LBMHigherDim
