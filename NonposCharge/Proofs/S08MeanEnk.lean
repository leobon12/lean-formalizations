import NonposCharge.Proofs.S08MeanMas

/-!
# Proposition 8.5 (`prop:conc`), part 12: integrals of the kernel

`lint_bk_u`, `lint_bk_y`: the integral of `k_{0,n,z}(σ,y)` over `z` or `y`. `lint_graph`: Tonelli's theorem for averages over a graph.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} (K : NoiseKernel d)

/-- `∫ K` -/
def Ki : ℝ := ∫ x, K.1 x

theorem Ki_nonneg : 0 ≤ Ki K := integral_nonneg fun x => K.2.nonneg x

theorem lint_K {σ : ℝ} (hσ : 0 < σ) : ∫⁻ w : Space d, ENNReal.ofReal (K.1 (σ⁻¹ • w)) = ENNReal.ofReal (σ ^ d * Ki K) := by
  have hc : Continuous fun w : Space d => K.1 (σ⁻¹ • w) := K.2.contDiff.continuous.comp (continuous_const_smul _)
  have hi : Integrable fun w : Space d => K.1 (σ⁻¹ • w) :=
    (K.2.contDiff.continuous.integrable_of_hasCompactSupport K.2.hasCompactSupport).comp_smul (inv_ne_zero hσ.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => K.2.nonneg _), Measure.integral_comp_smul]
  congr 1
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hσ d), smul_eq_mul]; rfl

/-- the total mass of `k_{0,n,z}(σ,·)` -/
def cs (d : ℕ) (σ : ℝ) : ℝ := σ ^ (-((d : ℝ) + 1) / 2)

theorem cs_nonneg {σ : ℝ} (hσ : 0 < σ) : 0 ≤ cs d σ := Real.rpow_nonneg hσ.le _

theorem cs_mul_le (hd : 3 ≤ d) {σ : ℝ} (hσ : 0 < σ) (h1 : σ ≤ 1) : cs d σ * σ ^ d ≤ σ := by
  rw [cs, ← Real.rpow_natCast σ d, ← Real.rpow_add hσ]
  conv_rhs => rw [← Real.rpow_one σ]
  refine Real.rpow_le_rpow_of_exponent_ge hσ h1 ?_
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem cs_sq {σ : ℝ} (hσ : 0 < σ) : cs d σ * (cs d σ * σ ^ d) = σ⁻¹ := by
  rw [cs, ← Real.rpow_natCast σ d, ← Real.rpow_add hσ, ← Real.rpow_add hσ, ← Real.rpow_neg_one]
  congr 1; ring

variable {K} {n : ℕ}

theorem lint_bk_u (z : Space d) {q : ℝ × Space d} (hq : q.1 ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1) :
    ∫⁻ u, ENNReal.ofReal (bk K n (z + u) q) = ENNReal.ofReal (cs d q.1 * (q.1 ^ d * Ki K)) := by
  have h0 : 0 < q.1 := (scale_pos _).trans hq.1
  simp only [bk_of_mem K n _ hq, ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (cs_nonneg h0), ← lint_K K h0]
  congr 1
  refine (lintegral_congr fun u => ?_).trans (lintegral_add_right_eq_self (fun w => ENNReal.ofReal (K.1 (q.1⁻¹ • w))) (z - q.2))
  rw [show z + u - q.2 = u + (z - q.2) by abel]

theorem lint_bk_y (z : Space d) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(n : ℝ))) 1) :
    ∫⁻ y, ENNReal.ofReal (bk K n z (σ, y)) = ENNReal.ofReal (cs d σ * (σ ^ d * Ki K)) := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  have h1 : ∀ y : Space d, bk K n z (σ, y) = σ ^ (-((d : ℝ) + 1) / 2) * K.1 (σ⁻¹ • (z - y)) := fun y => bk_of_mem K n z (q := (σ, y)) hσ
  simp only [h1, ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (cs_nonneg h0), ← lint_K K h0]
  congr 1
  exact lintegral_sub_left_eq_self (fun w => ENNReal.ofReal (K.1 (σ⁻¹ • w))) z

/-- Tonelli's theorem for averages over a graph. -/
theorem lint_graph {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (ξ : ℝ) (a n : ℕ) (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d)
    {κ : X → Space d → ℝ} (hκ : Measurable (Function.uncurry κ)) (h0 : ∀ x z, 0 ≤ κ x z) {B : ℝ} (hB : ∀ x z, κ x z ≤ B) {c : ℝ}
    (hc : ∀ z, ∫⁻ x, ENNReal.ofReal (κ x z) ∂μ = ENNReal.ofReal c) :
    ∫⁻ x, ENNReal.ofReal (∫ z in A, dens ξ a (f n) z * κ x z ∂(H1 d)) ∂μ = ENNReal.ofReal (lr ξ a n f A * c) := by
  have := isFinite_graph hA
  have hd := measurable_dens ξ a (f n).continuous
  have hi : ∀ x, IntegrableOn (fun z => dens ξ a (f n) z * κ x z) A (H1 d) := fun x =>
    (integrableOn_dens ξ a (f n) hA).mul_bdd (c := B) (hκ.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (h0 _ _)]; exact hB _ _)
  have h1 : ∀ x, ENNReal.ofReal (∫ z in A, dens ξ a (f n) z * κ x z ∂(H1 d)) = ∫⁻ z in A, ENNReal.ofReal (dens ξ a (f n) z) * ENNReal.ofReal (κ x z) ∂(H1 d) := fun x => by
    rw [ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ fun z => mul_nonneg (dens_nonneg _ _ _ _) (h0 _ _))]
    simp only [ENNReal.ofReal_mul (dens_nonneg _ _ _ _)]
  have h2 : Measurable (Function.uncurry fun x z => ENNReal.ofReal (dens ξ a (f n) z) * ENNReal.ofReal (κ x z)) :=
    (hd.comp measurable_snd).ennreal_ofReal.mul hκ.ennreal_ofReal
  simp only [h1]
  rw [lintegral_lintegral_swap h2.aemeasurable]
  have h3 : ∀ z, ∫⁻ x, ENNReal.ofReal (dens ξ a (f n) z) * ENNReal.ofReal (κ x z) ∂μ = ENNReal.ofReal (dens ξ a (f n) z) * ENNReal.ofReal c := fun z => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hc]
  simp only [h3]
  rw [lintegral_mul_const _ hd.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_dens ξ a (f n) hA) (ae_of_all _ fun z => dens_nonneg _ _ _ _),
    ← lr_eq, ENNReal.ofReal_mul (show 0 ≤ lr ξ a n f A from ENNReal.toReal_nonneg)]

theorem measurable_comp₂ {X U T : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace T] {κ : U → T → ℝ} (hκ : Measurable (Function.uncurry κ))
    {g : X → U} (hg : Measurable g) {h : X → T} (hh : Measurable h) : Measurable fun x => κ (g x) (h x) := hκ.comp (hg.prodMk hh)

theorem measurable_bk_u (q : ℝ × Space d) : Measurable (Function.uncurry fun (u z : Space d) => bk K n (z + u) q) :=
  measurable_comp₂ (κ := bk K n) (measurable_bk K n) (measurable_snd.add measurable_fst) measurable_const

theorem measurable_bk_y (u : Space d) (σ : ℝ) : Measurable (Function.uncurry fun (y z : Space d) => bk K n (z + u) (σ, y)) :=
  measurable_comp₂ (κ := bk K n) (measurable_bk K n) (measurable_snd.add_const u) (measurable_const.prodMk measurable_fst)

end NonposCharge.Proofs.Mean
