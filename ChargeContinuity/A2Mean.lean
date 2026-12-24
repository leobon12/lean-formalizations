import ChargeContinuity.A2Field

/-!
# The averages `m_{z,r} = (g(z + r·), φ)` for an arbitrary density `φ`

The library `StrongConfluence.Gbd*` has these facts for one fixed density (`Nrm.rho0`); here they are for every density.

* `mean_eq`: `mean φ hr z g = g (tst φ r z)`; `continuous_mean`, `measurable_mean`; `mean_addC`; `mean_zoom`: the average in the coordinates `z + r·`
* **(e), first half**: `mean_sub_law`: for every whole-space field `h` the difference `m_{z,r}(φ) - m_{z',r'}(ψ)` is a centered normal variable whose variance is bounded for comparable scales and `|z - z'| ≤ A r`; `mean_sub_tail`: its Gaussian tail
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup IsKernelRadius)
open HigherDimLQGMetric (affineComp ofCont affinePt testAffinePull testAffinePull_apply integral_testAffinePull)
open StrongConfluence.Gbd (exists_supp exists_sup fv exists_fine_bound exists_coarseInt_bound field_ae' coarseInt)
open HigherDimLQGMetric (integrable_testOn)
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.A2

variable {d : ℕ}

/-- `r^{-d} φ((· - z)/r)` -/
def tst (φ : PinDensity (Space d)) (r : ℝ) (z : Space d) : Test d := (r ^ d)⁻¹ • testAffinePull r z φ.toFun

theorem mean_eq (hd : 0 < d) (φ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z : Space d) (g : Distr d) : mean φ hr z g = g (tst φ r z) := by
  rw [mean, Can.similar_eq hd]; exact HigherDimLQGMetric.affineComp_apply_eq_apply_smul r z g _

theorem tst_apply (φ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z x : Space d) : tst φ r z x = (r ^ d)⁻¹ * φ.toFun (r⁻¹ • (x - z)) := by
  change (r ^ d)⁻¹ * testAffinePull r z φ.toFun x = _
  rw [testAffinePull_apply hr.ne']

theorem tst_nonneg (φ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z x : Space d) : 0 ≤ tst φ r z x := by
  rw [tst_apply φ hr]; exact mul_nonneg (by positivity) (φ.nonneg _)

theorem integral_tst (φ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z : Space d) : ∫ x, tst φ r z x = 1 := by
  change ∫ x, (r ^ d)⁻¹ * testAffinePull r z φ.toFun x = 1
  rw [integral_const_mul, integral_testAffinePull _ hr, φ.mass, mul_one, inv_mul_cancel₀ (by positivity)]

theorem tst_supp {φ : PinDensity (Space d)} {D : ℝ} (hD : ∀ x, D < ‖x‖ → φ.toFun x = 0) {r : ℝ} (hr : 0 < r) {z x : Space d} (hx : r * D + ‖z‖ < ‖x‖) : tst φ r z x = 0 := by
  rw [tst_apply φ hr, hD, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, lt_div_iff₀ hr]
  linarith [norm_sub_norm_le x z, mul_comm D r]

theorem tst_one_apply (φ : PinDensity (Space d)) (y x : Space d) : tst φ 1 y x = φ.toFun (x - y) := by rw [tst_apply φ one_pos, one_pow, inv_one, one_mul, one_smul]

/-- `m_{z,r}(g + c) = m_{z,r}(g) + c` -/
theorem mean_addC (hd : 0 < d) (φ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z : Space d) (g : Distr d) (c : ℝ) : mean φ hr z (addF g fun _ => c) = mean φ hr z g + c := by
  rw [mean, mean, Can.similar_eq hd, Can.similar_eq hd, Nrm.affineComp_addC hr, Pin.addF_const_apply]

theorem measurable_mean (φ : PinDensity (Space d)) (hd : 0 < d) {r : ℝ} (hr : 0 < r) (z : Space d) : Measurable[cylinder ⊤] (mean φ hr z) := by
  have : mean φ hr z = fun g => g (tst φ r z) := funext (mean_eq hd φ hr z)
  rw [this]; exact HigherDimLQGMetric.measurable_distOn_apply (tst φ r z)

/-- `y ↦ m_{y,1}` is continuous, for every distribution `g`. (`Gbd.continuous_pair_tst`, for every density.) -/
theorem continuous_pair_tst (φ : PinDensity (Space d)) (g : Distribution d) : Continuous fun y : Space d => g (tst φ 1 y) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  let φ₀ : Test d := testAffinePull 1 y₀ φ.toFun
  obtain ⟨R, -, hR⟩ := exists_supp φ₀
  have h1 : Continuous fun y : Space d => g (testAffinePull 1 (HigherDimLQGMetric.l2b_unitProj (y - y₀)) φ₀) :=
    g.continuous.comp ((HigherDimLQGMetric.l2b_continuous_projected_translate φ₀ R hR).comp (continuous_id.sub continuous_const))
  refine h1.continuousAt.congr ?_
  filter_upwards [Metric.closedBall_mem_nhds y₀ one_pos] with y hy
  have h2 : ‖y - y₀‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
  rw [HigherDimLQGMetric.l2b_unitProj_eq_self h2]
  congr 1
  ext x
  rw [tst_one_apply, HigherDimLQGMetric.testAffinePull_one_apply]
  change testAffinePull 1 y₀ φ.toFun (x - (y - y₀)) = _
  rw [HigherDimLQGMetric.testAffinePull_one_apply]
  congr 1; abel

/-- the averages of `g(z + r·)` are the averages of `g` -/
theorem mean_sim (hd : 0 < d) (φ : PinDensity (Space d)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : Space d) (g : Distr d) :
    mean φ hs w (affineComp r z g) = mean φ (mul_pos hr hs) (z + r • w) g := by
  rw [mean, mean, Can.similar_eq hd, Can.similar_eq hd, HigherDimLQGMetric.affineComp_affineComp, add_comm z]

theorem continuous_mean (φ : PinDensity (Space d)) (hd : 0 < d) {r : ℝ} (hr : 0 < r) (g : Distr d) : Continuous fun z => mean φ hr z g := by
  have h : (fun z => mean φ hr z g) = fun z => (affineComp r 0 g : Distribution d) (tst φ 1 (r⁻¹ • z)) := funext fun z => by
    rw [← mean_eq hd φ one_pos, mean_sim hd φ hr one_pos, zero_add, smul_inv_smul₀ hr.ne']
    congr 1; exact (mul_one r).symm
  rw [h]
  exact (continuous_pair_tst φ _).comp (continuous_const_smul r⁻¹)

section Noise
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the average in the coordinates `z + r·` -/
theorem mean_zoom (φ : PinDensity (Space d)) (S : Setup K P) (z w : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ω : Ω) :
    mean φ hs w (Noi.field (Noi.zoom S z hr) ω) = mean φ (mul_pos hr hs) (z + r • w) (Noi.field S ω) - Noi.H S r ω z := by
  rw [Noi.field_zoom, mean_addC (NeZero.pos d), mean_sim (NeZero.pos d) φ hr hs, sub_eq_add_neg]

theorem mean_ae (φ : PinDensity (Space d)) (S : Setup K P) {r : ℝ} (hr : 0 < r) (z : Space d) : (fun ω => mean φ hr z (Noi.field S ω)) =ᵐ[P] S.W (fv K (tst φ r z)) := by
  simp only [mean_eq (NeZero.pos d) φ hr]
  exact field_ae' S (tst φ r z)

variable (K) in
/-- the vectors of the averages at bounded places and at scales in `[A⁻¹, A]` are bounded -/
theorem exists_fv_bound (φ : PinDensity (Space d)) {A : ℝ} (hA : 1 ≤ A) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℝ) (w : Space d), 0 < s → s⁻¹ ≤ A → s ≤ A → ‖w‖ ≤ A → ‖fv K (tst φ s w)‖ ≤ B := by
  obtain ⟨D, hD0, hD⟩ := exists_supp φ.toFun
  obtain ⟨M, hM0, hM⟩ := exists_sup φ.toFun
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fine_bound K ⟨1, zero_lt_one⟩ (A * D + A)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_coarseInt_bound K (A * D + A)
  refine ⟨C₁ * (A ^ d * M) + C₂, by positivity, fun s w hs hs1 hs2 hw => ?_⟩
  have hsup : ∀ x, A * D + A < ‖x‖ → tst φ s w x = 0 := fun x hx => tst_supp hD hs (by nlinarith)
  refine (norm_add_le _ _).trans (add_le_add (h₁ _ _ (by positivity) (fun x => ?_) hsup) (h₂ _ (tst_nonneg φ hs w) (integral_tst φ hs w) hsup))
  rw [tst_apply φ hs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s ^ d)⁻¹)]
  refine mul_le_mul ?_ (hM _) (abs_nonneg _) (by positivity)
  rw [← inv_pow]
  exact pow_le_pow_left₀ (by positivity) hs1 d

end Noise

/-- the test of the difference of two averages has integral zero -/
theorem integral_tst_sub (φ ψ : PinDensity (Space d)) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (z z' : Space d) : ∫ x, (tst φ r z - tst ψ r' z') x = 0 := by
  change ∫ x, (tst φ r z x - tst ψ r' z' x) = 0
  rw [integral_sub (integrable_testOn _) (integrable_testOn _), integral_tst φ hr, integral_tst ψ hr', sub_self]

/-- **(e), first half.** For every whole-space field `h` (so also for the field pinned on the sphere), any two densities `φ, ψ`, comparable scales and `|z - z'| ≤ A r`: `m_{z,r} - m_{z',r'}` is centered normal with bounded variance. -/
theorem mean_sub_law (hd : 1 ≤ d) (φ ψ : PinDensity (Space d)) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distr d}, IsWholeSpaceField h P → ∀ {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (z z' : Space d),
      r ≤ A * r' → r' ≤ A * r → ‖z - z'‖ ≤ A * r → ∃ v : ℝ≥0, (v : ℝ) ≤ C ∧ P.map (fun ω => mean φ hr z (h ω) - mean ψ hr' z' (h ω)) = gaussianReal 0 v := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨K, -, -⟩ := Noi.exists_kernel d
  set A' := max A 1 with hA'
  obtain ⟨B, hB, hφ⟩ := exists_fv_bound K φ (le_max_right A 1)
  obtain ⟨B', hB', hψ⟩ := exists_fv_bound K ψ (le_max_right A 1)
  refine ⟨(B + B') ^ 2 + 1, by positivity, fun {Ω _ P _ h} hh {r r'} hr hr' z z' h1 h2 h3 => ?_⟩
  let δ : {δ : 𝓓((⊤ : Opens (Space d)), ℝ) // ∫ x, δ x = 0} := ⟨tst φ r z - tst ψ r' z', integral_tst_sub φ ψ hr hr' z z'⟩
  have e : ∀ g : Distr d, mean φ hr z g - mean ψ hr' z' g = g δ.1 := fun g => by rw [mean_eq hd, mean_eq hd]; exact (map_sub g _ _).symm
  have hv : ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr d}, IsWholeSpaceField h P → Var[fun ω => h ω δ.1; P] = ∫ x, ∫ y, δ.1 x * (-Real.log ‖x - y‖) * δ.1 y := fun hh => by
    rw [← hh.covariance_eq δ δ, covariance_self (hh.gaussian.hasGaussianLaw_eval δ).aemeasurable]
  let S := Noi.canon K
  have hS := Noi.isWholeSpaceField S
  have hvS : Var[fun ω => Noi.field S ω δ.1; Noi.P₀ d] = ∫ x, ∫ y, δ.1 x * (-Real.log ‖x - y‖) * δ.1 y := by
    rw [← hS.covariance_eq δ δ, covariance_self (hS.gaussian.hasGaussianLaw_eval δ).aemeasurable]
  have hbd : Var[fun ω => h ω δ.1; P] ≤ (B + B') ^ 2 := by
    rw [hv hh, ← hvS]
    have e2 : (fun ω => Noi.field S ω δ.1) = fun ω => mean φ one_pos 0 (Noi.field (Noi.zoom S z hr) ω) - mean ψ (div_pos hr' hr) (r⁻¹ • (z' - z)) (Noi.field (Noi.zoom S z hr) ω) := funext fun ω => by
      rw [mean_zoom, mean_zoom, ← e, sub_sub_sub_cancel_right]
      congr 1
      · rw [mean_eq hd, mean_eq hd, mul_one, smul_zero, add_zero]
      · rw [mean_eq hd, mean_eq hd, mul_div_cancel₀ _ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel]
    rw [e2, Gbd.var_sub (Noi.zoom S z hr) (mean_ae φ _ one_pos 0) (mean_ae ψ _ (div_pos hr' hr) _)]
    have hAA : A ≤ A' := le_max_left _ _
    have h1A : (1 : ℝ) ≤ A' := le_max_right _ _
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hφ 1 0 one_pos (by rwa [inv_one]) h1A (by rw [norm_zero]; linarith)) (hψ _ _ (div_pos hr' hr) ?_ ?_ ?_))) 2
    · rw [inv_div, div_le_iff₀ hr']; exact h1.trans (mul_le_mul_of_nonneg_right hAA hr'.le)
    · rw [div_le_iff₀ hr]; exact h2.trans (mul_le_mul_of_nonneg_right hAA hr.le)
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_le_iff₀ hr, norm_sub_rev]
      exact h3.trans (mul_le_mul_of_nonneg_right hAA hr.le)
  refine ⟨(Var[fun ω => h ω δ.1; P]).toNNReal, by rw [Real.coe_toNNReal _ (variance_nonneg _ _)]; linarith, ?_⟩
  simp only [e]
  exact (GaussianLQG.hasLaw_of_hasGaussianLaw (hh.gaussian.hasGaussianLaw_eval δ) (hh.centered δ)).map_eq

/-- the tail of the difference of two averages -/
theorem mean_sub_tail (hd : 1 ≤ d) (φ ψ : PinDensity (Space d)) (A : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distr d}, IsWholeSpaceField h P → ∀ {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (z z' : Space d),
      r ≤ A * r' → r' ≤ A * r → ‖z - z'‖ ≤ A * r → ∀ u : ℝ, 0 ≤ u → P {ω | u < |mean φ hr z (h ω) - mean ψ hr' z' (h ω)|} ≤ ENNReal.ofReal (2 * Real.exp (-c * u ^ 2)) := by
  obtain ⟨C, hC, H⟩ := mean_sub_law hd φ ψ A
  refine ⟨1 / (2 * C), by positivity, fun {Ω _ P _ h} hh {r r'} hr hr' z z' h1 h2 h3 u hu => ?_⟩
  obtain ⟨v, hv, hlaw⟩ := H hh hr hr' z z' h1 h2 h3
  have hm : Measurable fun ω => mean φ hr z (h ω) - mean ψ hr' z' (h ω) :=
    (((measurable_mean φ hd hr z).comp hh.measurable)).sub ((measurable_mean ψ hd hr' z').comp hh.measurable)
  have hL : HasLaw (fun ω => mean φ hr z (h ω) - mean ψ hr' z' (h ω)) (gaussianReal 0 v) P := ⟨hm.aemeasurable, hlaw⟩
  have h0 : ∫ ω, (mean φ hr z (h ω) - mean ψ hr' z' (h ω)) ∂P = 0 := by rw [hL.integral_eq, integral_id_gaussianReal]
  have hV : Var[fun ω => mean φ hr z (h ω) - mean ψ hr' z' (h ω); P] ≤ C := by rw [hL.variance_eq, variance_id_gaussianReal]; exact hv
  refine (HigherDimLQGMetric.w2_gaussian_abs_tail hL.hasGaussianLaw h0 hV (T := u) (s := u / C) (by positivity)).trans (le_of_eq ?_)
  congr 3; field_simp; ring

end ChargeContinuity.A2
