import GMCTilings.Prototype.GMC
import HigherDimLQGMetric.Field.Bump
import HigherDimLQGMetric.Field.Measurable

/-!
# The mollifier of Definition 4.B and the mollified field (block D, ruling G8)

`mollTest δ x y = δ^{-d} ρ((y - x)/δ)` with `ρ = mollTest 1 0` (`mollTest_apply_eq`): radial, nonnegative, of unit mass, supported in the
unit ball. `(δ, x) ↦ mollTest δ x` is continuous into `𝓓(ℝ^d)` on `δ > 0` (`continuousOn_mollTest`), so `h^{(δ)}(x) = h (mollTest δ x)` is
jointly continuous in `(δ, x)` for every distribution `h` (`continuousOn_mollField`) and jointly measurable in `(h, δ, x)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal Distributions

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

local notation "P₀" => HigherDimLQGMetric.radialProfile

/-- `ρ`: the radial mollifier at scale `1`, centred at `0`. -/
noncomputable def rhoM (d : ℕ) : TestRd d := mollTest 1 0

/-- The mollified field `h^{(δ)}(x) = h(ρ_δ(x - ·))`. -/
noncomputable def mollField (h : DistRd d) (δ : ℝ) (x : Rd d) : ℝ := h (mollTest δ x)

theorem mollTest_apply_of_ne {δ : ℝ} (hδ : δ ≠ 0) (x y : Rd d) :
    mollTest δ x y = (∫ w, P₀ d ((2 / δ) • (w - x)))⁻¹ * P₀ d ((2 / δ) • (y - x)) := by
  unfold mollTest
  simp only [hδ, ↓reduceDIte]
  rfl

theorem integral_profile_scale {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    ∫ w, P₀ d ((2 / δ) • (w - x)) = ((2 / δ) ^ d)⁻¹ * ∫ w, P₀ d w := by
  rw [integral_sub_right_eq_self (fun w => P₀ d ((2 / δ) • w)) x,
    Measure.integral_comp_smul_of_nonneg volume (fun w => P₀ d w) _ (hR := by positivity),
    finrank_rd, smul_eq_mul]

theorem mollTest_apply_pos {δ : ℝ} (hδ : 0 < δ) (x y : Rd d) :
    mollTest δ x y = (2 / δ) ^ d * (∫ w, P₀ d w)⁻¹ * P₀ d ((2 / δ) • (y - x)) := by
  rw [mollTest_apply_of_ne hδ.ne', integral_profile_scale hδ, mul_inv, inv_inv]

theorem rhoM_apply (u : Rd d) : rhoM d u = 2 ^ d * (∫ w, P₀ d w)⁻¹ * P₀ d ((2 : ℝ) • u) := by
  have := mollTest_apply_pos (d := d) one_pos 0 u
  simpa [rhoM] using this

/-- `mollTest δ x y = δ^{-d} ρ((y - x)/δ)`. -/
theorem mollTest_apply_eq {δ : ℝ} (hδ : 0 < δ) (x y : Rd d) :
    mollTest δ x y = (δ ^ d)⁻¹ * rhoM d (δ⁻¹ • (y - x)) := by
  rw [mollTest_apply_pos hδ, rhoM_apply, smul_smul, div_pow, div_eq_mul_inv (2 : ℝ) δ]
  ring

theorem mollTest_eq_smul_pull {δ : ℝ} (hδ : 0 < δ) (x : Rd d) :
    mollTest δ x = (δ ^ d)⁻¹ • testAffinePull δ x (rhoM d) := by
  ext y
  rw [mollTest_apply_eq hδ]
  simp [testAffinePull_apply hδ.ne']

theorem rhoM_nonneg (u : Rd d) : 0 ≤ rhoM d u := by
  rw [rhoM_apply]
  have h1 := integral_radialProfile_pos (d := d)
  have h2 := radialProfile_nonneg (d := d) ((2 : ℝ) • u)
  exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 h1.le)) h2

theorem mollTest_nonneg {δ : ℝ} (hδ : 0 < δ) (x y : Rd d) : 0 ≤ mollTest δ x y := by
  rw [mollTest_apply_eq hδ]
  exact mul_nonneg (by positivity) (rhoM_nonneg _)

theorem rhoM_eq_zero {u : Rd d} (hu : 1 ≤ ‖u‖) : rhoM d u = 0 := by
  rw [rhoM_apply, radialProfile_eq_zero, mul_zero]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

theorem rhoM_eq_of_norm_eq {u v : Rd d} (h : ‖u‖ = ‖v‖) : rhoM d u = rhoM d v := by
  rw [rhoM_apply, rhoM_apply, radialProfile_eq_of_norm_eq (y := (2 : ℝ) • u) (w := (2 : ℝ) • v)]
  simp only [norm_smul, h]

theorem rhoM_neg (u : Rd d) : rhoM d (-u) = rhoM d u :=
  rhoM_eq_of_norm_eq (norm_neg u)

theorem mollTest_eq_zero {δ : ℝ} (hδ : 0 < δ) {x y : Rd d} (h : δ ≤ ‖y - x‖) : mollTest δ x y = 0 := by
  rw [mollTest_apply_eq hδ, rhoM_eq_zero, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
  exact (one_le_inv_mul₀ hδ).2 h

theorem mollTest_comm {δ : ℝ} (hδ : 0 < δ) (x y : Rd d) : mollTest δ x y = mollTest δ y x := by
  rw [mollTest_apply_eq hδ, mollTest_apply_eq hδ, ← neg_sub x y, smul_neg, rhoM_neg]

theorem integral_rhoM : ∫ u, rhoM d u = 1 := by
  simp_rw [rhoM_apply]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun w => P₀ d w) _ (hR := by norm_num), finrank_rd,
    smul_eq_mul]
  have h1 := (integral_radialProfile_pos (d := d)).ne'
  field_simp

theorem integral_mollTest {δ : ℝ} (hδ : 0 < δ) (x : Rd d) : ∫ y, mollTest δ x y = 1 := by
  simp_rw [mollTest_apply_eq hδ]
  rw [integral_const_mul, integral_sub_right_eq_self (fun w => rhoM d (δ⁻¹ • w)) x,
    Measure.integral_comp_smul_of_nonneg volume (fun w => rhoM d w) _ (hR := by positivity), finrank_rd,
    integral_rhoM, smul_eq_mul, mul_one, inv_pow, inv_inv]
  exact inv_mul_cancel₀ (by positivity)

theorem continuous_rhoM : Continuous (rhoM d) := (rhoM d).continuous

theorem integrable_mollTest (δ : ℝ) (x : Rd d) : Integrable (mollTest δ x) := integrable_testOn _

/-- At dyadic scales the mollifier is the library's `bumpTest`. -/
theorem mollTest_two_pow_inv (n : ℕ) (x : Rd d) : mollTest ((2 : ℝ) ^ n)⁻¹ x = bumpTest n x := by
  ext y
  rw [mollTest_apply_pos (by positivity), bumpTest_apply]
  have e : (2 : ℝ) / ((2 : ℝ) ^ n)⁻¹ = 2 ^ (n + 1) := by
    rw [div_inv_eq_mul, pow_succ]; ring
  rw [e]

/-! ### Continuity into `𝓓(ℝ^d)` -/

theorem iteratedFDeriv_pull (φ : TestRd d) (i : ℕ) (r : ℝ) (z y : Rd d) :
    iteratedFDeriv ℝ i (φ ∘ affMap r z) y = (r⁻¹) ^ i • iteratedFDeriv ℝ i φ (r⁻¹ • (y - z)) := by
  rw [iteratedFDeriv_comp_affMap r z φ.contDiff i y, affMap_eq]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, affLin, smul_apply,
    ContinuousLinearMap.id_apply]
  have := (iteratedFDeriv ℝ i φ (r⁻¹ • (y - z))).map_smul_univ (fun _ => r⁻¹) v
  simpa [Finset.prod_const] using this

/-- `(r, z) ↦ φ((· - z)/r)` is continuous into `𝓓(ℝ^d)` on `r > 0`. -/
theorem continuousOn_testAffinePull (φ : TestRd d) :
    ContinuousOn (fun p : ℝ × Rd d => testAffinePull p.1 p.2 φ) (Ioi 0 ×ˢ univ) := by
  rintro ⟨r₀, z₀⟩ ⟨hr₀, -⟩
  have hr₀ : 0 < r₀ := hr₀
  refine ContinuousAt.continuousWithinAt ?_
  let S : Set (ℝ × Rd d) := Icc (r₀ / 2) (2 * r₀) ×ˢ Metric.closedBall z₀ 1
  have hScomp : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScomp
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  let K : Compacts (Rd d) := ⟨Metric.closedBall 0 (‖z₀‖ + 1 + 2 * r₀ * |R|), isCompact_closedBall _ _⟩
  have hSr : ∀ p : S, 0 < (p : ℝ × Rd d).1 := fun p => by
    have := p.2.1.1
    have : 0 < r₀ / 2 := by positivity
    linarith
  have hs : ∀ p : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Rd d => φ ((p : ℝ × Rd d).1⁻¹ • (y - (p : ℝ × Rd d).2))) :=
    fun p => φ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hK : ∀ p : S, ∀ y ∉ (K : Set (Rd d)), φ ((p : ℝ × Rd d).1⁻¹ • (y - (p : ℝ × Rd d).2)) = 0 := by
    intro p y hy
    refine image_eq_zero_of_notMem_tsupport fun hmem => hy ?_
    have h1 := hR _ hmem
    have hp := hSr p
    have hp2 : (p : ℝ × Rd d).1 ≤ 2 * r₀ := p.2.1.2
    have hz : ‖(p : ℝ × Rd d).2 - z₀‖ ≤ 1 := by
      have := p.2.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp] at h1
    have h2 : ‖y - (p : ℝ × Rd d).2‖ ≤ 2 * r₀ * |R| :=
      h1.trans (mul_le_mul hp2 (le_abs_self R) (by
        have h0 : 0 ≤ ‖(p : ℝ × Rd d).1⁻¹ • (y - (p : ℝ × Rd d).2)‖ := norm_nonneg _
        exact h0.trans (hR _ hmem)) (by positivity))
    have h3 : ‖y‖ ≤ ‖y - (p : ℝ × Rd d).2‖ + ‖(p : ℝ × Rd d).2 - z₀‖ + ‖z₀‖ := by
      calc ‖y‖ = ‖(y - (p : ℝ × Rd d).2) + ((p : ℝ × Rd d).2 - z₀) + z₀‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
    show y ∈ Metric.closedBall 0 (‖z₀‖ + 1 + 2 * r₀ * |R|)
    rw [mem_closedBall_zero_iff]
    linarith
  have hD : ∀ i : ℕ, Continuous fun p : S × Rd d =>
      iteratedFDeriv ℝ i (fun y : Rd d => φ ((p.1 : ℝ × Rd d).1⁻¹ • (y - (p.1 : ℝ × Rd d).2))) p.2 := by
    intro i
    have e : (fun p : S × Rd d =>
        iteratedFDeriv ℝ i (fun y : Rd d => φ ((p.1 : ℝ × Rd d).1⁻¹ • (y - (p.1 : ℝ × Rd d).2))) p.2) =
        fun p : S × Rd d => ((p.1 : ℝ × Rd d).1⁻¹) ^ i • iteratedFDeriv ℝ i φ
          ((p.1 : ℝ × Rd d).1⁻¹ • (p.2 - (p.1 : ℝ × Rd d).2)) := by
      funext p
      rw [← iteratedFDeriv_pull φ i]
      congr 1
    rw [e]
    have hinv : Continuous fun p : S × Rd d => ((p.1 : ℝ × Rd d).1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => (hSr p.1).ne'
    refine (hinv.pow i).smul ?_
    exact (φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (hinv.smul (by fun_prop))
  have hc := continuous_testFamK K (fun (p : S) (y : Rd d) => φ ((p : ℝ × Rd d).1⁻¹ • (y - (p : ℝ × Rd d).2))) hs hK hD
  have e : (fun p : S => testAffinePull (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 φ) = ofSuppRd K ∘ testFamK K _ hs hK := by
    funext p
    refine TestFunction.ext fun y => ?_
    show testAffinePull (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 φ y = φ ((p : ℝ × Rd d).1⁻¹ • (y - (p : ℝ × Rd d).2))
    rw [testAffinePull_apply (hSr p).ne']
  have h2 : Continuous fun p : S => testAffinePull (p : ℝ × Rd d).1 (p : ℝ × Rd d).2 φ := by
    rw [e]; exact (ofSuppRd K).continuous.comp hc
  refine (continuousOn_iff_continuous_domRestrict.2 h2).continuousAt ?_
  exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Metric.closedBall_mem_nhds _ one_pos)

/-- `(δ, x) ↦ mollTest δ x` is continuous into `𝓓(ℝ^d)` on `δ > 0`. -/
theorem continuousOn_mollTest :
    ContinuousOn (fun p : ℝ × Rd d => mollTest p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have h := continuousOn_testAffinePull (rhoM d)
  have hinv : ContinuousOn (fun p : ℝ × Rd d => (p.1 ^ d)⁻¹) (Ioi 0 ×ˢ univ) :=
    ContinuousOn.inv₀ (by fun_prop) fun p hp => (pow_pos hp.1 d).ne'
  refine (hinv.smul h).congr fun p hp => ?_
  exact mollTest_eq_smul_pull hp.1 p.2

/-- The mollified field is jointly continuous in `(δ, x)` on `δ > 0`, for every distribution. -/
theorem continuousOn_mollField (h : DistRd d) :
    ContinuousOn (fun p : ℝ × Rd d => mollField h p.1 p.2) (Ioi 0 ×ˢ univ) :=
  (map_continuous h).comp_continuousOn continuousOn_mollTest

theorem continuous_mollField_right (h : DistRd d) {δ : ℝ} (hδ : 0 < δ) : Continuous (mollField h δ) := by
  have := (continuousOn_mollField h).comp_continuous (f := fun x : Rd d => (δ, x)) (by fun_prop)
    (fun x => ⟨hδ, mem_univ _⟩)
  exact this

theorem continuousOn_mollField_left (h : DistRd d) (x : Rd d) :
    ContinuousOn (fun δ => mollField h δ x) (Ioi 0) := by
  have := (continuousOn_mollField h).comp (f := fun δ : ℝ => (δ, x)) (by fun_prop)
    (fun δ hδ => ⟨hδ, mem_univ _⟩)
  exact this

theorem measurable_mollField_left (δ : ℝ) (x : Rd d) : Measurable fun h : DistRd d => mollField h δ x :=
  measurable_distOn_apply _

/-- `(h, x) ↦ h^{(δ)}(x)` is jointly measurable. -/
theorem measurable_mollField_uncurry {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : DistRd d × Rd d => mollField p.1 δ p.2 := by
  have := measurable_uncurry_of_continuous_of_measurable (u := fun (x : Rd d) (h : DistRd d) =>
      mollField h δ x) (fun h => continuous_mollField_right h hδ)
    (fun x => measurable_mollField_left δ x)
  exact this.comp measurable_swap

end GMCTilings
