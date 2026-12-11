import ConformalDimension.Brouwer.DetPolynomial
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

/-!
# B2: no C¹ retraction of the closed unit ball onto the unit sphere

Packet PA-6, blueprint A §A9.2 (B2), Milnor–Rogers route, in every finite-dimensional real inner product space `E`.

Suppose `g` is C¹ on an open `U ⊇ B̄(0,1)`, `‖g‖ = 1` on `U` and `g = id` on the unit sphere. For small `t ≥ 0`
the maps `g_t x = x + t (g x - x)` are injective on the ball with positive Jacobian, map the open ball onto
itself up to the sphere, hence `∫_B det Dg_t = vol B` (change of variables). The left side is a polynomial in `t`
(B1), so it equals `vol B` also at `t = 1`; but `det Dg = 0` everywhere (`‖g‖ = 1` forces `range Dg ⊥ g`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Metric Set Filter Topology MeasureTheory Polynomial
open scoped RealInnerProductSpace

namespace ConformalDimension.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `1 + A` is invertible (nonzero determinant) when `‖A‖ < 1`. -/
theorem det_one_add_ne_zero {A : E →L[ℝ] E} (hA : ‖A‖ < 1) : (1 + A).det ≠ 0 := by
  set u := Units.oneSub (-A) (by rwa [norm_neg])
  have hu : (u : E →L[ℝ] E) = 1 + A := by simp [u, Units.val_oneSub, sub_neg_eq_add]
  set e := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have he : ((1 + A : E →L[ℝ] E) : E →ₗ[ℝ] E) = (e.toLinearEquiv : E →ₗ[ℝ] E) := by
    ext v
    simp [e, ContinuousLinearEquiv.unitsEquiv_apply, hu]
  rw [ContinuousLinearMap.det, he]
  exact (LinearEquiv.isUnit_det' _).ne_zero

/-- `det (1 + A) > 0` when `‖A‖ < 1` (intermediate values along `s ↦ det (1 + s A)`). -/
theorem det_one_add_pos {A : E →L[ℝ] E} (hA : ‖A‖ < 1) : 0 < (1 + A).det := by
  set φ : ℝ → ℝ := fun s => (1 + s • A).det with hφ
  have hφc : Continuous φ :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφne : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≠ 0 := fun s hs => by
    refine det_one_add_ne_zero ?_
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖A‖ ≤ 1 * ‖A‖ := by gcongr; exact hs.2
      _ < 1 := by rwa [one_mul]
  have hφ0 : φ 0 = 1 := by
    simp only [φ, zero_smul, add_zero]
    show LinearMap.det ((1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [ContinuousLinearMap.toLinearMap_one, map_one]
  have hφ1 : φ 1 = (1 + A).det := by simp [φ]
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hφc.continuousOn
    (show (0 : ℝ) ∈ Icc (φ 1) (φ 0) from ⟨by rw [hφ1]; exact hneg, by rw [hφ0]; exact zero_le_one⟩)
  exact hφne s hs hs0

/-- If `‖g‖ = 1` near `x` and `g` has derivative `g'` at `x`, then `det g' = 0`: the range of `g'` is orthogonal to
`g x ≠ 0`. -/
theorem det_eq_zero_of_eventually_norm_eq_one {g : E → E} {g' : E →L[ℝ] E} {x : E}
    (hg : HasFDerivAt g g' x) (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1) : g'.det = 0 := by
  have hconst : HasFDerivAt (fun y => ‖g y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h1.mono fun y hy => by simp [hy])
  have hzero := hg.norm_sq.unique hconst
  have hperp : ∀ v, ⟪g x, g' v⟫ = 0 := by
    intro v
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) hzero
    simpa using h
  by_contra hdet
  set e := g'.toContinuousLinearEquivOfDetNeZero hdet
  have hv : g' (e.symm (g x)) = g x := by
    have h := e.apply_symm_apply (g x)
    rwa [← ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] at h
  have h := hperp (e.symm (g x))
  rw [hv, real_inner_self_eq_norm_sq, h1.self_of_nhds] at h
  norm_num at h

/-- The matrix of a continuous linear endomorphism in the basis `Module.finBasis ℝ E` depends continuously on it. -/
theorem continuous_toMatrix_finBasis :
    Continuous fun A : E →L[ℝ] E =>
      LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E) (A : E →ₗ[ℝ] E) :=
  LinearMap.continuous_of_finiteDimensional
    ((LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)).toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℝ)

/-- The determinant of `1 + t • A` through the matrix of `A`. -/
theorem det_one_add_smul_eq_det_toMatrix (A : E →L[ℝ] E) (t : ℝ) :
    (1 + t • A).det = (1 + t • LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)
      (A : E →ₗ[ℝ] E)).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.finBasis ℝ E),
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_one, map_add, map_smul, LinearMap.toMatrix_one]

/-- **B2 (no C¹ retraction).** There is no map `g`, C¹ on an open set `U` containing the closed unit ball, with
`‖g‖ = 1` on `U` and `g = id` on the unit sphere. -/
theorem not_contDiffOn_retraction {U : Set E} (hU : IsOpen U) (hBU : closedBall (0 : E) 1 ⊆ U)
    {g : E → E} (hg : ContDiffOn ℝ 1 g U) (hnorm : ∀ x ∈ U, ‖g x‖ = 1)
    (hid : ∀ x : E, ‖x‖ = 1 → g x = x) : False := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 := hnorm 0 (hBU (mem_closedBall_self zero_le_one))
    rw [Subsingleton.elim (g 0) 0, norm_zero] at h0
    exact zero_ne_one h0
  borelize E
  set μ : Measure E := Measure.addHaar with hμ
  set B := closedBall (0 : E) 1 with hB_def
  have hBc : IsCompact B := isCompact_closedBall 0 1
  have h0B : (0 : E) ∈ B := mem_closedBall_self zero_le_one
  -- the derivative of `g`
  set g' := fderiv ℝ g with hg'_def
  have hgd : ∀ x ∈ U, HasFDerivAt g (g' x) x := fun x hx =>
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hgs : ∀ x ∈ U, HasStrictFDerivAt g (g' x) x := fun x hx =>
    (hg.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt one_ne_zero
  have hg'c : ContinuousOn g' U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hgc : ContinuousOn g U := hg.continuousOn
  obtain ⟨M₀, hM₀⟩ := hBc.exists_bound_of_continuousOn (hg'c.mono hBU)
  have hM₀nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 h0B)
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖g y - g x‖ ≤ M₀ * ‖y - x‖ := fun x hx y hy =>
    (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hgd z (hBU hz)).differentiableAt) hM₀ hx hy
  -- the small parameter
  set t₀ : ℝ := 1 / (2 * (M₀ + 1)) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have ht₀M : t₀ * (M₀ + 1) = 1 / 2 := by
    rw [ht₀]; field_simp
  have ht₀half : t₀ ≤ 1 / 2 := by
    rw [ht₀, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- the deformation `G t = id + t (g - id)` and its derivative
  set G : ℝ → E → E := fun t x => x + t • (g x - x) with hG
  set DG : ℝ → E → (E →L[ℝ] E) := fun t x => 1 + t • (g' x - 1) with hDG
  have hGd : ∀ t, ∀ x ∈ U, HasFDerivAt (G t) (DG t x) x := fun t x hx => by
    have h := (hasFDerivAt_id x).add (((hgd x hx).sub (hasFDerivAt_id x)).const_smul t)
    rw [← ContinuousLinearMap.one_def] at h
    exact h
  have hGs : ∀ t, ∀ x ∈ U, HasStrictFDerivAt (G t) (DG t x) x := fun t x hx => by
    have h := (hasStrictFDerivAt_id x).add
      (((hgs x hx).sub (hasStrictFDerivAt_id x)).const_smul t)
    rw [← ContinuousLinearMap.one_def] at h
    exact h
  have hDGnorm : ∀ t ∈ Icc 0 t₀, ∀ x ∈ B, ‖t • (g' x - 1)‖ ≤ 1 / 2 := fun t ht x hx => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have h1 : ‖g' x - 1‖ ≤ M₀ + 1 := (norm_sub_le _ _).trans (add_le_add (hM₀ x hx) norm_one.le)
    calc t * ‖g' x - 1‖ ≤ t₀ * (M₀ + 1) := mul_le_mul ht.2 h1 (norm_nonneg _) ht₀pos.le
      _ = 1 / 2 := ht₀M
  have hdetpos : ∀ t ∈ Icc 0 t₀, ∀ x ∈ B, 0 < (DG t x).det := fun t ht x hx =>
    det_one_add_pos ((hDGnorm t ht x hx).trans_lt (by norm_num))
  -- injectivity on the ball
  have hinj : ∀ t ∈ Icc 0 t₀, InjOn (G t) B := by
    intro t ht x hx y hy hxy
    have h1 : x - y = t • ((g y - y) - (g x - x)) := by
      simp only [G] at hxy
      rw [smul_sub]
      linear_combination (norm := module) hxy
    have h2 : ‖(g y - y) - (g x - x)‖ ≤ (M₀ + 1) * ‖x - y‖ := by
      have h3 : (g y - y) - (g x - x) = (g y - g x) - (y - x) := by abel
      rw [h3]
      calc ‖(g y - g x) - (y - x)‖ ≤ ‖g y - g x‖ + ‖y - x‖ := norm_sub_le _ _
        _ ≤ M₀ * ‖y - x‖ + ‖y - x‖ := by gcongr; exact hlip x hx y hy
        _ = (M₀ + 1) * ‖x - y‖ := by rw [norm_sub_rev]; ring
    have h4 : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
      calc ‖x - y‖ = t * ‖(g y - y) - (g x - x)‖ := by
            rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ t₀ * ((M₀ + 1) * ‖x - y‖) := mul_le_mul ht.2 h2 (norm_nonneg _) ht₀pos.le
        _ = 1 / 2 * ‖x - y‖ := by rw [← mul_assoc, ht₀M]
    have h5 : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h5)
  -- `G t` maps the closed and the open ball into themselves and fixes the sphere
  have hGnorm : ∀ t ∈ Icc (0 : ℝ) t₀, ∀ x ∈ B, ‖G t x‖ ≤ (1 - t) * ‖x‖ + t := by
    intro t ht x hx
    have ht1 : t ≤ 1 := ht.2.trans (ht₀half.trans (by norm_num))
    have h1 : G t x = (1 - t) • x + t • g x := by simp only [G]; module
    rw [h1]
    calc ‖(1 - t) • x + t • g x‖ ≤ ‖(1 - t) • x‖ + ‖t • g x‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖g x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht.1]
      _ = (1 - t) * ‖x‖ + t := by rw [hnorm x (hBU hx), mul_one]
  have hmapsB : ∀ t ∈ Icc (0 : ℝ) t₀, MapsTo (G t) B B := by
    intro t ht x hx
    have ht1 : t ≤ 1 := ht.2.trans (ht₀half.trans (by norm_num))
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    rw [mem_closedBall_zero_iff]
    calc ‖G t x‖ ≤ (1 - t) * ‖x‖ + t := hGnorm t ht x hx
      _ ≤ (1 - t) * 1 + t := by gcongr
      _ = 1 := by ring
  have hmapsball : ∀ t ∈ Icc (0 : ℝ) t₀, MapsTo (G t) (ball 0 1) (ball 0 1) := by
    intro t ht x hx
    have ht1 : t < 1 := ht.2.trans_lt (ht₀half.trans_lt (by norm_num))
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    rw [mem_ball_zero_iff]
    calc ‖G t x‖ ≤ (1 - t) * ‖x‖ + t := hGnorm t ht x (ball_subset_closedBall hx)
      _ < (1 - t) * 1 + t := by gcongr
      _ = 1 := by ring
  have hfix : ∀ t, ∀ x : E, ‖x‖ = 1 → G t x = x := fun t x hx => by
    simp only [G, hid x hx, sub_self, smul_zero, add_zero]
  -- `G t` is open on the open ball (inverse function theorem)
  have hopen : ∀ t ∈ Icc (0 : ℝ) t₀, IsOpen (G t '' ball 0 1) := by
    intro t ht
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    have hxB : x ∈ B := ball_subset_closedBall hx
    set e := (DG t x).toContinuousLinearEquivOfDetNeZero (hdetpos t ht x hxB).ne'
    have hs : HasStrictFDerivAt (G t) (e : E →L[ℝ] E) x := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hGs t x (hBU hxB)
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map (isOpen_ball.mem_nhds hx)
  -- `G t (B)` contains the open ball (connectedness)
  have hsurj : ∀ t ∈ Icc (0 : ℝ) t₀, ball (0 : E) 1 ⊆ G t '' B := by
    intro t ht
    have hcont : ContinuousOn (G t) B :=
      continuousOn_id.add (((hgc.mono hBU).sub continuousOn_id).const_smul t)
    have hclosed : IsClosed (G t '' B) := (hBc.image_of_continuousOn hcont).isClosed
    have hpre : IsPreconnected (ball (0 : E) 1) := (convex_ball (0 : E) 1).isPreconnected
    by_contra hns
    rw [not_subset] at hns
    obtain ⟨y, hy, hyn⟩ := hns
    have hcover : ball (0 : E) 1 ⊆ G t '' ball 0 1 ∪ (G t '' B)ᶜ := by
      intro z hz
      by_cases hzB : z ∈ G t '' B
      · left
        obtain ⟨x, hx, rfl⟩ := hzB
        refine ⟨x, ?_, rfl⟩
        rw [mem_ball_zero_iff]
        rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
        · exact h
        · exfalso
          rw [hfix t x h] at hz
          exact (mem_ball_zero_iff.1 hz).ne h
      · exact Or.inr hzB
    obtain ⟨z, _, hzu, hzv⟩ := hpre _ _ (hopen t ht) hclosed.isOpen_compl hcover
      ⟨G t 0, hmapsball t ht (mem_ball_self one_pos), 0, mem_ball_self one_pos, rfl⟩ ⟨y, hy, hyn⟩
    exact hzv (image_mono ball_subset_closedBall hzu)
  -- hence `G t` preserves the volume of the ball
  have hvol : ∀ t ∈ Icc (0 : ℝ) t₀, μ (G t '' B) = μ B := by
    intro t ht
    refine le_antisymm (measure_mono (hmapsB t ht).image_subset) ?_
    calc μ B = μ (ball 0 1) := Measure.addHaar_closedBall_eq_addHaar_ball μ 0 1
      _ ≤ μ (G t '' B) := measure_mono (hsurj t ht)
  -- change of variables: `∫_B det DG_t = vol B` for small `t`
  have hint : ∀ t ∈ Icc (0 : ℝ) t₀, ∫ x in B, (DG t x).det ∂μ = μ.real B := by
    intro t ht
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_closedBall
      (fun x hx => (hGd t x (hBU hx)).hasFDerivWithinAt) (hinj t ht) (fun _ => (1 : ℝ))
    rw [setIntegral_const, smul_eq_mul, mul_one] at hcv
    have hreal : μ.real (G t '' B) = μ.real B := by rw [measureReal_def, measureReal_def, hvol t ht]
    rw [← hreal, hcv]
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    simp only [smul_eq_mul, mul_one, abs_of_pos (hdetpos t ht x hx)]
  -- the polynomial identity (B1) in the matrix picture
  set b := Module.finBasis ℝ E with hb
  set Mx : E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun x => LinearMap.toMatrix b b ((g' x - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) with hMx
  have hMc : ContinuousOn Mx B :=
    continuous_toMatrix_finBasis.comp_continuousOn ((hg'c.mono hBU).sub continuousOn_const)
  have hdetM : ∀ t x, (DG t x).det = (1 + t • Mx x).det := fun t x =>
    det_one_add_smul_eq_det_toMatrix (g' x - 1) t
  obtain ⟨P, hP⟩ := exists_polynomial_setIntegral_det μ hBc hMc
  have hPt : ∀ t ∈ Icc (0 : ℝ) t₀, P.eval t = μ.real B := fun t ht => by
    rw [← hP t, ← hint t ht]
    exact setIntegral_congr_fun measurableSet_closedBall fun x _ => (hdetM t x).symm
  have hPC : P = C (μ.real B) := by
    have h : P - C (μ.real B) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Icc_infinite ht₀pos).mono fun t ht => ?_)
      simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_C, hPt t ht, sub_self]
    exact sub_eq_zero.1 h
  -- at `t = 1` the Jacobian vanishes identically
  have hdet1 : ∀ x ∈ B, (1 + (1 : ℝ) • Mx x).det = 0 := fun x hx => by
    rw [← hdetM]
    have h1 : DG 1 x = g' x := by simp only [DG, one_smul, add_sub_cancel]
    rw [h1]
    exact det_eq_zero_of_eventually_norm_eq_one (hgd x (hBU hx))
      (eventually_of_mem (hU.mem_nhds (hBU hx)) hnorm)
  have hzero : ∫ x in B, (1 + (1 : ℝ) • Mx x).det ∂μ = 0 := by
    rw [setIntegral_congr_fun measurableSet_closedBall hdet1]
    simp
  have hone : ∫ x in B, (1 + (1 : ℝ) • Mx x).det ∂μ = μ.real B := by
    rw [hP 1, hPC, eval_C]
  have hpos : 0 < μ.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  linarith

end ConformalDimension.Brouwer
