import ConformalDimension.Field.FieldShift

/-!
# Residual band vectors (blueprint B §B5, packet PB6)

White-noise vectors of the scale bands of the residual `G` (`K = κ₀`, `K_r(z) = r^{-(d+1)/2} K(z/r)`,
`k = K ⋆ K`; all vectors live in `WN d = L²(ℝ × ℝ^d)`, scale coordinate first).

* `bandResFun S x (r, y) = 1_S(r) [K_r(x − y) − k(x/r) K_r(−y)]`, the representative of `1_S Π^⊥ k^{δ_x}`;
  `bandResVec S x` its class in `L²` (for a measurable `S ⊆ [b, ∞)`, `b > 0`).
* `bandResCov x z r = (k((x − z)/r) − k(x/r) k(z/r)) / r`: the fibre identity
  `∫ (K_r(x − y) − k(x/r) K_r(−y))(K_r(z − y) − k(z/r) K_r(−y)) dy = bandResCov x z r`
  (`integral_resKer_mul`), hence `⟪bandResVec S x, bandResVec S' z⟫ = ∫_{S ∩ S'} bandResCov x z`
  (`inner_bandResVec`): bands over disjoint scale sets are orthogonal, and
  `‖bandResVec S x − bandResVec S z‖² ≤ L ‖x − z‖² / b²` with `L` independent of `S`, `b`
  (`exists_norm_bandResVec_sub_sq_le`); `bandResVec S 0 = 0` (`bandResVec_zero`).
* `bandResPart S φ = 1_S Π^⊥ k^φ` and `∫ φ(x) ⟪bandResVec S x, g⟫ dx = ⟪bandResPart S φ, g⟫`
  (`integral_mul_inner_bandResVec`).
* For `φ` supported in `{‖x‖ ≥ 2b}`: `Π^⊥ k^φ − 1_{[b,∞)} Π^⊥ k^φ = wnsFine b φ`
  (`resVec_sub_bandResPart_Ici`, the radial part vanishes below the cutoff), and for `φ` supported in the
  closed annulus `{a₁ ≤ ‖x‖ ≤ a₂}` the fine vector lies in the noise space of `(0, b) × {a₁ − b < ‖y‖ < a₂ + b}`
  (`wnsFine_mem_wnsNoiseSpace`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN scaleKernel)
open HigherDimLQGMetric (DistRd TestRd kappa0)

namespace ConformalDimension.Field

variable {d : ℕ}

/-! ## The fibre identity -/

/-- The residual kernel at scale `r`: `y ↦ K_r(x − y) − k(x/r) K_r(−y)`. -/
def resKer (r : ℝ) (x y : Rd d) : ℝ :=
  scaleKernel (kappa0 d) r (x - y) - kk d (r⁻¹ • x) * scaleKernel (kappa0 d) r (0 - y)

/-- The residual band covariance density `(k((x − z)/r) − k(x/r) k(z/r)) / r`. -/
def bandResCov (x z : Rd d) (r : ℝ) : ℝ :=
  (kk d (r⁻¹ • (x - z)) - kk d (r⁻¹ • x) * kk d (r⁻¹ • z)) / r

theorem integrable_resKer_mul {r : ℝ} (hr : 0 < r) (x z : Rd d) :
    Integrable fun y => resKer r x y * resKer r z y := by
  have hi : ∀ u v : Rd d, Integrable fun y =>
      scaleKernel (kappa0 d) r (u - y) * scaleKernel (kappa0 d) r (v - y) := fun u v =>
    HigherDimLFPP.integrable_scaleKernel_mul isLFPPKernel_kappa0 hr u v
  have e : (fun y => resKer r x y * resKer r z y) = fun y =>
      scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (z - y) -
        kk d (r⁻¹ • z) * (scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (0 - y)) -
        kk d (r⁻¹ • x) * (scaleKernel (kappa0 d) r (0 - y) * scaleKernel (kappa0 d) r (z - y)) +
        kk d (r⁻¹ • x) * kk d (r⁻¹ • z) *
          (scaleKernel (kappa0 d) r (0 - y) * scaleKernel (kappa0 d) r (0 - y)) := by
    funext y; simp only [resKer]; ring
  rw [e]
  exact (((hi x z).sub ((hi x 0).const_mul _)).sub ((hi 0 z).const_mul _)).add ((hi 0 0).const_mul _)

/-- **The fibre identity**: `∫ (K_r(x − y) − k(x/r) K_r(−y)) (K_r(z − y) − k(z/r) K_r(−y)) dy =
(k((x − z)/r) − k(x/r) k(z/r)) / r`. -/
theorem integral_resKer_mul {r : ℝ} (hr : 0 < r) (x z : Rd d) :
    ∫ y, resKer r x y * resKer r z y = bandResCov x z r := by
  have hi : ∀ u v : Rd d, Integrable fun y =>
      scaleKernel (kappa0 d) r (u - y) * scaleKernel (kappa0 d) r (v - y) := fun u v =>
    HigherDimLFPP.integrable_scaleKernel_mul isLFPPKernel_kappa0 hr u v
  have I : ∀ u v : Rd d, ∫ y, scaleKernel (kappa0 d) r (u - y) * scaleKernel (kappa0 d) r (v - y) =
      kk d (r⁻¹ • (u - v)) / r := fun u v => HigherDimLFPP.integral_scaleKernel_mul hr u v
  have e : (fun y => resKer r x y * resKer r z y) = fun y =>
      scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (z - y) -
        kk d (r⁻¹ • z) * (scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (0 - y)) -
        kk d (r⁻¹ • x) * (scaleKernel (kappa0 d) r (0 - y) * scaleKernel (kappa0 d) r (z - y)) +
        kk d (r⁻¹ • x) * kk d (r⁻¹ • z) *
          (scaleKernel (kappa0 d) r (0 - y) * scaleKernel (kappa0 d) r (0 - y)) := by
    funext y; simp only [resKer]; ring
  have h1 : Integrable fun y => scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (z - y) -
      kk d (r⁻¹ • z) * (scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (0 - y)) :=
    (hi x z).sub ((hi x 0).const_mul _)
  have h2 : Integrable fun y => scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (z - y) -
      kk d (r⁻¹ • z) * (scaleKernel (kappa0 d) r (x - y) * scaleKernel (kappa0 d) r (0 - y)) -
      kk d (r⁻¹ • x) * (scaleKernel (kappa0 d) r (0 - y) * scaleKernel (kappa0 d) r (z - y)) :=
    h1.sub ((hi 0 z).const_mul _)
  rw [e, integral_add h2 ((hi 0 0).const_mul _), integral_sub h1 ((hi 0 z).const_mul _),
    integral_sub (hi x z) ((hi x 0).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, I, I, I, I, sub_zero, sub_self, smul_zero, kk_zero, zero_sub, smul_neg,
    kk_eq_of_norm_eq (norm_neg (r⁻¹ • z)), bandResCov]
  ring

/-! ## The band vectors -/

/-- **The residual point vector of the scale band `S`**: `(r, y) ↦ 1_S(r) [K_r(x − y) − k(x/r) K_r(−y)]`
(`= 1_S Π^⊥ k^{δ_x}`). -/
def bandResFun (S : Set ℝ) (x : Rd d) (p : ℝ × Rd d) : ℝ :=
  S.indicator (fun r => resKer r x p.2) p.1

theorem measurable_resKer_uncurry : Measurable fun q : Rd d × (ℝ × Rd d) => resKer q.2.1 q.1 q.2.2 := by
  have hK : ∀ (f : Rd d × (ℝ × Rd d) → Rd d), Measurable f →
      Measurable fun q : Rd d × (ℝ × Rd d) => scaleKernel (kappa0 d) q.2.1 (f q) := fun f hf => by
    unfold scaleKernel
    exact (measurable_snd.fst.pow_const _).mul (isLFPPKernel_kappa0.continuous.measurable.comp
      (measurable_snd.fst.inv.smul hf))
  unfold resKer
  exact (hK _ (measurable_fst.sub measurable_snd.snd)).sub
    ((continuous_kk.measurable.comp (measurable_snd.fst.inv.smul measurable_fst)).mul
      (hK _ (measurable_const.sub measurable_snd.snd)))

theorem measurable_bandResFun_uncurry {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable fun q : Rd d × (ℝ × Rd d) => bandResFun S q.1 q.2 := by
  have e : (fun q : Rd d × (ℝ × Rd d) => bandResFun S q.1 q.2) =
      ((univ : Set (Rd d)) ×ˢ (S ×ˢ (univ : Set (Rd d)))).indicator
        fun q : Rd d × (ℝ × Rd d) => resKer q.2.1 q.1 q.2.2 := by
    funext q
    by_cases h : q.2.1 ∈ S
    · rw [bandResFun, indicator_of_mem h, indicator_of_mem (mk_mem_prod (mem_univ _)
        (mk_mem_prod h (mem_univ _)))]
    · rw [bandResFun, indicator_of_notMem h, indicator_of_notMem fun hq => h (mem_prod.1 (mem_prod.1 hq).2).1]
  rw [e]
  exact measurable_resKer_uncurry.indicator (MeasurableSet.univ.prod (hS.prod MeasurableSet.univ))

theorem measurable_resKer_fst (x : Rd d) : Measurable fun p : ℝ × Rd d => resKer p.1 x p.2 := by
  have hK : ∀ (f : ℝ × Rd d → Rd d), Measurable f →
      Measurable fun p : ℝ × Rd d => scaleKernel (kappa0 d) p.1 (f p) := fun f hf => by
    unfold scaleKernel
    exact (measurable_fst.pow_const _).mul (isLFPPKernel_kappa0.continuous.measurable.comp
      (measurable_fst.inv.smul hf))
  unfold resKer
  exact (hK _ (measurable_const.sub measurable_snd)).sub
    ((continuous_kk.measurable.comp (measurable_fst.inv.smul measurable_const)).mul
      (hK _ (measurable_const.sub measurable_snd)))

theorem bandResFun_eq_indicator (S : Set ℝ) (x : Rd d) :
    bandResFun S x = (S ×ˢ (univ : Set (Rd d))).indicator fun p : ℝ × Rd d => resKer p.1 x p.2 := by
  funext p
  by_cases h : p.1 ∈ S
  · rw [bandResFun, indicator_of_mem h, indicator_of_mem (mk_mem_prod h (mem_univ p.2))]
  · rw [bandResFun, indicator_of_notMem h, indicator_of_notMem fun hp => h (mem_prod.1 hp).1]

theorem measurable_bandResFun {S : Set ℝ} (hS : MeasurableSet S) (x : Rd d) :
    Measurable (bandResFun S x) := by
  rw [bandResFun_eq_indicator]
  exact (measurable_resKer_fst x).indicator (hS.prod MeasurableSet.univ)

/-- The fibre of a product of two band functions. -/
theorem bandResFun_mul_apply (S S' : Set ℝ) (x z : Rd d) (r : ℝ) (y : Rd d) :
    bandResFun S x (r, y) * bandResFun S' z (r, y) =
      (S ∩ S').indicator (fun r => resKer r x y * resKer r z y) r := by
  simp only [bandResFun]
  by_cases h1 : r ∈ S
  · by_cases h2 : r ∈ S'
    · rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (mem_inter h1 h2)]
    · rw [indicator_of_notMem h2, indicator_of_notMem (show r ∉ S ∩ S' from fun h => h2 h.2), mul_zero]
  · rw [indicator_of_notMem h1, indicator_of_notMem (show r ∉ S ∩ S' from fun h => h1 h.1), zero_mul]

/-! ## Bounds on the covariance density -/

/-- The quadratic constant of `k`: `0 ≤ 1 − k(v) ≤ kQuad d ‖v‖²` (HigherDimLFPP's `exists_one_sub_autoCorr_le`). -/
def kQuad (d : ℕ) : ℝ := (HigherDimLFPP.exists_one_sub_autoCorr_le (isLFPPKernel_kappa0 (d := d))).choose

theorem kQuad_nonneg : 0 ≤ kQuad d :=
  (HigherDimLFPP.exists_one_sub_autoCorr_le (isLFPPKernel_kappa0 (d := d))).choose_spec.1

theorem one_sub_kk_le (v : Rd d) : 1 - kk d v ≤ kQuad d * ‖v‖ ^ 2 :=
  ((HigherDimLFPP.exists_one_sub_autoCorr_le (isLFPPKernel_kappa0 (d := d))).choose_spec.2 v).2

theorem one_sub_kk_smul_le {r : ℝ} (hr : 0 < r) (v : Rd d) :
    1 - kk d (r⁻¹ • v) ≤ kQuad d * ‖v‖ ^ 2 / r ^ 2 := by
  have h := one_sub_kk_le (r⁻¹ • v)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_pow, inv_pow] at h
  calc 1 - kk d (r⁻¹ • v) ≤ kQuad d * ((r ^ 2)⁻¹ * ‖v‖ ^ 2) := h
    _ = kQuad d * ‖v‖ ^ 2 / r ^ 2 := by field_simp

theorem measurable_bandResCov (x z : Rd d) : Measurable (bandResCov x z) := by
  unfold bandResCov
  have h : ∀ v : Rd d, Measurable fun r : ℝ => kk d (r⁻¹ • v) := fun v =>
    continuous_kk.measurable.comp (measurable_inv.smul measurable_const)
  exact ((h _).sub ((h x).mul (h z))).div measurable_id

theorem bandResCov_self_nonneg {r : ℝ} (hr : 0 < r) (x : Rd d) : 0 ≤ bandResCov x x r := by
  unfold bandResCov
  rw [sub_self, smul_zero, kk_zero]
  have h1 := kk_nonneg (r⁻¹ • x)
  have h2 := kk_le_one (r⁻¹ • x)
  exact div_nonneg (by nlinarith) hr.le

theorem bandResCov_self_le {r : ℝ} (hr : 0 < r) (x : Rd d) :
    bandResCov x x r ≤ 2 * kQuad d * ‖x‖ ^ 2 * r ^ (-3 : ℝ) := by
  unfold bandResCov
  rw [sub_self, smul_zero, kk_zero]
  have h1 := kk_nonneg (r⁻¹ • x)
  have h2 := kk_le_one (r⁻¹ • x)
  have h3 := one_sub_kk_smul_le hr x
  have e : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [e, div_le_iff₀ hr]
  have h4 : 1 - kk d (r⁻¹ • x) * kk d (r⁻¹ • x) ≤ 2 * (1 - kk d (r⁻¹ • x)) := by nlinarith
  calc 1 - kk d (r⁻¹ • x) * kk d (r⁻¹ • x) ≤ 2 * (kQuad d * ‖x‖ ^ 2 / r ^ 2) := by linarith
    _ = 2 * kQuad d * ‖x‖ ^ 2 * (r ^ 3)⁻¹ * r := by field_simp

/-- The increment density: `cov(x,x) − 2 cov(x,z) + cov(z,z) ≤ 2 L ‖x − z‖² r⁻³`. -/
theorem bandResCov_incr_le {r : ℝ} (hr : 0 < r) (x z : Rd d) :
    bandResCov x x r - 2 * bandResCov x z r + bandResCov z z r ≤
      2 * kQuad d * ‖x - z‖ ^ 2 * r ^ (-3 : ℝ) := by
  have h3 := one_sub_kk_smul_le hr (x - z)
  have e : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  have key : bandResCov x x r - 2 * bandResCov x z r + bandResCov z z r =
      (2 * (1 - kk d (r⁻¹ • (x - z))) - (kk d (r⁻¹ • x) - kk d (r⁻¹ • z)) ^ 2) / r := by
    unfold bandResCov
    rw [sub_self, sub_self, smul_zero, kk_zero]
    field_simp
    ring
  rw [key, e, div_le_iff₀ hr]
  have h5 : 0 ≤ (kk d (r⁻¹ • x) - kk d (r⁻¹ • z)) ^ 2 := sq_nonneg _
  calc 2 * (1 - kk d (r⁻¹ • (x - z))) - (kk d (r⁻¹ • x) - kk d (r⁻¹ • z)) ^ 2
      ≤ 2 * (kQuad d * ‖x - z‖ ^ 2 / r ^ 2) := by linarith
    _ = 2 * kQuad d * ‖x - z‖ ^ 2 * (r ^ 3)⁻¹ * r := by field_simp

theorem integrableOn_rpow_neg_three {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r ^ (-3 : ℝ)) (Ici b) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by norm_num) hb)

theorem integral_Ici_rpow_neg_three {b : ℝ} (hb : 0 < b) :
    ∫ r in Ici b, r ^ (-3 : ℝ) = 1 / (2 * b ^ 2) := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hb,
    show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb.le, Real.rpow_natCast]
  field_simp
  ring

/-! ## `L²` membership and the Gram kernel -/

theorem integral_bandResFun_mul_fibre {S S' : Set ℝ} {b : ℝ} (hb : 0 < b) (hSb : S ⊆ Ici b)
    (x z : Rd d) (r : ℝ) :
    ∫ y, bandResFun S x (r, y) * bandResFun S' z (r, y) = (S ∩ S').indicator (bandResCov x z) r := by
  simp_rw [bandResFun_mul_apply]
  by_cases h : r ∈ S ∩ S'
  · have hr : 0 < r := lt_of_lt_of_le hb (hSb h.1)
    simp only [indicator_of_mem h]
    exact integral_resKer_mul hr x z
  · simp only [indicator_of_notMem h, integral_zero]

theorem memLp_bandResFun {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b) (hSb : S ⊆ Ici b)
    (x : Rd d) : MemLp (bandResFun S x) 2 volume := by
  refine (memLp_two_iff_integrable_sq (measurable_bandResFun hS x).aestronglyMeasurable).2 ?_
  rw [show (volume : Measure (ℝ × Rd d)) = (volume : Measure ℝ).prod (volume : Measure (Rd d)) from rfl]
  have hm : AEStronglyMeasurable (fun p : ℝ × Rd d => bandResFun S x p ^ 2)
      ((volume : Measure ℝ).prod (volume : Measure (Rd d))) :=
    ((measurable_bandResFun hS x).pow_const 2).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun r => ?_, ?_⟩
  · simp only [sq]
    by_cases h : r ∈ S
    · have hr : 0 < r := lt_of_lt_of_le hb (hSb h)
      simp only [bandResFun, indicator_of_mem h]
      exact integrable_resKer_mul hr x x
    · simp only [bandResFun, indicator_of_notMem h, mul_zero]
      exact integrable_zero _ _ _
  · have e : (fun r : ℝ => ∫ y, ‖bandResFun S x (r, y) ^ 2‖) = S.indicator (bandResCov x x) := by
      funext r
      have e1 : ∀ y, ‖bandResFun S x (r, y) ^ 2‖ = bandResFun S x (r, y) * bandResFun S x (r, y) :=
        fun y => by rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      simp_rw [e1]
      rw [integral_bandResFun_mul_fibre hb hSb, inter_self]
    rw [e]
    have hg : Integrable ((Ici b).indicator fun r : ℝ => 2 * kQuad d * ‖x‖ ^ 2 * r ^ (-3 : ℝ)) :=
      (integrable_indicator_iff measurableSet_Ici).2 ((integrableOn_rpow_neg_three hb).const_mul _)
    refine hg.mono' ((measurable_bandResCov x x).indicator hS).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    by_cases h : r ∈ S
    · have hr : 0 < r := lt_of_lt_of_le hb (hSb h)
      rw [indicator_of_mem h, indicator_of_mem (hSb h), Real.norm_of_nonneg (bandResCov_self_nonneg hr x)]
      exact bandResCov_self_le hr x
    · rw [indicator_of_notMem h, norm_zero]
      exact indicator_nonneg (fun r hr => by
        have : 0 ≤ r ^ (-3 : ℝ) := Real.rpow_nonneg (le_trans hb.le hr) _
        have := kQuad_nonneg (d := d)
        positivity) r

/-- **The residual band vector** `1_S Π^⊥ k^{δ_x}` (`0` if its representative is not square integrable). -/
def bandResVec (S : Set ℝ) (x : Rd d) : WN d := by
  classical
  exact if h : MemLp (bandResFun S x) 2 volume then h.toLp _ else 0

theorem coeFn_bandResVec {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b) (hSb : S ⊆ Ici b)
    (x : Rd d) : (bandResVec S x : ℝ × Rd d → ℝ) =ᵐ[volume] bandResFun S x := by
  rw [bandResVec, dite_eq_left (memLp_bandResFun hS hb hSb x)]
  exact MemLp.coeFn_toLp _

theorem integrable_bandResFun_mul {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') (hSb : S ⊆ Ici b) (hS'b : S' ⊆ Ici b') (x z : Rd d) :
    Integrable fun p => bandResFun S x p * bandResFun S' z p :=
  (memLp_bandResFun hS hb hSb x).integrable_mul (memLp_bandResFun hS' hb' hS'b z)

theorem integral_bandResFun_mul {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') (hSb : S ⊆ Ici b) (hS'b : S' ⊆ Ici b') (x z : Rd d) :
    ∫ p, bandResFun S x p * bandResFun S' z p = ∫ r in S ∩ S', bandResCov x z r := by
  have hi := integrable_bandResFun_mul hS hS' hb hb' hSb hS'b x z
  rw [show (volume : Measure (ℝ × Rd d)) = (volume : Measure ℝ).prod (volume : Measure (Rd d)) from rfl]
    at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_bandResFun_mul_fibre hb hSb x z]
  exact integral_indicator (hS.inter hS')

theorem integrableOn_bandResCov {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') (hSb : S ⊆ Ici b) (hS'b : S' ⊆ Ici b') (x z : Rd d) :
    IntegrableOn (bandResCov x z) (S ∩ S') := by
  have hi := integrable_bandResFun_mul hS hS' hb hb' hSb hS'b x z
  rw [show (volume : Measure (ℝ × Rd d)) = (volume : Measure ℝ).prod (volume : Measure (Rd d)) from rfl]
    at hi
  have h := hi.integral_prod_left
  simp_rw [integral_bandResFun_mul_fibre hb hSb x z] at h
  exact (integrable_indicator_iff (hS.inter hS')).1 h

/-- **The Gram kernel of the residual bands**: `⟪1_S Π^⊥ k^{δ_x}, 1_{S'} Π^⊥ k^{δ_z}⟫ = ∫_{S ∩ S'} bandResCov x z`. -/
theorem inner_bandResVec {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') (hSb : S ⊆ Ici b) (hS'b : S' ⊆ Ici b') (x z : Rd d) :
    ⟪bandResVec S x, bandResVec S' z⟫ = ∫ r in S ∩ S', bandResCov x z r := by
  rw [HigherDimLQGMetric.wns_inner_eq_integral, ← integral_bandResFun_mul hS hS' hb hb' hSb hS'b x z]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bandResVec hS hb hSb x, coeFn_bandResVec hS' hb' hS'b z] with p h1 h2
  rw [h1, h2]

/-- Bands over disjoint scale sets are orthogonal. -/
theorem inner_bandResVec_eq_zero {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') (hSb : S ⊆ Ici b) (hS'b : S' ⊆ Ici b')
    (hdisj : Disjoint S S') (x z : Rd d) : ⟪bandResVec S x, bandResVec S' z⟫ = 0 := by
  rw [inner_bandResVec hS hS' hb hb' hSb hS'b, hdisj.inter_eq, Measure.restrict_empty, integral_zero_measure]

theorem norm_bandResVec_sq {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b) (hSb : S ⊆ Ici b)
    (x : Rd d) : ‖bandResVec S x‖ ^ 2 = ∫ r in S, bandResCov x x r := by
  rw [← real_inner_self_eq_norm_sq, inner_bandResVec hS hS hb hb hSb hSb, inter_self]

/-- **Lipschitz increments of the residual bands**: `‖1_S Π^⊥ k^{δ_x} − 1_S Π^⊥ k^{δ_z}‖² ≤ L ‖x − z‖² / b²`
for `S ⊆ [b, ∞)`, with `L = kQuad d` independent of `S` and `b`. -/
theorem norm_bandResVec_sub_sq_le {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b)
    (hSb : S ⊆ Ici b) (x z : Rd d) :
    ‖bandResVec S x - bandResVec S z‖ ^ 2 ≤ kQuad d * ‖x - z‖ ^ 2 / b ^ 2 := by
  have hI : ∀ u v : Rd d, IntegrableOn (bandResCov u v) S := fun u v => by
    have h := integrableOn_bandResCov hS hS hb hb hSb hSb u v
    rwa [inter_self] at h
  have hinner : ∀ u v : Rd d, ⟪bandResVec S u, bandResVec S v⟫ = ∫ r in S, bandResCov u v r :=
    fun u v => by rw [inner_bandResVec hS hS hb hb hSb hSb, inter_self]
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner, hinner,
    hinner]
  have hg : IntegrableOn (fun r : ℝ => 2 * kQuad d * ‖x - z‖ ^ 2 * r ^ (-3 : ℝ)) (Ici b) :=
    (integrableOn_rpow_neg_three hb).const_mul _
  calc (∫ r in S, bandResCov x x r) - 2 * (∫ r in S, bandResCov x z r) + ∫ r in S, bandResCov z z r
      = ∫ r in S, (bandResCov x x r - 2 * bandResCov x z r + bandResCov z z r) := by
        have h1 : IntegrableOn (fun r => bandResCov x x r - 2 * bandResCov x z r) S :=
          (hI x x).sub ((hI x z).const_mul 2)
        have h2 : IntegrableOn (fun r => 2 * bandResCov x z r) S := (hI x z).const_mul 2
        rw [integral_add h1 (hI z z), integral_sub (hI x x) h2, integral_const_mul]
    _ ≤ ∫ r in S, 2 * kQuad d * ‖x - z‖ ^ 2 * r ^ (-3 : ℝ) :=
        setIntegral_mono_on (((hI x x).sub ((hI x z).const_mul 2)).add (hI z z)) (hg.mono_set hSb) hS
          fun r hr => bandResCov_incr_le (lt_of_lt_of_le hb (hSb hr)) x z
    _ ≤ ∫ r in Ici b, 2 * kQuad d * ‖x - z‖ ^ 2 * r ^ (-3 : ℝ) := by
        refine setIntegral_mono_set hg ?_ (Eventually.of_forall hSb)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
        have : 0 ≤ r ^ (-3 : ℝ) := Real.rpow_nonneg (le_trans hb.le hr) _
        have := kQuad_nonneg (d := d)
        positivity
    _ = kQuad d * ‖x - z‖ ^ 2 / b ^ 2 := by
        rw [integral_const_mul, integral_Ici_rpow_neg_three hb]
        field_simp

/-- The uniform increment bound in existential form (`L` independent of the band). -/
theorem exists_norm_bandResVec_sub_sq_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ {S : Set ℝ} {b : ℝ}, MeasurableSet S → 0 < b →
    S ⊆ Ici b → ∀ x z : Rd d, ‖bandResVec S x - bandResVec S z‖ ^ 2 ≤ L * ‖x - z‖ ^ 2 / b ^ 2 :=
  ⟨kQuad d, kQuad_nonneg, fun hS hb hSb x z => norm_bandResVec_sub_sq_le hS hb hSb x z⟩

theorem bandResFun_zero (S : Set ℝ) : bandResFun (d := d) S 0 = 0 := by
  funext p
  simp only [bandResFun, resKer, smul_zero, kk_zero, one_mul, sub_self, indicator_zero, Pi.zero_apply]

/-- **Every residual band vanishes at `0`** (B4.3(d), B5.1(d)): `1_S Π^⊥ k^{δ_0} = 0`. -/
theorem bandResVec_zero (S : Set ℝ) : bandResVec (d := d) S 0 = 0 := by
  classical
  unfold bandResVec
  split_ifs with h
  · rw [MemLp.toLp_congr h (MemLp.zero (p := 2) (μ := volume))
      (Eventually.of_forall fun p => by rw [bandResFun_zero])]
    exact MemLp.toLp_zero _
  · rfl

theorem norm_bandResVec_sq_le {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ} (hb : 0 < b)
    (hSb : S ⊆ Ici b) (x : Rd d) : ‖bandResVec S x‖ ^ 2 ≤ kQuad d * ‖x‖ ^ 2 / b ^ 2 := by
  have h := norm_bandResVec_sub_sq_le hS hb hSb x 0
  rwa [bandResVec_zero, sub_zero, sub_zero] at h

/-- **Additivity over disjoint bands**. -/
theorem bandResVec_union {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S') {b : ℝ}
    (hb : 0 < b) (hSb : S ⊆ Ici b) (hS'b : S' ⊆ Ici b) (hdisj : Disjoint S S') (x : Rd d) :
    bandResVec (S ∪ S') x = bandResVec S x + bandResVec S' x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_bandResVec (hS.union hS') hb (union_subset hSb hS'b) x,
    coeFn_bandResVec hS hb hSb x, coeFn_bandResVec hS' hb hS'b x,
    Lp.coeFn_add (bandResVec S x) (bandResVec S' x)] with p h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  simp only [bandResFun]
  rw [indicator_union_of_disjoint hdisj]

/-! ## Band parts of the residual vector `Π^⊥ k^φ` -/

/-- `1_S Π^⊥ k^φ` (the scale-`S` part of the residual vector; `0` if not square integrable). -/
def bandResPart (S : Set ℝ) (φ : TestRd d) : WN d := by
  classical
  exact if h : MemLp ((S ×ˢ (univ : Set (Rd d))).indicator (resFun φ)) 2 volume then h.toLp _ else 0

theorem coeFn_bandResPart [NeZero d] {S : Set ℝ} (hS : MeasurableSet S) (φ : TestRd d) :
    (bandResPart S φ : ℝ × Rd d → ℝ) =ᵐ[volume] (S ×ˢ (univ : Set (Rd d))).indicator (resFun φ) := by
  have h : MemLp ((S ×ˢ (univ : Set (Rd d))).indicator (resFun φ)) 2 volume :=
    (memLp_resFun one_le_of_neZero φ).indicator (hS.prod MeasurableSet.univ)
  rw [bandResPart, dite_eq_left h]
  exact MemLp.coeFn_toLp _

/-- The band point vectors integrate to the band part: `∫ φ(x) 1_S Π^⊥ k^{δ_x} dx = 1_S Π^⊥ k^φ`
(pointwise identity of representatives, `S ⊆ (0, ∞)`). -/
theorem integral_mul_bandResFun {S : Set ℝ} (hS0 : S ⊆ Ioi 0) (φ : TestRd d) (p : ℝ × Rd d) :
    ∫ x, φ x * bandResFun S x p = (S ×ˢ (univ : Set (Rd d))).indicator (resFun φ) p := by
  obtain ⟨r, y⟩ := p
  by_cases hr : r ∈ S
  · have hr0 : 0 < r := hS0 hr
    have e : ∀ x : Rd d, φ x * bandResFun S x (r, y) =
        scaleKernel (kappa0 d) r (x - y) * φ x -
          scaleKernel (kappa0 d) r (0 - y) * (φ x * kk d (r⁻¹ • x)) := by
      intro x
      simp only [bandResFun, resKer, indicator_of_mem hr]; ring
    simp_rw [e]
    have hφi := HigherDimLQGMetric.integrable_testOn φ
    have hk : Integrable fun x => φ x * kk d (r⁻¹ • x) :=
      (integrable_mul_kk_left φ (Real.log r)).congr (Eventually.of_forall fun x => by
        simp only [Real.exp_neg, Real.exp_log hr0])
    rw [integral_sub (HigherDimLQGMetric.integrable_scaleKernel_mul_wns r y hφi) (hk.const_mul _),
      integral_const_mul, indicator_of_mem (mk_mem_prod hr (mem_univ y)), resFun,
      indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0)]
    rfl
  · have e : ∀ x : Rd d, φ x * bandResFun S x (r, y) = 0 := by
      intro x
      simp only [bandResFun, indicator_of_notMem hr, mul_zero]
    simp_rw [e]
    rw [integral_zero, indicator_of_notMem fun h => hr (mem_prod.1 h).1]

/-- **Deterministic Fubini for the band vectors**: `∫ φ(x) ⟪1_S Π^⊥ k^{δ_x}, g⟫ dx = ⟪1_S Π^⊥ k^φ, g⟫`. -/
theorem integral_mul_inner_bandResVec [NeZero d] {S : Set ℝ} (hS : MeasurableSet S) {b : ℝ}
    (hb : 0 < b) (hSb : S ⊆ Ici b) (φ : TestRd d) (g : WN d) :
    ∫ x, φ x * ⟪bandResVec S x, g⟫ = ⟪bandResPart S φ, g⟫ := by
  have hS0 : S ⊆ Ioi 0 := fun r hr => lt_of_lt_of_le hb (hSb hr)
  refine HigherDimLQGMetric.wns_integral_mul_inner (measurable_bandResFun_uncurry hS)
    (fun x => coeFn_bandResVec hS hb hSb x) (fun R => ⟨kQuad d * R ^ 2 / b ^ 2, fun x hx => ?_⟩)
    φ.continuous φ.hasCompactSupport ?_ g
  · refine (norm_bandResVec_sq_le hS hb hSb x).trans ?_
    have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have := kQuad_nonneg (d := d)
    gcongr
  · filter_upwards [coeFn_bandResPart hS φ] with p hp
    rw [hp, integral_mul_bandResFun hS0 φ p]

/-! ## The fine part below the cutoff, and its noise region -/

/-- **The fine residual is the unpinned fine vector**: if `φ` vanishes on `{‖x‖ < 2b}`, then
`Π^⊥ k^φ − 1_{[b,∞)} Π^⊥ k^φ = wnsFine b φ` (`= 1_{(0,b)} ∫ φ(x) K_r(x − ·) dx`; the radial coefficient
`∫ φ(x) k(x/r) dx` vanishes for `r < b`). -/
theorem resVec_sub_bandResPart_Ici [NeZero d] {b : ℝ} (hb : 0 < b) (φ : TestRd d)
    (hφ : ∀ x, φ x ≠ 0 → 2 * b ≤ ‖x‖) :
    resVec one_le_of_neZero φ - bandResPart (Ici b) φ = HigherDimLQGMetric.wnsFine b φ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (resVec one_le_of_neZero φ) (bandResPart (Ici b) φ),
    coeFn_resVec one_le_of_neZero φ, coeFn_bandResPart measurableSet_Ici φ,
    HigherDimLQGMetric.coeFn_wnsFine hb φ] with p h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]
  obtain ⟨r, y⟩ := p
  by_cases hrb : b ≤ r
  · rw [indicator_of_mem (mk_mem_prod (show r ∈ Ici b from hrb) (mem_univ y)), sub_self,
      HigherDimLQGMetric.wnsFn, indicator_of_notMem fun h => absurd h.2 (not_lt.2 hrb)]
  · push Not at hrb
    rw [indicator_of_notMem fun h => absurd (mem_Ici.1 (mem_prod.1 h).1) (not_le.2 hrb), sub_zero]
    by_cases hr : 0 < r
    · have hk : ∫ x, φ x * kk d (r⁻¹ • x) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : φ x = 0
        · simp only [hx, zero_mul, Pi.zero_apply]
        · have h2 : 2 ≤ ‖r⁻¹ • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), le_inv_mul_iff₀ hr]
            nlinarith [hφ x hx]
          simp only [kk_eq_zero h2, mul_zero, Pi.zero_apply]
      rw [resFun, indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr), HigherDimLQGMetric.wnsFn,
        indicator_of_mem (show r ∈ Ioo (0 : ℝ) b from ⟨hr, hrb⟩)]
      simp only [hk, mul_zero, sub_zero]
    · rw [resFun, indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr), HigherDimLQGMetric.wnsFn,
        indicator_of_notMem fun h => hr h.1]

/-- **The noise region of the fine vector**: if `φ` is supported in `{a₁ ≤ ‖x‖ ≤ a₂}`, then `wnsFine b φ`
vanishes outside `(0, b) × {a₁ − b < ‖y‖ < a₂ + b}`. -/
theorem wnsFine_mem_wnsNoiseSpace [NeZero d] {b : ℝ} (hb : 0 < b) {a₁ a₂ : ℝ} (φ : TestRd d)
    (hφ : ∀ x, φ x ≠ 0 → a₁ ≤ ‖x‖ ∧ ‖x‖ ≤ a₂) :
    HigherDimLQGMetric.wnsFine b φ ∈
      HigherDimLQGMetric.wnsNoiseSpace {y : Rd d | a₁ - b < ‖y‖ ∧ ‖y‖ < a₂ + b} b := by
  show ∀ᵐ p ∂(volume : Measure (ℝ × Rd d)), p ∉ Ioo 0 b ×ˢ {y : Rd d | a₁ - b < ‖y‖ ∧ ‖y‖ < a₂ + b} →
    (HigherDimLQGMetric.wnsFine b φ : ℝ × Rd d → ℝ) p = 0
  filter_upwards [HigherDimLQGMetric.coeFn_wnsFine hb φ] with p hp hpn
  rw [hp, HigherDimLQGMetric.wnsFn]
  by_cases hr : p.1 ∈ Ioo 0 b
  · rw [indicator_of_mem hr]
    have hy : ¬ (a₁ - b < ‖p.2‖ ∧ ‖p.2‖ < a₂ + b) := fun hy => hpn (mk_mem_prod hr hy)
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : φ z = 0
    · simp only [hz, mul_zero, Pi.zero_apply]
    · obtain ⟨hz1, hz2⟩ := hφ z hz
      have hfar : p.1 ≤ ‖z - p.2‖ := by
        have h1 := abs_norm_sub_norm_le z p.2
        rw [not_and_or, not_lt, not_lt] at hy
        rcases hy with hy | hy
        · have : b ≤ ‖z‖ - ‖p.2‖ := by linarith
          linarith [le_abs_self (‖z‖ - ‖p.2‖), hr.2]
        · have : b ≤ ‖p.2‖ - ‖z‖ := by linarith
          linarith [neg_abs_le (‖z‖ - ‖p.2‖), hr.2]
      simp only [scaleKernel_eq_zero hr.1 hfar, zero_mul, Pi.zero_apply]
  · rw [indicator_of_notMem hr]

end ConformalDimension.Field
