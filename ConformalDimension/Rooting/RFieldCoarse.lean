import ConformalDimension.Rooting.Instance

/-!
# The coarse field at a point and its covariance with the normalized field (blueprint C §C.7.3.2; packet PC7a)

White noise `W` on `(Ω, P)`; `wnsPt 1 x` (HigherDimLQGMetric's WNSplit) is the white-noise vector of the coarse field at `x`
(scales `≥ 1`) normalized by `θ`: `coarse(δ_x − θ) − fine(θ)`.

* `coarsePt P W`: a version of `x ↦ W(wnsPt 1 x)` that is continuous in `x` for every `ω` (Kolmogorov, `wns_exists_version`
  with the Lipschitz bound `exists_norm_wnsPt_sub_sq_le`); `coarseC P W ω` the same as a continuous map.
* `coarseCov d u y = ⟪wnsPt 1 u, wnsPt 1 y⟫` (jointly continuous), `fineTheta d u = ∫_{(0,1)} t⁻¹ (θ ⋆ k(·/t))(u) dt`
  (continuous), `cTil = coarseCov − fineTheta`.
* **`inner_gramVec_subTheta_wnsPt`**: `⟪gramVec (φ − (∫φ)θ), wnsPt 1 y⟫ = ∫ φ(u) c̃(u, y) du`
  (coarse part: `wns_integral_mul_inner`; fine part: `scaleCov_eq_integral` and Fubini).
* **`inner_kbar_wnsPt`**: the covariance density of `Z_y = W(wnsPt 1 y)` with `h̄`:
  `⟪kbar φ, wnsPt 1 y⟫ = ∫ φ(u) cZ_y(u) du`, `cZ_y(u) = c̃(u, y) − ∫ c̃(v, y) σ(dv)`, jointly continuous (`continuous_cZ`);
  hence `(h̄, Z)` is a joint field (`isJointField_coarse`).
* **`lintegral_canonGMC_rooted_coarse`**: the rooting identity (blueprint C §C.7.3.1, instance) for the band field and the
  coarse field: `E ∫ G((h̄, (H, Z)), x) µ(dx) = ∫ w_γ(x) E G((h̄ + γK̄(x,·), (H + γc_·(x), Z + γ cZ_·(x))), x) dx`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim ConformalDimension.Chaos ConformalDimension.Field
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ}

/-! ### The coarse point vectors are Lipschitz -/

theorem exists_norm_wnsPt_one_sub_sq_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : Rd d, ‖wnsPt 1 x - wnsPt 1 x'‖ ^ 2 ≤ L * ‖x - x'‖ ^ 2 := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_wnsPt_sub_sq_le (d := d)
  exact ⟨L, hL0, fun x x' => by simpa using hL 1 one_pos x x'⟩

theorem continuous_wnsPt_one : Continuous fun x : Rd d => wnsPt 1 x := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_wnsPt_one_sub_sq_le (d := d)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √L) fun x x' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  calc ‖wnsPt 1 x - wnsPt 1 x'‖ = √(‖wnsPt 1 x - wnsPt 1 x'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(L * ‖x - x'‖ ^ 2) := Real.sqrt_le_sqrt (hL x x')
    _ = √L * ‖x - x'‖ := by rw [Real.sqrt_mul hL0, Real.sqrt_sq (norm_nonneg _)]

/-! ### The continuous coarse field -/

section Coarse

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem exists_coarse_version (hW : IsWhiteNoise P W) :
    ∃ Y : Rd d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧ (∀ x, Measurable (Y x)) ∧
      ∀ x, (fun ω => Y x ω) =ᵐ[P] W (wnsPt 1 x) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_wnsPt_one_sub_sq_le (d := d)
  exact wns_exists_version hW hL0 hL

open Classical in
/-- **The coarse field** `Z_x = W(wnsPt 1 x)` (scales `≥ 1`, `θ`-normalized), continuous in `x` for every `ω` (`0` if `W`
is not a white noise). -/
def coarsePt (P : Measure Ω) (W : WN d → Ω → ℝ) : Rd d → Ω → ℝ :=
  if hW : IsWhiteNoise P W then (exists_coarse_version hW).choose else fun _ _ => 0

theorem coarsePt_eq (hW : IsWhiteNoise P W) : coarsePt P W = (exists_coarse_version hW).choose := by
  simp only [coarsePt, hW, dite_true]

theorem continuous_coarsePt (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) :
    Continuous fun x => coarsePt P W x ω := by
  by_cases hW : IsWhiteNoise P W
  · rw [coarsePt_eq hW]; exact (exists_coarse_version hW).choose_spec.1 ω
  · simp only [coarsePt, hW, dite_false]; exact continuous_const

theorem measurable_coarsePt (hW : IsWhiteNoise P W) (x : Rd d) : Measurable (coarsePt P W x) := by
  rw [coarsePt_eq hW]; exact (exists_coarse_version hW).choose_spec.2.1 x

theorem coarsePt_ae (hW : IsWhiteNoise P W) (x : Rd d) :
    (fun ω => coarsePt P W x ω) =ᵐ[P] W (wnsPt 1 x) := by
  rw [coarsePt_eq hW]; exact (exists_coarse_version hW).choose_spec.2.2 x

theorem measurable_coarsePt_uncurry (hW : IsWhiteNoise P W) :
    Measurable fun p : Ω × Rd d => coarsePt P W p.2 p.1 := by
  have h : Measurable fun p : Rd d × Ω => coarsePt P W p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuous_coarsePt P W ω)
      (fun x => measurable_coarsePt hW x)
  exact h.comp measurable_swap

/-- The coarse field as a continuous map. -/
def coarseC (P : Measure Ω) (W : WN d → Ω → ℝ) (ω : Ω) : C(Rd d, ℝ) := ⟨fun x => coarsePt P W x ω, continuous_coarsePt P W ω⟩

theorem coarseC_apply (ω : Ω) (x : Rd d) : coarseC P W ω x = coarsePt P W x ω := rfl

theorem measurable_coarseC (hW : IsWhiteNoise P W) : Measurable (coarseC P W) :=
  ContinuousMap.measurable_iff_eval.2 fun x => measurable_coarsePt hW x

theorem contOf_coarsePt (ω : Ω) : (contOf fun x => coarsePt P W x ω) = coarseC P W ω := by
  ext x; exact contOf_apply (continuous_coarsePt P W ω) x

end Coarse

/-! ### The covariance density: coarse part -/

/-- `C(u, y) = ⟪wnsPt 1 u, wnsPt 1 y⟫`. -/
def coarseCov (d : ℕ) (u y : Rd d) : ℝ := ⟪wnsPt 1 u, wnsPt 1 y⟫

theorem continuous_coarseCov : Continuous fun p : Rd d × Rd d => coarseCov d p.1 p.2 :=
  (continuous_wnsPt_one.comp continuous_fst).inner (continuous_wnsPt_one.comp continuous_snd)

/-- The coarse vector of `φ` against a coarse point vector: `⟪wnsCoarse 1 φ, wnsPt 1 y⟫ = ∫ φ(u) C(u, y) du`. -/
theorem inner_wnsCoarse_wnsPt [NeZero d] (φ : TestRd d) (y : Rd d) :
    ⟪wnsCoarse 1 φ, wnsPt 1 y⟫ = ∫ u, φ u * coarseCov d u y :=
  (wns_integral_mul_inner (measurable_wnsPtRep 1) (fun x => coeFn_wnsPt one_pos x)
    (exists_norm_wnsPt_sq_le one_pos) φ.continuous φ.hasCompactSupport (coeFn_wnsCoarse one_pos φ)
    (wnsPt 1 y)).symm

/-! ### The covariance density: fine part -/

/-- A product of two compactly supported continuous functions and a continuous function is integrable on `ℝ^d × ℝ^d`. -/
theorem integrable_prod_mul_of_hasCompactSupport {f₁ f₂ : Rd d → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hs₁ : HasCompactSupport f₁) (hs₂ : HasCompactSupport f₂) {g : Rd d × Rd d → ℝ} (hg : Continuous g) :
    Integrable (fun p : Rd d × Rd d => f₁ p.1 * f₂ p.2 * g p) := by
  refine ((h₁.comp continuous_fst).mul (h₂.comp continuous_snd) |>.mul hg).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hs₁.prod hs₂) fun p hp => ?_
  show f₁ p.1 * f₂ p.2 * g p = 0
  rcases not_and_or.1 (show ¬(p.1 ∈ tsupport f₁ ∧ p.2 ∈ tsupport f₂) from hp) with h | h
  · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_mul]

/-- `∫ k(t⁻¹(u − w)) dw = t^d ∫ k`. -/
theorem integral_kk_inv_smul_sub {t : ℝ} (ht : 0 ≤ t) (u : Rd d) :
    ∫ w, kk d (t⁻¹ • (u - w)) = t ^ d * ∫ v, kk d v := by
  rw [integral_sub_left_eq_self (fun v => kk d (t⁻¹ • v)) volume u,
    Measure.integral_comp_inv_smul_of_nonneg volume (kk d) ht, finrank_euclideanSpace_fin, smul_eq_mul]

theorem integrable_kk : Integrable (kk d) :=
  continuous_kk.integrable_of_hasCompactSupport hasCompactSupport_kk

theorem integrable_kk_inv_smul_sub {t : ℝ} (ht : t ≠ 0) (u : Rd d) : Integrable fun w => kk d (t⁻¹ • (u - w)) :=
  (integrable_kk.comp_smul (inv_ne_zero ht)).comp_sub_left u

/-- The integrand of the fine `θ`-density: `t⁻¹ ∫ θ(w) k(t⁻¹(u − w)) dw`. -/
def fineDens (d : ℕ) (t : ℝ) (u : Rd d) : ℝ := t⁻¹ * ∫ w, theta d w * kk d (t⁻¹ • (u - w))

/-- **The fine `θ`-density** `F(u) = ∫_{(0,1)} t⁻¹ ∫ θ(w) k(t⁻¹(u − w)) dw dt` (the covariance of the fine field at `u`
with the fine part of the `θ`-pairing). -/
def fineTheta (d : ℕ) (u : Rd d) : ℝ := ∫ t in Ioo (0 : ℝ) 1, fineDens d t u

theorem measurable_fineDens : Measurable fun p : ℝ × Rd d => fineDens d p.1 p.2 := by
  have hm : Measurable fun q : (ℝ × Rd d) × Rd d => theta d q.2 * kk d (q.1.1⁻¹ • (q.1.2 - q.2)) :=
    ((theta d).continuous.measurable.comp measurable_snd).mul (continuous_kk.measurable.comp
      ((measurable_fst.fst.inv).smul (measurable_fst.snd.sub measurable_snd)))
  exact measurable_fst.inv.mul (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The fine density is bounded on `(0, 1) × ℝ^d`. -/
theorem exists_abs_fineDens_le [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : Rd d, |fineDens d t u| ≤ C := by
  obtain ⟨Mθ, hθ⟩ := wns_exists_isBddSupp_theta (d := d)
  have hMθ : 0 ≤ Mθ := (abs_nonneg _).trans (hθ.abs_le 0)
  set I : ℝ := ∫ v, kk d v with hI
  have hI0 : 0 ≤ I := integral_nonneg kk_nonneg
  refine ⟨Mθ * I, mul_nonneg hMθ hI0, fun t ht u => ?_⟩
  have ht0 : 0 < t := ht.1
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hint1 : Integrable fun w => theta d w * kk d (t⁻¹ • (u - w)) :=
    integrable_testOn_mul (theta d) (continuous_kk.comp ((continuous_const.sub continuous_id).const_smul t⁻¹))
  have hnn : 0 ≤ ∫ w, theta d w * kk d (t⁻¹ • (u - w)) :=
    integral_nonneg fun w => mul_nonneg (wns_theta_nonneg w) (kk_nonneg _)
  have hle : ∫ w, theta d w * kk d (t⁻¹ • (u - w)) ≤ Mθ * (t ^ d * I) := by
    rw [hI, ← integral_kk_inv_smul_sub ht0.le u, ← integral_const_mul]
    refine integral_mono hint1 ((integrable_kk_inv_smul_sub ht0.ne' u).const_mul Mθ) fun w => ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hθ.abs_le w)) (kk_nonneg _)
  have htd : t ^ d ≤ t := by
    calc t ^ d ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht.2.le hd1
      _ = t := pow_one t
  rw [fineDens, abs_mul, abs_inv, abs_of_pos ht0, abs_of_nonneg hnn]
  calc t⁻¹ * ∫ w, theta d w * kk d (t⁻¹ • (u - w)) ≤ t⁻¹ * (Mθ * (t ^ d * I)) := by gcongr
    _ ≤ t⁻¹ * (Mθ * (t * I)) := by gcongr
    _ = Mθ * I := by field_simp

theorem continuous_fineDens_right {t : ℝ} : Continuous fun u : Rd d => fineDens d t u := by
  unfold fineDens
  refine continuous_const.mul ?_
  refine continuous_of_dominated (F := fun u w => theta d w * kk d (t⁻¹ • (u - w)))
    (bound := fun w => |theta d w|) (fun u => ?_) (fun u => ?_) ?_ ?_
  · exact (integrable_testOn_mul (theta d) (continuous_kk.comp
      ((continuous_const.sub continuous_id).const_smul t⁻¹))).aestronglyMeasurable
  · refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kk_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (kk_le_one _)
  · exact (integrable_testOn (theta d)).abs
  · exact ae_of_all _ fun w => continuous_const.mul (continuous_kk.comp
      ((continuous_id.sub continuous_const).const_smul t⁻¹))

theorem continuous_fineTheta [NeZero d] : Continuous (fineTheta d) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_fineDens_le (d := d)
  refine continuous_of_dominated (F := fun u t => fineDens d t u) (bound := fun _ => C)
    (fun u => ?_) (fun u => ?_) ?_ ?_
  · exact (measurable_fineDens.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]; exact hC t ht u
  · exact integrable_const C
  · exact ae_of_all _ fun t => continuous_fineDens_right

/-- The scale density of the fine pair `(φ, θ)` at scale `t`: `∫ φ(u) fineDens t u du`. -/
theorem scalePair_posM_theta [NeZero d] (φ : TestRd d) (t : ℝ) :
    HigherDimLFPP.scalePair (kappa0 d) t (posM φ) (posM (-(φ : Rd d → ℝ))) (posM (theta d)) 0 =
      ∫ u, φ u * fineDens d t u := by
  have hφm : Measurable (φ : Rd d → ℝ) := φ.continuous.measurable
  have hθm : Measurable (theta d : Rd d → ℝ) := (theta d).continuous.measurable
  obtain ⟨g, hg⟩ : ∃ g : Rd d × Rd d → ℝ, g = fun p => HigherDimLFPP.autoCorr (kappa0 d) (t⁻¹ • (p.1 - p.2)) / t :=
    ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    exact (continuous_kk.comp ((continuous_fst.sub continuous_snd).const_smul t⁻¹)).div_const t
  have hmax : ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
      Continuous (fun z => max (f z) 0) ∧ HasCompactSupport (fun z => max (f z) 0) := fun f hf hfs =>
    ⟨hf.max continuous_const, hfs.comp_left (g := fun a : ℝ => max a 0) (max_self 0)⟩
  have hφ1 := hmax _ φ.continuous φ.hasCompactSupport
  have hφ2 := hmax _ φ.continuous.neg φ.hasCompactSupport.neg
  have hθ1 := hmax _ (theta d).continuous (theta d).hasCompactSupport
  have i1 : Integrable fun p : Rd d × Rd d => max (φ p.1) 0 * max (theta d p.2) 0 * g p :=
    integrable_prod_mul_of_hasCompactSupport hφ1.1 hθ1.1 hφ1.2 hθ1.2 hgc
  have i2 : Integrable fun p : Rd d × Rd d => max ((-(φ : Rd d → ℝ)) p.1) 0 * max (theta d p.2) 0 * g p :=
    integrable_prod_mul_of_hasCompactSupport hφ2.1 hθ1.1 hφ2.2 hθ1.2 hgc
  have i3 : Integrable fun p : Rd d × Rd d => φ p.1 * theta d p.2 * g p :=
    integrable_prod_mul_of_hasCompactSupport φ.continuous (theta d).continuous φ.hasCompactSupport
      (theta d).hasCompactSupport hgc
  have hsp : HigherDimLFPP.scalePair (kappa0 d) t (posM φ) (posM (-(φ : Rd d → ℝ))) (posM (theta d)) 0 =
      (∫ p, g p ∂((posM φ).prod (posM (theta d)))) - ∫ p, g p ∂((posM (-(φ : Rd d → ℝ))).prod (posM (theta d))) := by
    simp only [HigherDimLFPP.scalePair, HigherDimLFPP.mixInt, Measure.prod_zero, integral_zero_measure, sub_zero,
      add_zero, hg]
  rw [hsp, integral_prod_posM hφm hθm g, integral_prod_posM hφm.neg hθm g, ← integral_sub i1 i2]
  have e1 : (fun p : Rd d × Rd d => max (φ p.1) 0 * max (theta d p.2) 0 * g p -
      max ((-(φ : Rd d → ℝ)) p.1) 0 * max (theta d p.2) 0 * g p) = fun p => φ p.1 * theta d p.2 * g p := by
    funext p
    rw [max_eq_left (wns_theta_nonneg p.2), Pi.neg_apply, ← sub_mul, ← sub_mul,
      max_zero_sub_max_neg_zero_eq_self]
  rw [e1, show (volume : Measure (Rd d × Rd d)) = volume.prod volume from rfl, integral_prod _ i3]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [fineDens, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hg]
  ring

/-- Fubini in `(t, u)`: `∫_{(0,1)} ∫ φ(u) fineDens t u du dt = ∫ φ(u) F(u) du`. -/
theorem integral_Ioo_integral_mul_fineDens [NeZero d] (φ : TestRd d) :
    ∫ t in Ioo (0 : ℝ) 1, ∫ u, φ u * fineDens d t u = ∫ u, φ u * fineTheta d u := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_fineDens_le (d := d)
  have hint : Integrable (Function.uncurry fun t u => φ u * fineDens d t u)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    refine Integrable.mono' ((integrable_const C).mul_prod (integrable_testOn φ).norm) ?_ ?_
    · exact ((φ.continuous.measurable.comp measurable_snd).mul measurable_fineDens).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)] with p hp
      show ‖φ p.2 * fineDens d p.1 p.2‖ ≤ C * ‖φ p.2‖
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hC p.1 hp p.2) (norm_nonneg _)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  exact integral_const_mul _ _

/-- **The fine vector of `φ` against a coarse point vector**: `⟪wnsFine 1 φ, wnsPt 1 y⟫ = −∫ φ(u) F(u) du` (the coarse
band of `wnsPt 1 y` is orthogonal to the fine band; its fine part is `−fine(θ)`). -/
theorem inner_wnsFine_wnsPt [NeZero d] (φ : TestRd d) (y : Rd d) :
    ⟪wnsFine 1 (φ : Rd d → ℝ), wnsPt 1 y⟫ = -∫ u, φ u * fineTheta d u := by
  have hκ := wns_isLFPPKernel (d := d)
  obtain ⟨Mθ, hθ⟩ := wns_exists_isBddSupp_theta (d := d)
  obtain ⟨Mφ, Dφ, hφ'⟩ := exists_isBddSupp_testOn φ
  have hφ : IsBddSupp (φ : Rd d → ℝ) Mφ Dφ := hφ'
  have := isFiniteMeasure_posM hθ
  have := isFiniteMeasure_posM hφ
  have := isFiniteMeasure_posM hφ.neg
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun t h1 h2 => absurd (mem_Ici.1 h2) (not_le.2 h1.2)
  have h0 : ⟪wnsFine 1 (φ : Rd d → ℝ),
      HigherDimLFPP.bandVecM (kappa0 d) (Ici 1) (Measure.dirac y) (posM (theta d))⟫ = 0 :=
    HigherDimLFPP.inner_bandVecM_eq_zero_of_disjoint hdisj _ _ _ _
  have hsc := HigherDimLFPP.scaleCov_eq_integral hκ measurableSet_Ioo Ioo_subset_Ioi_self
    (wns_isPairable_fine one_pos φ) (wns_isPairable_theta_fine one_pos)
  rw [wnsPt, inner_sub_right, h0, zero_sub, neg_inj]
  show HigherDimLFPP.scaleCov (kappa0 d) (Ioo 0 1) (posM φ) (posM (-(φ : Rd d → ℝ))) (posM (theta d)) 0 = _
  rw [hsc, setIntegral_congr_fun measurableSet_Ioo (fun t _ => scalePair_posM_theta φ t)]
  exact integral_Ioo_integral_mul_fineDens φ

/-! ### The covariance density of the coarse field with `h̄` -/

/-- `c̃(u, y) = C(u, y) − F(u)`: the covariance of the white-noise LGF at `u` with `Z_y` (before normalization). -/
def cTil (d : ℕ) (u y : Rd d) : ℝ := coarseCov d u y - fineTheta d u

theorem continuous_cTil [NeZero d] : Continuous fun p : Rd d × Rd d => cTil d p.1 p.2 :=
  continuous_coarseCov.sub (continuous_fineTheta.comp' continuous_fst)

theorem continuous_coarseCov_left (y : Rd d) : Continuous fun u : Rd d => coarseCov d u y :=
  continuous_wnsPt_one.inner (continuous_const (y := wnsPt 1 y))

theorem continuous_coarseCov_right (u : Rd d) : Continuous fun y : Rd d => coarseCov d u y :=
  (continuous_const (y := wnsPt 1 u)).inner continuous_wnsPt_one

theorem continuous_cTil_left [NeZero d] (y : Rd d) : Continuous fun u : Rd d => cTil d u y :=
  (continuous_coarseCov_left y).sub continuous_fineTheta

theorem continuous_cTil_right (u : Rd d) : Continuous fun y : Rd d => cTil d u y :=
  (continuous_coarseCov_right u).sub (continuous_const (y := fineTheta d u))

/-- **`⟪gramVec (φ − (∫φ)θ), wnsPt 1 y⟫ = ∫ φ(u) c̃(u, y) du`** (coarse part + fine part). -/
theorem inner_gramVec_subTheta_wnsPt [NeZero d] (φ : TestRd d) (y : Rd d) :
    ⟪gramVec (subTheta φ), wnsPt 1 y⟫ = ∫ u, φ u * cTil d u y := by
  have e : gramVec (subTheta φ) = wnsCoarse 1 φ + wnsFine 1 (φ : Rd d → ℝ) := by
    rw [wnsCoarse, sub_add_cancel]
  have h1 : Integrable fun u => φ u * coarseCov d u y := integrable_testOn_mul φ (continuous_coarseCov_left y)
  have h2 : Integrable fun u => φ u * fineTheta d u := integrable_testOn_mul φ continuous_fineTheta
  rw [e, inner_add_left, inner_wnsCoarse_wnsPt, inner_wnsFine_wnsPt, ← sub_eq_add_neg, ← integral_sub h1 h2]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [cTil]
  ring

/-- `⟪sphVecLim, wnsPt 1 y⟫ = ∫ c̃(u, y) σ(du)` (the vector of `h₁(0)` against `Z_y`). -/
theorem inner_sphVecLim_wnsPt [NeZero d] (hd : 2 ≤ d) (y : Rd d) :
    ⟪sphVecLim d, wnsPt 1 y⟫ = ∫ u, cTil d u y ∂(unitSphereProb d) := by
  obtain ⟨g, hg⟩ : ∃ g : C(Rd d, ℝ), g = ⟨fun u => cTil d u y, continuous_cTil_left y⟩ := ⟨_, rfl⟩
  have hseq : ∀ n : ℕ, ⟪sphVec d n, wnsPt 1 y⟫ = sphereAvgSeq (ofCont g) 1 0 n := by
    intro n
    rw [sphVec, inner_gramVec_subTheta_wnsPt, sphereAvgSeq_eq_apply_sphMol, ofCont_apply, hg]
    rfl
  have hlim : Tendsto (fun n => ⟪sphVec d n, wnsPt 1 y⟫) atTop (𝓝 ⟪sphVecLim d, wnsPt 1 y⟫) :=
    (tendsto_sphVec hd).inner tendsto_const_nhds
  have hlim' : Tendsto (fun n => ⟪sphVec d n, wnsPt 1 y⟫) atTop
      (𝓝 (∫ u, cTil d u y ∂(unitSphereProb d))) := by
    simp_rw [hseq]
    have h := tendsto_sphereAvgSeq_ofCont g 1 0
    simp only [zero_add, one_smul] at h
    rw [hg] at h ⊢
    exact h
  exact tendsto_nhds_unique hlim hlim'

/-- **The covariance density of `Z_y = W(wnsPt 1 y)` with `h̄`**: `cZ_y(u) = c̃(u, y) − ∫ c̃(v, y) σ(dv)`. -/
def cZ (d : ℕ) [NeZero d] (y : Rd d) : C(Rd d, ℝ) :=
  ⟨fun u => cTil d u y - ∫ v, cTil d v y ∂(unitSphereProb d), (continuous_cTil_left y).sub continuous_const⟩

theorem cZ_apply [NeZero d] (y u : Rd d) : cZ d y u = cTil d u y - ∫ v, cTil d v y ∂(unitSphereProb d) := rfl

/-- `(y, u) ↦ cZ_y(u)` is jointly continuous. -/
theorem continuous_cTil_swap [NeZero d] : Continuous fun p : Rd d × Rd d => cTil d p.2 p.1 := by
  have h := (continuous_cTil (d := d)).comp' continuous_swap
  exact h

theorem continuous_integral_cTil [NeZero d] : Continuous fun y : Rd d => ∫ v, cTil d v y ∂(unitSphereProb d) :=
  continuous_integral_unitSphereProb (g := fun y v => cTil d v y) continuous_cTil_swap

theorem continuous_cZ [NeZero d] : Continuous fun p : Rd d × Rd d => cZ d p.1 p.2 := by
  have h2 := (continuous_integral_cTil (d := d)).comp' (continuous_fst (X := Rd d) (Y := Rd d))
  exact continuous_cTil_swap.sub h2

/-- **`⟪kbar φ, wnsPt 1 y⟫ = ∫ φ(u) cZ_y(u) du`**: `Cov(⟨h̄, φ⟩, Z_y) = ∫ φ cZ_y`. -/
theorem inner_kbar_wnsPt [NeZero d] (hd : 2 ≤ d) (φ : TestRd d) (y : Rd d) :
    ⟪kbar d φ, wnsPt 1 y⟫ = ∫ u, φ u * cZ d y u := by
  rw [kbar, inner_sub_left, real_inner_smul_left, inner_gramVec_subTheta_wnsPt, inner_sphVecLim_wnsPt hd]
  have h1 : Integrable fun u => φ u * cTil d u y := integrable_testOn_mul φ (continuous_cTil_left y)
  have h2 : Integrable fun u => φ u * ∫ v, cTil d v y ∂(unitSphereProb d) := (integrable_testOn φ).mul_const _
  simp only [cZ_apply, mul_sub]
  rw [integral_sub h1 h2, integral_mul_const]

/-! ### The rooting identity for the band field and the coarse field -/

/-- The shift of the coarse field under rooting at `x`: `y ↦ cZ_y(x)`. -/
def cZx (d : ℕ) [NeZero d] (x : Rd d) : C(Rd d, ℝ) :=
  ⟨fun y => cZ d y x, (continuous_cTil_right x).sub continuous_integral_cTil⟩

theorem cZx_apply [NeZero d] (x y : Rd d) : cZx d x y = cZ d y x := rfl

theorem continuous_cZ_left [NeZero d] (x : Rd d) : Continuous fun y : Rd d => cZ d y x := (cZx d x).continuous

theorem contOf_cZ [NeZero d] (x : Rd d) : (contOf fun y => cZ d y x) = cZx d x := by
  ext y; exact contOf_apply (continuous_cZ_left x) y

section Rooted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

/-- **The coarse field is jointly Gaussian with `h̄`**, with continuous covariance densities `cZ_y`. -/
theorem isJointField_coarse [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) :
    IsJointField P (hbar P W) (coarsePt P W) (cZ d) :=
  isJointField_hbar_wn hd hW (fun y => wnsPt 1 y) (coarsePt P W) (measurable_coarsePt hW) (coarsePt_ae hW) (cZ d)
    (fun y φ => inner_kbar_wnsPt hd φ y)

/-- **The rooting identity for `(h̄, H, Z)`** (blueprint C §C.7.3.1 with `Y = (H_t(y); Z_y)`): for every Borel
`G ≥ 0` on `(DistRd d × (C(ℝ × ℝ^d, ℝ) × C(ℝ^d, ℝ))) × ℝ^d`,
`E ∫ G((h̄, (H, Z)), x) µ(dx) = ∫ w_γ(x) E G((h̄ + γK̄(x,·), (H + γc_·(x), Z + γ cZ_·(x))), x) dx`. -/
theorem lintegral_canonGMC_rooted_coarse [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ^ 2 < 2 * d)
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) (hH : IsBandField P W H)
    {G : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ x, G ((hbar P W ω, (bandC H ω, coarseC P W ω)), x) ∂(canonGMC γ (hbar P W ω)) ∂P =
      ∫⁻ x, ENNReal.ofReal (gmcWeight d γ x) *
        ∫⁻ ω, G ((hbar P W ω + GMCTilings.Normalizer.insF γ x,
          (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∂P := by
  have h := lintegral_canonGMC_rooted_band_add hd hγ hγ2 hW hH (fun y => wnsPt 1 y) (coarsePt P W)
    (measurable_coarsePt hW) (coarsePt_ae hW) (continuous_coarsePt P W) (cZ d)
    continuous_cZ_left (fun y φ => inner_kbar_wnsPt hd φ y) hG
  simp only [contOf_coarsePt, contOf_cZ] at h
  exact h

end Rooted

end ConformalDimension.Rooting
