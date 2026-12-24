import ThickPoints.QgKernel
import ThickPoints.QgVec

/-!
# Step M11: `k_x`, `g_u`, `p^lam_u` as slabs, and part (b)

* `kVec_eq`, `gVec_eq`, `pVec_eq`: the three vectors are slabs; `coeFn_kVec`, `coeFn_gVec`, `coeFn_pVec`: their functions;
* `inner_kVec_gVec`: `⟨p_u,g_v⟩ = 0`, since `∂_tK` is odd in `t` and `K` even;
* `norm_gVec`: `‖g_u‖ = σ > 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Metric
open PositiveQMetric
open HigherDimLFPP (bandVec bandKernel)
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qg

variable {d m : ℕ} {S lam : ℝ}

theorem abs_rpow_le (hS : 1 < S) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) {q : ℝ} (hq : 0 ≤ q) : |s ^ (-q)| ≤ S ^ q := by
  have hS0 : 0 < S := one_pos.trans hS
  have h0 : 0 < s := (inv_pos.2 hS0).trans hs.1
  rw [abs_of_nonneg (Real.rpow_nonneg h0.le _), Real.rpow_neg h0.le, ← Real.inv_rpow h0.le]
  exact Real.rpow_le_rpow (inv_nonneg.2 h0.le) ((inv_le_comm₀ h0 hS0).2 hs.1.le) hq

/-- `θ = log lam/log S ≥ 1`. -/
theorem one_le_exponent (hS : 1 < S) (h : S ≤ lam) : 1 ≤ Real.log lam / Real.log S :=
  (one_le_div (Real.log_pos hS)).2 (Real.log_le_log (one_pos.trans hS) h)

/-- The scale `s' = s^θ` satisfies `1/lam < s' ≤ s`. -/
theorem scale_bounds (hS : 1 < S) (h : S ≤ lam) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) : lam⁻¹ < s ^ (Real.log lam / Real.log S) ∧ s ^ (Real.log lam / Real.log S) ≤ s := by
  have hS0 : 0 < S := one_pos.trans hS
  have h0 : 0 < s := (inv_pos.2 hS0).trans hs.1
  have h1 := one_le_exponent hS h
  constructor
  · have h2 : S⁻¹ ^ (Real.log lam / Real.log S) = lam⁻¹ := by
      rw [Real.rpow_def_of_pos (inv_pos.2 hS0), Real.log_inv, neg_mul, mul_div_cancel₀ _ (Real.log_pos hS).ne', Real.exp_neg, Real.exp_log (hS0.trans_le h)]
    rw [← h2]
    exact Real.rpow_lt_rpow (inv_nonneg.2 hS0.le) hs.1 (one_pos.trans_le h1)
  · simpa using Real.rpow_le_rpow_of_exponent_ge h0 hs.2.le h1

theorem adm_of (hS : 1 < S) {q : ℝ} (hq : 0 ≤ q) {f : Space d → ℝ} (hf : Continuous f) (hb : ∃ M, 0 ≤ M ∧ ∀ x, |f x| ≤ M) (h0 : ∀ x, 1 ≤ ‖x‖ → f x = 0) :
    Adm S (fun s => s ^ (-q)) id f where
  mA := measurable_id.pow_const _
  mr := measurable_id
  mf := hf.measurable
  bA := ⟨S ^ q, Real.rpow_nonneg (one_pos.trans hS).le _, fun s hs => abs_rpow_le hS hs hq⟩
  hr s hs := ⟨(inv_pos.2 (one_pos.trans hS)).trans hs.1, hs.2.le⟩
  bf := hb
  f0 := h0

/-! ### The three slabs -/

variable (d) in
/-- The weight `s^{-(d+1)/2}` of `k_x`. -/
def wK (s : ℝ) : ℝ := s ^ (-(((d : ℝ) + 1) / 2))

variable (d) in
/-- The weight `s^{-(d+3)/2}` of `g_u`. -/
def wG (s : ℝ) : ℝ := s ^ (-(((d : ℝ) + 3) / 2))

/-- The scale `s' = s^(log lam/log S)`. -/
def scP (S lam s : ℝ) : ℝ := s ^ (Real.log lam / Real.log S)

variable (d) in
/-- The weight `s^{-1/2} s'^{-d/2}` of `p^lam_u`. -/
def wP (S lam s : ℝ) : ℝ := s ^ (-(1 / 2) : ℝ) * scP S lam s ^ (-(d : ℝ) / 2)

theorem adm_k (hS : 1 < S) : Adm S (wK d) id (kern d) := adm_of hS (by positivity) contDiff_kern.continuous exists_bound_kern fun _ h => kern_eq_zero h

theorem adm_g (hS : 1 < S) (i : Fin d) : Adm S (wG d) id (gradKer d i) :=
  adm_of hS (by positivity) (contDiff_gradKer i).continuous (exists_bound_gradKer i) fun _ h => gradKer_eq_zero i h

theorem adm_p (hS : 1 < S) (h : S ≤ lam) : Adm S (wP d S lam) (scP S lam) (kern d) where
  mA := (measurable_id.pow_const _).mul ((measurable_id.pow_const _).pow_const _)
  mr := measurable_id.pow_const _
  mf := contDiff_kern.continuous.measurable
  bA := by
    have hl : 0 < lam := (one_pos.trans hS).trans_le h
    refine ⟨S ^ (1 / 2 : ℝ) * lam ^ ((d : ℝ) / 2), mul_nonneg (Real.rpow_nonneg (one_pos.trans hS).le _) (Real.rpow_nonneg hl.le _), fun s hs => ?_⟩
    have h1 := scale_bounds hS h hs
    have h2 : scP S lam s ∈ Ioo lam⁻¹ 1 := ⟨h1.1, h1.2.trans_lt hs.2⟩
    rw [wP, abs_mul, neg_div]
    exact mul_le_mul (abs_rpow_le hS hs (by norm_num)) (abs_rpow_le (hS.trans_le h) h2 (by positivity)) (abs_nonneg _) (Real.rpow_nonneg (one_pos.trans hS).le _)
  hr s hs := by
    have h1 := scale_bounds hS h hs
    exact ⟨(inv_pos.2 ((one_pos.trans hS).trans_le h)).trans h1.1, h1.2.trans hs.2.le⟩
  bf := exists_bound_kern
  f0 _ h := kern_eq_zero h

theorem kVec_eq (S : ℝ) (x : Space d) : kVec S x = vec (slab S (wK d) id (kern d) x) := by
  have e : bandKernel (kern d) S⁻¹ 1 x = slab S (wK d) id (kern d) x := by
    funext p
    simp only [bandKernel, slab, HigherDimLFPP.scaleKernel, wK, neg_div, id]
  unfold kVec bandVec vec
  rw [e]

theorem gVec_eq (S : ℝ) (u : Space m) : gVec S u = vec (slab S (wG (m + 1)) id (gradKer (m + 1) (Fin.last m)) (pt u 0)) := by
  unfold gVec
  congr 1
  funext p
  simp only [slab, wG, neg_div, id, eT, fderiv_kern]

theorem pVec_eq (S lam : ℝ) (u : Space m) : pVec S lam u = vec (slab S (wP (m + 1) S lam) (scP S lam) (kern (m + 1)) (pt u 0)) := rfl

theorem coeFn_kVec (hS : 1 < S) (x : Space d) : (kVec S x : ℝ × Space d → ℝ) =ᵐ[volume] slab S (wK d) id (kern d) x := by
  rw [kVec_eq]; exact coeFn_slab (adm_k hS) x

theorem coeFn_gVec (hS : 1 < S) (u : Space m) : (gVec S u : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] slab S (wG (m + 1)) id (gradKer (m + 1) (Fin.last m)) (pt u 0) := by
  rw [gVec_eq]; exact coeFn_slab (adm_g hS _) _

theorem coeFn_pVec (hS : 1 < S) (h : S ≤ lam) (u : Space m) : (pVec S lam u : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] slab S (wP (m + 1) S lam) (scP S lam) (kern (m + 1)) (pt u 0) := by
  rw [pVec_eq]; exact coeFn_slab (adm_p hS h) _

/-! ### Points -/

theorem pt_zero (u : Space m) : pt u 0 = incl m u := by simp [pt]

theorem pt_sub (u v : Space m) : pt u 0 - pt v 0 = incl m (u - v) := by rw [pt_zero, pt_zero, map_sub]

theorem norm_incl (u : Space m) : ‖incl m u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [incl]

theorem incl_last (u : Space m) : incl m u (Fin.last m) = 0 := by simp [incl]

theorem norm_pt_sub (u v : Space m) : ‖pt u 0 - pt v 0‖ = ‖u - v‖ := by rw [pt_sub, norm_incl]

/-! ### Oddness -/

/-- The reflection in the coordinate `i`. -/
def flip (i : Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j => if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flip_apply (i j : Fin d) (x : Space d) : flip i x j = if j = i then -x j else x j := by
  rw [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : j = i <;> simp [h]

theorem flip_fix {i : Fin d} {v : Space d} (hv : v i = 0) : flip i v = v := by
  ext j; rw [flip_apply]
  by_cases h : j = i
  · rw [ite_eq_left h, h, hv, neg_zero]
  · rw [ite_eq_right h]

theorem gradKer_flip (i : Fin d) (x : Space d) : gradKer d i (flip i x) = -gradKer d i x := by
  unfold gradKer
  rw [LinearIsometryEquiv.norm_map, flip_apply, ite_eq_left rfl]; ring

theorem integral_odd (i : Fin d) {v : Space d} (hv : v i = 0) : ∫ z, kern d (z + v) * gradKer d i z = 0 := by
  have h1 := (flip i).measurePreserving.integral_comp (flip i).toHomeomorph.measurableEmbedding (g := fun z => kern d (z + v) * gradKer d i z)
  have h2 : ∀ z, kern d (flip i z + v) * gradKer d i (flip i z) = -(kern d (z + v) * gradKer d i z) := fun z => by
    have h3 : flip i z + v = flip i (z + v) := by rw [map_add, flip_fix hv]
    rw [gradKer_flip, h3, kern, kern, profile, profile, LinearIsometryEquiv.norm_map]; ring
  simp only [h2, integral_neg] at h1
  linarith

/-- **`⟨p_u, g_v⟩ = 0`**: the flat vectors are even in `t`, the normal derivatives odd. -/
theorem inner_kVec_gVec (hS : 1 < S) (u v : Space m) : ⟪kVec S (pt u 0), gVec S v⟫ = 0 := by
  rw [kVec_eq, gVec_eq, inner_slab (adm_k hS) (adm_g hS _)]
  refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioo fun s _ => ?_).trans (integral_zero _ _)
  have h1 : ((id s)⁻¹ • (pt u 0 - pt v 0)) (Fin.last m) = 0 := by rw [pt_sub, PiLp.smul_apply, incl_last, smul_zero]
  simp only [integral_odd (Fin.last m) h1, mul_zero]

/-! ### The norm of `g_u` -/

theorem norm_gVec_sq (hS : 1 < S) (u : Space m) :
    ‖gVec S u‖ ^ 2 = (∫ s in Ioo S⁻¹ 1, wG (m + 1) s * wG (m + 1) s * s ^ (m + 1)) * ∫ z, gradKer (m + 1) (Fin.last m) z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gVec_eq, inner_slab (adm_g hS _) (adm_g hS _), ← integral_mul_const]
  simp only [sub_self, smul_zero, add_zero, id, sq]

theorem weight_g {s : ℝ} (hs : 0 < s) : wG d s * wG d s * s ^ d = s ^ (-3 : ℝ) := by
  rw [wG, ← Real.rpow_add hs, ← Real.rpow_natCast, ← Real.rpow_add hs]
  congr 1; ring

theorem weight_pos (hS : 1 < S) : 0 < ∫ s in Ioo S⁻¹ 1, wG d s * wG d s * s ^ d := by
  have hS1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ hS
  have h0 : 0 < S⁻¹ := inv_pos.2 (one_pos.trans hS)
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => weight_g (d := d) (h0.trans hs.1), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS1.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => Real.rpow_pos_of_pos (h0.trans hs.1) _) hS1
  refine ContinuousOn.intervalIntegrable fun s hs => ?_
  rw [uIcc_of_le hS1.le] at hs
  exact (Real.continuousAt_rpow_const s _ (Or.inl (h0.trans_le hs.1).ne')).continuousWithinAt

variable (m) in
/-- `σ = ‖g_u‖`. -/
def sigma (S : ℝ) : ℝ := ‖gVec S (0 : Space m)‖

theorem norm_gVec (hS : 1 < S) (u : Space m) : ‖gVec S u‖ = sigma m S := by
  have h : ‖gVec S u‖ ^ 2 = sigma m S ^ 2 := by rw [sigma, norm_gVec_sq hS, norm_gVec_sq hS]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem sigma_pos (hS : 1 < S) : 0 < sigma m S := by
  have h : 0 < sigma m S ^ 2 := by rw [sigma, norm_gVec_sq hS]; exact mul_pos (weight_pos hS) (integral_gradKer_sq_pos _)
  exact lt_of_le_of_ne (norm_nonneg _) fun e => h.ne' (by rw [← e, zero_pow two_ne_zero])

theorem exists_lipschitz_gVec (hS : 1 < S) : ∃ C, 0 ≤ C ∧ ∀ u v : Space m, ‖gVec S u - gVec S v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_gradKer (Fin.last m)
  obtain ⟨C, hC0, hC⟩ := norm_slab_sub_le (adm_g hS (Fin.last m)) hL0 (inv_pos.2 (one_pos.trans hS)) hL fun s hs => hs.1.le
  exact ⟨C, hC0, fun u v => by rw [gVec_eq, gVec_eq, ← norm_pt_sub]; exact hC _ _⟩

/-- `x ↦ k_x` is Lipschitz. -/
theorem exists_lipschitz_kVec (hS : 1 < S) : ∃ C, 0 ≤ C ∧ ∀ x y : Space d, ‖kVec S x - kVec S y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_kern (d := d)
  obtain ⟨C, hC0, hC⟩ := norm_slab_sub_le (adm_k hS) hL0 (inv_pos.2 (one_pos.trans hS)) hL fun s hs => hs.1.le
  exact ⟨C, hC0, fun x y => by rw [kVec_eq, kVec_eq]; exact hC _ _⟩

theorem inner_gVec_far (hS : 1 < S) {u v : Space m} (h : 2 < ‖u - v‖) : ⟪gVec S u, gVec S v⟫ = 0 := by
  rw [gVec_eq, gVec_eq]; exact inner_slab_far (adm_g hS _) (adm_g hS _) (by rwa [norm_pt_sub])

end ThickPoints.Qg
