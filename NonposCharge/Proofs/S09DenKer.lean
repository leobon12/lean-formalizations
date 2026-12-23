import NonposCharge.Proofs.S02Band

/-!
# The gradient of the coarse field in `L²` (for Lemma 9.10 (b))

`x ↦ gradKer K n j z k x` is the vector of `∂_k` of `x ↦ H_n(z + 2^{-j}x)`. Norm and Lipschitz constant are at most `M 2^{n-j}`, and vectors of different levels are
almost orthogonal.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem inner_bandLp {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (b r : ℝ) {φ φ' : Space d → ℝ} (h : IsBump φ) (h' : IsBump φ')
    (x x' : Space d) : ⟪bandLp ha b r h x, bandLp ha' b r h' x'⟫ = ∫ p, bandFun a b r φ x p * bandFun a' b r φ' x' p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bandLp ha b r h x, coeFn_bandLp ha' b r h' x'] with p h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- The vector with the smaller cutoff can be cut at the larger one. -/
theorem inner_bandLp_cut {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (haa : a' ≤ a) (b r : ℝ) {φ φ' : Space d → ℝ}
    (h : IsBump φ) (h' : IsBump φ') (x x' : Space d) :
    ⟪bandLp ha b r h x, bandLp ha' b r h' x'⟫ = ⟪bandLp ha b r h x, bandLp ha b r h' x'⟫ := by
  rw [inner_bandLp, inner_bandLp]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p.1 ∈ Ioo a b
  · have hp' : p.1 ∈ Ioo a' b := ⟨haa.trans_lt hp.1, hp.2⟩
    simp only [bandFun, indicator_of_mem hp, indicator_of_mem hp']
  · simp only [bandFun, indicator_of_notMem hp, zero_mul]

theorem integral_sq_scaled (φ : Space d → ℝ) {u : ℝ} (hu : 0 < u) (x : Space d) :
    ∫ y, φ (u⁻¹ • (x - y)) ^ 2 = u ^ d * ∫ y, φ y ^ 2 := by
  rw [integral_sub_left_eq_self (fun y => φ (u⁻¹ • y) ^ 2) volume x,
    Measure.integral_comp_inv_smul volume (fun y => φ y ^ 2) u]
  simp [abs_of_pos hu]

/-- `‖k‖² ≤ ‖φ‖² a^{2r+d+1}` for `2r + d ≤ -3`. -/
theorem norm_sq_bandLp_le {a : ℝ} (ha : 0 < a) (b r : ℝ) (hr : 2 * r + d ≤ -3) {φ : Space d → ℝ} (h : IsBump φ)
    (x : Space d) : ‖bandLp ha b r h x‖ ^ 2 ≤ (∫ y, φ y ^ 2) * a ^ (2 * r + d + 1) := by
  have hφ : 0 ≤ ∫ y, φ y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hi : Integrable (fun p : ℝ × Space d => bandFun a b r φ x p * bandFun a b r φ x p) (volume.prod volume) :=
    (memLp_bandFun ha b r h x).integrable_mul (memLp_bandFun ha b r h x)
  rw [← real_inner_self_eq_norm_sq, inner_bandLp, show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl,
    integral_prod _ hi]
  have hin : ∀ u : ℝ, ∫ y : Space d, bandFun a b r φ x (u, y) * bandFun a b r φ x (u, y) =
      (Ioo a b).indicator (fun u => u ^ (2 * r + d) * ∫ y, φ y ^ 2) u := by
    intro u
    by_cases hu : u ∈ Ioo a b
    · have hu0 : 0 < u := ha.trans hu.1
      simp only [bandFun, indicator_of_mem hu]
      have : ∀ y : Space d, u ^ r * φ (u⁻¹ • (x - y)) * (u ^ r * φ (u⁻¹ • (x - y))) =
          (u ^ r * u ^ r) * φ (u⁻¹ • (x - y)) ^ 2 := fun y => by ring
      simp_rw [this]
      rw [integral_const_mul, integral_sq_scaled φ hu0, ← mul_assoc, ← Real.rpow_add hu0, ← Real.rpow_natCast,
        ← Real.rpow_add hu0]
      congr 2; ring
    · simp only [bandFun, indicator_of_notMem hu, zero_mul, integral_zero]
  simp_rw [hin]
  rw [integral_indicator measurableSet_Ioo, integral_mul_const, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hφ
  have hlt : 2 * r + d < -1 := by linarith
  calc ∫ u in Ioo a b, u ^ (2 * r + d) ≤ ∫ u in Ioi a, u ^ (2 * r + d) := by
        refine setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt hlt ha) ?_ Ioo_subset_Ioi_self.eventuallyLE
        exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => Real.rpow_nonneg (ha.trans hu).le _)
    _ = a ^ (2 * r + d + 1) / -(2 * r + d + 1) := by rw [integral_Ioi_rpow_of_lt hlt ha]; rw [neg_div, div_neg]
    _ ≤ _ := div_le_self (Real.rpow_nonneg ha.le _) (by linarith)

/-- The square of the `L²` norm of the gradient. -/
def gradSq (φ : Space d → ℝ) : ℝ := ∫ y, ‖fderiv ℝ φ y‖ ^ 2

theorem gradSq_nonneg (φ : Space d → ℝ) : 0 ≤ gradSq φ := integral_nonneg fun _ => sq_nonneg _

theorem integral_dir_sq_le {φ : Space d → ℝ} (h : IsBump φ) (e : Space d) :
    ∫ y, fderiv ℝ φ y e ^ 2 ≤ gradSq φ * ‖e‖ ^ 2 := by
  have hc : Continuous fun y => ‖fderiv ℝ φ y‖ ^ 2 := ((h.smooth.continuous_fderiv (by simp)).norm).pow 2
  have hs : HasCompactSupport fun y => ‖fderiv ℝ φ y‖ ^ 2 :=
    (h.supp.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space d →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  rw [gradSq, ← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((hc.integrable_of_hasCompactSupport hs).mul_const _)
    (ae_of_all _ fun y => ?_)
  change fderiv ℝ φ y e ^ 2 ≤ ‖fderiv ℝ φ y‖ ^ 2 * ‖e‖ ^ 2
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((fderiv ℝ φ y).le_opNorm e) 2

theorem norm_bandLp_sub_le {a : ℝ} (ha : 0 < a) (b r : ℝ) (hr : 2 * (r - 1) + d ≤ -3) {φ : Space d → ℝ} (h : IsBump φ)
    (x y : Space d) :
    ‖bandLp ha b r h x - bandLp ha b r h y‖ ≤ √(gradSq φ * a ^ (2 * (r - 1) + d + 1)) * ‖x - y‖ := by
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := bandLp ha b r h)
    (fun z _ => (hasFDerivAt_bandLp ha b r h z).differentiableAt) (fun z _ => ?_) (mem_univ y) (mem_univ x)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun e => ?_
  rw [congrFun (fderiv_bandLp ha b r h e) z]
  rw [← Real.sqrt_sq (norm_nonneg e), ← Real.sqrt_mul (mul_nonneg (gradSq_nonneg φ) (Real.rpow_nonneg ha.le _)),
    ← Real.sqrt_sq (norm_nonneg (bandLp ha b (r - 1) (h.dir e) z))]
  refine Real.sqrt_le_sqrt ((norm_sq_bandLp_le ha b (r - 1) hr (h.dir e) z).trans ?_)
  calc _ ≤ (gradSq φ * ‖e‖ ^ 2) * a ^ (2 * (r - 1) + d + 1) :=
        mul_le_mul_of_nonneg_right (integral_dir_sq_le h e) (Real.rpow_nonneg ha.le _)
    _ = _ := by ring

/-- The coordinate vector `e_k`. -/
def eVec (k : Fin d) : Space d := EuclideanSpace.single k 1

/-- `x ↦ k_{0,n,z+2^{-j}x}`. -/
def zoomKer (K : NoiseKernel d) (n j : ℕ) (z : Space d) (x : Space d) : WhiteNoiseIndex d :=
  bandKer K 0 n (z + (2 : ℝ) ^ (-(j : ℝ)) • x)

theorem contDiff_zoomKer (K : NoiseKernel d) (n j : ℕ) (z : Space d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (zoomKer K n j z) :=
  (contDiff_bandKer K 0 n).comp (contDiff_const.add (contDiff_id.const_smul ((2 : ℝ) ^ (-(j : ℝ)))))

/-- The derivative of `zoomKer` in the direction `e_k`. -/
def gradKer (K : NoiseKernel d) (n j : ℕ) (z : Space d) (k : Fin d) (x : Space d) : WhiteNoiseIndex d :=
  fderiv ℝ (zoomKer K n j z) x (eVec k)

theorem gradKer_eq (K : NoiseKernel d) (n j : ℕ) (z : Space d) (k : Fin d) (x : Space d) :
    gradKer K n j z k x = (2 : ℝ) ^ (-(j : ℝ)) • bandLp (two_rpow_pos (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) (-((d : ℝ) + 1) / 2 - 1)
      ((isBump_kernel K).dir (eVec k)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) := by
  rw [← fderiv_bandLp _ _ _ (isBump_kernel K), ← bandKer_eq_bandLp]
  have h1 : HasFDerivAt (fun x : Space d => z + (2 : ℝ) ^ (-(j : ℝ)) • x)
      ((2 : ℝ) ^ (-(j : ℝ)) • ContinuousLinearMap.id ℝ (Space d)) x :=
    ((hasFDerivAt_id x).const_smul ((2 : ℝ) ^ (-(j : ℝ)))).const_add z
  have h2 := ((contDiff_bandKer K 0 n).differentiable (by simp) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)).hasFDerivAt.comp x h1
  have h3 : fderiv ℝ (zoomKer K n j z) x = _ := h2.fderiv
  rw [gradKer, h3]
  simp

/-- The kernel bounds: size, Lipschitz constant and decay of the correlations between the levels. -/
theorem exists_gradKer_bound (K : NoiseKernel d) : ∃ M : ℝ, 0 < M ∧
    (∀ (n j : ℕ) (z : Space d) (k : Fin d) (x : Space d), ‖gradKer K n j z k x‖ ≤ M * (2 ^ n / 2 ^ j)) ∧
    (∀ (n j : ℕ) (z : Space d) (k : Fin d) (x y : Space d), n ≤ j →
      ‖gradKer K n j z k x - gradKer K n j z k y‖ ≤ M * (2 ^ n / 2 ^ j) * ‖x - y‖) ∧
    ∀ (n j n' j' : ℕ) (z z' : Space d) (k k' : Fin d) (x x' : Space d), n ≤ n' →
      |⟪gradKer K n j z k x, gradKer K n' j' z' k' x'⟫| ≤ M ^ 2 * ((2 ^ n / 2 ^ j) * (2 ^ n / 2 ^ j')) := by
  set h := isBump_kernel K
  set M₀ : ℝ := 1 + ∑ k : Fin d, ((∫ y, fderiv ℝ K.1 y (eVec k) ^ 2) + gradSq fun y => fderiv ℝ K.1 y (eVec k))
  have ht : ∀ k : Fin d, 0 ≤ ∫ y, fderiv ℝ K.1 y (eVec k) ^ 2 := fun k => integral_nonneg fun _ => sq_nonneg _
  have hterm : ∀ k : Fin d, (∫ y, fderiv ℝ K.1 y (eVec k) ^ 2) + (gradSq fun y => fderiv ℝ K.1 y (eVec k)) ≤ M₀ - 1 := fun k => by
    have := Finset.single_le_sum (f := fun k : Fin d => (∫ y, fderiv ℝ K.1 y (eVec k) ^ 2) +
      (gradSq fun y => fderiv ℝ K.1 y (eVec k))) (fun k _ => add_nonneg (ht k) (gradSq_nonneg _)) (Finset.mem_univ k)
    simpa [M₀] using this
  have hM1 : ∀ k : Fin d, ∫ y, fderiv ℝ K.1 y (eVec k) ^ 2 ≤ M₀ ^ 2 := fun k => by
    have h1 := hterm k
    have h2 := ht k
    have h3 := gradSq_nonneg fun y => fderiv ℝ K.1 y (eVec k)
    nlinarith
  have hM2 : ∀ k : Fin d, (gradSq fun y => fderiv ℝ K.1 y (eVec k)) ≤ M₀ ^ 2 := fun k => by
    have h1 := hterm k
    have h2 := ht k
    have h3 := gradSq_nonneg fun y => fderiv ℝ K.1 y (eVec k)
    nlinarith
  have hM0 : 1 ≤ M₀ := by
    have : 0 ≤ ∑ k : Fin d, ((∫ y, fderiv ℝ K.1 y (eVec k) ^ 2) + gradSq fun y => fderiv ℝ K.1 y (eVec k)) :=
      Finset.sum_nonneg fun k _ => add_nonneg (ht k) (gradSq_nonneg _)
    simp only [M₀]; linarith
  have hM : 0 < M₀ := by linarith
  have e2 : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := fun m => by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
  have p2 : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
  have hB : ∀ (n : ℕ) (k : Fin d) (x : Space d), ‖bandLp (two_rpow_pos (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ)))
      (-((d : ℝ) + 1) / 2 - 1) (h.dir (eVec k)) x‖ ≤ M₀ * 2 ^ n := fun n k x => by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (norm_sq_bandLp_le _ _ _ (by linarith) _ x).trans ?_
    have he : ((2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (-((d : ℝ) + 1) / 2 - 1) + d + 1) = (2 ^ n) ^ 2 := by
      rw [show 2 * (-((d : ℝ) + 1) / 2 - 1) + d + 1 = -((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (two_rpow_pos _).le,
        Real.rpow_natCast, e2, inv_pow, inv_inv]
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right (hM1 k) (by positivity)
  refine ⟨M₀, hM, fun n j z k x => ?_, fun n j z k x y hnj => ?_, fun n j n' j' z z' k k' x x' hn => ?_⟩
  · rw [gradKer_eq, norm_smul, Real.norm_of_nonneg (two_rpow_pos _).le, e2 j]
    calc _ ≤ ((2 : ℝ) ^ j)⁻¹ * (M₀ * 2 ^ n) := by gcongr; exact hB n k _
      _ = _ := by ring
  · rw [gradKer_eq, gradKer_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg (two_rpow_pos _).le]
    have h1 := norm_bandLp_sub_le (two_rpow_pos (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) (-((d : ℝ) + 1) / 2 - 1) (by linarith)
      (h.dir (eVec k)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) (z + (2 : ℝ) ^ (-(j : ℝ)) • y)
    have he : ((2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (-((d : ℝ) + 1) / 2 - 1 - 1) + d + 1) = (2 ^ n) ^ 4 := by
      rw [show 2 * (-((d : ℝ) + 1) / 2 - 1 - 1) + d + 1 = -((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (two_rpow_pos _).le,
        Real.rpow_natCast, e2, inv_pow, inv_inv]
    rw [he, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (two_rpow_pos _).le] at h1
    have h2 : √((gradSq fun y => fderiv ℝ K.1 y (eVec k)) * (2 ^ n) ^ 4) ≤ M₀ * (2 ^ n) ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ M₀ ^ 2 * (2 ^ n) ^ 4 := by gcongr; exact hM2 k
        _ = _ := by ring
    have h3 : (2 : ℝ) ^ n / 2 ^ j ≤ 1 := div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two hnj) (by positivity)
    calc _ ≤ (2 : ℝ) ^ (-(j : ℝ)) * ((M₀ * (2 ^ n) ^ 2) * ((2 : ℝ) ^ (-(j : ℝ)) * ‖x - y‖)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (two_rpow_pos _).le
          gcongr
      _ = M₀ * (2 ^ n / 2 ^ j) * ‖x - y‖ * (2 ^ n / 2 ^ j) := by rw [e2]; ring
      _ ≤ M₀ * (2 ^ n / 2 ^ j) * ‖x - y‖ * 1 := by gcongr
      _ = _ := mul_one _
  · rw [gradKer_eq, gradKer_eq, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
      abs_of_pos (two_rpow_pos _), abs_of_pos (two_rpow_pos _), inner_bandLp_cut _ _
        (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.cast_le.2 hn)))]
    have h1 := (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB n k (z + (2 : ℝ) ^ (-(j : ℝ)) • x))
      (hB n k' (z' + (2 : ℝ) ^ (-(j' : ℝ)) • x')) (norm_nonneg _) (by positivity))
    calc _ ≤ (2 : ℝ) ^ (-(j : ℝ)) * ((2 : ℝ) ^ (-(j' : ℝ)) * (M₀ * 2 ^ n * (M₀ * 2 ^ n))) := by
          have := (two_rpow_pos (-(j : ℝ))).le
          have := (two_rpow_pos (-(j' : ℝ))).le
          gcongr
      _ = _ := by rw [e2, e2]; ring

end NonposCharge.Proofs
