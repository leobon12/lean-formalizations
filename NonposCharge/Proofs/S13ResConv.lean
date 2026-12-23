import NonposCharge.Proofs.S13ResEnv

/-!
# `x ↦` the noise kernel of `(φ * h)(x)` is a smooth map into `L²` (for Lemma 13.1)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ}

/-- Smooth, and all derivatives are `O(w)`. -/
structure Nice (φ : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  decay : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ n φ z‖ ≤ C * wt z

namespace Nice

variable {φ : Space d → ℝ}

theorem dir (h : Nice φ) (e : Space d) : Nice fun z => fderiv ℝ φ z e := by
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.1 h.smooth).2
  refine ⟨hf.clm_apply contDiff_const, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h.decay (n + 1)
  refine ⟨‖e‖ * C, by positivity, fun z => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (hf.contDiffAt) (by exact_mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)

theorem exists_adm (h : Nice φ) : ∃ A : ℝ, 0 ≤ A ∧ Adm φ A := by
  obtain ⟨C, hC0, hC⟩ := h.decay 0
  exact ⟨C, hC0, h.smooth.continuous, fun z => by simpa using hC z⟩

theorem exists_fderiv_le (h : Nice φ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, ‖fderiv ℝ φ z‖ ≤ A * wt z := by
  obtain ⟨C, hC0, hC⟩ := h.decay 1
  exact ⟨C, hC0, fun z => by rw [← norm_iteratedFDeriv_one]; exact hC z⟩

theorem exists_fderiv_fderiv_le (h : Nice φ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A * wt z := by
  obtain ⟨C, hC0, hC⟩ := h.decay 2
  exact ⟨C, hC0, fun z => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hC z⟩

/-- The Lipschitz bound with weight, for a map into a normed space whose derivative is `O(w)`. -/
theorem lip_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Space d → F} (hg : Differentiable ℝ g) {A R : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z, ‖fderiv ℝ g z‖ ≤ A * wt z) (w k : Space d) (hk : ‖k‖ ≤ R) :
    ‖g (w + k) - g w‖ ≤ (1 + R) ^ ((d : ℝ) + 1 / 2) * A * wt w * ‖k‖ := by
  have h1 := (convex_closedBall w ‖k‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
    (C := (1 + R) ^ ((d : ℝ) + 1 / 2) * A * wt w) (x := w) (y := w + k) (fun z _ => hg z) (fun z hz => ?_) ?_ ?_
  · simpa using h1
  · refine (hA z).trans ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (mul_le_mul_of_nonneg_left (wt_le_of_near (hz.trans hk)) hA0).trans_eq (by ring)
  · simp
  · simp

theorem exists_lip (h : Nice φ) (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ w k : Space d, ‖k‖ ≤ R → |φ (w + k) - φ w| ≤ L * wt w * ‖k‖ := by
  obtain ⟨A, hA0, hA⟩ := h.exists_fderiv_le
  by_cases hR : 0 ≤ R
  · exact ⟨_, by positivity, fun w k hk => lip_aux (h.smooth.differentiable (by simp)) hA0 hA w k hk⟩
  · exact ⟨0, le_rfl, fun w k hk => absurd ((norm_nonneg k).trans hk) hR⟩

theorem exists_taylor (h : Nice φ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ w k : Space d, ‖k‖ ≤ 1 →
    |φ (w + k) - φ w - fderiv ℝ φ w k| ≤ L * wt w * ‖k‖ ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := h.exists_fderiv_fderiv_le
  refine ⟨(1 + 1) ^ ((d : ℝ) + 1 / 2) * A, by positivity, fun w k hk => ?_⟩
  have hd : Differentiable ℝ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.1 h.smooth).2.differentiable (by simp)
  have h1 := (convex_closedBall w ‖k‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := φ) (φ := fderiv ℝ φ w)
    (C := (1 + 1) ^ ((d : ℝ) + 1 / 2) * A * wt w * ‖k‖) (x := w) (y := w + k) (fun z _ => (h.smooth.differentiable (by simp)) z)
    (fun z hz => ?_) ?_ ?_
  · rw [add_sub_cancel_left] at h1
    refine h1.trans_eq (by ring)
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 := lip_aux hd hA0 hA w (z - w) (hz.trans hk)
    rw [add_sub_cancel] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hz (by have := wt_pos w; positivity))
  · simp
  · simp

end Nice

theorem wt_neg (z : Space d) : wt (-z) = wt z := by simp [wt]

theorem wt_sub_le (x z : Space d) {R : ℝ} (hx : ‖x‖ ≤ R) : wt (x - z) ≤ (1 + R) ^ ((d : ℝ) + 1 / 2) * wt z := by
  rw [← wt_neg z]
  exact wt_le_of_near (by simpa using hx)

theorem Adm.refl {φ : Space d → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (h : Adm φ A) (x : Space d) :
    Adm (fun z => φ (x - z)) (A * (1 + ‖x‖) ^ ((d : ℝ) + 1 / 2)) :=
  ⟨h.cont.comp (continuous_const.sub continuous_id), fun z => (h.bound _).trans
    ((mul_le_mul_of_nonneg_left (wt_sub_le x z le_rfl) hA0).trans_eq (by ring))⟩

variable [NeZero d] (K : NoiseKernel d) {φ : Space d → ℝ}

theorem Nice.memLp_refl (h : Nice φ) (x : Space d) : MemLp (tfun K fun z => φ (x - z)) 2 volume := by
  obtain ⟨A, hA0, hA⟩ := h.exists_adm
  exact (hA.refl hA0 x).memLp K

/-- The noise kernel of `(φ * h)(x)`. -/
def cvec (h : Nice φ) (x : Space d) : WhiteNoiseIndex d := (h.memLp_refl K x).toLp _

theorem coeFn_cvec (h : Nice φ) (x : Space d) : (cvec K h x : ℝ × Space d → ℝ) =ᵐ[volume] tfun K fun z => φ (x - z) := MemLp.coeFn_toLp _

omit [NeZero d] in
theorem Nice.integrable_refl (h : Nice φ) (x : Space d) : Integrable fun z => φ (x - z) := by
  obtain ⟨A, hA0, hA⟩ := h.exists_adm
  exact (hA.refl hA0 x).integrable

/-- The derivative. -/
def cvecDeriv (h : Nice φ) (x : Space d) : Space d →L[ℝ] WhiteNoiseIndex d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => cvec K (h.dir e) x
      map_add' := fun e e' => by
        refine Lp.ext ?_
        filter_upwards [coeFn_cvec K (h.dir (e + e')) x, coeFn_cvec K (h.dir e) x, coeFn_cvec K (h.dir e') x,
          Lp.coeFn_add (cvec K (h.dir e) x) (cvec K (h.dir e') x)] with p h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, ← tfun_add K ((h.dir e).integrable_refl x) ((h.dir e').integrable_refl x)]
        simp only [map_add]
      map_smul' := fun c e => by
        refine Lp.ext ?_
        filter_upwards [coeFn_cvec K (h.dir (c • e)) x, coeFn_cvec K (h.dir e) x, Lp.coeFn_smul c (cvec K (h.dir e) x)] with p h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, smul_eq_mul, ← tfun_const_mul]
        simp only [map_smul, smul_eq_mul] }

theorem hasFDerivAt_cvec (h : Nice φ) (x : Space d) : HasFDerivAt (cvec K h) (cvecDeriv K h x) x := by
  obtain ⟨L, hL0, hL⟩ := h.exists_taylor
  set B : ℝ := L * (1 + ‖x‖) ^ ((d : ℝ) + 1 / 2) with hB
  have hB0 : 0 ≤ B := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun e : Space d => cvec K h (x + e) - cvec K h x - cvecDeriv K h x e) =O[𝓝 0] fun e => ‖e‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (B * ‖(memLp_env K).toLp _‖) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : Space d) one_pos] with e he
    rw [mem_closedBall_zero_iff] at he
    rw [Real.norm_of_nonneg (by positivity), mul_right_comm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (cvec K h (x + e) - cvec K h x) (cvecDeriv K h x e), Lp.coeFn_sub (cvec K h (x + e)) (cvec K h x),
      coeFn_cvec K h (x + e), coeFn_cvec K h x, coeFn_cvec K (h.dir e) x, (memLp_env K).coeFn_toLp] with p h1 h2 h3 h4 h5 h6
    have h5' : (cvecDeriv K h x e : ℝ × Space d → ℝ) p = tfun K (fun z => fderiv ℝ φ (x - z) e) p := h5
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5', h6, ← tfun_sub K (h.integrable_refl _) (h.integrable_refl _),
      ← tfun_sub K (φ := fun z => φ (x + e - z) - φ (x - z)) ((h.integrable_refl _).sub (h.integrable_refl _)) ((h.dir e).integrable_refl _), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (env_nonneg K p)]
    refine abs_tfun_le K ⟨?_, fun z => ?_⟩ p
    · exact ((h.smooth.continuous.comp (continuous_const.sub continuous_id)).sub
        (h.smooth.continuous.comp (continuous_const.sub continuous_id))).sub ((h.dir e).smooth.continuous.comp (continuous_const.sub continuous_id))
    · have h7 := hL (x - z) e he
      rw [show x - z + e = x + e - z by abel] at h7
      refine h7.trans ?_
      have := mul_le_mul_of_nonneg_left (wt_sub_le x z le_rfl) hL0
      calc L * wt (x - z) * ‖e‖ ^ 2 ≤ L * ((1 + ‖x‖) ^ ((d : ℝ) + 1 / 2) * wt z) * ‖e‖ ^ 2 := by gcongr
        _ = _ := by rw [hB]; ring
  refine h1.trans_isLittleO ?_
  simpa using (Asymptotics.isLittleO_norm_pow_id (E' := Space d) one_lt_two)

theorem contDiff_cvec (h : Nice φ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cvec K h) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing φ with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hasFDerivAt_cvec K h x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hasFDerivAt_cvec K h x).differentiableAt, by simp, fun e => ?_⟩
    have : (fun x => fderiv ℝ (cvec K h) x e) = cvec K (h.dir e) := by funext x; rw [(hasFDerivAt_cvec K h x).fderiv]; rfl
    rw [this]
    exact ih (h.dir e)

end NonposCharge.Proofs.S13Res
