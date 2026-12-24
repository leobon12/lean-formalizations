import ThickPoints.QhSplit
import ThickPoints.QhBounds

/-! # M7, part 4: the motion `Φ`: size of the derivatives, its derivative on `t = 0` and in the direction `t` -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace

namespace ThickPoints.Qh

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {i : U →L[ℝ] E} {q : E →L[ℝ] U} {t : E →L[ℝ] ℝ} {n : E}

/-- `Φ - id`. -/
def phi (i : U →L[ℝ] E) (q : E →L[ℝ] U) (t : E →L[ℝ] ℝ) (n : E) (χ : ℝ → ℝ) (w : U → ℝ) (τ γ : U → U) (κ : U → ℝ) (y : E) : E :=
  χ (t y) • (i (τ (q y) - t y • (gradient w (q y) + γ (q y))) + (w (q y) + t y * κ (q y)) • n)

/-- The antisymmetric first-order part. -/
def Apart (i : U →L[ℝ] E) (q : E →L[ℝ] U) (t : E →L[ℝ] ℝ) (n : E) (w : U → ℝ) (u : U) : E →L[ℝ] E :=
  ((innerSL ℝ (gradient w u)).comp q).smulRight n - t.smulRight (i (gradient w u))

/-- The second-order part. -/
def Bpart (i : U →L[ℝ] E) (q : E →L[ℝ] U) (t : E →L[ℝ] ℝ) (n : E) (τ γ : U → U) (κ : U → ℝ) (u : U) : E →L[ℝ] E :=
  i.comp ((fderiv ℝ τ u).comp q) - t.smulRight (i (γ u)) + κ u • t.smulRight n

theorem Apart_anti (hs : Split i q t n) (w : U → ℝ) (u : U) : Apart i q t n w u + ContinuousLinearMap.adjoint (Apart i q t n w u) = 0 := by
  ext x
  refine ext_inner_right ℝ fun y => ?_
  rw [add_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left, zero_apply, inner_zero_left]
  have h1 : ⟪x, n⟫ = t x := by rw [real_inner_comm, hs.inner_n]
  have h2 : ⟪x, i (gradient w u)⟫ = ⟪gradient w u, q x⟫ := by rw [real_inner_comm, hs.inner_i]
  simp only [Apart, sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, hs.inner_n, hs.inner_i, h1, h2, RCLike.conj_to_real]
  ring

theorem phi_ckBound (hs : Split i q t n) {χ : ℝ → ℝ} {w : U → ℝ} {τ γ : U → U} {κ : U → ℝ} {c W ω : ℝ} (hc : CkBound 4 χ c) (hc' : CkBound 4 (fun s => s * χ s) c)
    (hw : CkBound 4 w (W * ω)) (hτ : CkBound 4 τ (W * ω ^ 2)) (hγ : CkBound 4 γ (W * ω ^ 2)) (hκ : CkBound 4 κ (W * ω ^ 2)) (hW : 0 ≤ W) (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    CkBound 3 (phi i q t n χ w τ γ κ) (40 * c * W * ω) := by
  have hn : ‖ContinuousLinearMap.toSpanSingleton ℝ n‖ ≤ 1 := by rw [ContinuousLinearMap.norm_toSpanSingleton]; exact hs.norm_n
  have a1 := (((hτ.mono (show 3 ≤ 4 by norm_num) le_rfl).comp_clm q hs.norm_q).clm i hs.norm_i).add
    (((hw.mono (show 3 ≤ 4 by norm_num) le_rfl).comp_clm q hs.norm_q).clm _ hn)
  have a2 := (((hκ.mono (show 3 ≤ 4 by norm_num) le_rfl).comp_clm q hs.norm_q).clm _ hn).add
    ((((CkBound.gradient hw).add (hγ.mono (show 3 ≤ 4 by norm_num) le_rfl)).comp_clm q hs.norm_q).clm (-i) (by rw [norm_neg]; exact hs.norm_i))
  have b := (((hc.mono (show 3 ≤ 4 by norm_num) le_rfl).comp_clm t hs.norm_t).smul a1).add (((hc'.mono (show 3 ≤ 4 by norm_num) le_rfl).comp_clm t hs.norm_t).smul a2)
  have hc0 := hc.nonneg
  have h2 : ω ^ 2 ≤ ω := by nlinarith
  have hWω : W * ω ^ 2 ≤ W * ω := mul_le_mul_of_nonneg_left h2 hW
  have hcc : c * (W * ω ^ 2) ≤ c * (W * ω) := mul_le_mul_of_nonneg_left hWω hc0
  have := b.mono (le_refl 3) (B' := 40 * c * W * ω) (by nlinarith)
  convert this using 1
  funext y
  simp only [phi, ContinuousLinearMap.toSpanSingleton_apply, neg_apply, map_sub, map_add, map_smul]
  module

theorem Bpart_ckBound (hs : Split i q t n) {τ γ : U → U} {κ : U → ℝ} {b : ℝ} (hτ : CkBound 4 τ b) (hγ : CkBound 4 γ b) (hκ : CkBound 4 κ b) :
    CkBound 1 (Bpart i q t n τ γ κ) (3 * b) := by
  let L1 : (U →L[ℝ] U) →L[ℝ] (E →L[ℝ] E) := LinearMap.mkContinuous
    { toFun := fun T => i.comp (T.comp q), map_add' := fun T T' => by ext; simp, map_smul' := fun c T => by ext; simp } 1 fun T => by
      rw [one_mul]
      calc ‖i.comp (T.comp q)‖ ≤ ‖i‖ * (‖T‖ * ‖q‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 1 * (‖T‖ * 1) := by gcongr <;> [exact hs.norm_i; exact hs.norm_q]
        _ = ‖T‖ := by ring
  let L2 : U →L[ℝ] (E →L[ℝ] E) := LinearMap.mkContinuous
    { toFun := fun v => -t.smulRight (i v), map_add' := fun T T' => by ext; simp; abel, map_smul' := fun c T => by ext; simp [smul_comm c] } 1 fun v => by
      rw [one_mul]
      calc ‖-t.smulRight (i v)‖ = ‖t‖ * ‖i v‖ := by rw [norm_neg, ContinuousLinearMap.norm_smulRight_apply]
        _ ≤ 1 * (1 * ‖v‖) := by gcongr <;> [exact hs.norm_t; exact i.le_of_opNorm_le hs.norm_i v]
        _ = ‖v‖ := by ring
  have h1 : ‖L1‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h2 : ‖L2‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h3 : ‖ContinuousLinearMap.toSpanSingleton ℝ (t.smulRight n)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul hs.norm_t hs.norm_n (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  have := (((hτ.mono (show 2 ≤ 4 by norm_num) le_rfl).fderiv.clm L1 h1).add ((hγ.mono (show 1 ≤ 4 by norm_num) le_rfl).clm L2 h2)).add
    ((hκ.mono (show 1 ≤ 4 by norm_num) le_rfl).clm _ h3)
  convert this.mono (le_refl 1) (B' := 3 * b) (by linarith) using 1
  funext u
  ext x
  simp [Bpart, L1, L2]
  abel

/-- The derivative of `Φ - id` where `χ₀ = 1`. -/
theorem phi_hasFDerivAt {χ : ℝ → ℝ} (h1 : ∀ s, |s| < 1 → χ s = 1) {w : U → ℝ} {τ γ : U → U} {κ : U → ℝ}
    (hw : ContDiff ℝ sm w) (hτ : ContDiff ℝ sm τ) (hγ : ContDiff ℝ sm γ) (hκ : ContDiff ℝ sm κ) (hg : ContDiff ℝ sm (gradient w)) {y : E} (hy : |t y| < 1) (v : E) :
    fderiv ℝ (phi i q t n χ w τ γ κ) y v =
      i (fderiv ℝ τ (q y) (q v) - (t y • (fderiv ℝ (gradient w) (q y) (q v) + fderiv ℝ γ (q y) (q v)) + t v • (gradient w (q y) + γ (q y)))) +
        (fderiv ℝ w (q y) (q v) + (t y * fderiv ℝ κ (q y) (q v) + κ (q y) * t v)) • n := by
  have hne : sm ≠ 0 := by simp
  have hev : phi i q t n χ w τ γ κ =ᶠ[𝓝 y] fun y => i (τ (q y) - t y • (gradient w (q y) + γ (q y))) + (w (q y) + t y * κ (q y)) • n := by
    have : ∀ᶠ z in 𝓝 y, |t z| < 1 := (continuous_abs.comp t.continuous).continuousAt.eventually_lt continuousAt_const hy
    filter_upwards [this] with z hz
    rw [phi, h1 _ hz, one_smul]
  rw [hev.fderiv_eq]
  have dτ := ((hτ.differentiable hne) (q y)).hasFDerivAt.comp y q.hasFDerivAt
  have dw := ((hw.differentiable hne) (q y)).hasFDerivAt.comp y q.hasFDerivAt
  have dγ := ((hγ.differentiable hne) (q y)).hasFDerivAt.comp y q.hasFDerivAt
  have dκ := ((hκ.differentiable hne) (q y)).hasFDerivAt.comp y q.hasFDerivAt
  have dg := ((hg.differentiable hne) (q y)).hasFDerivAt.comp y q.hasFDerivAt
  have dt : HasFDerivAt t t y := t.hasFDerivAt
  have key := (i.hasFDerivAt.comp y (dτ.sub (dt.smul (dg.add dγ)))).add ((dw.add (dt.mul dκ)).smul_const n)
  have := key.fderiv
  simp only [Function.comp_def] at this
  erw [this]
  simp

theorem phi_deriv_zero (hs : Split i q t n) {χ : ℝ → ℝ} (h1 : ∀ s, |s| < 1 → χ s = 1) {w : U → ℝ} {τ γ : U → U} {κ : U → ℝ}
    (hw : ContDiff ℝ sm w) (hτ : ContDiff ℝ sm τ) (hγ : ContDiff ℝ sm γ) (hκ : ContDiff ℝ sm κ) (hg : ContDiff ℝ sm (gradient w)) (u : U) :
    fderiv ℝ (phi i q t n χ w τ γ κ) (i u) = Apart i q t n w u + Bpart i q t n τ γ κ u := by
  ext v
  rw [phi_hasFDerivAt h1 hw hτ hγ hκ hg (by rw [hs.t_i]; simp) v]
  have e : ⟪gradient w u, q v⟫ = fderiv ℝ w u (q v) := by simp [gradient]
  simp only [hs.t_i, hs.q_i, Apart, Bpart, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, e,
    smul_apply, map_sub, map_add, map_smul, zero_smul, zero_mul, map_zero]
  module

theorem phi_dn (hs : Split i q t n) {χ : ℝ → ℝ} (h1 : ∀ s, |s| < 1 → χ s = 1) {w : U → ℝ} {τ γ : U → U} {κ : U → ℝ}
    (hw : ContDiff ℝ sm w) (hτ : ContDiff ℝ sm τ) (hγ : ContDiff ℝ sm γ) (hκ : ContDiff ℝ sm κ) (hg : ContDiff ℝ sm (gradient w)) {y : E} (hy : |t y| < 1) :
    fderiv ℝ (phi i q t n χ w τ γ κ) y n = -i (gradient w (q y) + γ (q y)) + κ (q y) • n := by
  rw [phi_hasFDerivAt h1 hw hτ hγ hκ hg hy n]
  simp [hs.q_n, hs.t_n]

/-- `∂_t²Φ = 0` where `χ₀ = 1`. -/
theorem phi_dnn (hs : Split i q t n) {χ : ℝ → ℝ} (h1 : ∀ s, |s| < 1 → χ s = 1) {w : U → ℝ} {τ γ : U → U} {κ : U → ℝ}
    (hw : ContDiff ℝ sm w) (hτ : ContDiff ℝ sm τ) (hγ : ContDiff ℝ sm γ) (hκ : ContDiff ℝ sm κ) (hg : ContDiff ℝ sm (gradient w))
    (hφ : ContDiff ℝ sm (phi i q t n χ w τ γ κ)) {y : E} (hy : |t y| < 1) :
    fderiv ℝ (fderiv ℝ (phi i q t n χ w τ γ κ)) y n n = 0 := by
  have hne : sm ≠ 0 := by simp
  have hd : DifferentiableAt ℝ (fderiv ℝ (phi i q t n χ w τ γ κ)) y := ((hφ.fderiv_right (m := sm) (by simp)).differentiable hne) y
  have e1 : fderiv ℝ (fun z => fderiv ℝ (phi i q t n χ w τ γ κ) z n) y n = fderiv ℝ (fderiv ℝ (phi i q t n χ w τ γ κ)) y n n := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const n y)).fderiv]; simp
  rw [← e1]
  have hev : (fun z => fderiv ℝ (phi i q t n χ w τ γ κ) z n) =ᶠ[𝓝 y] fun z => (fun u => -i (gradient w u + γ u) + κ u • n) (q z) := by
    have : ∀ᶠ z in 𝓝 y, |t z| < 1 := (continuous_abs.comp t.continuous).continuousAt.eventually_lt continuousAt_const hy
    filter_upwards [this] with z hz
    exact phi_dn hs h1 hw hτ hγ hκ hg hz
  have hh : ContDiff ℝ sm fun u => -i (gradient w u + γ u) + κ u • n := (i.contDiff.comp (hg.add hγ)).neg.add (hκ.smul contDiff_const)
  rw [hev.fderiv_eq]
  have h2 : HasFDerivAt (fun z => (fun u => -i (gradient w u + γ u) + κ u • n) (q z)) _ y := ((hh.differentiable hne) (q y)).hasFDerivAt.comp y q.hasFDerivAt
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, hs.q_n, map_zero]

end ThickPoints.Qh
