import ThickPoints.QeCore

/-!
# M8, part 3: the motion which restores the metric, free of coordinates

`exists_motion`: from the corrugation `Corr E c` with `0 ≤ c`. The radius of the mollification is `1/32`, the error of the corrugation `1/32`; the total error is `η²/16`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff

namespace ThickPoints.Qe

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ E] in
theorem norm_iteratedFDeriv_const_mul_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (a : ℝ) {j : ℕ} {u : E} {b : ℝ}
    (hb : ‖iteratedFDeriv ℝ j f u‖ ≤ b) (ha : 0 ≤ a) :
    ‖iteratedFDeriv ℝ j (fun x => a • f x) u‖ ≤ a * b := by
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  gcongr

theorem tangential_smul {w : E → ℝ} {τ : E → E} (hw : ContDiff ℝ ∞ w) (hτ : ContDiff ℝ ∞ τ)
    (a : ℝ) (u : E) :
    tangential (fun x => a • w x) (fun x => a ^ 2 • τ x) u = a ^ 2 • tangential w τ u := by
  have h1 : fderiv ℝ (fun x => a ^ 2 • τ x) u = a ^ 2 • fderiv ℝ τ u :=
    fderiv_fun_const_smul ((hτ.differentiable (by simp)) u) _
  have h2 : gradient (fun x => a • w x) u = a • gradient w u := gradient_const_mul hw a u
  have h3 : InnerProductSpace.rankOne ℝ (a • gradient w u) (a • gradient w u)
      = a ^ 2 • InnerProductSpace.rankOne ℝ (gradient w u) (gradient w u) := by
    ext x
    simp only [_root_.smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul,
      conj_trivial]
    congr 1; ring
  have h4 : ContinuousLinearMap.adjoint (a ^ 2 • fderiv ℝ τ u)
      = a ^ 2 • ContinuousLinearMap.adjoint (fderiv ℝ τ u) := by
    rw [map_smulₛₗ]; simp
  simp only [tangential, h1, h2, h3, h4, smul_add]

/-- The compression `T ↦ iᵀ T i`. -/
def compress (i : E →ₗᵢ[ℝ] X) : (X →L[ℝ] X) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    { toFun := fun T => ContinuousLinearMap.adjoint i.toContinuousLinearMap ∘L T ∘L
        i.toContinuousLinearMap
      map_add' := fun S T => by ext x; simp
      map_smul' := fun c T => by ext x; simp } 1 fun T => by
    have hi : ‖i.toContinuousLinearMap‖ ≤ 1 := i.norm_toContinuousLinearMap_le
    calc ‖ContinuousLinearMap.adjoint i.toContinuousLinearMap ∘L T ∘L i.toContinuousLinearMap‖
        ≤ ‖ContinuousLinearMap.adjoint i.toContinuousLinearMap‖ *
            (‖T‖ * ‖i.toContinuousLinearMap‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 * (‖T‖ * 1) := by rw [LinearIsometryEquiv.norm_map]; gcongr
      _ = 1 * ‖T‖ := by ring

theorem compress_apply (i : E →ₗᵢ[ℝ] X) (T : X →L[ℝ] X) :
    compress i T = ContinuousLinearMap.adjoint i.toContinuousLinearMap ∘L T ∘L
      i.toContinuousLinearMap := rfl

theorem norm_compress_le (i : E →ₗᵢ[ℝ] X) : ‖compress i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **M8 without coordinates.** -/
theorem exists_motion {i : E →ₗᵢ[ℝ] X} {e : X} (hs : Splits i e) {c : ℝ} (hc : 0 ≤ c)
    (hcorr : Corr E c) :
    ∃ W : ℝ, ∀ (η : ℝ) (G : E → X →L[ℝ] X), 0 < η → η ≤ 1 →
      Differentiable ℝ G → (∀ u x y, ⟪G u x, y⟫ = ⟪x, G u y⟫) →
      (∀ u, ‖G u - (1 - c * η ^ 2) • ContinuousLinearMap.id ℝ X‖ ≤ η ^ 2) →
      (∀ u, ‖fderiv ℝ G u‖ ≤ η ^ 2) →
      ∃ (w : E → ℝ) (τ γ : E → E) (κ : E → ℝ),
        (ContDiff ℝ ∞ w ∧ ∀ j ≤ 5, ∀ u, ‖iteratedFDeriv ℝ j w u‖ ≤ W * η) ∧
        (ContDiff ℝ ∞ τ ∧ ∀ j ≤ 5, ∀ u, ‖iteratedFDeriv ℝ j τ u‖ ≤ W * η ^ 2) ∧
        (ContDiff ℝ ∞ γ ∧ ∀ j ≤ 4, ∀ u, ‖iteratedFDeriv ℝ j γ u‖ ≤ W * η ^ 2) ∧
        (ContDiff ℝ ∞ κ ∧ ∀ j ≤ 4, ∀ u, ‖iteratedFDeriv ℝ j κ u‖ ≤ W * η ^ 2) ∧
        ∀ u, ‖G u - ContinuousLinearMap.id ℝ X + blockDelta i e w τ γ κ u‖ ≤ η ^ 2 / 16 := by
  obtain ⟨B, hB⟩ := exists_mollify E (h := 1 / 32) (by norm_num)
  obtain ⟨W, hW⟩ := hcorr B (1 / 32) (by norm_num)
  have hB0 : ∀ j, 0 ≤ B j := fun j => by
    obtain ⟨M, -, -, -, hM, -⟩ := hB ℝ (fun _ => 0) (by simp) (by simp)
    exact (norm_nonneg _).trans (hM j 0)
  set D : ℝ := ∑ j ∈ Finset.range 5, B j with hD
  have hBD : ∀ j ≤ 4, B j ≤ D := fun j hj =>
    Finset.single_le_sum (f := B) (fun k _ => hB0 k) (Finset.mem_range.2 (by omega))
  have hD0 : 0 ≤ D := (hB0 0).trans (hBD 0 (by norm_num))
  set Q : ℝ := Module.finrank ℝ E * (16 * W ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨|W| + D + (c + D + Q), fun η G hη hη1 hGd hGs hG hG' => ?_⟩
  have hη2 : 0 < η ^ 2 := by positivity
  -- the normalized error of the metric
  let N : E → X →L[ℝ] X := fun u =>
    (η ^ 2)⁻¹ • (G u - (1 - c * η ^ 2) • ContinuousLinearMap.id ℝ X)
  have hN1 : ∀ u, ‖N u‖ ≤ 1 := fun u => by
    simp only [N, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hη2]
    rw [inv_mul_le_iff₀ hη2, mul_one]; exact hG u
  have hNL : ∀ u v, ‖N u - N v‖ ≤ ‖u - v‖ := fun u v => by
    have h1 : ‖G u - G v‖ ≤ η ^ 2 * ‖u - v‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
        (fun x _ => hGd x) (fun x _ => hG' x) convex_univ (mem_univ v) (mem_univ u)
    have h2 : N u - N v = (η ^ 2)⁻¹ • (G u - G v) := by simp only [N]; module
    rw [h2, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hη2, inv_mul_le_iff₀ hη2]
    exact h1
  have hNs : ∀ u x y, ⟪N u x, y⟫ = ⟪x, N u y⟫ := fun u x y => by
    simp only [N, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hGs u x y, conj_trivial]
  obtain ⟨M, hMs, hMN, hM1, hMB, hMrel⟩ := hB (X →L[ℝ] X) N hN1 hNL
  have hMsym : ∀ u x y, ⟪M u x, y⟫ = ⟪x, M u y⟫ := fun u x y => by
    have := hMrel (((innerSL ℝ y) ∘L ContinuousLinearMap.apply ℝ X x) -
      ((innerSL ℝ x) ∘L ContinuousLinearMap.apply ℝ X y)) (fun v => by
        simp [real_inner_comm, ← hNs v x y]) u
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply] at this
    rw [real_inner_comm]; linarith
  have hMD : ∀ j ≤ 4, ∀ u, ‖iteratedFDeriv ℝ j M u‖ ≤ D := fun j hj u =>
    (hMB j u).trans (hBD j hj)
  -- the corrugation for the tangential block
  let P := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hPi : ∀ x v, ⟪P x, v⟫ = ⟪x, i v⟫ := fun x v =>
    ContinuousLinearMap.adjoint_inner_left _ _ _
  obtain ⟨w, τ, hw, hτ, hwτ, herr⟩ := hW (fun u => compress i (M u))
    ((compress i).contDiff.comp hMs)
    (fun u x y => by
      simp only [compress_apply, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      exact hMsym u _ _)
    (fun u => ((compress i).le_opNorm _).trans
      ((mul_le_mul (norm_compress_le i) (hM1 u) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
    (fun j _ u => norm_iteratedFDeriv_clm_le (compress i) (norm_compress_le i) hMs (hMB j u))
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hwτ 0 (by norm_num) 0).1
  rw [abs_of_nonneg hW0]
  obtain ⟨hgs, hgb⟩ := sq_gradient_bound hw fun j hj u => (hwτ j hj u).1
  -- the mixed block and the normal block
  have hP1 : ‖P‖ ≤ 1 := by
    simp only [P, LinearIsometryEquiv.norm_map]; exact i.norm_toContinuousLinearMap_le
  let Lut : (X →L[ℝ] X) →L[ℝ] E := P ∘L ContinuousLinearMap.apply ℝ X e
  have hLut : ‖Lut‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    calc ‖P (T e)‖ ≤ ‖P‖ * (‖T‖ * ‖e‖) := P.le_opNorm_of_le (T.le_opNorm e)
      _ ≤ 1 * (‖T‖ * 1) := by rw [hs.1]; gcongr
      _ = 1 * ‖T‖ := by ring
  let Ltt : (X →L[ℝ] X) →L[ℝ] ℝ := innerSL ℝ e ∘L ContinuousLinearMap.apply ℝ X e
  have hLtt : ‖Ltt‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    calc ‖⟪e, T e⟫‖ ≤ ‖e‖ * ‖T e‖ := norm_inner_le_norm _ _
      _ ≤ ‖e‖ * (‖T‖ * ‖e‖) := by gcongr; exact T.le_opNorm e
      _ = 1 * ‖T‖ := by rw [hs.1]; ring
  have hus : ContDiff ℝ ∞ fun u => Lut (M u) := Lut.contDiff.comp hMs
  have hts : ContDiff ℝ ∞ fun u => Ltt (M u) := Ltt.contDiff.comp hMs
  have hk1 : ContDiff ℝ ∞ fun u => c - Ltt (M u) := contDiff_const.sub hts
  have hks : ContDiff ℝ ∞ fun u => (c - Ltt (M u)) - ‖gradient w u‖ ^ 2 := hk1.sub hgs
  have hkb : ∀ j ≤ 4, ∀ u,
      ‖iteratedFDeriv ℝ j (fun u => (c - Ltt (M u)) - ‖gradient w u‖ ^ 2) u‖ ≤ c + D + Q := by
    intro j hj u
    have hle : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e1 := fun_iteratedFDeriv_sub_apply (i := j) (x := u) (hk1.of_le hle).contDiffAt
      (hgs.of_le hle).contDiffAt
    have e2 := fun_iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (x := u) (f := fun _ : E => c)
      contDiffAt_const (hts.of_le hle).contDiffAt
    rw [e1, e2]
    have h0 : ‖iteratedFDeriv ℝ j (fun _ : E => c) u‖ ≤ c := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [abs_of_nonneg hc]
      · rw [iteratedFDeriv_const_of_ne hj0.ne']; simpa using hc
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h0
      (norm_iteratedFDeriv_clm_le Ltt hLtt hMs (hMD j hj u)))) (hgb j hj u))
  refine ⟨fun u => η • w u, fun u => η ^ 2 • τ u, fun u => η ^ 2 • Lut (M u),
    fun u => (η ^ 2 / 2) • ((c - Ltt (M u)) - ‖gradient w u‖ ^ 2),
    ⟨hw.const_smul _, fun j hj u => ?_⟩, ⟨hτ.const_smul _, fun j hj u => ?_⟩,
    ⟨hus.const_smul _, fun j hj u => ?_⟩, ⟨hks.const_smul _, fun j hj u => ?_⟩,
    fun u => ?_⟩
  · refine (norm_iteratedFDeriv_const_mul_le hw η (hwτ j hj u).1 hη.le).trans ?_
    rw [mul_comm]; gcongr; linarith
  · refine (norm_iteratedFDeriv_const_mul_le hτ _ (hwτ j hj u).2 hη2.le).trans ?_
    rw [mul_comm]; gcongr; linarith
  · refine (norm_iteratedFDeriv_const_mul_le hus _
      (norm_iteratedFDeriv_clm_le Lut hLut hMs (hMD j hj u)) hη2.le).trans ?_
    rw [mul_comm]; gcongr; linarith
  · refine (norm_iteratedFDeriv_const_mul_le hks _ (hkb j hj u) (by positivity)).trans ?_
    nlinarith [mul_nonneg hη2.le (by linarith : 0 ≤ W + D + (c + D + Q)),
      mul_nonneg hη2.le (by linarith : 0 ≤ W + D)]
  · rw [block_identity hs c η (G u) (M u) (hMsym u) _ w _ τ _ _ u (tangential_smul hw hτ η u) rfl
      (by
        have : gradient (fun x => η • w x) u = η • gradient w u := gradient_const_mul hw η u
        rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        simp only [Ltt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          innerSL_apply_apply, smul_eq_mul]
        ring)]
    have h1 : G u - ContinuousLinearMap.id ℝ X + (c * η ^ 2) • ContinuousLinearMap.id ℝ X
        - η ^ 2 • M u = η ^ 2 • (N u - M u) := by
      have : η ^ 2 • N u = G u - (1 - c * η ^ 2) • ContinuousLinearMap.id ℝ X :=
        smul_inv_smul₀ hη2.ne' _
      rw [smul_sub, this]
      module
    have h2 := herr u
    rw [compress_apply] at h2
    have h3 : ‖N u - M u‖ ≤ 1 / 32 := by rw [norm_sub_rev]; exact hMN u
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hη2]
    have h4 : ‖i.toContinuousLinearMap ∘L (tangential w τ u +
        ContinuousLinearMap.adjoint i.toContinuousLinearMap ∘L M u ∘L i.toContinuousLinearMap
          - c • ContinuousLinearMap.id ℝ E) ∘L
        ContinuousLinearMap.adjoint i.toContinuousLinearMap‖ ≤ 1 / 32 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul i.norm_toContinuousLinearMap_le ?_ (norm_nonneg _) zero_le_one).trans
        (by norm_num : (1 : ℝ) * (1 / 32 * 1) ≤ 1 / 32)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h2 hP1 (norm_nonneg _) (by norm_num))
    nlinarith

end ThickPoints.Qe
