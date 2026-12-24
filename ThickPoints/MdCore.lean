import ThickPoints.MdNumbers
import ThickPoints.HbMain

/-!
# Step H10, third part: the band system, from H1 and the statement `StH2`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric ThickPoints.RT7
open HigherDimLFPP (IsLFPPKernel bandVec IsBandVersion)
open scoped RealInnerProductSpace

namespace ThickPoints.Md

variable {d m : ℕ} {K : Space d → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `ℓ κ(L t)` as a linear map in `t`, for a linear `κ`. -/
def gradLin {κ : Space d → WhiteNoiseIndex d} (hκ : ∀ t t' (c : ℝ), κ (c • t + t') = c • κ t + κ t') (ℓ : ℝ) (L : Space m →ₗᵢ[ℝ] Space d) : Space m →ₗ[ℝ] WhiteNoiseIndex d where
  toFun t := ℓ • κ (L t)
  map_add' t t' := by
    have h := hκ (L t) (L t') 1
    rw [one_smul, one_smul] at h
    rw [map_add, h, smul_add]
  map_smul' c t := by
    have h := hκ (L t) 0 c
    have h0 := hκ 0 0 1
    rw [one_smul, one_smul, add_zero] at h0
    rw [left_eq_add.1 h0, add_zero, add_zero] at h
    rw [map_smul, h, smul_comm, RingHom.id_apply]

/-- **H10 for a given kernel**: only the values of `∫(∂_e K)²` and a bound for `∫(∂_v ∂_e K)²` are used; `ver` is any isometric embedding. -/
theorem exists_bandSystem (hH2 : RT7.StH2) (hd : 1 ≤ d) (hK : IsLFPPKernel K) {S₁ C : ℝ} (hC : 0 ≤ C) (h₁ : ∀ e, ‖e‖ = 1 → ∫ x, RT7.dK K e x ^ 2 = S₁)
    (h₂ : ∀ v e, ‖v‖ = 1 → ‖e‖ = 1 → ∫ x, RT7.dK (RT7.dK K e) v x ^ 2 ≤ C * d ^ 2) (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W K H)
    {J : ℕ} (hJ : 1 ≤ J) (i₀ : ℕ) (ver : Space m →ₗᵢ[ℝ] Space d) : ∃ (Z : ℕ → Space d → Ω → ℝ) (g : ℕ → Space d → Ω → Space m),
      BandSystem P ver J ((2 : ℝ)⁻¹ ^ (J * (i₀ + 1)) / √d) (sig d J S₁) (√C / 2) Z g ∧
        ∀ᵐ ω ∂P, ∀ n x, ∑ i ∈ Finset.range n, Z i x ω = H (J * (i₀ + n)) x ω - H (J * i₀) x ω := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hS : 0 ≤ S₁ := by
    rw [← h₁ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)]
    exact integral_nonneg fun x => sq_nonneg _
  have pa := edge_pos J i₀
  have pl : ∀ i, 0 < edge J i₀ (i + 1) / √d := fun i => div_pos (pa _) (Real.sqrt_pos.2 hd')
  have hab : ∀ i, edge J i₀ (i + 1) ≤ edge J i₀ i := fun i => edge_anti J i₀ i.le_succ
  have hσ : 0 ≤ sig d J S₁ := Real.sqrt_nonneg _
  have hlt : ∀ i, edge J i₀ (i + 1) < edge J i₀ i := fun i => by
    rw [edge_succ]
    exact mul_lt_of_lt_one_left (pa i) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have A := fun i => hH2 d hd K hK S₁ (C * d ^ 2) h₁ h₂ _ _ (pa (i + 1)) (hlt i)
  have hτ : ∀ i, √(S₁ * ((edge J i₀ (i + 1))⁻¹ ^ 2 - (edge J i₀ i)⁻¹ ^ 2) / 2) = sig d J S₁ / (edge J i₀ (i + 1) / √d) := fun i => by
    have h := tauSq_eq hd hJ hS i₀ i
    rw [tauSq] at h
    rw [h, ← div_pow, Real.sqrt_sq (div_nonneg hσ (pl i).le)]
  have hM := sqrt_hessSq_le hd (J := J) hC i₀
  simp only [hessSq] at hM
  simp only [hτ] at A
  let v : ℕ → Space d → Space m →ₗ[ℝ] WhiteNoiseIndex d := fun i => fun x => gradLin ((A i).1 x) (edge J i₀ (i + 1) / √d) ver
  have hv : ∀ i x t, v i x t = (edge J i₀ (i + 1) / √d) • RT7.gradVec K (edge J i₀ (i + 1)) (edge J i₀ i) x (ver t) := fun _ _ _ => rfl
  have h3 : ∀ i x x' t, ‖v i x t - v i x' t‖ ≤ √C / 2 * ‖t‖ * ‖x - x'‖ / (edge J i₀ (i + 1) / √d) := fun i x x' t => by
    have p := pl i
    rw [hv, hv, ← smul_sub, norm_smul, Real.norm_of_nonneg p.le]
    calc _ ≤ edge J i₀ (i + 1) / √d * (√C / 2 / (edge J i₀ (i + 1) / √d) ^ 2 * ‖ver t‖ * ‖x - x'‖) := by
          refine mul_le_mul_of_nonneg_left (((A i).2.2.1 x x' (ver t)).trans ?_) p.le
          gcongr
          exact hM i
      _ = _ := by rw [ver.norm_map]; field_simp
  choose Z hZ using fun i => HigherDimLFPP.exists_isBandVersion hK hW (pa (i + 1)) (edge J i₀ i)
  choose g cg mg hg using fun i => exists_gradient_version hW (v := v i) (M := √C / 2 / (edge J i₀ (i + 1) / √d)) fun x x' t =>
    (h3 i x x' t).trans_eq (by ring)
  refine ⟨Z, g, bandSystem_of_vectors (u := fun i => bandVec K (edge J i₀ (i + 1)) (edge J i₀ i)) (v := v) hW (fun i => (hZ i).continuous) cg (fun i => (hZ i).measurable) mg
    (fun i => (hZ i).ae_eq) hg (fun i i' hi x x' t t' => ?_) (fun i x x' y t t' => ?_) (fun i x => ?_) (fun i x t => ?_) (fun i x x' t => ?_) (fun i x t w => ?_), sum_bands hK hW hH J i₀ hZ⟩
  · rcases lt_or_gt_of_ne hi with h | h
    · obtain ⟨e1, e2, e3, e4⟩ := (A i).2.2.2.2.2 _ _ (pa (i' + 1)) (hlt i') (edge_anti J i₀ h) x x' (ver t) (ver t')
      simp only [hv, real_inner_smul_left, real_inner_smul_right, e1, e2, e3, e4, mul_zero, and_self]
    · obtain ⟨e1, e2, e3, e4⟩ := (A i').2.2.2.2.2 _ _ (pa (i + 1)) (hlt i) (edge_anti J i₀ h) x' x (ver t') (ver t)
      rw [real_inner_comm] at e1 e2 e3 e4
      simp only [hv, real_inner_smul_left, real_inner_smul_right, e1, e2, e3, e4, mul_zero, and_self]
  · obtain ⟨e1, e2, e3⟩ := (A i).2.2.2.2.1 x x' y (ver t) (ver t')
    simp only [hv, real_inner_smul_left, real_inner_smul_right, e1, e2, e3, and_self]
  · have h2 : edge J i₀ i / edge J i₀ (i + 1) = 2 ^ J := by
      have := (pa i).ne'
      rw [edge_succ, inv_pow]; field_simp
    rw [HigherDimLFPP.norm_bandVec_sq hK (pa _) (hab i), h2, Real.log_pow]
  · have p := (pa (i + 1)).ne'
    rw [hv, norm_smul, mul_pow, Real.norm_of_nonneg (pl i).le, ← real_inner_self_eq_norm_sq, (A i).2.1,
      real_inner_self_eq_norm_sq, ver.norm_map]
    field_simp
  · rw [ell_eq]; exact h3 i x x' t
  · have p := pl i
    have h := (A i).2.2.2.1 x (ver w) (ver t)
    have hM := hM i
    rw [ver.inner_map_map, ver.norm_map, ver.norm_map] at h
    rw [ell_eq, hv, real_inner_smul_left]
    generalize edge J i₀ (i + 1) / √d = l at *
    generalize ⟪RT7.gradVec K _ _ x (ver t), _⟫ = I at *
    calc |l * I - sig d J S₁ ^ 2 / l * ⟪t, w⟫| = l * |I - (sig d J S₁ / l) ^ 2 * ⟪t, w⟫| := by
          rw [← abs_of_pos p, ← abs_mul, abs_of_pos p]; congr 1; field_simp
      _ ≤ l * (sig d J S₁ / l * (√C / 2 / l ^ 2) * ‖t‖ * ‖w‖ ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) p.le
          gcongr
      _ = _ := by field_simp

/-- **H10 from H2.** -/
theorem main_H10_of (hH2 : RT7.StH2) : RT7.StH10 := by
  obtain ⟨C, hC, h⟩ := Hb.main_StH1
  refine ⟨√(3 / 32), √(C / 2), √C / 2, by positivity, Real.sqrt_le_sqrt (by linarith), by positivity, fun d hd => ?_⟩
  obtain ⟨K, hK, -, h1, h2⟩ := h d hd
  refine ⟨K, hK, fun Ω _ P W hW H hH k J i₀ ver hJ => ?_⟩
  have he : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : Space d)‖ = 1 := by simp
  obtain ⟨h3, h4⟩ := h1 _ he
  exact ⟨_, sig_mem hd hJ h3 h4, exists_bandSystem hH2 hd hK (by linarith) (fun e h => Hb.integral_dK_sq_eq hK.radial (h.trans he.symm)) h2 hW hH hJ i₀ ver⟩

end ThickPoints.Md
