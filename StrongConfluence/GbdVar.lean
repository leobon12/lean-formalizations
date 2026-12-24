import StrongConfluence.GbdVec

/-!
# The Gaussian bounds, part 2: the variances

For every setup `S` (every probability space), every pin `ρ`, with constants which depend on `K`, `ρ` and the region only:

* `var_avg_le`: `Var h_r(z) ≤ log(1/r) + C` for `0 < r ≤ 1`, `‖z‖ ≤ R`; `var_avg_dyadic`: `≤ k log 2 + C` for `r = 2^{-k}`
* `var_avg_sub_le`: `Var(h_r(z) - h_{r'}(z')) ≤ C_A` for `r/2 ≤ r' ≤ 2r`, `‖z - z'‖ ≤ Ar`, for every `r > 0`
* `var_H_sub_avg`: `Var(H_r(z) - h_r(z)) = C`, the same number for all `r > 0`, `z`

`Hpin S ρ r = H_r - (h,ρ)` is `H_r` for the field pinned by `ρ`: `pinned S ρ = X_r + Hpin S ρ r` (`pinned_eq`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open StrongConfluence.Noi
open StrongConfluence.Nrm hiding Test
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Gbd

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_r = h - X_r` for the field `h` pinned by `ρ` -/
def Hpin (S : Setup K P) (ρ : PinDensity (Space d)) (r : ℝ) (ω : Ω) : C(Space d, ℝ) := H S r ω + ContinuousMap.const _ (-(field S ω ρ.toFun))

theorem Hpin_apply (S : Setup K P) (ρ : PinDensity (Space d)) (r : ℝ) (ω : Ω) (x : Space d) : Hpin S ρ r ω x = H S r ω x - field S ω ρ.toFun := (sub_eq_add_neg _ _).symm

theorem pinned_eq (S : Setup K P) (ρ : PinDensity (Space d)) (r : ℝ) (ω : Ω) : pinned S ρ ω = X S r ω + ofCont (Hpin S ρ r ω) := by
  rw [Hpin, ofCont_add, ← add_assoc, ← field_eq]; rfl

theorem avg_pinned (S : Setup K P) (ρ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z : Space d) (ω : Ω) : avg (pinned S ρ ω) r z = avg (field S ω) r z - field S ω ρ.toFun := by
  rw [pinned, avg_addC hr, sub_eq_add_neg]

/-- the average in the coordinates `z + r·` -/
theorem avg_zoom (S : Setup K P) (z w : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ω : Ω) : avg (field (zoom S z hr) ω) s w = avg (field S ω) (r * s) (z + r • w) - H S r ω z := by
  rw [field_zoom, avg_addC hs, avg_sim, sub_eq_add_neg]

variable (K) in
/-- the vector of `(h,φ)` -/
def fv (φ : Test d) : WhiteNoiseIndex d := fineVector K ⟨1, zero_lt_one⟩ φ + coarseInt K φ

theorem avg_ae (S : Setup K P) (r : ℝ) (z : Space d) : (fun ω => avg (field S ω) r z) =ᵐ[P] S.W (fv K (tst r z)) := by
  simp only [avg_eq]
  exact field_ae' S (tst r z)

theorem var_sub (S : Setup K P) {X Y : Ω → ℝ} {f g : WhiteNoiseIndex d} (hX : X =ᵐ[P] S.W f) (hY : Y =ᵐ[P] S.W g) : Var[fun ω => X ω - Y ω; P] = ‖f - g‖ ^ 2 := by
  rw [← S.whiteNoise.variance_eq]
  refine variance_congr ?_
  filter_upwards [hX, hY, S.whiteNoise.sub_ae f g] with ω h1 h2 h3
  rw [h1, h2, h3]

theorem norm_fv_sub_sq (φ ψ : Test d) : ‖fv K φ - fv K ψ‖ ^ 2 = ‖fineVector K ⟨1, zero_lt_one⟩ φ - fineVector K ⟨1, zero_lt_one⟩ ψ‖ ^ 2 + ‖coarseInt K φ - coarseInt K ψ‖ ^ 2 := by
  have e : fv K φ - fv K ψ = (fineVector K ⟨1, zero_lt_one⟩ φ - fineVector K ⟨1, zero_lt_one⟩ ψ) + (coarseInt K φ - coarseInt K ψ) := by unfold fv; abel
  have h : ⟪fineVector K ⟨1, zero_lt_one⟩ φ - fineVector K ⟨1, zero_lt_one⟩ ψ, coarseInt K φ - coarseInt K ψ⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, inner_sub_right, inner_sub_right, inner_fine_coarseInt, inner_fine_coarseInt, inner_fine_coarseInt, inner_fine_coarseInt]; ring
  rw [e, norm_add_sq_real, h]; ring

theorem norm_fine_sub_sq_le (b : Scale) {φ ψ : Test d} (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) : ‖fineVector K b φ - fineVector K b ψ‖ ^ 2 ≤ ‖fineVector K b φ‖ ^ 2 + ‖fineVector K b ψ‖ ^ 2 := by
  rw [norm_sub_sq_real]; linarith [inner_fine_nonneg K b hφ hψ]

variable (K) in
/-- **The bound of the variances, first part**: `Var h_r(z) ≤ log(1/r) + C`. -/
theorem var_avg_le (ρ : PinDensity (Space d)) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r : ℝ) (z : Space d), 0 < r → r ≤ 1 → ‖z‖ ≤ R →
    Var[fun ω => avg (pinned S ρ ω) r z; P] ≤ Real.log (1 / r) + C := by
  obtain ⟨D, hD0, hD⟩ := exists_supp (rho0 d).toFun
  obtain ⟨D', hD0', hD'⟩ := exists_supp ρ.toFun
  obtain ⟨C, hC, h⟩ := exists_coarseInt_bound K (max (D + R) D')
  refine ⟨‖fineVector K ⟨1, zero_lt_one⟩ (rho0 d).toFun‖ ^ 2 + ‖fineVector K ⟨1, zero_lt_one⟩ ρ.toFun‖ ^ 2 + (C + C) ^ 2 + 1, by positivity, fun {Ω _ P} S r z hr hr1 hz => ?_⟩
  have h1 := var_sub S (avg_ae S r z) (field_ae' S ρ.toFun)
  simp only [avg_pinned S ρ hr]
  rw [h1]
  change ‖fv K (tst r z) - fv K ρ.toFun‖ ^ 2 ≤ _
  rw [norm_fv_sub_sq]
  have h2 := norm_fine_sub_sq_le (K := K) ⟨1, zero_lt_one⟩ (tst_nonneg hr z) ρ.nonneg
  have h3 := norm_fine_sq_le K (a := ⟨r, hr⟩) (b := ⟨1, zero_lt_one⟩) hr1 (tst_nonneg hr z) (integral_tst hr z)
  rw [norm_fine_tst K ⟨r, hr⟩ z] at h3
  have h4 := h (tst r z) (tst_nonneg hr z) (integral_tst hr z) fun x hx => tst_supp hD hr (by
    have := le_max_left (D + R) D'
    nlinarith)
  have h5 := h ρ.toFun ρ.nonneg ρ.mass fun x hx => hD' x ((le_max_right _ _).trans_lt hx)
  have h6 : ‖coarseInt K (tst r z) - coarseInt K ρ.toFun‖ ^ 2 ≤ (C + C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h4 h5)) 2
  change _ ≤ Real.log (1 / r) + _ at h3
  linarith

variable (K) in
/-- **The bound of the variances, first part**, for `r = 2^{-k}`. -/
theorem var_avg_dyadic (ρ : PinDensity (Space d)) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (z : Space d), ‖z‖ ≤ R →
    Var[fun ω => avg (pinned S ρ ω) (2⁻¹ ^ k) z; P] ≤ k * Real.log 2 + C := by
  obtain ⟨C, hC, h⟩ := var_avg_le K ρ R
  refine ⟨C, hC, fun {Ω _ P} S k z hz => ?_⟩
  have h1 := h S (2⁻¹ ^ k) z (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hz
  have e : Real.log (1 / 2⁻¹ ^ k) = k * Real.log 2 := by rw [one_div, inv_pow, inv_inv, Real.log_pow]
  rwa [e] at h1

variable (K) in
/-- **The bound of the variances, second part**: `Var(h_r(z) - h_{r'}(z')) ≤ C_A` for `r/2 ≤ r' ≤ 2r`, `‖z - z'‖ ≤ Ar`. -/
theorem var_avg_sub_le (A : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ρ : PinDensity (Space d)) (r r' : ℝ) (z z' : Space d), 0 < r → r / 2 ≤ r' → r' ≤ 2 * r →
    ‖z - z'‖ ≤ A * r → Var[fun ω => avg (pinned S ρ ω) r z - avg (pinned S ρ ω) r' z'; P] ≤ C := by
  obtain ⟨D, hD0, hD⟩ := exists_supp (rho0 d).toFun
  obtain ⟨M, hM0, hM⟩ := exists_sup (rho0 d).toFun
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fine_bound K ⟨1, zero_lt_one⟩ (2 * D + |A|)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_coarseInt_bound K (2 * D + |A|)
  set B := C₁ * (2 ^ d * M) with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ (s : ℝ) (w : Space d), 1 / 2 ≤ s → s ≤ 2 → ‖w‖ ≤ |A| → ‖fv K (tst s w)‖ ≤ B + C₂ := fun s w hs hs' hw => by
    have hs0 : 0 < s := by linarith
    have hsup : ∀ x, 2 * D + |A| < ‖x‖ → tst s w x = 0 := fun x hx => tst_supp hD hs0 (by nlinarith)
    refine (norm_add_le _ _).trans (add_le_add (h₁ _ _ (by positivity) (fun x => ?_) hsup) (h₂ _ (tst_nonneg hs0 w) (integral_tst hs0 w) hsup))
    rw [tst_apply hs0, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s ^ d)⁻¹)]
    refine mul_le_mul ?_ (hM _) (abs_nonneg _) (by positivity)
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [inv_le_comm₀ hs0 two_pos]; linarith
  refine ⟨(B + C₂ + (B + C₂)) ^ 2 + 1, by positivity, fun {Ω _ P} S ρ r r' z z' hr h1 h2 h3 => ?_⟩
  have hr' : 0 < r' := by linarith
  have hA : ‖r⁻¹ • (z' - z)‖ ≤ |A| := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_le_iff₀ hr, norm_sub_rev]
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hr.le)
  have e : ∀ ω, avg (pinned S ρ ω) r z - avg (pinned S ρ ω) r' z' = avg (field (zoom S z hr) ω) 1 0 - avg (field (zoom S z hr) ω) (r' / r) (r⁻¹ • (z' - z)) := fun ω => by
    rw [avg_pinned S ρ hr, avg_pinned S ρ hr', avg_zoom S z 0 hr one_pos, avg_zoom S z _ hr (div_pos hr' hr), mul_one, smul_zero, add_zero, mul_div_cancel₀ _ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel]; ring
  simp only [e]
  rw [var_sub (zoom S z hr) (avg_ae _ _ _) (avg_ae _ _ _)]
  have k1 := key 1 0 (by norm_num) (by norm_num) (by rw [norm_zero]; exact abs_nonneg A)
  have k2 := key (r' / r) (r⁻¹ • (z' - z)) (by rw [le_div_iff₀ hr]; linarith) (by rw [div_le_iff₀ hr]; exact h2) hA
  have := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (fv K (tst 1 0)) (fv K (tst (r' / r) (r⁻¹ • (z' - z))))).trans (add_le_add k1 k2)) 2
  linarith

/-- **The bound of the variances, third part**: `Var(H_r(z) - h_r(z))` is the same number for all `r > 0`, all `z` and all setups. -/
theorem var_H_sub_avg (S : Setup K P) (ρ : PinDensity (Space d)) {r : ℝ} (hr : 0 < r) (z : Space d) :
    Var[fun ω => Hpin S ρ r ω z - avg (pinned S ρ ω) r z; P] = ‖fv K (tst 1 0)‖ ^ 2 := by
  have e : ∀ ω, Hpin S ρ r ω z - avg (pinned S ρ ω) r z = -avg (field (zoom S z hr) ω) 1 0 := fun ω => by
    rw [avg_pinned S ρ hr, avg_zoom S z 0 hr one_pos, mul_one, smul_zero, add_zero, Hpin_apply]; ring
  simp only [e]
  rw [variance_fun_neg, variance_congr (avg_ae (zoom S z hr) 1 0), (zoom S z hr).whiteNoise.variance_eq]

end StrongConfluence.Gbd
