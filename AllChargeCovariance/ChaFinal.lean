import AllChargeCovariance.ChaBound
import AllChargeCovariance.AdmFinal
import NonposCharge.Defs.S09

/-!
# The charts `ψ_p` in the boxes `C_r`, and the local form of a conformal map

`R₀ = 64 d`. With `|x|_∞ ≤ 4` and `|p| ≥ R₀` one has `16|x| ≤ |p|`, so the bounds of `ChaBound.lean` hold on `C_4`.

* `chart_lam`: `λ_{ψ_p}(x) = |p|²/|x-p|²`; `chart_symm_lam`: the same for the inverse.
* `isPreconnected_away`: `ℝ^d \ {p}` is connected, so the theorems of `PullTheory` apply to `chart hp`.
* `chart_bounds`, `norm_psi_sub_box`, `mapsTo_cbox`, `cbox_subset_image`, `image_image_psi`: bounds in the boxes.
* `chart_zoom`: the zoom identity in the form needed for `PullTheory.zoom`.
* `local_form`: a conformal map near a point.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)

namespace AllChargeCovariance.Cha

variable {d : ℕ}

theorem norm_sq_le_of_cbox {x : Space d} {r : ℝ} (hx : x ∈ cbox (0 : Space d) r) : ‖x‖ ^ 2 ≤ d * r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hx i
        rw [show (0 : Space d) i = 0 from rfl, sub_zero] at h
        rw [Real.norm_eq_abs]; gcongr
    _ = d * r ^ 2 := by simp

theorem norm_le_of_cbox {x : Space d} {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ cbox (0 : Space d) r) : ‖x‖ ≤ d * r := by
  have h1 : ‖x‖ ^ 2 ≤ (d * r) ^ 2 := by
    refine (norm_sq_le_of_cbox hx).trans ?_
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      rw [mul_pow]; gcongr; nlinarith
  exact abs_le_of_sq_le_sq' h1 (by positivity) |>.2

theorem mem_cbox_of_norm {x y : Space d} {r : ℝ} (h : ‖y - x‖ ≤ r) : y ∈ cbox x r := fun i => by
  have := (PiLp.norm_apply_le (y - x) i).trans h
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at this

theorem mem_obox_of_norm {x y : Space d} {r : ℝ} (h : ‖y - x‖ < r) : y ∈ obox x r := fun i => by
  have := (PiLp.norm_apply_le (y - x) i).trans_lt h
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at this

/-- `|p| ≥ 64 d` and `x ∈ C_4` give `16|x| ≤ |p|`. -/
theorem near_of_box {p x : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) (hx : x ∈ cbox (0 : Space d) 4) : 16 * ‖x‖ ≤ ‖p‖ := by
  have := norm_le_of_cbox (by norm_num) hx; linarith

theorem ne_zero_of_far (hd : 0 < d) {p : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) : p ≠ 0 := by
  rintro rfl
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [norm_zero] at hp; linarith

theorem cbox_subset_away (hd : 0 < d) {p : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) : cbox (0 : Space d) 4 ⊆ away p :=
  fun _ hx => near_ne (ne_zero_of_far hd hp) (near_of_box hp hx)

theorem isPreconnected_away (hd : 2 ≤ d) (p : Space d) : IsPreconnected (away p : Set (Space d)) := by
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ p).isPreconnected
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hd

theorem chart_lam (hd : 0 < d) {p x : Space d} (hp : p ≠ 0) (hx : x ≠ p) : (chart hp).lam x = lamP p x := by
  have : Nontrivial (Space d) := by have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; infer_instance
  rw [ST.lam_eq_of_fderiv (chart hp) ((refl (x - p)).trans (refl p)) (hasFDerivAt_psi hx).fderiv (ST.abs_det_isometry _), abs_of_pos (lamP_pos hp hx)]

theorem chart_symm_lam (hd : 0 < d) {p y : Space d} (hp : p ≠ 0) (hy : y ≠ -p) : (chart hp).symm.lam y = lamP (-p) y := by
  have : Nontrivial (Space d) := by have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; infer_instance
  rw [ST.lam_eq_of_fderiv (chart hp).symm ((refl (y - -p)).trans (refl (-p))) (hasFDerivAt_psi hy).fderiv (ST.abs_det_isometry _),
    abs_of_pos (lamP_pos (neg_ne_zero.2 hp) hy)]

/-- **Bounds for `ψ_p`** on `C_4`, with the constant `200 d²`. -/
theorem chart_bounds (hd : 0 < d) {p x : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) (hx : x ∈ cbox (0 : Space d) 4) :
    ‖psi p x - x‖ ≤ 200 * d ^ 2 / ‖p‖ ∧ ‖fderiv ℝ (psi p) x - ContinuousLinearMap.id ℝ (Space d)‖ ≤ 200 * d ^ 2 / ‖p‖ ∧ |Real.log (lamP p x)| ≤ 200 * d ^ 2 / ‖p‖ := by
  have h0 := ne_zero_of_far hd hp
  have h1 := near_of_box hp hx
  have h2 := norm_le_of_cbox (by norm_num) hx
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : ‖x‖ ≤ 4 * d ^ 2 := by nlinarith
  refine ⟨(norm_psi_sub_le h0 h1).trans ?_, (norm_fderiv_psi_sub_le h0 h1).trans ?_, (abs_log_lamP_le h0 h1).trans ?_⟩
  · refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have : ‖x‖ ^ 2 ≤ (d * 4) ^ 2 := by gcongr
    nlinarith
  · rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (norm_nonneg _); nlinarith
  · rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (norm_nonneg _); nlinarith

/-- `ψ_p` moves points of the box `C_r`, `r ≤ 4`, by at most `r²/16`. -/
theorem norm_psi_sub_box (hd : 0 < d) {p x : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) {r : ℝ} (hr : r ≤ 4) (hx : x ∈ cbox (0 : Space d) r) :
    ‖psi p x - x‖ ≤ r ^ 2 / 16 := by
  have h0 := ne_zero_of_far hd hp
  have h1 : 16 * ‖x‖ ≤ ‖p‖ := near_of_box hp fun i => (hx i).trans hr
  refine (norm_psi_sub_le h0 h1).trans ?_
  rw [div_le_iff₀ (norm_pos_iff.2 h0)]
  calc 4 * ‖x‖ ^ 2 ≤ 4 * (d * r ^ 2) := by gcongr; exact norm_sq_le_of_cbox hx
    _ = r ^ 2 / 16 * (64 * d) := by ring
    _ ≤ _ := by gcongr

/-- `ψ_p(C_r) ⊆ C_{r + r²/16}`, `r ≤ 4`; for example `ψ_p(C_2) ⊆ C_{9/4}` and `ψ_p(C_1) ⊆ C_{17/16}`. -/
theorem mapsTo_cbox (hd : 0 < d) {p : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) {r : ℝ} (hr : r ≤ 4) :
    MapsTo (psi p) (cbox (0 : Space d) r) (cbox (0 : Space d) (r + r ^ 2 / 16)) := fun x hx i => by
  have h1 := mem_cbox_of_norm (norm_psi_sub_box hd hp hr hx) i
  have h2 := hx i
  have h3 := abs_sub_le (psi p x i) (x i) ((0 : Space d) i)
  linarith

/-- `C_r ⊆ ψ_p(C_s)` for `r + r²/16 ≤ s`, `r ≤ 4`; for example `C_1 ⊆ ψ_p(C_2)`. -/
theorem cbox_subset_image (hd : 0 < d) {p : Space d} (hp : 64 * (d : ℝ) ≤ ‖p‖) {r s : ℝ} (hr : r ≤ 4) (hs : r + r ^ 2 / 16 ≤ s) :
    cbox (0 : Space d) r ⊆ psi p '' cbox (0 : Space d) s := fun y hy => by
  have hp' : 64 * (d : ℝ) ≤ ‖-p‖ := by rwa [norm_neg]
  refine ⟨psi (-p) y, fun i => (mapsTo_cbox hd hp' hr hy i).trans hs, ?_⟩
  have h := psi_neg_psi (neg_ne_zero.2 (ne_zero_of_far hd hp)) (x := y) (cbox_subset_away hd hp' fun i => (hy i).trans hr)
  rwa [neg_neg] at h

/-- `ψ_{-p}(ψ_p(S)) = S` for `p ∉ S`. -/
theorem image_image_psi {p : Space d} (hp : p ≠ 0) {S : Set (Space d)} (hS : p ∉ S) : psi (-p) '' (psi p '' S) = S := by
  rw [image_image]
  exact (image_congr fun x hx => psi_neg_psi hp fun h => hS (h ▸ hx)).trans (image_id' S)

/-- **Zoom**, in the form of `PullTheory.zoom`: `φ = ψ_p`, `φ' = ψ_{p'}`, `p' = r⁻¹(p - z)`. -/
theorem chart_zoom {p z : Space d} (hp : p ≠ 0) (hz : z ≠ p) {r : ℝ} (hr : 0 < r) (hp' : r⁻¹ • (p - z) ≠ 0) :
    ∀ x ∈ away (r⁻¹ • (p - z)), z + r • x ∈ away p ∧
      (chart hp).toFun (z + r • x) = psi p z + (r * lamP p z) • ((refl (z - p)).trans (refl p)) ((chart hp').toFun x) := by
  refine fun x hx => ⟨fun h => hx ?_, psi_zoom hz hr.ne' x⟩
  change x = _
  change z + r • x = p at h
  rw [← h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- **The local form of a conformal map** near `a ∈ U`: for all small `ρ` the points `a + ρx`, `x ∈ C_4`, are in `U`, and either `φ(a + ρx) = φ(a) + s O x` or
`φ(a + ρx) = φ(a) + s O ψ_p(x)` with `|p| ≥ 64 d`; the second formula holds for all `x` with `a + ρx ∈ U`, and `a + ρp ∉ U`. -/
theorem local_form (hd : 3 ≤ d) {U V : Opens (Space d)} (hU : IsPreconnected (U : Set (Space d))) (φ : ConformalDiffeo U V) {a : Space d} (ha : a ∈ U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → (∀ x ∈ cbox (0 : Space d) 4, a + ρ • x ∈ U) ∧
      ∃ (s : ℝ) (O : Space d ≃ₗᵢ[ℝ] Space d), 0 < s ∧ ((∀ x, a + ρ • x ∈ U → φ.toFun (a + ρ • x) = φ.toFun a + s • O x) ∨
        ∃ p : Space d, 64 * (d : ℝ) ≤ ‖p‖ ∧ a + ρ • p ∉ U ∧ ∀ x, a + ρ • x ∈ U → φ.toFun (a + ρ • x) = φ.toFun a + s • O (psi p x)) := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen a ha
  have hin : ∀ ρ : ℝ, 0 < ρ → ρ < ε / (8 * d) → ∀ x ∈ cbox (0 : Space d) 4, a + ρ • x ∈ U := fun ρ h0 h1 x hx => hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    rw [lt_div_iff₀ (by positivity)] at h1
    have := norm_le_of_cbox (by norm_num) hx
    nlinarith)
  obtain ⟨b, c, O', hc, h⟩ := Moebius.liouville_theorem hd U.isOpen hU (Adm.isConformalOn φ)
  let O : Space d ≃ₗᵢ[ℝ] Space d := O'.toLinearIsometryEquiv rfl
  have hO : ∀ x, O' x = O x := fun _ => rfl
  rcases h with h | ⟨x₀, hx₀, h⟩
  · refine ⟨ε / (8 * d), by positivity, fun ρ h0 h1 => ⟨hin ρ h0 h1, c * ρ, O, by positivity, Or.inl fun x hx => ?_⟩⟩
    rw [h _ hx, h _ ha, hO, hO, map_add, map_smul, smul_add, smul_smul, add_assoc]
  · have hne : x₀ - a ≠ 0 := fun e => hx₀ (by rwa [sub_eq_zero.1 e])
    have hn := norm_pos_iff.2 hne
    refine ⟨min (ε / (8 * d)) (‖x₀ - a‖ / (64 * d)), by positivity, fun ρ h0 h1 => ⟨hin ρ h0 (h1.trans_le (min_le_left _ _)), ?_⟩⟩
    have h2 := h1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    set p := ρ⁻¹ • (x₀ - a) with hp
    have hpn : ‖p‖ = ‖x₀ - a‖ / ρ := by rw [hp, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, div_eq_inv_mul]
    have hp0 : p ≠ 0 := norm_pos_iff.1 (by rw [hpn]; positivity)
    have hap : a + ρ • p = x₀ := by rw [hp, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]; abel
    refine ⟨c * ρ⁻¹ * (‖p‖ ^ 2)⁻¹, (refl p).trans O, by have := norm_pos_iff.2 hp0; positivity, Or.inr ⟨p, ?_, by rwa [hap], ?_⟩⟩
    · rw [hpn, le_div_iff₀ h0]; linarith
    · have key : ∀ x, a + ρ • x ∈ U → φ.toFun (a + ρ • x) = b + c • O x₀ + (c * ρ⁻¹ * (‖p‖ ^ 2)⁻¹) • O (refl p (psi p x + p)) := fun x hx => by
        have e1 : a + ρ • x - x₀ = ρ • (x - p) := by rw [← hap]; module
        have hP : ‖p‖ ^ 2 ≠ 0 := by simpa using hp0
        rw [h _ hx, hO, e1, ← inv0, inv0_smul h0.ne', psi_add, map_smul (refl p), refl_refl, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, add_assoc]
        congr 3
        field_simp
      intro x hx
      have k0 := key 0 (by rwa [smul_zero, add_zero])
      rw [smul_zero, add_zero, psi_zero hp0, zero_add] at k0
      rw [key x hx, k0, LinearIsometryEquiv.trans_apply, map_add, map_add, smul_add]
      abel

end AllChargeCovariance.Cha
