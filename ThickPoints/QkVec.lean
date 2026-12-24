import ThickPoints.QkPoint
import ThickPoints.QkFlat
import ThickPoints.QfMain

/-!
# Step M13: the vector `a_u`

`dv S Ψ U z = U k_{Ψz} - k_z`. With the reflection `(Rf)(s,(v,t)) = f(s,(v,-t))` of `𝓗`, `a_u` is the odd part `½(D - RD)` of `D = dv (u,0)`. No formula for `a_u` is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Metric
open PositiveQMetric
open HigherDimLFPP (bandKernel bandVec)
open scoped RealInnerProductSpace

namespace ThickPoints.Qk
open RT8

variable {m : ℕ} {S β : ℝ} {Ψ : Space (m + 1) → Space (m + 1)} {U : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)}

/-- `U k_{Ψz} - k_z`. -/
def dv (S : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (U : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) (z : Space (m + 1)) : WhiteNoiseIndex (m + 1) := U (kVec S (Ψ z)) - kVec S z

/-- The function of `dv`. -/
def fdv (S : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (z : Space (m + 1)) (p : ℝ × Space (m + 1)) : ℝ := (Ioo S⁻¹ 1).indicator (fun s => Qg.wK (m + 1) s * dif Ψ s p.2 z) p.1

theorem coeFn_dv (hS : 1 < S) (h : Near Ψ β) (hU : IsPull Ψ U) (z : Space (m + 1)) : (dv S Ψ U z : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] fdv S Ψ z := by
  have h1 := Qf.isPull_bandVec (h.smooth.of_le (by norm_num)) h.bij h.inv hU (Qg.isBandKernel_kern (d := m + 1)) (inv_pos.2 (one_pos.trans hS)) 1 (Ψ z)
  have h2 : (U (kVec S (Ψ z)) : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] fun p => jac Ψ p.2 * bandKernel (kern (m + 1)) S⁻¹ 1 (Ψ z) (p.1, Ψ p.2) := h1
  filter_upwards [Lp.coeFn_sub (U (kVec S (Ψ z))) (kVec S z), h2, coeFn_k hS z] with p e1 e2 e3
  rw [dv, e1, Pi.sub_apply, e2, e3]
  by_cases hp : p.1 ∈ Ioo S⁻¹ 1
  · simp only [fdv, dif, bandKernel, HigherDimLFPP.scaleKernel, indicator_of_mem hp, Qg.wK, neg_div]; ring
  · simp only [fdv, bandKernel, indicator_of_notMem hp, mul_zero, sub_zero]

theorem fdv_of_mem (z : Space (m + 1)) {p : ℝ × Space (m + 1)} (hp : p.1 ∈ Ioo S⁻¹ 1) : fdv S Ψ z p = Qg.wK (m + 1) p.1 * dif Ψ p.1 p.2 z := indicator_of_mem hp _

theorem fdv_zero (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) (hS : 1 < S) {z : Space (m + 1)} (hz : |ver m z| ≤ 1) {p : ℝ × Space (m + 1)} (hp : p ∉ box2 S z) : fdv S Ψ z p = 0 := by
  by_cases hp1 : p.1 ∈ Ioo S⁻¹ 1
  · have h2 : 2 < ‖z - p.2‖ := by
      by_contra hc
      exact hp (mk_mem_prod hp1 (by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact not_lt.1 hc))
    rw [fdv_of_mem z hp1, dif_zero h h0 h1 (one_pos.trans hS) hp1 hz h2, mul_zero]
  · exact indicator_of_notMem hp1 _

/-! ### The reflection -/

variable (m) in
/-- `(s,(v,t)) ↦ (s,(v,-t))`. -/
def refl (p : ℝ × Space (m + 1)) : ℝ × Space (m + 1) := (p.1, Qg.flip (Fin.last m) p.2)

theorem measurePreserving_refl : MeasurePreserving (refl m) volume volume := (MeasurePreserving.id volume).prod (Qg.flip (Fin.last m)).measurePreserving

variable (m) in
/-- `(Rf)(s,(v,t)) = f(s,(v,-t))`. -/
def Rf : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1) := Lp.compMeasurePreservingₗᵢ ℝ (refl m) measurePreserving_refl

theorem coeFn_Rf {k : WhiteNoiseIndex (m + 1)} {F : ℝ × Space (m + 1) → ℝ} (h : (k : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] F) : (Rf m k : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] fun p => F (refl m p) :=
  (Lp.coeFn_compMeasurePreserving k measurePreserving_refl).trans (measurePreserving_refl.quasiMeasurePreserving.ae h)

theorem flip_pt (v : Space m) (t : ℝ) : Qg.flip (Fin.last m) (pt v t) = pt v (-t) := by
  ext i; rw [Qg.flip_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [pt, incl, eT]
  · simp [pt, incl, eT, (Fin.castSucc_lt_last j).ne]

theorem norm_sub_flip (u : Space m) (y : Space (m + 1)) : ‖pt u 0 - Qg.flip (Fin.last m) y‖ = ‖pt u 0 - y‖ := by
  have h : pt u 0 - Qg.flip (Fin.last m) y = Qg.flip (Fin.last m) (pt u 0 - y) := by rw [map_sub, flip_pt, neg_zero]
  rw [h, LinearIsometryEquiv.norm_map]

theorem refl_mem {u : Space m} {p : ℝ × Space (m + 1)} : refl m p ∈ box2 S (pt u 0) ↔ p ∈ box2 S (pt u 0) := by
  simp only [box2, refl, mem_prod, mem_closedBall, dist_comm _ (pt u 0), dist_eq_norm, norm_sub_flip]

theorem Rf_kVec (hS : 1 < S) (v : Space m) : Rf m (kVec S (pt v 0)) = kVec S (pt v 0) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_Rf (coeFn_k hS (pt v 0)), coeFn_k hS (pt v 0)] with p e1 e2
  have : ∀ s : ℝ, kern (m + 1) (s⁻¹ • (pt v 0 - Qg.flip (Fin.last m) p.2)) = kern (m + 1) (s⁻¹ • (pt v 0 - p.2)) := fun s => by
    rw [kern_smul, kern_smul, norm_sub_flip]
  rw [e1, e2]
  simp only [refl, this]

/-! ### The odd part -/

/-- `a_u = ½(D - RD)`, `D = U k_{Ψ(u,0)} - k_{(u,0)}`. -/
def aV (S : ℝ) (Ψ : Space (m + 1) → Space (m + 1)) (U : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) (u : Space m) : WhiteNoiseIndex (m + 1) :=
  (1 / 2 : ℝ) • (dv S Ψ U (pt u 0) - Rf m (dv S Ψ U (pt u 0)))

theorem norm_half (x : WhiteNoiseIndex (m + 1)) : ‖(1 / 2 : ℝ) • (x - Rf m x)‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have := norm_sub_le x (Rf m x)
  rw [LinearIsometry.norm_map] at this; linarith

theorem norm_aV_le (u : Space m) : ‖aV S Ψ U u‖ ≤ ‖dv S Ψ U (pt u 0)‖ := norm_half _

theorem norm_aV_sub_le (u v : Space m) : ‖aV S Ψ U u - aV S Ψ U v‖ ≤ ‖dv S Ψ U (pt u 0) - dv S Ψ U (pt v 0)‖ := by
  have h : aV S Ψ U u - aV S Ψ U v = (1 / 2 : ℝ) • ((dv S Ψ U (pt u 0) - dv S Ψ U (pt v 0)) - Rf m (dv S Ψ U (pt u 0) - dv S Ψ U (pt v 0))) := by
    rw [aV, aV, map_sub]; module
  rw [h]; exact norm_half _

/-- An odd vector is orthogonal to the flat vectors. -/
theorem inner_aV_kVec (hS : 1 < S) (u v : Space m) : ⟪aV S Ψ U u, kVec S (pt v 0)⟫ = 0 := by
  have h : ⟪Rf m (dv S Ψ U (pt u 0)), kVec S (pt v 0)⟫ = ⟪dv S Ψ U (pt u 0), kVec S (pt v 0)⟫ := by
    conv_lhs => rw [← Rf_kVec hS v]
    exact (Rf m).inner_map_map _ _
  rw [aV, real_inner_smul_left, inner_sub_left, h, sub_self, mul_zero]

theorem coeFn_aV (hS : 1 < S) (h : Near Ψ β) (hU : IsPull Ψ U) (u : Space m) :
    (aV S Ψ U u : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] fun p => 1 / 2 * (fdv S Ψ (pt u 0) p - fdv S Ψ (pt u 0) (refl m p)) := by
  have h1 := coeFn_dv hS h hU (pt u 0)
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (dv S Ψ U (pt u 0) - Rf m (dv S Ψ U (pt u 0))), Lp.coeFn_sub (dv S Ψ U (pt u 0)) (Rf m (dv S Ψ U (pt u 0))), h1, coeFn_Rf h1] with p e1 e2 e3 e4
  rw [aV, e1, Pi.smul_apply, e2, Pi.sub_apply, e3, e4, smul_eq_mul]

theorem faV_zero (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) (hS : 1 < S) {u : Space m} {p : ℝ × Space (m + 1)} (hp : p ∉ box2 S (pt u 0)) :
    1 / 2 * (fdv S Ψ (pt u 0) p - fdv S Ψ (pt u 0) (refl m p)) = 0 := by
  rw [fdv_zero h h0 h1 hS (by simp) hp, fdv_zero h h0 h1 hS (by simp) (fun hq => hp (refl_mem.1 hq)), sub_self, mul_zero]

theorem inner_aV_far (hS : 1 < S) (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) (hU : IsPull Ψ U) {u v : Space m} (huv : 4 < ‖u - v‖) :
    ⟪aV S Ψ U u, aV S Ψ U v⟫ = 0 ∧ ⟪aV S Ψ U u, gVec S v⟫ = 0 := by
  have hd : ∀ p : ℝ × Space (m + 1), p ∈ box2 S (pt u 0) → p ∉ box2 S (pt v 0) := fun p hp hq => by
    have a1 := mem_closedBall_iff_norm.1 (mem_prod.1 hp).2
    have a2 := mem_closedBall_iff_norm.1 (mem_prod.1 hq).2
    have a3 := norm_sub_le (p.2 - pt v 0) (p.2 - pt u 0)
    rw [sub_sub_sub_cancel_left, pt_sub_pt, sub_zero, norm_pt_zero] at a3
    linarith
  refine ⟨inner_eq_zero_of_ae (coeFn_aV hS h hU u) (coeFn_aV hS h hU v) fun p => ?_, inner_eq_zero_of_ae (coeFn_aV hS h hU u) (Qg.coeFn_gVec hS v) fun p => ?_⟩
  · by_cases hp : p ∈ box2 S (pt u 0)
    · exact Or.inr (faV_zero h h0 h1 hS (hd p hp))
    · exact Or.inl (faV_zero h h0 h1 hS hp)
  · by_cases hp : p ∈ box2 S (pt u 0)
    · refine Or.inr (Qg.slab_eq_zero (Qg.adm_g hS _) fun hq => hd p hp ?_)
      exact mk_mem_prod (mem_prod.1 hq).1 (closedBall_subset_closedBall one_le_two (mem_prod.1 hq).2)
    · exact Or.inl (faV_zero h h0 h1 hS hp)

/-! ### The estimates -/

theorem exists_dv_bound (m : ℕ) (hS : 1 < S) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧ ∀ (Ψ : Space (m + 1) → Space (m + 1)) (U : WhiteNoiseIndex (m + 1) →ₗᵢ[ℝ] WhiteNoiseIndex (m + 1)) (β : ℝ),
    0 < β → β ≤ δ → Near Ψ β → IsPull Ψ U →
      (∀ z, |ver m z| ≤ 1 → ‖dv S Ψ U z‖ ≤ C * β ∧ ∀ z', |ver m z'| ≤ 1 → ‖dv S Ψ U z - dv S Ψ U z'‖ ≤ C * β * ‖z - z'‖) ∧
      ∀ u : Space m, ‖dv S Ψ U (pt u 0) - aV S Ψ U u‖ ≤ C * (β * √β) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hδ1, H1⟩ := exists_dif_bound m S hS
  obtain ⟨C₂, δ₂, hC₂, hδ₂, hδ2, H2⟩ := exists_dif_even m S hS
  set w := S ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) with hw
  have w0 : 0 ≤ w := Real.rpow_nonneg (one_pos.trans hS).le _
  have r0 : 0 ≤ rV (m + 1) S := rV_nonneg
  refine ⟨w * (C₁ + C₂) * rV (m + 1) S, min δ₁ δ₂, by positivity, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ1, fun Ψ U β h0 hle h hU => ?_⟩
  have h1 : β ≤ 1 / 100 := hle.trans ((min_le_left _ _).trans hδ1)
  have K1 := H1 Ψ β h0 (hle.trans (min_le_left _ _)) h
  have K2 := H2 Ψ β h0 (hle.trans (min_le_right _ _)) h
  refine ⟨fun z hz => ⟨?_, fun z' hz' => ?_⟩, fun u => ?_⟩
  · refine (norm_le_of_ae (S := S) (coeFn_dv hS h hU z) z z (B := w * (C₁ + C₂) * β) (by positivity) (fun p hp => ?_) fun p hp => fdv_zero h h0.le h1 hS hz fun hq => hp (Or.inl hq)).trans_eq (by ring)
    rw [fdv_of_mem z hp, abs_mul, mul_assoc w]
    refine mul_le_mul (wK_le hS hp) ((K1 p.1 hp p.2 z hz).1.trans ?_) (abs_nonneg _) w0
    exact mul_le_mul_of_nonneg_right (by linarith) h0.le
  · have hae : ((dv S Ψ U z - dv S Ψ U z' : WhiteNoiseIndex (m + 1)) : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] fun p => fdv S Ψ z p - fdv S Ψ z' p := by
      filter_upwards [Lp.coeFn_sub (dv S Ψ U z) (dv S Ψ U z'), coeFn_dv hS h hU z, coeFn_dv hS h hU z'] with p e1 e2 e3
      rw [e1, Pi.sub_apply, e2, e3]
    refine (norm_le_of_ae (S := S) hae z z' (B := w * (C₁ + C₂) * β * ‖z - z'‖) (by positivity) (fun p hp => ?_) fun p hp => ?_).trans_eq (by ring)
    · rw [fdv_of_mem z hp, fdv_of_mem z' hp, ← mul_sub, abs_mul, mul_assoc w, mul_assoc w]
      refine mul_le_mul (wK_le hS hp) (((K1 p.1 hp p.2 z hz).2 z' hz').trans ?_) (abs_nonneg _) w0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0.le) (norm_nonneg _)
    · rw [fdv_zero h h0.le h1 hS hz fun hq => hp (Or.inl hq), fdv_zero h h0.le h1 hS hz' fun hq => hp (Or.inr hq), sub_zero]
  · have hae : ((dv S Ψ U (pt u 0) - aV S Ψ U u : WhiteNoiseIndex (m + 1)) : ℝ × Space (m + 1) → ℝ) =ᵐ[volume] fun p => 1 / 2 * (fdv S Ψ (pt u 0) p + fdv S Ψ (pt u 0) (refl m p)) := by
      filter_upwards [Lp.coeFn_sub (dv S Ψ U (pt u 0)) (aV S Ψ U u), coeFn_dv hS h hU (pt u 0), coeFn_aV hS h hU u] with p e1 e2 e3
      rw [e1, Pi.sub_apply, e2, e3]; ring
    have hb : 0 ≤ β * √β := by positivity
    refine (norm_le_of_ae (S := S) hae (pt u 0) (pt u 0) (B := w * (C₁ + C₂) * (β * √β)) (by positivity) (fun p hp => ?_) fun p hp => ?_).trans_eq (by ring)
    · have hp' : (refl m p).1 ∈ Ioo S⁻¹ 1 := hp
      rw [fdv_of_mem _ hp, fdv_of_mem _ hp']
      have e : (refl m p).2 = pt (hor m p.2) (-ver m p.2) := by rw [← flip_pt, pt_hor_ver]; rfl
      have h3 := K2 p.1 hp u (hor m p.2) (ver m p.2)
      rw [pt_hor_ver, ← e] at h3
      have e2 : 1 / 2 * (Qg.wK (m + 1) p.1 * dif Ψ p.1 p.2 (pt u 0) + Qg.wK (m + 1) (refl m p).1 * dif Ψ (refl m p).1 (refl m p).2 (pt u 0)) =
          Qg.wK (m + 1) p.1 * (1 / 2 * (dif Ψ p.1 p.2 (pt u 0) + dif Ψ p.1 (refl m p).2 (pt u 0))) := by simp only [refl]; ring
      rw [e2, abs_mul, mul_assoc w]
      refine mul_le_mul (wK_le hS hp) ?_ (abs_nonneg _) w0
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h4 : 0 ≤ C₁ * (β * √β) := by positivity
      have h5 : 0 ≤ C₂ * (β * √β) := by positivity
      linarith
    · have hp2 : p ∉ box2 S (pt u 0) := fun hq => hp (Or.inl hq)
      rw [fdv_zero h h0.le h1 hS (by simp) hp2, fdv_zero h h0.le h1 hS (by simp) (fun hq => hp2 (refl_mem.1 hq)), add_zero, mul_zero]

end ThickPoints.Qk
