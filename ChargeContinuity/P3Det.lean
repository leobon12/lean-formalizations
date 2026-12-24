import ChargeContinuity.A5Skel
import AllChargeCovariance.GluScale

/-!
# `StP3`, part 1: the annular test in other coordinates (deterministic)

`hTestAt_of_hTest`: if `M(x,y) = c D(z+rx, z+ry)` and `N(x,y) = c' E(z+rx, z+ry)` with `c ≤ k c'`, the test for `(M,N)` in the unit annulus with the cap `m` gives the test for `(D,E)` at `(z,r)` with the cap `m/c` and the constant `b k`.
-/

set_option autoImplicit false
noncomputable section
open Set PositiveQMetric NonposCharge
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.P3
variable {d : ℕ}

/-- `x ↦ z + r x` -/
def aff (z : Space d) (r : ℝ) (x : Space d) : Space d := z + r • x
/-- `x ↦ (x - z)/r` -/
def ffa (z : Space d) (r : ℝ) (x : Space d) : Space d := r⁻¹ • (x - z)

theorem aff_ffa {z : Space d} {r : ℝ} (hr : 0 < r) (x : Space d) : aff z r (ffa z r x) = x := by
  rw [aff, ffa, smul_inv_smul₀ hr.ne', add_sub_cancel]
theorem ffa_aff {z : Space d} {r : ℝ} (hr : 0 < r) (x : Space d) : ffa z r (aff z r x) = x := by
  rw [aff, ffa, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
theorem aff_injective {z : Space d} {r : ℝ} (hr : 0 < r) : Function.Injective (aff z r) := Function.LeftInverse.injective (ffa_aff hr)

theorem norm_ffa {z : Space d} {r : ℝ} (hr : 0 < r) (x : Space d) : r * ‖ffa z r x - 0‖ = ‖x - z‖ := by
  rw [sub_zero, ffa, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mul_inv_cancel_left₀ hr.ne']

theorem ffa_mem_cband {z : Space d} {r : ℝ} (hr : 0 < r) (a b : ℝ) (x : Space d) : ffa z r x ∈ cband .round 0 1 a b ↔ x ∈ cband .round z r a b := by
  change 1 * a ≤ ‖ffa z r x - 0‖ ∧ ‖ffa z r x - 0‖ ≤ 1 * b ↔ r * a ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ r * b
  rw [← norm_ffa hr x, mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr, one_mul, one_mul]

theorem ffa_mem_oband {z : Space d} {r : ℝ} (hr : 0 < r) (a b : ℝ) (x : Space d) : ffa z r x ∈ oband .round 0 1 a b ↔ x ∈ oband .round z r a b := by
  change 1 * a < ‖ffa z r x - 0‖ ∧ ‖ffa z r x - 0‖ < 1 * b ↔ r * a < ‖x - z‖ ∧ ‖x - z‖ < r * b
  rw [← norm_ffa hr x, mul_lt_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr, one_mul, one_mul]

theorem ffa_level {z : Space d} {r : ℝ} (hr : 0 < r) (a : ℝ) (x : Space d) : gau .round (ffa z r x - 0) = 1 * a ↔ gau .round (x - z) = r * a := by
  change ‖ffa z r x - 0‖ = 1 * a ↔ ‖x - z‖ = r * a
  rw [← norm_ffa hr x, mul_right_inj' hr.ne', one_mul]

theorem aff_image_oband {z : Space d} {r : ℝ} (hr : 0 < r) (a b : ℝ) : aff z r '' oband .round 0 1 a b = oband .round z r a b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [← ffa_mem_oband hr, ffa_aff hr]
  · exact fun hx => ⟨ffa z r x, (ffa_mem_oband hr a b x).2 hx, aff_ffa hr x⟩

/-- the metric `c D` in the coordinates of `(z,r)` -/
def co (D : ExtMetric (Space d)) (z : Space d) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) : ExtMetric (Space d) := (AllChargeCovariance.Plane.pullMet D (aff z r) (aff_injective hr)).scale c hc

section Co
variable {D E : ExtMetric (Space d)} {z : Space d} {r c c' : ℝ} (hr : 0 < r) (hc : 0 < c) (hc' : 0 < c')

theorem co_len (P : ℝ → Space d) (a b : ℝ) : (co D z hr hc).len (fun s => ffa z r (P s)) a b = ENNReal.ofReal c * D.len P a b := by
  rw [co, ExtMetric.len_scale]
  congr 1
  change D.len (fun s => aff z r (ffa z r (P s))) a b = _
  simp only [aff_ffa hr]

theorem co_curve {P : ℝ → Space d} {a b : ℝ} (h : D.IsCurve P a b) : (co D z hr hc).IsCurve (fun s => ffa z r (P s)) a b := by
  refine ⟨h.1, (ExtMetric.continuousOn_scale_iff _ c hc _ _).2 ?_⟩
  have h1 : Isometry fun q : D.Space => (AllChargeCovariance.Plane.pullMet D (aff z r) (aff_injective hr)).pt (ffa z r (D.val q)) := fun p q => by
    change D (aff z r (ffa z r (D.val p)), aff z r (ffa z r (D.val q))) = D (D.val p, D.val q)
    rw [aff_ffa hr, aff_ffa hr]
  exact h1.continuous.comp_continuousOn h.2

theorem co_intDist (x y : Space d) : intDist (co D z hr hc) (oband .round 0 1 (1 / 4) 4) (ffa z r x) (ffa z r y) = ENNReal.ofReal c * intDist D (oband .round z r (1 / 4) 4) x y := by
  have h1 := AllChargeCovariance.Glu.intDist_scale (AllChargeCovariance.Plane.pullMet D (aff z r) (aff_injective hr)) hc (oband .round 0 1 (1 / 4) 4) (ffa z r x) (ffa z r y)
  rw [AllChargeCovariance.Plane.intDist_pullMet, aff_image_oband hr, aff_ffa hr, aff_ffa hr] at h1
  exact h1

theorem co_arm {P : ℝ → Space d} {a b u v : ℝ} (h : IsArm .round D z r a b P u v) : IsArm .round (co D z hr hc) 0 1 a b (fun s => ffa z r (P s)) u v where
  curve := co_curve hr hc h.curve
  finite := by rw [co_len]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite
  mapsTo := fun s hs => (ffa_mem_cband hr a b _).2 (h.mapsTo hs)
  ends := by simpa only [ffa_level hr] using h.ends

/-- **Change of coordinates.** -/
theorem hTestAt_of_hTest {k m b : ℝ} (hk : 0 ≤ k) (hck : c ≤ k * c') (h : HTest (co D z hr hc) (co E z hr hc') m b) {cap : ℝ} (hcap : c * cap ≤ m) : HTestAt D E z r cap (b * k) := by
  intro P u v hP hQ hL s t hus hst htv hS
  have h1 := h (fun s => ffa z r (P s)) u v (co_arm hr hc hP) ⟨(co_arm hr hc hP).toIsPath, fun s t hs hst ht h1 h2 => ?_⟩ ?_ s t hus hst htv (co_arm hr hc hS)
  · rw [co_len, co_intDist] at h1
    have h2 : ENNReal.ofReal c' * intDist E (oband .round z r (1 / 4) 4) (P s) (P t) ≤ ENNReal.ofReal c' * (ENNReal.ofReal (b * k) * D.len P s t) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul' hk]
      calc _ ≤ ENNReal.ofReal b * (ENNReal.ofReal (k * c') * D.len P s t) := by gcongr
        _ = _ := by rw [ENNReal.ofReal_mul hk]; ring
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc').ne' ENNReal.ofReal_ne_top).1 h2
  · rw [co_len, co_intDist]
    calc _ ≤ ENNReal.ofReal c * (ENNReal.ofReal 2 * intDist D (oband .round z r (1 / 4) 4) (P s) (P t)) := by
          gcongr; exact hQ.bound s t hs hst ht ((ffa_mem_oband hr _ _ _).1 h1) ((ffa_mem_oband hr _ _ _).1 h2)
      _ = _ := by ring
  · rw [co_len]
    calc _ ≤ ENNReal.ofReal c * ENNReal.ofReal cap := by gcongr
      _ = ENNReal.ofReal (c * cap) := (ENNReal.ofReal_mul hc.le).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hcap

end Co
end ChargeContinuity.P3
