import ThickPoints.QkDefs
import ThickPoints.QgMain

/-!
# Step M13: vectors with bounded support, and the flat vectors near `t = 0`

* `norm_le_of_ae`, `inner_eq_zero_of_ae`: norms and scalar products from pointwise information;
* `exists_flat`: `k_{(u,0)+e} - k_{(u,0)+e'} = (e^t-e'^t) g_u + O(ε|e^t-e'^t| + |e^u-e'^u|)` for `|e|, |e'| ≤ ε ≤ 1`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Metric
open PositiveQMetric
open scoped RealInnerProductSpace ENNReal

namespace ThickPoints.Qk
open RT8

variable {d m : ℕ} {S : ℝ}

/-! ### Boxes and norms -/

/-- `(1/S,1) × B̄(x,2)`. -/
def box2 (S : ℝ) (x : Space d) : Set (ℝ × Space d) := Ioo S⁻¹ 1 ×ˢ closedBall x 2

theorem measurableSet_box2 (x : Space d) : MeasurableSet (box2 S x) := measurableSet_Ioo.prod measurableSet_closedBall

theorem volume_box2 (x : Space d) : volume (box2 S x) = volume (Ioo S⁻¹ (1 : ℝ)) * volume (closedBall (0 : Space d) 2) := by
  rw [box2, show (volume : Measure (ℝ × Space d)) = volume.prod volume from rfl, Measure.prod_prod, Measure.addHaar_closedBall_center]

theorem volume_box2_ne_top (x : Space d) : volume (box2 S x) ≠ ⊤ := by
  rw [volume_box2]; exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) measure_closedBall_lt_top.ne

variable (d) in
/-- A bound for the root of the volume of two boxes. -/
def rV (S : ℝ) : ℝ := √(2 * volume.real (box2 S (0 : Space d)))

theorem rV_nonneg : 0 ≤ rV d S := Real.sqrt_nonneg _

theorem norm_le_of_ae {k : WhiteNoiseIndex d} {F : ℝ × Space d → ℝ} (h : (k : ℝ × Space d → ℝ) =ᵐ[volume] F) (x x' : Space d) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p : ℝ × Space d, p.1 ∈ Ioo S⁻¹ 1 → |F p| ≤ B) (h0 : ∀ p : ℝ × Space d, p ∉ box2 S x ∪ box2 S x' → F p = 0) : ‖k‖ ≤ B * rV d S := by
  have h1 := Qg.norm_sub_le_of_ae (k' := 0) (F' := fun _ => 0) h (Lp.coeFn_zero _ _ _) ((measurableSet_box2 (S := S) x).union (measurableSet_box2 x')) (measure_union_ne_top (volume_box2_ne_top x) (volume_box2_ne_top x')) hB
    (fun p hp => by rw [sub_zero]; exact hb p (hp.elim (fun h => (mem_prod.1 h).1) fun h => (mem_prod.1 h).1)) fun p hp => ⟨h0 p hp, rfl⟩
  rw [sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((measureReal_union_le _ _).trans_eq ?_)) hB)
  simp only [Measure.real, volume_box2]; ring

theorem inner_eq_zero_of_ae {k k' : WhiteNoiseIndex d} {F F' : ℝ × Space d → ℝ} (h : (k : ℝ × Space d → ℝ) =ᵐ[volume] F) (h' : (k' : ℝ × Space d → ℝ) =ᵐ[volume] F') (h0 : ∀ p, F p = 0 ∨ F' p = 0) : ⟪k, k'⟫ = 0 := by
  rw [Qg.inner_eq_integral h h']
  have : ∀ p, F p * F' p = 0 := fun p => mul_eq_zero.2 (h0 p)
  simp only [this, integral_zero]

/-! ### The functions behind the vectors -/

theorem coeFn_k (hS : 1 < S) (x : Space d) : (kVec S x : ℝ × Space d → ℝ) =ᵐ[volume] fun p => (Ioo S⁻¹ 1).indicator (fun s => Qg.wK d s * kern d (s⁻¹ • (x - p.2))) p.1 := Qg.coeFn_kVec hS x

theorem wG_eq {s : ℝ} (hs : 0 < s) : Qg.wG d s = Qg.wK d s * s⁻¹ := by
  rw [Qg.wG, Qg.wK, ← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring

theorem coeFn_g (hS : 1 < S) (u : Space m) : (gVec S u : ℝ × Space (m + 1) → ℝ) =ᵐ[volume]
    fun p => (Ioo S⁻¹ 1).indicator (fun s => Qg.wK (m + 1) s * (s⁻¹ * fderiv ℝ (kern (m + 1)) (s⁻¹ • (pt u 0 - p.2)) (eT m))) p.1 := by
  refine (Qg.coeFn_gVec hS u).trans (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ∈ Ioo S⁻¹ 1
  · have h1 : fderiv ℝ (kern (m + 1)) (p.1⁻¹ • (pt u 0 - p.2)) (eT m) = Qg.gradKer (m + 1) (Fin.last m) (p.1⁻¹ • (pt u 0 - p.2)) := Qg.fderiv_kern _ _
    rw [Qg.slab_of_mem hp]
    simp only [indicator_of_mem hp]
    rw [wG_eq ((inv_pos.2 (one_pos.trans hS)).trans hp.1), h1, mul_assoc]; rfl
  · exact (indicator_of_notMem hp _).trans (indicator_of_notMem hp _).symm

theorem wK_le (hS : 1 < S) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) : |Qg.wK d s| ≤ S ^ (((d : ℝ) + 1) / 2) := Qg.abs_rpow_le hS hs (by positivity)

theorem inv_mem (hS : 1 < S) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) : 1 ≤ s⁻¹ ∧ s⁻¹ ≤ S := by
  have hS0 := one_pos.trans hS
  have h0 : 0 < s := (inv_pos.2 hS0).trans hs.1
  exact ⟨(one_le_inv₀ h0).2 hs.2.le, (inv_le_comm₀ h0 hS0).2 hs.1.le⟩

/-! ### The flat vectors near `t = 0` -/

theorem exists_grad : ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x : Space d, ‖fderiv ℝ (kern d) x‖ ≤ M) ∧ ∀ x y : Space d, ‖fderiv ℝ (kern d) x - fderiv ℝ (kern d) y‖ ≤ L * ‖x - y‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (kern d)) := (Qg.contDiff_kern (d := d)).fderiv_right (by norm_num)
  have h2 : HasCompactSupport (fderiv ℝ (kern d)) := (Qg.hasCompactSupport_kern (d := d)).fderiv ℝ
  obtain ⟨M, hM⟩ := h1.continuous.bounded_above_of_compact_support h2
  obtain ⟨L, hL⟩ := h1.lipschitzWith_of_hasCompactSupport h2 one_ne_zero
  exact ⟨M, L, (norm_nonneg _).trans (hM 0), L.2, hM, fun x y => by simpa [dist_eq_norm] using hL.dist_le_mul x y⟩

theorem fderiv_kern_zero {x : Space d} (hx : 1 ≤ ‖x‖) : fderiv ℝ (kern d) x = 0 := by
  have h : HasFDerivAt (kern d) _ x := Qg.hasFDerivAt_kern x
  rw [h.fderiv, max_eq_left (by nlinarith), zero_pow (by norm_num), mul_zero, mul_zero, zero_smul]

theorem one_le_arg {i : ℝ} (hi : 1 ≤ i) {x : Space d} (hx : 1 ≤ ‖x‖) : 1 ≤ ‖i • x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]; exact one_le_mul_of_one_le_of_one_le hi hx

theorem exists_flat (m : ℕ) (hS : 1 < S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Space m) (e e' : Space (m + 1)) (ε : ℝ), ‖e‖ ≤ ε → ‖e'‖ ≤ ε → ε ≤ 1 →
    ‖kVec S (pt u 0 + e) - kVec S (pt u 0 + e') - ver m (e - e') • gVec S u‖ ≤ C * (ε * |ver m (e - e')| + ‖hor m (e - e')‖) := by
  obtain ⟨M, L, hM0, hL0, hM, hL⟩ := exists_grad (d := m + 1)
  have hS0 := one_pos.trans hS
  set w := S ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) with hw
  have w0 : 0 ≤ w := Real.rpow_nonneg hS0.le _
  refine ⟨w * (S * (L * S + M)) * rV (m + 1) S, mul_nonneg (by positivity) rV_nonneg, fun u e e' ε he he' hε => ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans he
  set t := ver m (e - e') with ht
  set h := hor m (e - e') with hh
  have hae : ((kVec S (pt u 0 + e) - kVec S (pt u 0 + e') - t • gVec S u : WhiteNoiseIndex (m + 1)) : ℝ × Space (m + 1) → ℝ) =ᵐ[volume]
      fun p => (Ioo S⁻¹ 1).indicator (fun s => Qg.wK (m + 1) s * (kern (m + 1) (s⁻¹ • (pt u 0 + e - p.2)) - kern (m + 1) (s⁻¹ • (pt u 0 + e' - p.2)) - t * (s⁻¹ * fderiv ℝ (kern (m + 1)) (s⁻¹ • (pt u 0 - p.2)) (eT m)))) p.1 := by
    filter_upwards [Lp.coeFn_sub (kVec S (pt u 0 + e) - kVec S (pt u 0 + e')) (t • gVec S u), Lp.coeFn_sub (kVec S (pt u 0 + e)) (kVec S (pt u 0 + e')), Lp.coeFn_smul t (gVec S u),
      coeFn_k hS (pt u 0 + e), coeFn_k hS (pt u 0 + e'), coeFn_g hS u] with p h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]
    by_cases hp : p.1 ∈ Ioo S⁻¹ 1
    · simp only [indicator_of_mem hp, smul_eq_mul]; ring
    · simp only [indicator_of_notMem hp, smul_zero, sub_zero]
  have hn : 0 ≤ ε * |t| + ‖h‖ := by positivity
  refine (norm_le_of_ae (S := S) hae (pt u 0) (pt u 0) (B := w * (S * (L * S + M)) * (ε * |t| + ‖h‖)) (by positivity) (fun p hp => ?_) fun p hp => ?_).trans_eq (by ring)
  · simp only [indicator_of_mem hp]
    obtain ⟨i1, i2⟩ := inv_mem hS hp
    set i := p.1⁻¹
    have i0 : 0 ≤ i := by linarith
    set x0 := i • (pt u 0 - p.2) with hx0
    have hd : ∀ e : Space (m + 1), i • (pt u 0 + e - p.2) = x0 + i • e := fun e => by rw [hx0]; module
    have hb : ∀ e : Space (m + 1), ‖e‖ ≤ ε → x0 + i • e ∈ closedBall x0 (S * ε) := fun e he => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg i0]; exact mul_le_mul i2 he (norm_nonneg _) hS0.le
    have h1 := (convex_closedBall x0 (S * ε)).norm_image_sub_le_of_norm_fderiv_le' (f := kern (m + 1)) (φ := fderiv ℝ (kern (m + 1)) x0) (C := L * (S * ε))
      (fun x _ => (Qg.contDiff_kern (d := m + 1)).differentiable (by norm_num) x) (fun x hx => (hL x x0).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hL0)) (hb e' he') (hb e he)
    have e1 : x0 + i • e - (x0 + i • e') = i • (e - e') := by module
    have e2 : e - e' = pt h 0 + t • eT m := by rw [pt_add_smul, zero_add, hh, ht, pt_hor_ver]
    have n1 : ‖i • (e - e')‖ ≤ S * (‖h‖ + |t|) := by
      rw [norm_smul, Real.norm_of_nonneg i0]; exact mul_le_mul i2 (norm_le_split _) (norm_nonneg _) hS0.le
    have h2 : fderiv ℝ (kern (m + 1)) x0 (i • (e - e')) = i * fderiv ℝ (kern (m + 1)) x0 (pt h 0) + t * (i * fderiv ℝ (kern (m + 1)) x0 (eT m)) := by
      rw [e2, map_smul, map_add, map_smul]; simp only [smul_eq_mul]; ring
    have h3 : |i * fderiv ℝ (kern (m + 1)) x0 (pt h 0)| ≤ S * (M * ‖h‖) := by
      rw [abs_mul, abs_of_nonneg i0]
      refine mul_le_mul i2 (((fderiv ℝ (kern (m + 1)) x0).le_opNorm _).trans ?_) (abs_nonneg _) hS0.le
      rw [norm_pt_zero]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    rw [e1, h2, Real.norm_eq_abs] at h1
    rw [hd, hd, abs_mul]
    have h4 : L * (S * ε) * ‖i • (e - e')‖ ≤ L * (S * ε) * (S * (‖h‖ + |t|)) := mul_le_mul_of_nonneg_left n1 (by positivity)
    have h5 : L * S * S * (ε * ‖h‖) ≤ L * S * S * (1 * ‖h‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε (norm_nonneg _)) (by positivity)
    have h6 : 0 ≤ S * M * (ε * |t|) := by positivity
    rw [mul_assoc w]
    refine mul_le_mul (wK_le hS hp) ?_ (abs_nonneg _) w0
    set A := kern (m + 1) (x0 + i • e) - kern (m + 1) (x0 + i • e')
    set G := t * (i * fderiv ℝ (kern (m + 1)) x0 (eT m))
    set Q := i * fderiv ℝ (kern (m + 1)) x0 (pt h 0)
    have h7 : |A - G| ≤ |A - (Q + G)| + |Q| := by
      have := abs_add_le (A - (Q + G)) Q
      rwa [show A - (Q + G) + Q = A - G by ring] at this
    linarith
  · by_cases hp1 : p.1 ∈ Ioo S⁻¹ 1
    · simp only [indicator_of_mem hp1]
      have h2 : 2 < ‖pt u 0 - p.2‖ := by
        by_contra hc
        exact hp (Or.inl (mk_mem_prod hp1 (by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact not_lt.1 hc)))
      have h3 : ∀ e : Space (m + 1), ‖e‖ ≤ ε → 1 ≤ ‖pt u 0 + e - p.2‖ := fun e he => by
        have := norm_sub_le (pt u 0 + e - p.2) e
        rw [show pt u 0 + e - p.2 - e = pt u 0 - p.2 by abel] at this; linarith
      have hi := (inv_mem hS hp1).1
      have z : ∀ x : Space (m + 1), 1 ≤ ‖x‖ → kern (m + 1) x = 0 := fun x hx => Qg.kern_eq_zero hx
      rw [z _ (one_le_arg hi (h3 e he)), z _ (one_le_arg hi (h3 e' he')), fderiv_kern_zero (one_le_arg hi (by linarith))]
      simp
    · exact indicator_of_notMem hp1 _

end ThickPoints.Qk
