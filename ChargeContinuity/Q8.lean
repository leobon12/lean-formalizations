import ChargeContinuity.SkelQ
import ChargeContinuity.SkelPJoin
import ChargeContinuity.Q8Det
import ChargeContinuity.P2
import ChargeContinuity.P4
import ChargeContinuity.B9
import ChargeContinuity.D1All
import ChargeContinuity.B6Main

/-!
# `StQ8`: the new path is shorter, (6.1)

`main_of : StP2 K → StQ8 K`, `main : StQ8 K`. `StP2` is used once, for the pair `(s,t)` (from `E = D_s` to `D = D_t`), in the ball `B̄(0,12)`, with `δ = 1/X`, `H = k₀ = X`, `V = {1/150 ≤ |z| ≤ 11}`, for a path which `Q8.cheap` gives.
`n = ⌈T(kX)⌉`, `k = 1000 + b`, `T` from `PJoin.exists_large`; `C₁` is the constant of `StP2`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped ENNReal

namespace ChargeContinuity.Q8
variable {d : ℕ}

/-- a small tube about a set in `F₀` is in the compact `F` of Section 6 -/
theorem tube_subset {A : Set (Space d)} (hA : A ⊆ F₀ d) {r : ℝ} (hr : r ≤ 1 / 1000) : Metric.cthickening r A ⊆ inspC 0 1 := fun z hz => by
  obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.1 (Metric.cthickening_subset_thickening' (δ₂ := 1 / 500) (by norm_num) (hr.trans_lt (by norm_num)) A hz)
  have h1 := mem_F₀.1 (hA hy)
  rw [dist_eq_norm] at hzy
  have h2 := norm_sub_norm_le y z
  have h3 := norm_sub_norm_le z y
  rw [norm_sub_rev] at h2
  simp only [inspC, cband, gau, mem_ofPred_eq, sub_zero, one_mul]
  constructor <;> linarith [h1.1, h1.2]

/-- the logarithm of the weight of a shift: bound and Lipschitz constant -/
theorem shift_log {f : Space d → ℝ} {X t b : ℝ} (hf : IsShift f X) (ht : 0 ≤ t) (htb : t ≤ b) (x y : Space d) :
    |Real.log (ew t f x)| ≤ b * X ∧ |Real.log (ew t f x) - Real.log (ew t f y)| ≤ b * X * ‖x - y‖ := by
  have h0 : ∀ z, ‖f z‖ ≤ X := fun z => by simpa using hf.deriv 0 (Nat.zero_le _) z
  have h1 : ‖f x - f y‖ ≤ X * ‖x - y‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => (hf.smooth.differentiable (by simp)).differentiableAt)
    (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact hf.deriv 1 (by omega) z) (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs] at h1
  have h2 := h0 x
  rw [Real.norm_eq_abs] at h2
  simp only [ew, Real.log_exp]
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg ht, mul_assoc]
  exact ⟨mul_le_mul htb h2 (abs_nonneg _) (ht.trans htb), mul_le_mul htb h1 (abs_nonneg _) (ht.trans htb)⟩

variable [NeZero d]

/-- **`StQ8` from `StP2`** -/
theorem main_of (hd : 2 ≤ d) (K : NoiseKernel d) (hP2 : StP2 K) : StQ8 K := by
  obtain ⟨p₀, p₁, hp₀, hp₁, hP2⟩ := hP2
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ _ => ?_⟩⟩
  obtain ⟨C₀, c₀, Φ, C, c, hC₀, hc₀, hΦ, hC, hc, hP2⟩ := hP2 χ D a b β θ R hW φ 12 (by norm_num)
  refine ⟨C₀, hC₀, fun p' hp' => ?_⟩
  have hb : 0 < b := hW.pos.trans_le hW.le
  obtain ⟨T, hT, hlarge⟩ := PJoin.exists_large (C := C) (c := min c₀ c) hΦ (lt_min hc₀ hc) hp'
  set k : ℝ := 1000 + b with hk
  have hk1 : 1 ≤ k := by linarith
  refine ⟨fun X => max 1 (1 / c₀) * (T (k * X) + 1), ((hT.comp (A1.InT.id.const_mul hk1)).add (A1.InT.const le_rfl)).const_mul (le_max_left _ _), ?_⟩
  intro X hX t ht s hs hts Ω _ μ S
  have := S.isProbabilityMeasure
  have hX0 : 0 < X := by linarith
  have hkX : X ≤ k * X := le_mul_of_one_le_left hX0.le hk1
  have hT0 : 0 < T (k * X) := hT.pos (hX.trans hkX)
  obtain ⟨e1, e2, -, e4, e5⟩ := hlarge (k * X) X⁻¹ (k * X) (hX.trans hkX) (inv_pos.2 hX0) (inv_le_one_of_one_le₀ hX) (by simpa using hkX) le_rfl ⌈T (k * X)⌉₊ (Nat.le_ceil _)
  set n : ℕ := ⌈T (k * X)⌉₊
  have hn : (n : ℝ) ≤ T (k * X) + 1 := (Nat.ceil_lt_add_one hT0.le).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcm : min c₀ c * X⁻¹ * n ≤ c₀ * X⁻¹ * n := by gcongr; exact min_le_left _ _
  have hnts : |s - t| * n ≤ c₀ := by
    rw [abs_sub_comm]
    have h1 : 0 < T (k * X) + 1 := by linarith
    have h2 : 1 ≤ c₀ * max 1 (1 / c₀) := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 (1 / c₀)) hc₀.le
      rwa [mul_one_div_cancel hc₀.ne'] at this
    have h3 : 0 < max 1 (1 / c₀) := lt_max_of_lt_left one_pos
    calc |t - s| * n ≤ (max 1 (1 / c₀) * (T (k * X) + 1))⁻¹ * (T (k * X) + 1) := by gcongr
      _ = (max 1 (1 / c₀))⁻¹ := by field_simp
      _ ≤ c₀ := by rw [inv_le_iff_one_le_mul₀ h3]; exact h2
  have hreg := A7.ae_reg (hW.fam s (hW.pos_of_mem hs)) μ _ (P4.isAdmissible_nf hd S (.pin (pinA d)))
  refine ((hP2 S (gA S) (isWorkField_gA S) s hs t ht n hnts).of_ae (hreg.mono fun ω hN h => ?_)).le ?_
  swap
  · refine le_trans ?_ e1
    gcongr
    exact min_le_right _ _
  intro N G m f ho hB hC₁ hQ hm hf hnear
  have hN' : Tkt.Reg (D s (gA S ω)).toExtMetric := hN
  have ha₀ := ho.a₀_pos
  have hNC : 0 < N.C₀ := by linarith [ho.C₀_ge]
  have hch := cheap hN' ho hQ hm hf.smooth.continuous hnear
  obtain ⟨P, u, v, hP, hPF, hu, hv, hlen⟩ := A6.wdist_lt_iff.1 (hch.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (q := N.a₀ / (10 * N.C₀)) (by positivity)).2 (by gcongr; norm_num)))
  set ε := c₀ * X⁻¹ * n with hε
  have h5 : k * X + Φ (1 / X⁻¹) ≤ ε := e5.trans hcm
  have hΦ0 : 0 < Φ (1 / X⁻¹) := hΦ.pos (by simpa using hX)
  have hεk : k * X ≤ ε := by linarith
  have hkX' : 1000 * X + b * X = k * X := by rw [hk]; ring
  have hbX : b * X ≤ ε := by linarith
  have hexp : Real.exp (-ε) ≤ 1 / (k * X) := (Real.exp_le_exp.2 (neg_le_neg hcm)).trans e2
  have h1000 : 1 / (k * X) ≤ 1 / (1000 * X) := by gcongr; linarith
  have hr : Real.exp (-ε) ≤ 1 / 1000 := hexp.trans (h1000.trans (by gcongr; linarith))
  have hEε : ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have hreg' : ∀ {x : Space d}, Reg2 φ (gA S ω) χ t s N.R x → RegPt φ (gA S ω) (chg χ t) X⁻¹ X X x := fun h => h.1.mono (inv_anti₀ (by linarith [ho.R_ge]) hB.R_le) hB.R_le hB.R_le
  have h6 := h P u v (inspC 0 1) (ew t f) X⁻¹ X X hP
    (fun τ hτ => by rw [mem_closedBall_zero_iff]; linarith [(mem_F₀.1 (hPF hτ)).2]) (tube_subset hPF.image_subset hr) (inv_pos.2 hX0) (inv_le_one_of_one_le₀ hX) hX0.le hX0.le
    (by nlinarith) (hu ▸ hreg' hQ.reg_x) (hv ▸ hreg' hQ.reg_y)
    (fun x _ => ⟨ew_pos t f x, (shift_log hf (hW.pos_of_mem ht).le ht.2 x x).1.trans hbX⟩)
    (fun x _ y _ _ => (shift_log hf (hW.pos_of_mem ht).le ht.2 x y).2.trans (mul_le_mul_of_nonneg_right (hbX.trans hEε) (norm_nonneg _)))
    (hlen.le.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [hu, hv] at h6
    refine h6.trans ((add_le_add (mul_le_mul' le_rfl hlen.le) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have g1 : C₀ * (N.a₀ / (10 * N.C₀)) ≤ N.a₀ / 10 := by
      calc C₀ * (N.a₀ / (10 * N.C₀)) ≤ N.C₀ * (N.a₀ / (10 * N.C₀)) := by gcongr
        _ = N.a₀ / 10 := by field_simp
    have g2 : 1 / (1000 * X) ≤ N.a₀ / 1000 := by
      calc 1 / (1000 * X) = X⁻¹ / 1000 := by field_simp
        _ ≤ N.a₀ / 1000 := by have := hB.a₀_ge; gcongr
    linarith
  · have g1 : N.a₀ / (10 * N.C₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [ho.a₀_le, ho.C₀_ge]
    exact g1.trans (Real.one_le_exp (by nlinarith))

/-- **`StQ8`** -/
theorem main (hd : 2 ≤ d) (K : NoiseKernel d) : StQ8 K :=
  have hB5 : StB5 d K := B5.main (B3.main K)
  main_of hd K (P2.main hd K (B7.main hB5 (B6.main hB5)) (B9.main K) (D1.closed hd))

end ChargeContinuity.Q8
