import LFPPSmallDisorder.Hess.RMT.Dyson
import LFPPSmallDisorder.Hess.RMT.OpNorm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology

namespace LFPPSmallDisorder


/-! ### RM6, spectral side: one term `(z − λ)⁻¹` -/

theorem inv_sub_ofReal_re_im {z : ℂ} (lam : ℝ) :
    (z - lam)⁻¹.re = (z.re - lam) / ((z.re - lam) ^ 2 + z.im ^ 2) ∧
      (z - lam)⁻¹.im = -z.im / ((z.re - lam) ^ 2 + z.im ^ 2) := by
  have h : Complex.normSq (z - lam) = (z.re - lam) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_re, h]; simp
  · rw [Complex.inv_im, h]; simp

/-- Pointwise bounds for one resolvent term at `z = x + iη`, `η ≤ δ/2`, with the indicator
`s = 1_{λ ≥ x − δ/2}`. -/
theorem rmt_term_bounds {z : ℂ} {δ R : ℝ} (hη : 0 < z.im) (hδ : 0 < δ) (hηδ : z.im ≤ δ / 2) (hR : 0 < R)
    (hxR : 0 < z.re + R) (lam : ℝ) :
    let s : ℝ := if z.re - δ / 2 ≤ lam then 1 else 0
    (z - lam)⁻¹.re ≤ 2 / δ + s / z.im ∧ -(s / z.im) ≤ (z - lam)⁻¹.re ∧
      |(z - lam)⁻¹.im| ≤ 4 * z.im / δ ^ 2 + s / z.im ∧
      (1 - s - lam ^ 2 / R ^ 2) / (2 * (z.re + R)) - s / z.im ≤ (z - lam)⁻¹.re := by
  intro s
  obtain ⟨hre, him⟩ := inv_sub_ofReal_re_im (z := z) lam
  set η := z.im with hηdef
  set d := z.re - lam with hd
  set q := d ^ 2 + η ^ 2 with hq
  have hqpos : 0 < q := by positivity
  have hηq : η ^ 2 ≤ q := by nlinarith [sq_nonneg d]
  -- generic bounds
  have habs_re : |d / q| ≤ 1 / η := by
    rw [abs_div, abs_of_pos hqpos, div_le_div_iff₀ hqpos hη]
    nlinarith [sq_nonneg (|d| - η), sq_abs d, abs_nonneg d]
  have habs_im : |-η / q| ≤ 1 / η := by
    rw [abs_div, abs_neg, abs_of_pos hη, abs_of_pos hqpos, div_le_div_iff₀ hqpos hη]
    nlinarith
  rw [hre, him]
  by_cases hS : z.re - δ / 2 ≤ lam
  · have hs : s = 1 := by simp only [s, hS, ite_true]
    rw [hs]
    have h1 := abs_le.mp habs_re
    have h2 := abs_le.mp habs_im
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) ≤ 2 / δ := by positivity
      linarith [h1.2]
    · linarith [h1.1]
    · have : (0 : ℝ) ≤ 4 * η / δ ^ 2 := by positivity
      linarith [habs_im]
    · have h3 : (1 - 1 - lam ^ 2 / R ^ 2) / (2 * (z.re + R)) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        have : 0 ≤ lam ^ 2 / R ^ 2 := by positivity
        linarith
      linarith [h1.1]
  · have hs : s = 0 := by simp only [s, hS, ite_false]
    rw [hs]
    rw [not_le] at hS
    have hdpos : δ / 2 < d := by rw [hd]; linarith
    have hηd : η < d := lt_of_le_of_lt hηδ hdpos
    have hd0 : 0 < d := by linarith
    simp only [zero_div, add_zero, neg_zero, sub_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- d / q ≤ 1/d ≤ 2/δ
      have h1 : d / q ≤ 1 / d := by
        rw [div_le_div_iff₀ hqpos hd0]; nlinarith
      have h2 : 1 / d ≤ 2 / δ := by
        rw [div_le_div_iff₀ hd0 hδ]; linarith
      linarith
    · positivity
    · rw [abs_div, abs_neg, abs_of_pos hη, abs_of_pos hqpos]
      have hdd : δ ^ 2 / 4 ≤ d ^ 2 := by nlinarith
      rw [div_le_div_iff₀ hqpos (by positivity)]
      nlinarith [sq_nonneg η]
    · -- d/q ≥ 1/(2d) ≥ (1 - λ²/R²)/(2(x+R))
      have h1 : 1 / (2 * d) ≤ d / q := by
        rw [div_le_div_iff₀ (by positivity) hqpos]; nlinarith
      by_cases hlR : -R ≤ lam
      · have hdle : d ≤ z.re + R := by rw [hd]; linarith
        have h2 : 1 / (2 * (z.re + R)) ≤ 1 / (2 * d) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h3 : (1 - lam ^ 2 / R ^ 2) / (2 * (z.re + R)) ≤ 1 / (2 * (z.re + R)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 ≤ lam ^ 2 / R ^ 2 := by positivity
          linarith
        linarith
      · rw [not_le] at hlR
        have hl2 : R ^ 2 < lam ^ 2 := by nlinarith
        have h3 : (1 - lam ^ 2 / R ^ 2) / (2 * (z.re + R)) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          rw [sub_nonpos, le_div_iff₀ (by positivity)]; linarith
        have h4 : 0 ≤ d / q := by positivity
        linarith


/-- **RM6, spectral side** (weighted form): for weights `π ≥ 0` with `Σ π = 1`, `π_i ≤ κ`, at most `N`
indices with `λ_i ≥ x − δ/2`, and `Σ π_i λ_i² ≤ Q`, the sum `u = Σ π_i (z − λ_i)⁻¹` (`z = x + iη`,
`η ≤ δ/2`) satisfies `Re u ≤ 2/δ + κN/η`, `Re u ≥ −κN/η`, `|Im u| ≤ 4η/δ² + κN/η` and
`Re u ≥ (1 − κN − Q/R²)/(2(x + R)) − κN/η`. -/
theorem rmt_spectral_side {ι : Type*} [Fintype ι] (lam π : ι → ℝ) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) {κ N Q : ℝ} (hκ : 0 ≤ κ) (hπκ : ∀ i, π i ≤ κ) {z : ℂ} {δ R : ℝ}
    (hη : 0 < z.im) (hδ : 0 < δ) (hηδ : z.im ≤ δ / 2) (hR : 0 < R) (hxR : 0 < z.re + R)
    (hN : ((univ.filter fun i => z.re - δ / 2 ≤ lam i).card : ℝ) ≤ N)
    (hQ : ∑ i, π i * lam i ^ 2 ≤ Q) :
    let u : ℂ := ∑ i, (π i : ℂ) * (z - lam i)⁻¹
    u.re ≤ 2 / δ + κ * N / z.im ∧ -(κ * N / z.im) ≤ u.re ∧ |u.im| ≤ 4 * z.im / δ ^ 2 + κ * N / z.im ∧
      (1 - κ * N - Q / R ^ 2) / (2 * (z.re + R)) - κ * N / z.im ≤ u.re := by
  intro u
  set s : ι → ℝ := fun i => if z.re - δ / 2 ≤ lam i then 1 else 0 with hs
  have hT := fun i => rmt_term_bounds hη hδ hηδ hR hxR (lam i)
  have hs0 : ∀ i, 0 ≤ s i := fun i => by simp only [hs]; split_ifs <;> norm_num
  have hsum_s : ∑ i, π i * s i ≤ κ * N := by
    calc ∑ i, π i * s i ≤ ∑ i, κ * s i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hπκ i) (hs0 i)
      _ = κ * ((univ.filter fun i => z.re - δ / 2 ≤ lam i).card : ℝ) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [hs]; rw [Finset.sum_boole]
      _ ≤ κ * N := mul_le_mul_of_nonneg_left hN hκ
  have hre : u.re = ∑ i, π i * (z - lam i)⁻¹.re := by
    simp only [u, Complex.re_sum, Complex.re_ofReal_mul]
  have him : u.im = ∑ i, π i * (z - lam i)⁻¹.im := by
    simp only [u, Complex.im_sum, Complex.im_ofReal_mul]
  have hη' : 0 < z.im := hη
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre]
    calc ∑ i, π i * (z - lam i)⁻¹.re ≤ ∑ i, π i * (2 / δ + s i / z.im) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hT i).1 (hπ0 i)
      _ = 2 / δ * ∑ i, π i + (∑ i, π i * s i) / z.im := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ ≤ 2 / δ + κ * N / z.im := by
          rw [hπ1, mul_one]; gcongr
  · rw [hre]
    calc -(κ * N / z.im) ≤ -((∑ i, π i * s i) / z.im) := by
          rw [neg_le_neg_iff]; gcongr
      _ = ∑ i, π i * (-(s i / z.im)) := by
          rw [Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ ≤ ∑ i, π i * (z - lam i)⁻¹.re :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hT i).2.1 (hπ0 i)
  · rw [him]
    calc |∑ i, π i * (z - lam i)⁻¹.im| ≤ ∑ i, |π i * (z - lam i)⁻¹.im| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, π i * |(z - lam i)⁻¹.im| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hπ0 i)]
      _ ≤ ∑ i, π i * (4 * z.im / δ ^ 2 + s i / z.im) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hT i).2.2.1 (hπ0 i)
      _ = 4 * z.im / δ ^ 2 * ∑ i, π i + (∑ i, π i * s i) / z.im := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ ≤ 4 * z.im / δ ^ 2 + κ * N / z.im := by
          rw [hπ1, mul_one]; gcongr
  · rw [hre]
    have hxR2 : 0 < 2 * (z.re + R) := by positivity
    calc (1 - κ * N - Q / R ^ 2) / (2 * (z.re + R)) - κ * N / z.im
        ≤ (1 - ∑ i, π i * s i - (∑ i, π i * lam i ^ 2) / R ^ 2) / (2 * (z.re + R))
            - (∑ i, π i * s i) / z.im := by
          have h1 : (1 - κ * N - Q / R ^ 2) ≤ (1 - ∑ i, π i * s i - (∑ i, π i * lam i ^ 2) / R ^ 2) := by
            have : (∑ i, π i * lam i ^ 2) / R ^ 2 ≤ Q / R ^ 2 := by gcongr
            linarith
          have h2 : (∑ i, π i * s i) / z.im ≤ κ * N / z.im := by gcongr
          have h3 := div_le_div_of_nonneg_right h1 hxR2.le
          linarith
      _ = ∑ i, π i * ((1 - s i - lam i ^ 2 / R ^ 2) / (2 * (z.re + R)) - s i / z.im) := by
          have e1 : ∑ i, π i * ((1 - s i - lam i ^ 2 / R ^ 2) / (2 * (z.re + R)) - s i / z.im)
              = (∑ i, π i * (1 - s i - lam i ^ 2 / R ^ 2)) / (2 * (z.re + R))
                - (∑ i, π i * s i) / z.im := by
            rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          have e2 : ∑ i, π i * (1 - s i - lam i ^ 2 / R ^ 2)
              = ∑ i, π i - ∑ i, π i * s i - (∑ i, π i * lam i ^ 2) / R ^ 2 := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [e1, e2, hπ1]
      _ ≤ ∑ i, π i * (z - lam i)⁻¹.re :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hT i).2.2.2 (hπ0 i)

/-- **RM6, the contradiction at one complex point** (deterministic core). With `x = 𝖾 − δ/2`, the
approximate Dyson equations `|ω − 1/w| ≤ ε_m`, `|s − R(w)| ≤ ε_m` with `z = w + σ² s`, and a real
part of `ω` bounded below by `t₀ − e` (spectral side), small errors are contradictory. -/
theorem rmt_rm6_core {M : ℕ} (hM : 0 < M) {t σ δ t₀ e em : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (ht₀ : 0 < t₀)
    {z w s ω : ℂ} (hzw : z = w + (σ : ℂ) ^ 2 * s) (hzre : z.re = edgeFn M t (σ ^ 2) - δ / 2)
    (hD1 : ‖ω - w⁻¹‖ ≤ em) (hD2 : ‖s - RresC M t w‖ ≤ em)
    (hT1 : t₀ - e ≤ ω.re) (hT2 : ω.re ≤ 2 / δ + e) (hT3 : |ω.im| ≤ e)
    (he0 : 0 ≤ e) (hem0 : 0 ≤ em) (he1 : e ≤ t₀ / 4)
    (hs1 : e + em ≤ t₀ / 4) (hs2 : 8 * (e + em) / t₀ ^ 2 ≤ δ / 8)
    (hs3 : 8 * (e + em) / t₀ ^ 2 * (1 + 64 * σ ^ 2 / δ ^ 2) + σ ^ 2 * em < δ / 2) : False := by
  set T : ℝ := ω.re with hTdef
  set ε₁ := e + em with hε₁
  set ε₂ := 8 * ε₁ / t₀ ^ 2 with hε₂
  have hTlo : t₀ / 2 ≤ T := by linarith
  have hThi : T ≤ 4 / δ := by
    have : 2 / δ + 2 / δ = 4 / δ := by ring
    linarith
  have hTpos : 0 < T := by linarith
  -- |ω − T| ≤ e
  have hωT : ‖ω - (T : ℂ)‖ ≤ e := by
    have : ω - (T : ℂ) = (ω.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hTdef]
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hT3
  -- |1/w − T| ≤ ε₁
  have h1 : ‖w⁻¹ - (T : ℂ)‖ ≤ ε₁ := by
    calc ‖w⁻¹ - (T : ℂ)‖ = ‖(w⁻¹ - ω) + (ω - (T : ℂ))‖ := by ring_nf
      _ ≤ ‖w⁻¹ - ω‖ + ‖ω - (T : ℂ)‖ := norm_add_le _ _
      _ ≤ em + e := by
          gcongr
          rw [norm_sub_rev]; exact hD1
      _ = ε₁ := by ring
  -- |1/w| ≥ t₀/4
  have h2 : t₀ / 4 ≤ ‖w⁻¹‖ := by
    have : ‖(T : ℂ)‖ ≤ ‖w⁻¹‖ + ‖w⁻¹ - (T : ℂ)‖ := by
      calc ‖(T : ℂ)‖ = ‖w⁻¹ - (w⁻¹ - (T : ℂ))‖ := by ring_nf
        _ ≤ ‖w⁻¹‖ + ‖w⁻¹ - (T : ℂ)‖ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTpos] at this
    linarith
  have hwinv0 : w⁻¹ ≠ 0 := by
    intro h; rw [h, norm_zero] at h2; linarith
  have hw0 : w ≠ 0 := by intro h; exact hwinv0 (by rw [h, _root_.inv_zero])
  -- v := 1/T
  set v : ℝ := T⁻¹ with hv
  have hvpos : 0 < v := inv_pos.mpr hTpos
  have hvge : δ / 4 ≤ v := by
    rw [hv, le_inv_comm₀ (by positivity) hTpos]
    calc T ≤ 4 / δ := hThi
      _ = (δ / 4)⁻¹ := by field_simp
  -- |w − v| ≤ ε₂
  have h3 : ‖w - (v : ℂ)‖ ≤ ε₂ := by
    have hid : w - (v : ℂ) = ((T : ℂ) - w⁻¹) / (w⁻¹ * (T : ℂ)) := by
      have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
      rw [hv, Complex.ofReal_inv]
      field_simp
    rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTpos, norm_sub_rev]
    rw [div_le_iff₀ (by positivity)]
    calc ‖w⁻¹ - (T : ℂ)‖ ≤ ε₁ := h1
      _ = ε₂ * ((t₀ / 4) * (t₀ / 2)) := by rw [hε₂]; field_simp; ring
      _ ≤ ε₂ * (‖w⁻¹‖ * T) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul h2 hTlo (by positivity) (norm_nonneg _)
  -- Re w ≥ δ/8
  have hwre : δ / 8 ≤ w.re := by
    have : |(w - (v : ℂ)).re| ≤ ‖w - (v : ℂ)‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    have := (abs_le.mp this).1
    linarith
  have hvre : δ / 8 ≤ ((v : ℂ)).re := by simp; linarith
  have h4 : ‖RresC M t w - RresC M t (v : ℂ)‖ ≤ ε₂ / (δ / 8) ^ 2 :=
    (norm_RresC_sub_le M ht (by positivity) hwre hvre).trans (by gcongr)
  rw [RresC_ofReal M ht hvpos] at h4
  -- Re s ≥ R(v) − 64 ε₂/δ² − em
  have h5 : Rres M t v - ε₂ / (δ / 8) ^ 2 - em ≤ s.re := by
    have a1 : |(s - RresC M t w).re| ≤ em := (Complex.abs_re_le_norm _).trans hD2
    have a2 : |(RresC M t w - (Rres M t v : ℂ)).re| ≤ ε₂ / (δ / 8) ^ 2 :=
      (Complex.abs_re_le_norm _).trans h4
    simp only [Complex.sub_re, Complex.ofReal_re] at a1 a2
    linarith [(abs_le.mp a1).1, (abs_le.mp a2).1]
  have hwre2 : v - ε₂ ≤ w.re := by
    have : |(w - (v : ℂ)).re| ≤ ‖w - (v : ℂ)‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith [(abs_le.mp this).1]
  have hzre2 : z.re = w.re + σ ^ 2 * s.re := by
    rw [hzw]; simp [Complex.add_re, Complex.mul_re]
    norm_cast; ring_nf
  have hedge : edgeFn M t (σ ^ 2) ≤ v + σ ^ 2 * Rres M t v := edgeFn_le M hM ht (sq_nonneg σ) hvpos
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have key : edgeFn M t (σ ^ 2) - (ε₂ * (1 + 64 * σ ^ 2 / δ ^ 2) + σ ^ 2 * em) ≤ z.re := by
    have e1 : ε₂ / (δ / 8) ^ 2 = 64 * ε₂ / δ ^ 2 := by field_simp; ring
    rw [hzre2]
    have : σ ^ 2 * (Rres M t v - ε₂ / (δ / 8) ^ 2 - em) ≤ σ ^ 2 * s.re := mul_le_mul_of_nonneg_left h5 hσ2
    rw [e1] at this
    have e2 : ε₂ * (1 + 64 * σ ^ 2 / δ ^ 2) = ε₂ + σ ^ 2 * (64 * ε₂ / δ ^ 2) := by field_simp
    nlinarith
  rw [hzre] at key
  have : ε₂ * (1 + 64 * σ ^ 2 / δ ^ 2) + σ ^ 2 * em < δ / 2 := hs3
  linarith


section EdgeSpec

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The `i`-th real orthonormal eigenvector of a real symmetric matrix, as a function. -/
abbrev rmtEvec {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (i : κ) : κ → ℝ := ⇑(hA.eigenvectorBasis i)

theorem rmtEvec_dot {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (i k : κ) :
    rmtEvec hA i ⬝ᵥ rmtEvec hA k = if i = k then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i k
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

theorem mulVec_rmtEvec {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (i : κ) :
    A *ᵥ rmtEvec hA i = hA.eigenvalues i • rmtEvec hA i :=
  hA.mulVec_eigenvectorBasis i

theorem sum_rmtEvec_sq {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (i : κ) : ∑ x, rmtEvec hA i x ^ 2 = 1 := by
  have h := rmtEvec_dot hA i i
  simpa [dotProduct, sq] using h

/-- `Σ_i λ_i² = ‖A‖_F²`. -/
theorem sum_eigenvalues_sq_eq_frob {A : Matrix κ κ ℝ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i ^ 2 = ∑ x, ∑ y, A x y ^ 2 := by
  have h1 : ∀ i, hA.eigenvalues i ^ 2 = ∑ x, (∑ y, A x y * rmtEvec hA i y) ^ 2 := by
    intro i
    have hev : ∀ x, ∑ y, A x y * rmtEvec hA i y = hA.eigenvalues i * rmtEvec hA i x := fun x => by
      have := congrFun (mulVec_rmtEvec hA i) x
      simpa [mulVec, dotProduct] using this
    simp only [hev, mul_pow, ← Finset.mul_sum, sum_rmtEvec_sq, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ i, (∑ y, A x y * rmtEvec hA i y) ^ 2
      = ∑ i, ∑ y, ∑ y', A x y * A x y' * (rmtEvec hA i y * rmtEvec hA i y') := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        ring
    _ = ∑ y, ∑ y', A x y * A x y' * ∑ i, rmtEvec hA i y * rmtEvec hA i y' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ y, A x y ^ 2 := by
        simp only [sum_eigenvectorBasis_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]

/-- The span of the eigenvectors with eigenvalue `≥ thr` witnesses `#{i : λ_i ≥ thr} ≤ edgeCountOn ⊤ A thr`. -/
theorem card_eigen_ge_le_edgeCountOn {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (thr : ℝ) :
    (univ.filter fun i => thr ≤ hA.eigenvalues i).card ≤ edgeCountOn ⊤ A thr := by
  let S := {i // thr ≤ hA.eigenvalues i}
  let v : S → (κ → ℝ) := fun i => rmtEvec hA i.1
  have hdot : ∀ c d : S → ℝ, (∑ i, c i • v i) ⬝ᵥ (∑ k, d k • v k) = ∑ i, c i * d i := by
    intro c d
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, v, rmtEvec_dot]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hk
      have : ¬ (k : κ) = i := fun h => hk (Subtype.ext h)
      simp [this]
    · simp
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := hdot g fun k => if k = i then 1 else 0
    rw [hg, zero_dotProduct] at h
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h.symm
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range v))
      = (univ.filter fun i => thr ≤ hA.eigenvalues i).card := by
    rw [finrank_span_eq_card hli, Fintype.card_subtype]
  rw [← hfin]
  refine le_csSup ⟨Fintype.card κ, ?_⟩ ⟨_, le_top, rfl, ?_⟩
  · rintro k ⟨W, -, rfl, -⟩
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le W
  · intro x hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    have hAx : A *ᵥ (∑ i, c i • v i) = ∑ i, (c i * hA.eigenvalues i.1) • v i := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, mulVec_rmtEvec, smul_smul]
    rw [hAx, hdot, hdot, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := i.2
    nlinarith [mul_self_nonneg (c i)]

end EdgeSpec

section ZeroWeight

variable {m M : ℕ}

/-- Zero-mode weights `π_i = n⁻¹ Σ_a (Σ_j φ_i(j,a))²` (`n = m M`). -/
def zeroWeight {A : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ} (hA : A.IsHermitian) (i : Fin M × Fin m) : ℝ :=
  ((m : ℝ) * M)⁻¹ * ∑ a, (∑ j, rmtEvec hA i (j, a)) ^ 2

theorem zeroWeight_nonneg {A : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ} (hA : A.IsHermitian) (i : Fin M × Fin m) :
    0 ≤ zeroWeight hA i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sum_zeroWeight (hm : 0 < m) (hM : 0 < M) {A : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ}
    (hA : A.IsHermitian) : ∑ i, zeroWeight hA i = 1 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h : ∀ a : Fin m, ∑ i, (∑ j, rmtEvec hA i (j, a)) ^ 2 = M := by
    intro a
    calc ∑ i, (∑ j, rmtEvec hA i (j, a)) ^ 2
        = ∑ i, ∑ j, ∑ k, rmtEvec hA i (j, a) * rmtEvec hA i (k, a) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ j, ∑ k, ∑ i, rmtEvec hA i (j, a) * rmtEvec hA i (k, a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
      _ = M := by
          simp only [sum_eigenvectorBasis_mul, Matrix.one_apply, Prod.mk.injEq, and_true,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [zeroWeight, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => h a]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem zeroWeight_le (hM : 0 < M) {A : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ} (hA : A.IsHermitian)
    (i : Fin M × Fin m) : zeroWeight hA i ≤ (m : ℝ)⁻¹ := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [zeroWeight]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcs : ∀ a : Fin m, (∑ j, rmtEvec hA i (j, a)) ^ 2 ≤ M * ∑ j, rmtEvec hA i (j, a) ^ 2 := fun a => by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin M))) (f := fun j => rmtEvec hA i (j, a))
    simpa using this
  have h1 : ∑ a : Fin m, ∑ j : Fin M, rmtEvec hA i (j, a) ^ 2 = 1 := by
    rw [Finset.sum_comm, ← sum_rmtEvec_sq hA i, Fintype.sum_prod_type]
  calc zeroWeight hA i ≤ ((m : ℝ) * M)⁻¹ * ∑ a : Fin m, (M : ℝ) * ∑ j, rmtEvec hA i (j, a) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hcs a) (by positivity)
    _ = (m : ℝ)⁻¹ := by rw [← Finset.mul_sum, h1]; field_simp

/-- `Σ_i π_i λ_i² ≤ m⁻¹ ‖A‖_F²`. -/
theorem sum_zeroWeight_mul_sq_le (hM : 0 < M) {A : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ}
    (hA : A.IsHermitian) :
    ∑ i, zeroWeight hA i * hA.eigenvalues i ^ 2 ≤ (m : ℝ)⁻¹ * ∑ x, ∑ y, A x y ^ 2 := by
  rw [← sum_eigenvalues_sq_eq_frob hA, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (zeroWeight_le hM hA i) (sq_nonneg _)

/-- **Spectral side**: `n⁻¹ Σ_a Σ_{j,k} G_{(j,a),(k,a)} = Σ_i π_i (z − λ_i)⁻¹`. -/
theorem zeroMode_resolv_eq_sum {A : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) :
    ((m : ℂ) * M)⁻¹ * ∑ a, ∑ j, ∑ k, resolv A z (j, a) (k, a)
      = ∑ i, (zeroWeight hA i : ℂ) * (z - (hA.eigenvalues i : ℂ))⁻¹ := by
  simp only [resolv_apply_eq_sum hA hz]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zeroWeight]
  push_cast
  simp only [sq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem norm_sum_zeroWeight_le (hm : 0 < m) (hM : 0 < M) {A : Matrix (Fin M × Fin m) (Fin M × Fin m) ℝ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖∑ i, (zeroWeight hA i : ℂ) * (z - (hA.eigenvalues i : ℂ))⁻¹‖ ≤ 1 / z.im := by
  calc ‖∑ i, (zeroWeight hA i : ℂ) * (z - (hA.eigenvalues i : ℂ))⁻¹‖
      ≤ ∑ i, zeroWeight hA i * (1 / z.im) := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zeroWeight_nonneg hA i)]
        refine mul_le_mul_of_nonneg_left ?_ (zeroWeight_nonneg hA i)
        rw [norm_inv, one_div]
        refine inv_anti₀ hz ?_
        have := Complex.abs_im_le_norm (z - (hA.eigenvalues i : ℂ))
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        exact (le_abs_self _).trans this
    _ = 1 / z.im := by rw [← Finset.sum_mul, sum_zeroWeight hm hM hA, one_mul]

end ZeroWeight

/-! ### RM6: from the approximate Dyson equation to the edge count -/

section Glue

variable {m M : ℕ}

/-- The zero-mode integrand `u(ζ) = n⁻¹ Σ_a Σ_{j,k} G_{(j,a),(k,a)}`, so that `dysonOmega = E u`. -/
def zeroModeFn (m M : ℕ) (σ t : ℝ) (z : ℂ) (ζ : Fin M × Fin m × Fin m → ℝ) : ℂ :=
  ((m : ℂ) * M)⁻¹ * ∑ a, ∑ j, ∑ k, resolvGOE m M σ t z ζ (j, a) (k, a)

theorem integrable_zeroModeFn (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (zeroModeFn m M σ t z) (stdCoord (Fin M × Fin m × Fin m)) := by
  unfold zeroModeFn
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
  exact integrable_resolvGOE_apply σ t hz _ _

theorem zeroModeFn_eq_sum (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (ζ : Fin M × Fin m × Fin m → ℝ) :
    zeroModeFn m M σ t z ζ = ∑ i, (zeroWeight (blockA_goeBlocks_isHermitian σ t ζ) i : ℂ)
      * (z - ((blockA_goeBlocks_isHermitian σ t ζ).eigenvalues i : ℂ))⁻¹ :=
  zeroMode_resolv_eq_sum _ hz

theorem norm_zeroModeFn_le (hm : 0 < m) (hM : 0 < M) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ : Fin M × Fin m × Fin m → ℝ) : ‖zeroModeFn m M σ t z ζ‖ ≤ 1 / z.im := by
  rw [zeroModeFn_eq_sum σ t hz]
  exact norm_sum_zeroWeight_le hm hM _ hz

/-- Pointwise spectral bounds on `u(ζ)` in terms of a bound `N` on the edge count at `Re z − δ/2`. -/
theorem zeroModeFn_spectral (hm : 0 < m) (hM : 0 < M) (σ t : ℝ) {z : ℂ} {δ R N : ℝ}
    (hη : 0 < z.im) (hδ : 0 < δ) (hηδ : z.im ≤ δ / 2) (hR : 0 < R) (hxR : 0 < z.re + R)
    (ζ : Fin M × Fin m × Fin m → ℝ)
    (hN : (edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (z.re - δ / 2) : ℝ) ≤ N) :
    (zeroModeFn m M σ t z ζ).re ≤ 2 / δ + (m : ℝ)⁻¹ * N / z.im ∧
    -((m : ℝ)⁻¹ * N / z.im) ≤ (zeroModeFn m M σ t z ζ).re ∧
    |(zeroModeFn m M σ t z ζ).im| ≤ 4 * z.im / δ ^ 2 + (m : ℝ)⁻¹ * N / z.im ∧
    (1 - (m : ℝ)⁻¹ * N - (m : ℝ)⁻¹ * (∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2) / R ^ 2)
      / (2 * (z.re + R)) - (m : ℝ)⁻¹ * N / z.im ≤ (zeroModeFn m M σ t z ζ).re := by
  have hA := blockA_goeBlocks_isHermitian σ t ζ
  have hcard : ((univ.filter fun i => z.re - δ / 2 ≤ hA.eigenvalues i).card : ℝ) ≤ N :=
    le_trans (by exact_mod_cast card_eigen_ge_le_edgeCountOn hA _) hN
  have h := rmt_spectral_side hA.eigenvalues (zeroWeight hA) (zeroWeight_nonneg hA)
    (sum_zeroWeight hm hM hA) (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹) (zeroWeight_le hM hA) hη hδ hηδ hR hxR hcard
    (sum_zeroWeight_mul_sq_le hM hA)
  rw [zeroModeFn_eq_sum σ t hη]
  exact h

/-- **Averaging the spectral bounds** over `ζ`, given a measurable set `T` of probability `≤ c` off which the edge
count at `Re z − δ/2` is `≤ c n`: bounds on `ω = dysonOmega` (the `Re ω ≥ ·` bound uses `P(‖A‖_F² ≥ K n)` small). -/
theorem omega_bounds_of_count (hm : 0 < m) (hM : 0 < M) {σ t : ℝ} {z : ℂ} {δ R K c : ℝ}
    (hη : 0 < z.im) (hδ : 0 < δ) (hηδ : z.im ≤ δ / 2) (hR : 0 < R) (hxR : 0 < z.re + R) (hK : 0 < K)
    (hc : 0 ≤ c) {T : Set (Fin M × Fin m × Fin m → ℝ)} (hT : MeasurableSet T)
    (hTc : (stdCoord (Fin M × Fin m × Fin m)).real T ≤ c)
    (hcount : ∀ ζ ∉ T, (edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (z.re - δ / 2) : ℝ) ≤ c * (m * M))
    (hL : 0 ≤ 1 - c * M - K * M / R ^ 2) :
    (dysonOmega m M σ t z).re ≤ 2 / δ + c * (M + 1) / z.im ∧
    |(dysonOmega m M σ t z).im| ≤ 4 * z.im / δ ^ 2 + c * (M + 1) / z.im ∧
    (1 - c * M - K * M / R ^ 2) / (2 * (z.re + R)) * (1 - c - (4 * σ ^ 2 + 8 * t ^ 2 * M) / K)
      - c * (M + 1) / z.im ≤ (dysonOmega m M σ t z).re := by
  set μ := stdCoord (Fin M × Fin m × Fin m) with hμ
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set u := zeroModeFn m M σ t z with hu
  have hui : Integrable u μ := integrable_zeroModeFn σ t hη
  have hω : dysonOmega m M σ t z = ∫ ζ, u ζ ∂μ := rfl
  have hb : ∀ ζ, ‖u ζ‖ ≤ 1 / z.im := norm_zeroModeFn_le hm hM σ t hη
  have hκN : (m : ℝ)⁻¹ * (c * (m * M)) = c * M := by field_simp
  have hsp := fun ζ (hζ : ζ ∉ T) => zeroModeFn_spectral hm hM σ t hη hδ hηδ hR hxR ζ (hcount ζ hζ)
  have hcM : 0 ≤ c * M / z.im := by positivity
  have hiη : 0 ≤ 1 / z.im := by positivity
  have hTi : Integrable (T.indicator fun _ => 1 / z.im) μ := (integrable_const _).indicator hT
  have hTint : ∫ ζ, T.indicator (fun _ => 1 / z.im) ζ ∂μ = μ.real T * (1 / z.im) := by
    rw [integral_indicator_const _ hT, smul_eq_mul]
  have hTη : μ.real T * (1 / z.im) ≤ c / z.im := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hTc hη.le
  have hupper : ∀ C : ℝ, ∫ ζ, (C + T.indicator (fun _ => 1 / z.im) ζ) ∂μ ≤ C + c / z.im := by
    intro C
    rw [integral_add (integrable_const _) hTi, integral_const, probReal_univ, one_smul, hTint]
    linarith
  have hsplit : c * (M + 1) / z.im = c * M / z.im + c / z.im := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- upper bound on `Re ω`
    have hgU : Integrable (fun ζ => (2 / δ + c * M / z.im) + T.indicator (fun _ => 1 / z.im) ζ) μ :=
      (integrable_const _).add hTi
    rw [hω, ← complex_integral_re hui]
    refine (integral_mono hui.re hgU fun ζ => ?_).trans ((hupper _).trans (by linarith))
    by_cases hζ : ζ ∈ T
    · rw [Set.indicator_of_mem hζ]
      have h1 := (Complex.re_le_norm (u ζ)).trans (hb ζ)
      have h2 : 0 ≤ 2 / δ := by positivity
      show (u ζ).re ≤ _
      linarith
    · rw [Set.indicator_of_notMem hζ]
      have h := (hsp ζ hζ).1
      rw [hκN] at h
      show (u ζ).re ≤ _
      linarith
  · -- bound on `|Im ω|`
    have hgI : Integrable (fun ζ => (4 * z.im / δ ^ 2 + c * M / z.im) + T.indicator (fun _ => 1 / z.im) ζ) μ :=
      (integrable_const _).add hTi
    rw [hω, ← complex_integral_im hui]
    refine abs_integral_le_integral_abs.trans
      ((integral_mono hui.im.abs hgI fun ζ => ?_).trans ((hupper _).trans (by linarith)))
    by_cases hζ : ζ ∈ T
    · rw [Set.indicator_of_mem hζ]
      have h1 := (Complex.abs_im_le_norm (u ζ)).trans (hb ζ)
      have h2 : 0 ≤ 4 * z.im / δ ^ 2 := by positivity
      show |(u ζ).im| ≤ _
      linarith
    · rw [Set.indicator_of_notMem hζ]
      have h := (hsp ζ hζ).2.2.1
      rw [hκN] at h
      show |(u ζ).im| ≤ _
      linarith
  · -- lower bound on `Re ω`
    set G₂ : Set (Fin M × Fin m × Fin m → ℝ) :=
      Tᶜ ∩ {ζ | ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2 < K * (m * M)} with hG₂
    have hG₂m : MeasurableSet G₂ := hT.compl.inter
      (measurableSet_lt (continuous_frob_blockA_goeBlocks m M σ t).measurable measurable_const)
    set L := (1 - c * M - K * M / R ^ 2) / (2 * (z.re + R)) with hLdef
    have hL0 : 0 ≤ L := div_nonneg hL (by positivity)
    have hgL1 : Integrable (fun ζ => G₂.indicator (fun _ => L) ζ - c * M / z.im) μ :=
      ((integrable_const _).indicator hG₂m).sub (integrable_const _)
    have hgL : Integrable (fun ζ => G₂.indicator (fun _ => L) ζ - c * M / z.im
        - T.indicator (fun _ => 1 / z.im) ζ) μ := hgL1.sub hTi
    have hintL : ∫ ζ, (G₂.indicator (fun _ => L) ζ - c * M / z.im - T.indicator (fun _ => 1 / z.im) ζ) ∂μ
        = μ.real G₂ * L - c * M / z.im - μ.real T * (1 / z.im) := by
      rw [integral_sub hgL1 hTi, integral_sub ((integrable_const _).indicator hG₂m) (integrable_const _),
        integral_indicator_const _ hG₂m, integral_const, probReal_univ, one_smul, hTint, smul_eq_mul]
    have hG₂P : 1 - c - (4 * σ ^ 2 + 8 * t ^ 2 * M) / K ≤ μ.real G₂ := by
      have hB := measureReal_frob_blockA_goeBlocks_ge_le hm hM σ t hK
      have hcover : (Set.univ : Set (Fin M × Fin m × Fin m → ℝ)) ⊆ G₂ ∪ (T ∪
          {ζ | K * (m * M) ≤ ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2}) := by
        intro ζ _
        by_cases hζT : ζ ∈ T
        · exact Or.inr (Or.inl hζT)
        by_cases hζF : K * (m * M) ≤ ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2
        · exact Or.inr (Or.inr hζF)
        · exact Or.inl ⟨hζT, not_le.mp hζF⟩
      have h1 : (1 : ℝ) ≤ μ.real (G₂ ∪ (T ∪
          {ζ | K * (m * M) ≤ ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2})) := by
        rw [← probReal_univ (μ := μ)]; exact measureReal_mono hcover
      have h2 := measureReal_union_le (μ := μ) G₂ (T ∪
          {ζ | K * (m * M) ≤ ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2})
      have h3 := measureReal_union_le (μ := μ) T
          {ζ | K * (m * M) ≤ ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2}
      linarith
    rw [hω, ← complex_integral_re hui]
    refine le_trans ?_ (integral_mono hgL hui.re fun ζ => ?_)
    · rw [hintL]
      have := mul_le_mul_of_nonneg_left hG₂P hL0
      linarith
    · show G₂.indicator (fun _ => L) ζ - c * M / z.im - T.indicator (fun _ => 1 / z.im) ζ ≤ (u ζ).re
      by_cases hζ : ζ ∈ T
      · have hζ2 : ζ ∉ G₂ := fun h => h.1 hζ
        rw [Set.indicator_of_notMem hζ2, Set.indicator_of_mem hζ]
        have := (abs_le.mp ((Complex.abs_re_le_norm (u ζ)).trans (hb ζ))).1
        linarith
      · rw [Set.indicator_of_notMem hζ]
        have h := hsp ζ hζ
        rw [hκN] at h
        by_cases hζ2 : ζ ∈ G₂
        · rw [Set.indicator_of_mem hζ2]
          have hF2 : ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2 < K * (m * M) := hζ2.2
          have hQ : (m : ℝ)⁻¹ * (∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2) / R ^ 2
              ≤ K * M / R ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            rw [inv_mul_le_iff₀ hmR]; nlinarith
          have hLle : L ≤ (1 - c * M - (m : ℝ)⁻¹ * (∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2) / R ^ 2)
              / (2 * (z.re + R)) := by
            apply div_le_div_of_nonneg_right _ (by positivity); linarith
          linarith [h.2.2.2]
        · rw [Set.indicator_of_notMem hζ2]
          linarith [h.2.1]

end Glue

/-! ### The H5 headline (`HESS:RM6`, `HESS:thmRMT`) -/

/-- `ε_m → 0`: the Dyson error rate vanishes as `m → ∞` (fixed `M`, `σ`, `η`). -/
theorem tendsto_dysonRate (M : ℕ) (σ η : ℝ) :
    Tendsto (fun m : ℕ => dysonRate m M σ η) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => (Real.sqrt m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 := ((h1.const_mul (2 * σ / η ^ 4)).add (h2.const_mul (1 / η ^ 3))).const_mul (σ ^ 2 * Real.sqrt M)
  simp only [mul_zero, add_zero] at h3
  refine Tendsto.congr (fun m => ?_) h3
  simp only [dysonRate]
  ring

/-- **H5 headline** (LS-HESS HR6, `HESS:RM6`), conditional on the block-trace variance bound HR3 (`VarBlockTrStmt`,
statement-identical to H5a's `variance_blockTrace_le_form`): for fixed `M ≥ 3`, `σ, t, δ > 0`, with probability
`≥ c₁` the GOE block model has at least `c₁ m M` eigen-directions above `edgeFn M t σ² − δ`, for all large `m`. -/
theorem P_H5_edge_count_lower_of (hVar : VarBlockTrStmt) (M : ℕ) (hM : 3 ≤ M) {σ t δ : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      c₁ ≤ (stdCoord (Fin M × Fin m × Fin m)).real
        {ζ | c₁ * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ)} := by
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  set x₀ := edgeFn M t (σ ^ 2) with hx₀
  set K : ℝ := 4 * (4 * σ ^ 2 + 8 * t ^ 2 * M) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set R : ℝ := |x₀| + δ + 2 * Real.sqrt (K * M) + 1 with hR
  have hsq0 : 0 ≤ Real.sqrt (K * M) := Real.sqrt_nonneg _
  have hR0 : 0 < R := by rw [hR]; positivity
  have hxR : 0 < x₀ - δ / 2 + R := by
    have := neg_abs_le x₀
    rw [hR]; linarith
  have hKR : K * M / R ^ 2 ≤ 1 / 4 := by
    have h2 : 2 * Real.sqrt (K * M) ≤ R := by have := abs_nonneg x₀; rw [hR]; linarith
    have h3 : (2 * Real.sqrt (K * M)) ^ 2 = 4 * (K * M) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h4 : (2 * Real.sqrt (K * M)) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set t₀ : ℝ := 1 / (8 * (x₀ - δ / 2 + R)) with ht₀
  have ht₀0 : 0 < t₀ := by rw [ht₀]; positivity
  set B : ℝ := 8 / t₀ ^ 2 * (1 + 64 * σ ^ 2 / δ ^ 2) + σ ^ 2 with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have hB8 : 8 / t₀ ^ 2 ≤ B := by
    have h1 : 8 / t₀ ^ 2 ≤ 8 / t₀ ^ 2 * (1 + 64 * σ ^ 2 / δ ^ 2) :=
      le_mul_of_one_le_right (by positivity) (by have : 0 ≤ 64 * σ ^ 2 / δ ^ 2 := (by positivity); linarith)
    have h2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    rw [hB]; linarith
  set ε : ℝ := min (min (t₀ / 4) (2 / δ)) (δ / (8 * B)) with hε
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hεt : ε ≤ t₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hεB : ε ≤ δ / (8 * B) := min_le_right _ _
  set η : ℝ := min (δ / 2) (ε * δ ^ 2 / 16) with hη
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hηε : 4 * η / δ ^ 2 ≤ ε / 4 := by
    have : η ≤ ε * δ ^ 2 / 16 := min_le_right _ _
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set c : ℝ := min (ε * η / (4 * (M + 1))) (1 / (4 * (M + 1))) with hc
  have hc0 : 0 < c := by rw [hc]; exact lt_min (by positivity) (by positivity)
  have hcε : c * (M + 1) / η ≤ ε / 4 := by
    have : c ≤ ε * η / (4 * (M + 1)) := min_le_left _ _
    rw [div_le_iff₀ hη0]
    calc c * (M + 1) ≤ ε * η / (4 * (M + 1)) * (M + 1) := by gcongr
      _ = ε / 4 * η := by field_simp
  have hc4 : c * (M + 1) ≤ 1 / 4 := by
    have : c ≤ 1 / (4 * (M + 1)) := min_le_right _ _
    calc c * (M + 1) ≤ 1 / (4 * (M + 1)) * (M + 1) := by gcongr
      _ = 1 / 4 := by field_simp
  have hcM : c * M ≤ c * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have hc1 : c ≤ c * (M + 1) := le_mul_of_one_le_right hc0.le (by linarith)
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp (tendsto_dysonRate M σ η) (ε / 2) (by positivity)
  refine ⟨c, hc0, max m₀ 1, fun m hm => ?_⟩
  have hm1 : 0 < m := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hm)
  have hem : dysonRate m M σ η ≤ ε / 2 := by
    have := hm₀ m (le_of_max_le_left hm)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hem0 : 0 ≤ dysonRate m M σ η := by unfold dysonRate; positivity
  by_contra hlt
  rw [not_le] at hlt
  set μ := stdCoord (Fin M × Fin m × Fin m) with hμ
  set S := {ζ : Fin M × Fin m × Fin m → ℝ |
    c * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (x₀ - δ)} with hS
  have hTm : MeasurableSet (toMeasurable μ S) := measurableSet_toMeasurable μ S
  have hTc : μ.real (toMeasurable μ S) ≤ c := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]; exact hlt.le
  set z : ℂ := ⟨x₀ - δ / 2, η⟩ with hz
  have hzim : z.im = η := rfl
  have hzre : z.re = x₀ - δ / 2 := rfl
  have hthr : z.re - δ / 2 = x₀ - δ := by rw [hzre]; ring
  have hcount : ∀ ζ ∉ toMeasurable μ S,
      (edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (z.re - δ / 2) : ℝ) ≤ c * (m * M) := by
    intro ζ hζ
    have hζS : ζ ∉ S := fun h => hζ (subset_toMeasurable μ S h)
    rw [hthr]
    simp only [hS, Set.mem_ofPred_eq, not_le] at hζS
    exact hζS.le
  have hL : 0 ≤ 1 - c * M - K * M / R ^ 2 := by linarith
  obtain ⟨hT2, hT3, hT1⟩ := omega_bounds_of_count hm1 hM0 (σ := σ) (t := t) (z := z)
    (by rw [hzim]; exact hη0) hδ (by rw [hzim]; exact hηδ) hR0 (by rw [hzre]; exact hxR) hK0 hc0.le hTm hTc
    hcount hL
  obtain ⟨-, hD2, hD1⟩ := approx_dyson_of hVar hm1 hM0 hσ t (z := z) (by rw [hzim]; exact hη0)
  rw [hzim] at hT2 hT3 hT1 hD2 hD1
  set e : ℝ := 4 * η / δ ^ 2 + c * (M + 1) / η with he
  have hηδ2 : 0 ≤ 4 * η / δ ^ 2 := by positivity
  have hcη : 0 ≤ c * (M + 1) / η := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have heε : e ≤ ε / 2 := by rw [he]; linarith
  have hP : (4 * σ ^ 2 + 8 * t ^ 2 * M) / K = 1 / 4 := by
    rw [hK]; field_simp
  have hLlow : t₀ ≤ (1 - c * M - K * M / R ^ 2) / (2 * (z.re + R))
      * (1 - c - (4 * σ ^ 2 + 8 * t ^ 2 * M) / K) := by
    rw [hP, hzre, ht₀]
    have h1 : 1 / 2 ≤ 1 - c * M - K * M / R ^ 2 := by linarith
    have h2 : 1 / 2 ≤ 1 - c - 1 / 4 := by linarith
    have hpos : 0 < 2 * (x₀ - δ / 2 + R) := by positivity
    calc 1 / (8 * (x₀ - δ / 2 + R)) = (1 / 2) / (2 * (x₀ - δ / 2 + R)) * (1 / 2) := by
          field_simp; ring
      _ ≤ (1 - c * M - K * M / R ^ 2) / (2 * (x₀ - δ / 2 + R)) * (1 - c - 1 / 4) := by
          gcongr
  have hsum0 : 0 ≤ e + dysonRate m M σ η := by linarith
  have hBs : B * (e + dysonRate m M σ η) ≤ δ / 8 := by
    calc B * (e + dysonRate m M σ η) ≤ B * (δ / (8 * B)) := by gcongr; linarith
      _ = δ / 8 := by field_simp
  have hs2 : 8 * (e + dysonRate m M σ η) / t₀ ^ 2 ≤ δ / 8 := by
    calc 8 * (e + dysonRate m M σ η) / t₀ ^ 2 = 8 / t₀ ^ 2 * (e + dysonRate m M σ η) := by ring
      _ ≤ B * (e + dysonRate m M σ η) := mul_le_mul_of_nonneg_right hB8 hsum0
      _ ≤ δ / 8 := hBs
  have hs3 : 8 * (e + dysonRate m M σ η) / t₀ ^ 2 * (1 + 64 * σ ^ 2 / δ ^ 2) + σ ^ 2 * dysonRate m M σ η
      < δ / 2 := by
    have hσe : σ ^ 2 * dysonRate m M σ η ≤ σ ^ 2 * (e + dysonRate m M σ η) := by
      gcongr; linarith
    have hexp : B * (e + dysonRate m M σ η) = 8 * (e + dysonRate m M σ η) / t₀ ^ 2 * (1 + 64 * σ ^ 2 / δ ^ 2)
        + σ ^ 2 * (e + dysonRate m M σ η) := by rw [hB]; ring
    linarith
  exact rmt_rm6_core hM0 ht.le hδ ht₀0 (σ := σ) (e := e) (em := dysonRate m M σ η) (z := z)
    (w := z - (σ : ℂ) ^ 2 * dysonS m M σ t z) (s := dysonS m M σ t z) (ω := dysonOmega m M σ t z)
    (by ring) hzre hD1 hD2 (by linarith) (by linarith) (by linarith) he0 hem0 (by linarith) (by linarith) hs2 hs3

/-- **H5 headline** (LS-HESS HR6, `HESS:RM6`/`HESS:thmRMT`; probe statement verbatim). -/
theorem P_H5_edge_count_lower (M : ℕ) (hM : 3 ≤ M) {σ t δ : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      c₁ ≤ (stdCoord (Fin M × Fin m × Fin m)).real
        {ζ | c₁ * (m * M) ≤ edgeCountOn ⊤ (blockA m M σ t (goeBlocks m M ζ)) (edgeFn M t (σ ^ 2) - δ)} :=
  P_H5_edge_count_lower_of varBlockTrStmt_holds M hM hσ ht hδ

end LFPPSmallDisorder
