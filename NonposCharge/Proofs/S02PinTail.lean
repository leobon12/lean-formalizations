import NonposCharge.Defs.S02
import PositiveQMetric.Field.FineSphere

/-!
# Gaussian tails for suprema of gradients, with constants which depend only on bounds for the vectors

`Z` is a continuous version of `x ↦ W(u(x))`, where `u` is `A`-Lipschitz on the cube `C_R` and `‖u(0)‖ ≤ A`. Then
`P[sup_{C_R} |Z| > v] ≤ C e^{-c v²}` with `c, C` depending on `d, A, R` only (`exists_sup_tail`). The same for the gradient of a field whose partial
derivatives are such versions (`exists_grad_tail`). This replaces Sobolev's inequality and Theorem 2.3 in the proof of Lemma 2.24.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The coordinatewise projection onto the cube `C_R`. -/
def clampBox (R : ℝ) (x : Space d) : Space d := WithLp.toLp 2 fun i => max (-R) (min R (x i))

theorem mem_cbox_zero {R : ℝ} {x : Space d} : x ∈ cbox (0 : Space d) R ↔ ∀ i, |x i| ≤ R := by
  simp [HigherDimLFPP.DGZ.cbox]

theorem clampBox_mem {R : ℝ} (hR : 0 ≤ R) (x : Space d) : clampBox R x ∈ cbox (0 : Space d) R :=
  mem_cbox_zero.2 fun _ => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampBox_eq {R : ℝ} {x : Space d} (hx : x ∈ cbox (0 : Space d) R) : clampBox R x = x := by
  ext i
  have h := abs_le.1 (mem_cbox_zero.1 hx i)
  change max (-R) (min R (x i)) = x i
  rw [min_eq_right h.2, max_eq_right h.1]

theorem norm_clampBox_sub_le (R : ℝ) (x y : Space d) : ‖clampBox R x - clampBox R y‖ ≤ ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  change |max (-R) (min R (x i)) - max (-R) (min R (y i))| ≤ |x i - y i|
  rw [max_comm (-R), max_comm (-R), min_comm R, min_comm R]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa using abs_min_sub_min_le_max (x i) R (y i) R

theorem continuous_clampBox (R : ℝ) : Continuous (clampBox (d := d) R) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [dist_eq_norm] using norm_clampBox_sub_le R x y).continuous

theorem norm_le_of_mem_cbox {R : ℝ} (hR : 0 ≤ R) {x : Space d} (hx : x ∈ cbox (0 : Space d) R) : ‖x‖ ≤ √(d : ℝ) * R := by
  simpa using HigherDimLFPP.Osc.norm_sub_le_of_mem_box (x₀ := (0 : Space d)) hR hx

/-- From a shifted Gaussian tail to `C e^{-c u²}`, with explicit constants. -/
theorem tail_of_shifted {p : ℝ → ℝ≥0∞} (hp : ∀ u, p u ≤ 1) {B s : ℝ} (hs : 0 < s)
    (h : ∀ t : ℝ, 0 ≤ t → p (B + 2 * t) ≤ ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * s)))) {u : ℝ} (hu : 0 ≤ u) :
    p u ≤ ENNReal.ofReal (max 4 (Real.exp (1 / (32 * s) * (2 * B) ^ 2)) * Real.exp (-(1 / (32 * s)) * u ^ 2)) := by
  have hc : 0 < 1 / (32 * s) := by positivity
  rcases le_total (2 * B) u with hB | hB
  · have h1 := h ((u - B) / 2) (by linarith)
    rw [show B + 2 * ((u - B) / 2) = u by ring] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)))
    have h2 : (u / 4) ^ 2 ≤ ((u - B) / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (u / 4) ^ 2 / (2 * s) ≤ ((u - B) / 2) ^ 2 / (2 * s) := by gcongr
    have h4 : 1 / (32 * s) * u ^ 2 = (u / 4) ^ 2 / (2 * s) := by field_simp; ring
    rw [neg_div, neg_mul, h4]; linarith
  · refine (hp u).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hB 2) hc.le
    linarith

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `P[|W(f)| > t] ≤ 2 e^{-t²/(2A²)}` if `‖f‖ ≤ A`. -/
theorem noise_tail (hW : IsWhiteNoise P W) {f : WhiteNoiseIndex d} {A : ℝ} (hA : 0 < A) (hf : ‖f‖ ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < |W f ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * A ^ 2))) := by
  have := hW.isProbabilityMeasure
  have hb := w2_gaussian_abs_tail (hW.isGaussianProcess.hasGaussianLaw_eval f) (hW.integral_eq_zero f) (V := A ^ 2) (T := t)
    (s := t / A ^ 2) (by rw [hW.variance_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hf 2) (by positivity)
  convert hb using 4
  field_simp
  ring

/-- Gaussian tail of the supremum over a cube, uniform in the field. -/
theorem exists_sup_tail (d : ℕ) {A R : ℝ} (hA : 0 < A) (hR : 0 ≤ R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ},
      IsWhiteNoise P W → ∀ (u : Space d → WhiteNoiseIndex d) (Z : Space d → Ω → ℝ),
        (∀ ω, Continuous fun x => Z x ω) → (∀ x, Z x =ᵐ[P] W (u x)) →
        (∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, ‖u x - u y‖ ≤ A * ‖x - y‖) → ‖u 0‖ ≤ A →
        ∀ v : ℝ, 0 ≤ v → P {ω | ∃ x ∈ cbox (0 : Space d) R, v < |Z x ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  set r : ℝ := √(d : ℝ) * R + 1 with hr
  have hr0 : 0 < r := by positivity
  set s : ℝ := (r ^ 2 + 1) * A ^ 2 with hs
  have hs0 : 0 < s := by positivity
  set B : ℝ := HigherDimLFPP.Osc.blockConst d (A ^ 2) r with hB
  refine ⟨1 / (32 * s), max 4 (Real.exp (1 / (32 * s) * (2 * B) ^ 2)), by positivity, by positivity, ?_⟩
  intro Ω _ P W hW u Z hZc hZ hu hu0 v hv
  have := hW.isProbabilityMeasure
  refine tail_of_shifted (p := fun v => P {ω | ∃ x ∈ cbox (0 : Space d) R, v < |Z x ω|}) (fun _ => prob_le_one) hs0
    (fun t ht => ?_) hv
  have h0 : (0 : Space d) ∈ cbox (0 : Space d) R := mem_cbox_zero.2 fun i => by simpa using hR
  have hblock := wns_block_tail hW (Y := fun x => Z (clampBox R x)) (u := fun x => u (clampBox R x))
    (fun ω => (hZc ω).comp (continuous_clampBox R)) (fun x => hZ _) (a := 1) one_pos (L := A ^ 2) (sq_nonneg _)
    (fun x y => by
      rw [one_pow, div_one, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hu _ (clampBox_mem hR x) _ (clampBox_mem hR y)).trans
        (mul_le_mul_of_nonneg_left (norm_clampBox_sub_le R x y) hA.le)) 2) 0 hr0.le ht
  have hpoint : P {ω | t < |Z 0 ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * A ^ 2))) := by
    refine le_of_eq_of_le (measure_congr ?_) (noise_tail hW hA hu0 ht)
    filter_upwards [hZ 0] with ω hω
    simp only [hω]
  have hexp : ∀ q : ℝ, q ≤ s → 0 < q → Real.exp (-t ^ 2 / (2 * q)) ≤ Real.exp (-t ^ 2 / (2 * s)) := fun q hq hq0 => by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]; gcongr
  have hblock' : P {ω | ∃ x ∈ cbox (0 : Space d) R, B + t < |Z x ω - Z 0 ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) := by
    refine (measure_mono fun ω hω => ?_).trans (hblock.trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨x, hx, h1⟩ := hω
      refine ⟨x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, mul_one]; exact (norm_le_of_mem_cbox hR hx).trans (by linarith)
      · rw [clampBox_eq hx, clampBox_eq h0]; exact h1
    · exact mul_le_mul_of_nonneg_left (hexp _ (by rw [hs]; nlinarith [sq_nonneg A]) (by positivity)) zero_le_two
  calc P {ω | ∃ x ∈ cbox (0 : Space d) R, B + 2 * t < |Z x ω|}
      ≤ P ({ω | ∃ x ∈ cbox (0 : Space d) R, B + t < |Z x ω - Z 0 ω|} ∪ {ω | t < |Z 0 ω|}) := by
        refine measure_mono fun ω ⟨x, hx, h1⟩ => ?_
        by_contra h2
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at h2
        have := abs_add_le (Z x ω - Z 0 ω) (Z 0 ω)
        rw [sub_add_cancel] at this
        linarith [h2.1 x hx, h2.2]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) + ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * s))) :=
        (measure_union_le _ _).trans (add_le_add hblock' (hpoint.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hexp _ (by rw [hs]; nlinarith [sq_nonneg r, sq_nonneg A, mul_nonneg (sq_nonneg r) (sq_nonneg A)]) (by positivity)) zero_le_two))))
    _ = ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * s))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- `‖f‖ ≤ Σ_i |f(e_i)|`. -/
theorem norm_clm_le_sum (f : Space d →L[ℝ] ℝ) : ‖f‖ ≤ ∑ i, |f (coarseCoordinate i)| := by
  refine f.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  have hx : x = ∑ i, x i • (coarseCoordinate i : Space d) := by
    ext j
    simp [coarseCoordinate, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (abs_nonneg _)

/-- Gaussian tail of the supremum of the gradient over a cube, uniform in the field. -/
theorem exists_grad_tail (d : ℕ) [NeZero d] {A R : ℝ} (hA : 0 < A) (hR : 0 ≤ R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ},
      IsWhiteNoise P W → ∀ (X : Space d → Ω → ℝ) (u : Fin d → Space d → WhiteNoiseIndex d) (Z : Fin d → Space d → Ω → ℝ),
        (∀ i ω, Continuous fun x => Z i x ω) → (∀ i x, Z i x =ᵐ[P] W (u i x)) →
        (∀ᵐ ω ∂P, ∀ i x, fderiv ℝ (fun y => X y ω) x (coarseCoordinate i) = Z i x ω) →
        (∀ i, ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, ‖u i x - u i y‖ ≤ A * ‖x - y‖) → (∀ i, ‖u i 0‖ ≤ A) →
        ∀ v : ℝ, 0 ≤ v → P {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, ‖fderiv ℝ (fun y => X y ω) x‖ ≤ v} ≤
          ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_sup_tail d hA hR
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨c / d ^ 2, d * C, by positivity, by positivity, ?_⟩
  intro Ω _ P W hW X u Z hZc hZ hXZ hu hu0 v hv
  have hsub : {ω | ¬ ∀ x ∈ cbox (0 : Space d) R, ‖fderiv ℝ (fun y => X y ω) x‖ ≤ v} ≤ᵐ[P]
      ⋃ i : Fin d, {ω | ∃ x ∈ cbox (0 : Space d) R, v / d < |Z i x ω|} := by
    filter_upwards [hXZ] with ω hω h1
    by_contra h2
    refine h1 fun x hx => ?_
    have h3 : ∀ i, |Z i x ω| ≤ v / d := fun i => by
      by_contra h4
      exact h2 (mem_iUnion.2 ⟨i, x, hx, not_le.1 h4⟩)
    calc _ ≤ ∑ i, |fderiv ℝ (fun y => X y ω) x (coarseCoordinate i)| := norm_clm_le_sum _
      _ ≤ ∑ _i : Fin d, v / d := Finset.sum_le_sum fun i _ => by rw [hω]; exact h3 i
      _ = v := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  calc _ ≤ P (⋃ i : Fin d, {ω | ∃ x ∈ cbox (0 : Space d) R, v / d < |Z i x ω|}) := measure_mono_ae hsub
    _ ≤ ∑ i : Fin d, P {ω | ∃ x ∈ cbox (0 : Space d) R, v / d < |Z i x ω|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal (C * Real.exp (-c * (v / d) ^ 2)) :=
        Finset.sum_le_sum fun i _ => h hW (u i) (Z i) (hZc i) (hZ i) (hu i) (hu0 i) _ (by positivity)
    _ = ENNReal.ofReal (d * C * Real.exp (-(c / d ^ 2) * v ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_assoc]
        congr 4
        field_simp

end Noise

end NonposCharge.Proofs
