import StrongConfluence.GbdTail
import NonposCharge.Proofs.S05MtaTO

/-!
# The Gaussian bounds, part 4: the union over the cells of size `2^{-k}`, and the oscillation

* `cell_tail`: `P[sup_{cbox 0 N} |h_r - H_r| > v] ≤ C 2^{dk} e^{-cv²}`, `r = 2^{-k}`: on each cell of size `r` the coordinates `z + r·` reduce it to `sup_diff_tail`
* `band_sup_tail`: `P[sup_{cbox 0 N} |H_{0,k}| > u] ≤ C e^{Ck - cu²/(k+1)}`
* `sup_tail`: **the tail of the oscillation**; `inf_tail`: `P[inf (H_r - H_1) < -u]` with the same bound
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox latPt)
open HigherDimLQGMetric.DGZ
open NonposCharge.Proofs.S05Mta (bigBox mem_bigBox card_bigBox)
open StrongConfluence.Noi
open StrongConfluence.Nrm hiding Test
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Gbd

variable {d : ℕ}

/-- Every point of the cube of radius `N` is in a cell `latPt 2^{-k} n + 2^{-k} [-1,1]^d`, `n` in the box `bigBox d N k`. (`S05Mta.exists_near_latPt`, without a geometry.) -/
theorem exists_cell (N k : ℕ) {x : Space d} (hx : x ∈ cbox (0 : Space d) N) :
    ∃ n ∈ bigBox d N k, ∃ y ∈ cbox (0 : Space d) 1, x = latPt ((2 : ℝ)⁻¹ ^ k) n + (2 : ℝ)⁻¹ ^ k • y := by
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hp0 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : ∀ i, |x i * 2 ^ k - (round (x i * 2 ^ k) : ℤ)| ≤ 1 / 2 := fun i => abs_sub_round _
  refine ⟨fun i => round (x i * 2 ^ k), mem_bigBox fun i => ?_, WithLp.toLp 2 fun i => x i * 2 ^ k - (round (x i * 2 ^ k) : ℤ), mem_cbox_zero.2 fun i => (h1 i).trans (by norm_num), ?_⟩
  · have h2 := abs_le.1 (h1 i)
    have h3 : |x i * 2 ^ k| ≤ N * 2 ^ k := by
      rw [abs_mul, abs_of_pos hp0]
      exact mul_le_mul_of_nonneg_right (mem_cbox_zero.1 hx i) hp0.le
    have h4 := abs_le.1 h3
    rw [abs_le]
    constructor <;> nlinarith [h2.1, h2.2, h4.1, h4.2]
  · ext i
    change x i = (2 : ℝ)⁻¹ ^ k * ((round (x i * 2 ^ k) : ℤ) : ℝ) + (2 : ℝ)⁻¹ ^ k * (x i * 2 ^ k - (round (x i * 2 ^ k) : ℤ))
    rw [← mul_add, add_sub_cancel, inv_pow, mul_comm (x i), inv_mul_cancel_left₀ hp0.ne']

variable [NeZero d] (K : NoiseKernel d)

theorem cell_tail (N : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (v : ℝ), 0 ≤ v →
    P {ω | ∃ x ∈ cbox (0 : Space d) N, v < |avg (field S ω) (2⁻¹ ^ k) x - H S (2⁻¹ ^ k) ω x|} ≤ ENNReal.ofReal (C * Real.exp (d * Real.log 2 * k) * Real.exp (-c * v ^ 2)) := by
  obtain ⟨c, C, hc, hC, h⟩ := sup_diff_tail K
  refine ⟨c, (2 * N + 5) ^ d * C, hc, by positivity, fun {Ω _ P} S k v hv => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hsub : {ω | ∃ x ∈ cbox (0 : Space d) N, v < |avg (field S ω) (2⁻¹ ^ k) x - H S (2⁻¹ ^ k) ω x|} ⊆
      ⋃ n ∈ bigBox d N k, {ω | ∃ y ∈ cbox (0 : Space d) 1, v < |avg (field (zoom S (latPt (2⁻¹ ^ k) n) hr) ω) 1 y - (zoom S (latPt (2⁻¹ ^ k) n) hr).g ω y|} := by
    rintro ω ⟨x, hx, hlt⟩
    obtain ⟨n, hn, y, hy, rfl⟩ := exists_cell N k hx
    refine mem_iUnion₂.2 ⟨n, hn, y, hy, ?_⟩
    have e : (zoom S (latPt (2⁻¹ ^ k) n) hr).g ω y = H S (2⁻¹ ^ k) ω (latPt (2⁻¹ ^ k) n + (2 : ℝ)⁻¹ ^ k • y) - H S (2⁻¹ ^ k) ω (latPt (2⁻¹ ^ k) n) := by
      change H S (2⁻¹ ^ k) ω ((2 : ℝ)⁻¹ ^ k • y + latPt (2⁻¹ ^ k) n) - H S (2⁻¹ ^ k) ω (latPt (2⁻¹ ^ k) n) = _
      rw [add_comm]
    rwa [e, avg_zoom S _ y hr one_pos, mul_one, sub_sub_sub_cancel_right]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => h (zoom S (latPt (2⁻¹ ^ k) n) hr) v hv).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ((2 * N + 5) ^ d * Real.exp (d * Real.log 2 * k)) * (C * Real.exp (-c * v ^ 2)) := mul_le_mul_of_nonneg_right (card_bigBox d N k) (by positivity)
    _ = _ := by ring

/-! ### The oscillation -/

/-- The right-hand side of the tail of the oscillation -/
def rhs (c C : ℝ) (k : ℕ) (u : ℝ) : ℝ := C * Real.exp (C * k - c * u ^ 2 / (k + 1))

theorem rhs_mono {c c' C C' : ℝ} (hc : c ≤ c') (h0 : 0 ≤ C') (hC : C' ≤ C) (k : ℕ) (u : ℝ) : rhs c' C' k u ≤ rhs c C k u := by
  refine mul_le_mul hC (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (h0.trans hC)
  have h1 := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) k)
  have h2 : c * u ^ 2 / (k + 1) ≤ c' * u ^ 2 / (k + 1) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg u)) (by positivity)
  linarith

/-- `e^{-cu²} ≤ e^{Ck - cu²/(k+1)}` -/
theorem le_rhs {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (k : ℕ) (u : ℝ) : C * Real.exp (-c * u ^ 2) ≤ rhs c C k u := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have h1 : c * u ^ 2 / (k + 1) ≤ c * u ^ 2 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : 0 ≤ C * k := by positivity
  linarith

theorem band_sup_tail (N : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
    P {ω | ∃ x ∈ cbox (0 : Space d) N, u < |S.H 0 k x ω|} ≤ ENNReal.ofReal (rhs c C k u) := by
  obtain ⟨C₁, hC₁, h⟩ := exists_sup_cbox_gaussian_tail (d := d) K.2 (Nat.cast_nonneg (α := ℝ) N)
  set T : ℝ := √(2 * d) + 2 * C₁ with hT
  have hT0 : 0 ≤ T := by positivity
  set C : ℝ := 2 * Real.exp (T ^ 2 / 2) + T ^ 2 / 2 with hC
  have hC2 : 2 * Real.exp (T ^ 2 / 2) ≤ C := by rw [hC]; linarith [sq_nonneg T]
  have hC3 : T ^ 2 / 2 ≤ C := by rw [hC]; linarith [Real.exp_pos (T ^ 2 / 2)]
  have hC4 : 2 ≤ C := (by linarith [Real.one_le_exp (show 0 ≤ T ^ 2 / 2 by positivity)] : 2 ≤ 2 * Real.exp (T ^ 2 / 2)).trans hC2
  refine ⟨1 / 8, C, by norm_num, by linarith, fun {Ω _ P} S k u hu => ?_⟩
  have := S.isProbabilityMeasure
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : {ω | ∃ x ∈ cbox (0 : Space d) N, u < |S.H 0 (0 : ℕ) x ω|} = ∅ := eq_empty_of_forall_notMem fun ω ⟨x, _, hx⟩ => by
      rw [Nat.cast_zero, S.band_self, abs_zero] at hx; exact hx.not_ge hu
    rw [this, measure_empty]; exact zero_le
  rcases lt_or_ge u (2 * T * (k + 1)) with hlt | hge
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 / 8 * u ^ 2 / (k + 1) ≤ T ^ 2 / 2 * (k + 1) := by
      rw [div_le_iff₀ hk1]
      have := pow_le_pow_left₀ hu hlt.le 2
      nlinarith
    have h2 : -(T ^ 2 / 2) ≤ C * k - 1 / 8 * u ^ 2 / (k + 1) := by
      have := mul_le_mul_of_nonneg_right hC3 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    calc (1 : ℝ) ≤ 2 * Real.exp (T ^ 2 / 2) * Real.exp (-(T ^ 2 / 2)) := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; norm_num
      _ ≤ _ := mul_le_mul hC2 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by linarith)
  · have hl := Real.log_pos one_lt_two
    have hl1 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    set v : ℝ := k * Real.log 2 with hv
    have hv0 : 0 < v := mul_pos hkr hl
    have hvk : v ≤ k + 1 := by nlinarith
    have hvs : √v ≤ k + 1 := by
      rw [Real.sqrt_le_left hk1.le]; nlinarith
    have hb := S.band_le (s := 0) (t := k) k.cast_nonneg
    rw [neg_zero, Real.rpow_zero] at hb
    have hlog : Real.log ((1 : ℝ) / (2 : ℝ) ^ (-(k : ℝ))) = v := by
      rw [Real.rpow_neg two_pos.le, one_div, inv_inv, Real.log_rpow two_pos]
    have h1 := h S.whiteNoise (scale_pos _) (by simpa using scale_le (s := 0) (t := (k : ℝ)) k.cast_nonneg) hb (0 : Space d) (u := u - T * (k + 1)) (by nlinarith)
    rw [hlog, mul_one] at h1
    refine (measure_mono ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro ω ⟨x, hx, hlt⟩
      refine ⟨x, hx, lt_of_le_of_lt ?_ hlt⟩
      have a1 : √(2 * d) * v ≤ √(2 * d) * (k + 1) := mul_le_mul_of_nonneg_left hvk (Real.sqrt_nonneg _)
      have a2 : C₁ * √v ≤ C₁ * (k + 1) := mul_le_mul_of_nonneg_left hvs hC₁
      have a3 : C₁ ≤ C₁ * (k + 1) := le_mul_of_one_le_right hC₁ (by linarith)
      rw [hT]; nlinarith
    · refine mul_le_mul hC4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
      have a1 : (u / 2) ^ 2 ≤ (u - T * (k + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have a2 : (u / 2) ^ 2 / (2 * (k + 1)) ≤ (u - T * (k + 1)) ^ 2 / (2 * v) := div_le_div₀ (sq_nonneg _) a1 (by positivity) (by linarith)
      have a3 : (u / 2) ^ 2 / (2 * (k + 1)) = 1 / 8 * u ^ 2 / (k + 1) := by field_simp; ring
      have a4 : 0 ≤ C * k := by positivity
      rw [neg_div]; linarith

theorem union_rhs {c₁ c₂ C₁ C₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) (k : ℕ) (u : ℝ) {p p₁ p₂ : ℝ≥0∞} (hp : p ≤ p₁ + p₂) (hp₁ : p₁ ≤ ENNReal.ofReal (rhs c₁ C₁ k u))
    (hp₂ : p₂ ≤ ENNReal.ofReal (rhs c₂ C₂ k u)) : p ≤ ENNReal.ofReal (rhs (min c₁ c₂) (C₁ + C₂) k u) := by
  refine hp.trans ((add_le_add hp₁ hp₂).trans ?_)
  have hpos : ∀ {c C : ℝ}, 0 < C → 0 ≤ rhs c C k u := fun h => mul_nonneg h.le (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add (hpos h₁) (hpos h₂)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : rhs (min c₁ c₂) (C₁ + C₂) k u = C₁ * Real.exp ((C₁ + C₂) * k - min c₁ c₂ * u ^ 2 / (k + 1)) + C₂ * Real.exp ((C₁ + C₂) * k - min c₁ c₂ * u ^ 2 / (k + 1)) := add_mul _ _ _
  have aux : ∀ {c C : ℝ}, 0 < C → C ≤ C₁ + C₂ → min c₁ c₂ ≤ c → rhs c C k u ≤ C * Real.exp ((C₁ + C₂) * k - min c₁ c₂ * u ^ 2 / (k + 1)) := fun {c C} h h' h'' => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.le
    have a1 := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) k)
    have a2 : min c₁ c₂ * u ^ 2 / (k + 1) ≤ c * u ^ 2 / (k + 1) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h'' (sq_nonneg u)) (by positivity)
    linarith
  rw [e]
  exact add_le_add (aux h₁ (by linarith) (min_le_left _ _)) (aux h₂ (by linarith) (min_le_right _ _))

theorem rhs_scale (c C : ℝ) (k : ℕ) (u a : ℝ) : rhs c C k (a * u) = rhs (c * a ^ 2) C k u := by
  rw [rhs, rhs, mul_pow, mul_assoc]

theorem H_dyadic' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ρ : PinDensity (Space d)) (k : ℕ) (ω : Ω) (x : Space d) :
    Hpin S ρ (2⁻¹ ^ k) ω x = S.g ω x + S.H 0 k x ω - field S ω ρ.toFun := by rw [Hpin_apply, H_dyadic]

/-- **The tail of the oscillation**, for all `u ≥ 0`; `r = 2^{-k}` -/
theorem sup_tail (ρ : PinDensity (Space d)) (N : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
    P {ω | ∃ x ∈ cbox (0 : Space d) N, u < |Hpin S ρ (2⁻¹ ^ k) ω x| + |avg (pinned S ρ ω) (2⁻¹ ^ k) x|} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / (k + 1))) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := cell_tail K N
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := sup_g_tail K (Nat.cast_nonneg (α := ℝ) N)
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := band_sup_tail K N
  set A : ℝ := ‖fv K ρ.toFun‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  set C₁' : ℝ := C₁ + d * Real.log 2 with hC₁'
  have hl := Real.log_nonneg one_le_two
  have hdl : 0 ≤ d * Real.log 2 := by positivity
  refine ⟨min (min (c₁ * (1 / 8) ^ 2) (c₂ * (1 / 8) ^ 2)) (min (c₃ * (1 / 8) ^ 2) (1 / (2 * A ^ 2) * (1 / 8) ^ 2)), (C₁' + C₂) + (C₃ + 2), by positivity, by positivity, fun {Ω _ P} S k u hu => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have hu8 : 0 ≤ 1 / 8 * u := by positivity
  let E₁ := {ω | ∃ x ∈ cbox (0 : Space d) N, 1 / 8 * u < |avg (field S ω) (2⁻¹ ^ k) x - H S (2⁻¹ ^ k) ω x|}
  let E₂ := {ω | ∃ x ∈ cbox (0 : Space d) N, 1 / 8 * u < |S.g ω x|}
  let E₃ := {ω | ∃ x ∈ cbox (0 : Space d) N, 1 / 8 * u < |S.H 0 k x ω|}
  let E₄ := {ω | 1 / 8 * u < |field S ω ρ.toFun|}
  have hsub : {ω | ∃ x ∈ cbox (0 : Space d) N, u < |Hpin S ρ (2⁻¹ ^ k) ω x| + |avg (pinned S ρ ω) (2⁻¹ ^ k) x|} ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    rintro ω ⟨x, hx, hlt⟩
    by_contra hn
    simp only [E₁, E₂, E₃, E₄, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hn
    have b1 := abs_le.1 (a1 x hx); have b2 := abs_le.1 (a2 x hx); have b3 := abs_le.1 (a3 x hx); have b4 := abs_le.1 a4
    rw [H_dyadic] at b1
    have d1 : |Hpin S ρ (2⁻¹ ^ k) ω x| ≤ 3 / 8 * u := by rw [H_dyadic', abs_le]; constructor <;> linarith
    have d2 : |avg (pinned S ρ ω) (2⁻¹ ^ k) x| ≤ 4 / 8 * u := by rw [avg_pinned S ρ hr, abs_le]; constructor <;> linarith
    linarith
  have p1 : P E₁ ≤ ENNReal.ofReal (rhs (c₁ * (1 / 8) ^ 2) C₁' k u) := (h₁ S k _ hu8).trans (ENNReal.ofReal_le_ofReal (by
    rw [← rhs_scale, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have q1 : c₁ * (1 / 8 * u) ^ 2 / (k + 1) ≤ c₁ * (1 / 8 * u) ^ 2 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have q2 : 0 ≤ C₁ * k := by positivity
    rw [hC₁']; linarith))
  have p2 : P E₂ ≤ ENNReal.ofReal (rhs (c₂ * (1 / 8) ^ 2) C₂ k u) := (h₂ S _ hu8).trans (ENNReal.ofReal_le_ofReal (by rw [← rhs_scale]; exact le_rhs hc₂.le hC₂.le k _))
  have p3 : P E₃ ≤ ENNReal.ofReal (rhs (c₃ * (1 / 8) ^ 2) C₃ k u) := by rw [← rhs_scale]; exact h₃ S k _ hu8
  have p4 : P E₄ ≤ ENNReal.ofReal (rhs (1 / (2 * A ^ 2) * (1 / 8) ^ 2) 2 k u) := by
    have q := noise_tail S.whiteNoise hA0 (f := fv K ρ.toFun) (by linarith) hu8
    refine (measure_congr ?_).trans_le (q.trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [field_ae' S ρ.toFun] with ω hω
      have e : field S ω ρ.toFun = S.W (fv K ρ.toFun) ω := hω
      exact propext (by simp only [E₄, mem_ofPred_eq, e])
    · rw [← rhs_scale]
      refine le_trans (le_of_eq ?_) (le_rhs (c := 1 / (2 * A ^ 2)) (by positivity) zero_le_two k _)
      congr 2; ring
  exact union_rhs (by positivity) (by positivity) k u ((measure_mono hsub).trans (measure_union_le _ _)) (union_rhs (by positivity) hC₂ k u (measure_union_le _ _) p1 p2)
    (union_rhs hC₃ two_pos k u (measure_union_le _ _) p3 p4)

/-- `P[inf (H_r - H_1) < -u]` has the bound of the tail of the oscillation. -/
theorem inf_tail (N : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ρ : PinDensity (Space d)) (k : ℕ) (u : ℝ), 0 ≤ u →
    P {ω | ∃ x ∈ cbox (0 : Space d) N, Hpin S ρ (2⁻¹ ^ k) ω x - Hpin S ρ 1 ω x < -u} ≤ ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / (k + 1))) := by
  obtain ⟨c, C, hc, hC, h⟩ := band_sup_tail K N
  refine ⟨c, C, hc, hC, fun {Ω _ P} S ρ k u hu => (measure_mono ?_).trans (h S k u hu)⟩
  rintro ω ⟨x, hx, hlt⟩
  refine ⟨x, hx, ?_⟩
  rw [H_dyadic', Hpin_apply, H_one] at hlt
  exact lt_abs.2 (Or.inr (by linarith))

end StrongConfluence.Gbd
