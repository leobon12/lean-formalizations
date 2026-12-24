import ThickPoints.NaChain
import ThickPoints.SkelRT1

/-!
# Step F1: supremum of a Gaussian field on a cube, Hölder metric

`cube_tail`: the bound with the explicit constant `cubeC d ν`, for fields which are almost surely continuous on the cube; `cube_osc_tail`: the same for two points of the cube; `main_F1` is the step.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open ThickPoints.RT1

namespace ThickPoints.Na

variable {d : ℕ}

theorem norm_le_sqrt_mul {v : Space d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ √d * c := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = d * c ^ 2 := by simp

/-- The point `z + b 2^{-j} k` of the grid of level `j`. -/
def gpt (z : Space d) (b : ℝ) (j : ℕ) (k : Fin d → ℤ) : Space d := WithLp.toLp 2 fun i => z i + b * (2 : ℝ)⁻¹ ^ j * k i

/-- The indices of the grid of level `j` in the cube. -/
def gix (d j : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(2 ^ j : ℤ)) (2 ^ j)

theorem gix_card (d j : ℕ) : (gix d j).card ≤ (2 ^ (j + 2)) ^ d := by
  rw [gix, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  refine Nat.pow_le_pow_left ?_ d
  have : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h : (2 : ℤ) ^ (j + 2) = 4 * 2 ^ j := by ring
  rw [Int.toNat_le]; push_cast; rw [h]; linarith

/-- The links between the levels `j` and `j + 1`. -/
def links (z : Space d) (b : ℝ) (j : ℕ) : Finset (Space d × Space d) := by
  classical exact ((gix d j ×ˢ gix d (j + 1)).image fun k => (gpt z b j k.1, gpt z b (j + 1) k.2)).filter fun e => ‖e.1 - e.2‖ ≤ 2 * √d * b * (2 : ℝ)⁻¹ ^ j

theorem links_card (z : Space d) (b : ℝ) (j : ℕ) : ((links z b j).card : ℝ) ≤ Real.exp (5 * d * Real.log 2 * (j + 1)) := by
  classical
  have h1 : (links z b j).card ≤ 2 ^ ((2 * j + 5) * d) := by
    calc (links z b j).card ≤ (gix d j ×ˢ gix d (j + 1)).card := (Finset.card_filter_le _ _).trans Finset.card_image_le
      _ ≤ (2 ^ (j + 2)) ^ d * (2 ^ (j + 1 + 2)) ^ d := by rw [Finset.card_product]; exact Nat.mul_le_mul (gix_card _ _) (gix_card _ _)
      _ = _ := by rw [← mul_pow, ← pow_add, ← pow_mul]; congr 2; ring
  have h2 : (2 : ℝ) ^ ((2 * j + 5) * d) = Real.exp ((((2 * j + 5) * d : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc ((links z b j).card : ℝ) ≤ 2 ^ ((2 * j + 5) * d) := by exact_mod_cast h1
    _ ≤ _ := by
      rw [h2]
      refine Real.exp_le_exp.2 ?_
      have h3 : (0 : ℝ) ≤ d * Real.log 2 * j := by have := Real.log_nonneg (one_le_two (α := ℝ)); positivity
      push_cast; nlinarith

theorem gpt_mem {z : Space d} {b : ℝ} (hb : 0 < b) {j : ℕ} {k : Fin d → ℤ} (hk : k ∈ gix d j) : gpt z b j k ∈ cubeAt z b := fun i => by
  have h1 := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
  have h2 : |(k i : ℝ)| ≤ 2 ^ j := by
    have := abs_le.2 h1
    exact_mod_cast this
  have h3 : gpt z b j k i - z i = b * (2 : ℝ)⁻¹ ^ j * k i := by simp [gpt]
  rw [h3, abs_mul, abs_of_pos (by positivity)]
  calc b * (2 : ℝ)⁻¹ ^ j * |(k i : ℝ)| ≤ b * (2 : ℝ)⁻¹ ^ j * 2 ^ j := by gcongr
    _ = b := by rw [mul_assoc, ← mul_pow]; norm_num

/-- The approximations of `x`: first `z`, then the corner of the cell of `x`. -/
def app (z : Space d) (b : ℝ) (x : Space d) : ℕ → Fin d → ℤ
  | 0 => 0
  | j + 1 => fun i => ⌊2 ^ (j + 1) * ((x i - z i) / b)⌋

theorem app_mem {z x : Space d} {b : ℝ} (hb : 0 < b) (hx : x ∈ cubeAt z b) (j : ℕ) : app z b x j ∈ gix d j := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  cases j with
  | zero => simp [app]
  | succ j =>
    have h1 := abs_le.1 (hx i)
    have h2 : -1 ≤ (x i - z i) / b := by rw [le_div_iff₀ hb]; linarith
    have h3 : (x i - z i) / b ≤ 1 := by rw [div_le_iff₀ hb]; linarith
    have h4 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
    constructor
    · refine Int.le_floor.2 ?_
      push_cast; nlinarith
    · have h5 : ((⌊(2 : ℝ) ^ (j + 1) * ((x i - z i) / b)⌋ : ℤ) : ℝ) ≤ 2 ^ (j + 1) := (Int.floor_le _).trans (by nlinarith)
      show ⌊(2 : ℝ) ^ (j + 1) * ((x i - z i) / b)⌋ ≤ 2 ^ (j + 1)
      exact_mod_cast h5

theorem app_near {z x : Space d} {b : ℝ} (hb : 0 < b) (hx : x ∈ cubeAt z b) (j : ℕ) (i : Fin d) : |gpt z b j (app z b x j) i - x i| ≤ b * (2 : ℝ)⁻¹ ^ j := by
  cases j with
  | zero => simpa [gpt, app, abs_sub_comm] using hx i
  | succ j =>
    set r : ℝ := (2 : ℝ)⁻¹ ^ (j + 1) with hr
    have hr0 : 0 < r := by positivity
    have h1 : r * 2 ^ (j + 1) = 1 := by rw [hr, ← mul_pow]; norm_num
    set y := (x i - z i) / b with hy
    have h2 : x i = z i + b * y := by rw [hy]; field_simp; ring
    have h3 := Int.floor_le (2 ^ (j + 1) * y)
    have h4 := (Int.lt_floor_add_one (2 ^ (j + 1) * y)).le
    have h5 : gpt z b (j + 1) (app z b x (j + 1)) i - x i = b * r * (⌊2 ^ (j + 1) * y⌋ - 2 ^ (j + 1) * y) := by
      have h6 : b * r * (2 ^ (j + 1) * y) = b * y := by linear_combination b * y * h1
      rw [mul_sub, h6, h2]; simp [gpt, app, hr, hy]
    rw [h5, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem app_links {z x : Space d} {b : ℝ} (hb : 0 < b) (hx : x ∈ cubeAt z b) (j : ℕ) :
    (gpt z b j (app z b x j), gpt z b (j + 1) (app z b x (j + 1))) ∈ links z b j := by
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(_, _), Finset.mk_mem_product (app_mem hb hx j) (app_mem hb hx (j + 1)), rfl⟩, ?_⟩
  refine (norm_le_sqrt_mul (c := 2 * (b * (2 : ℝ)⁻¹ ^ j)) (by positivity) fun i => ?_).trans (le_of_eq (by ring))
  have h1 := abs_le.1 (app_near hb hx j i)
  have h2 := abs_le.1 (app_near hb hx (j + 1) i)
  have h3 : b * (2 : ℝ)⁻¹ ^ (j + 1) ≤ b * (2 : ℝ)⁻¹ ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ) hb.le
  simp only [PiLp.sub_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem app_tendsto {z x : Space d} {b : ℝ} (hb : 0 < b) (hx : x ∈ cubeAt z b) : Tendsto (fun j => gpt z b j (app z b x j)) atTop (𝓝 x) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => norm_le_sqrt_mul (by positivity) (app_near hb hx j)) ?_)
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul b).const_mul √(d : ℝ)
  simpa using h

/-- The constant of F1. -/
def cubeC (d : ℕ) (ν : ℝ) : ℝ := chainC (5 * d * Real.log 2) ((2 : ℝ)⁻¹ ^ ν) * (2 * √d) ^ ν + 1

theorem cubeC_pos (d : ℕ) (ν : ℝ) : 0 < cubeC d ν := by
  have h1 := Real.log_nonneg (one_le_two (α := ℝ))
  have h2 := chainC_nonneg (M := 5 * d * Real.log 2) (ρ := (2 : ℝ)⁻¹ ^ ν) (by positivity) (by positivity)
  unfold cubeC; positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Space d → Ω → ℝ}

/-- **F1** for every `ν > 0`, in every universe, with an explicit constant, for a field which is almost surely continuous on the cube. -/
theorem cube_tail {ν : ℝ} (hν : 0 < ν) (hX : IsGaussianProcess X P) (h0 : ∀ x, ∫ ω, X x ω ∂P = 0) {z : Space d} {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun x => X x ω) (cubeAt z b))
    (hv : ∀ x ∈ cubeAt z b, ∀ y ∈ cubeAt z b, ∫ ω, (X x ω - X y ω) ^ 2 ∂P ≤ A ^ 2 * (‖x - y‖ / b) ^ (2 * ν)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ x ∈ cubeAt z b, cubeC d ν * A * (1 + u) < |X x ω - X z ω|} ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) := by
  classical
  have hl := Real.log_nonneg (one_le_two (α := ℝ))
  have hz : gpt z b 0 (app z b z 0) = z := by ext i; simp [gpt, app]
  refine le_trans (measure_mono ?_) (chain_tail hX h0 (M := 5 * d * Real.log 2) (ρ := (2 : ℝ)⁻¹ ^ ν) (A := A * (2 * √d) ^ ν) (by positivity) (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hν) (by positivity) z (cubeAt z b) (links z b) (links_card z b) (fun j e he => ?_) ?_ hu)
  · rintro ω ⟨x, hx, h⟩
    refine ⟨x, hx, lt_of_le_of_lt ?_ h⟩
    have h1 : 0 ≤ A * (1 + u) := by positivity
    unfold cubeC; nlinarith
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.1 hk
    refine (hv _ (gpt_mem hb hk1) _ (gpt_mem hb hk2)).trans ?_
    have h3 : ‖gpt z b j k.1 - gpt z b (j + 1) k.2‖ / b ≤ 2 * √d * (2 : ℝ)⁻¹ ^ j := by
      rw [div_le_iff₀ hb]; exact h2.trans (le_of_eq (by ring))
    calc _ ≤ A ^ 2 * (2 * √d * (2 : ℝ)⁻¹ ^ j) ^ (2 * ν) := by gcongr
      _ = _ := by
        rw [mul_comm 2 ν, Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ)⁻¹) j, ← Real.rpow_mul (by norm_num),
          mul_comm (j : ℝ) ν, Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_two]
        ring
  · filter_upwards [hc] with ω hω x hx
    refine ⟨fun j => gpt z b j (app z b x j), ?_, app_links hb hx, ?_⟩
    · ext i; simp [gpt, app]
    · exact (hω x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨app_tendsto hb hx, Eventually.of_forall fun j => gpt_mem hb (app_mem hb hx j)⟩)

/-- The oscillation on the cube: two free points. -/
theorem cube_osc_tail {ν : ℝ} (hν : 0 < ν) (hX : IsGaussianProcess X P) (h0 : ∀ x, ∫ ω, X x ω ∂P = 0) {z : Space d} {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun x => X x ω) (cubeAt z b))
    (hv : ∀ x ∈ cubeAt z b, ∀ y ∈ cubeAt z b, ∫ ω, (X x ω - X y ω) ^ 2 ∂P ≤ A ^ 2 * (‖x - y‖ / b) ^ (2 * ν)) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | ∃ x ∈ cubeAt z b, ∃ y ∈ cubeAt z b, 2 * cubeC d ν * A * (1 + u) < |X x ω - X y ω|} ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) := by
  refine (measure_mono ?_).trans (cube_tail hν hX h0 hb hA hc hv hu)
  rintro ω ⟨x, hx, y, hy, h⟩
  by_contra hn
  have h1 : ∀ x ∈ cubeAt z b, |X x ω - X z ω| ≤ cubeC d ν * A * (1 + u) := fun x hx => not_lt.1 fun h' => hn ⟨x, hx, h'⟩
  have h2 := abs_le.1 (h1 x hx)
  have h3 := abs_le.1 (h1 y hy)
  exact absurd h (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))

/-- **Step F1.** -/
theorem main_F1 : RT1.StF1 := fun d ν hν _ =>
  ⟨cubeC d ν, cubeC_pos d ν, fun _ _ hX h0 hc _ _ _ hb hA hv _ hu => cube_tail hν hX h0 hb hA (Eventually.of_forall fun ω => (hc ω).continuousOn) hv hu⟩

end ThickPoints.Na
