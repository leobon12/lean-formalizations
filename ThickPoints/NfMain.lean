import ThickPoints.NfUnion
import ThickPoints.NeMain

/-!
# Step F9b: (2.5), the field and its traces against the bands

* **`exists_field_band`**, the stronger form: for `|x| ≤ R`, `|ι x - y| ≤ C 2^{-n}`, `ε ∈ [c 2^{-n}, C 2^{-n}]`, all `n ≥ 0`: `|(h ∗ ρ_ε)(x) - H_n(y)| ≤ B √(n+1)`; one field `h` for all `ρ`, one null set for all `R, c, C`.
* **`main_F9b : RT1.StF9b`**.
* `band_H11`: H11 for every kernel with `IsBandKernel`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLFPP.DGZ (cbox)
open ThickPoints.Va
open scoped ENNReal NNReal

namespace ThickPoints.Nf

variable {d j : ℕ} {K : Space d → ℝ}

/-- `g ∗ ρ_ε` is within `B √(n+1)` of `f_n`, for all comparable scales and nearby points, locally uniformly. -/
def BandClose (ι : Space j → Space d) (ρ : SmoothDensity j) (g : Distribution j) (f : ℕ → Space d → ℝ) : Prop :=
  ∀ R c C : ℝ, 0 < c → ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (ε : Scale) (x : Space j) (y : Space d), ‖x‖ ≤ R → ‖ι x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n →
    ε.1 ∈ Icc (c * (2 : ℝ)⁻¹ ^ n) (C * (2 : ℝ)⁻¹ ^ n) → |smoothed ρ ε g x - f n y| ≤ B * √(n + 1)

/-- The finitely many small `n`: compactness. -/
theorem exists_bound (ι : Space j →ᵃⁱ[ℝ] Space d) (ρ : SmoothDensity j) (g : Distribution j) {f : Space d → ℝ} (hf : Continuous f) (R : ℝ) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ε : Scale) (x : Space j) (y : Space d), ‖x‖ ≤ R → ‖ι x - y‖ ≤ b → ε.1 ∈ Icc a b → |smoothed ρ ε g x - f y| ≤ B := by
  obtain ⟨B₁, h1⟩ := Me.bounded_sc (Me.refl ρ) b R ha g
  obtain ⟨B₂, h2⟩ := (isCompact_closedBall (0 : Space d) (‖ι 0‖ + R + b)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max (B₁ + B₂) 0, le_max_right _ _, fun ε x y hx hy hε => le_max_of_le_left ?_⟩
  rw [Me.smoothed_eq]
  refine (abs_sub _ _).trans (add_le_add (h1 _ hε x hx) (h2 y ?_))
  rw [mem_closedBall_zero_iff]
  have e : y = ι 0 + (ι x - ι 0) - (ι x - y) := by abel
  have k1 : ‖ι x - ι 0‖ = ‖x‖ := by rw [← dist_eq_norm, ι.dist_map, dist_zero_right]
  rw [e]
  linarith [norm_sub_le (ι 0 + (ι x - ι 0)) (ι x - y), norm_add_le (ι 0) (ι x - ι 0)]

theorem ae_bandClose (hK : IsBandKernel K) (hj : 1 ≤ j) (ι : Space j →ᵃⁱ[ℝ] Space d) (hL2 : ∀ φ : PositiveQMetric.Test j, MemLp (RT1.traceFun K ι φ) 2 volume) (θ : PositiveQMetric.Test j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} {h : Ω → Distribution j} (hm : RT1.Model K P W H) (hh : IsLogField h P)
    (ht : IsTrace P K ι W θ h) (ρ : SmoothDensity j) : ∀ᵐ ω ∂P, BandClose ι ρ (h ω) fun n x => H n x ω := by
  have h1 : ∀ m : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ {ω | ∃ x ∈ cbox (0 : Space j) m, ∃ s ∈ Icc (1 / ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n) (m * (2 : ℝ)⁻¹ ^ n),
      ∃ y : Space d, ‖ι x - y‖ ≤ m * (2 : ℝ)⁻¹ ^ n ∧ L * √(n + 1) < |h ω (sc (Me.refl ρ) s x) + W ((hL2 θ).toLp _) ω - H n y ω|} := fun m => by
    obtain ⟨L, C, hL, T⟩ := union_tail hK hj ι hL2 θ (Me.refl ρ) m m (c₀ := 1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨L, hL, ae_eventually fun n => T hm hh ht n⟩
  choose L hL h2 using h1
  filter_upwards [ae_all_iff.2 h2] with ω hω R c C hc
  obtain ⟨m₁, k₁⟩ := exists_nat_ge (max R C)
  obtain ⟨m₂, k₂⟩ := exists_nat_one_div_lt hc
  set m := max m₁ m₂
  have hR : R ≤ m := (le_max_left _ _).trans (k₁.trans (Nat.cast_le.2 (le_max_left _ _)))
  have hC : C ≤ m := (le_max_right _ _).trans (k₁.trans (Nat.cast_le.2 (le_max_left _ _)))
  have hc' : 1 / ((m : ℝ) + 1) ≤ c := (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right m₁ m₂)).trans k₂.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  have hfin : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (ε : Scale) (x : Space j) (y : Space d), ‖x‖ ≤ R → ‖ι x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n → ε.1 ∈ Icc (c * (2 : ℝ)⁻¹ ^ n) (C * (2 : ℝ)⁻¹ ^ n) →
      |smoothed ρ ε (h ω) x - H n y ω| ≤ B := fun n => exists_bound ι ρ (h ω) ((hm.bands n).continuous ω) R _ (by positivity)
  choose B hB0 hB using hfin
  set X := W ((hL2 θ).toLp _) ω
  have hS : 0 ≤ ∑ n ∈ Finset.range N, B n := Finset.sum_nonneg fun n _ => hB0 n
  refine ⟨L m + |X| + ∑ n ∈ Finset.range N, B n, by have := hL m; positivity, fun n ε x y hx hy hε => ?_⟩
  have hs1 : (1 : ℝ) ≤ √(n + 1) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hr : (0 : ℝ) < 2⁻¹ ^ n := by positivity
  rcases lt_or_ge n N with hn | hn
  · have e1 : B n ≤ ∑ n ∈ Finset.range N, B n := Finset.single_le_sum (fun n _ => hB0 n) (Finset.mem_range.2 hn)
    have e2 : 0 ≤ L m + |X| := add_nonneg (hL m).le (abs_nonneg X)
    calc _ ≤ B n := hB n ε x y hx hy hε
      _ ≤ (L m + |X| + ∑ n ∈ Finset.range N, B n) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (by linarith)
  · have e1 := hN n hn
    simp only [not_exists, not_and, not_lt] at e1
    have e2 := e1 x (StrongConfluence.Gbd.mem_cbox_of_norm_le (hx.trans hR)) ε.1 ⟨(mul_le_mul_of_nonneg_right hc' hr.le).trans hε.1, hε.2.trans (mul_le_mul_of_nonneg_right hC hr.le)⟩ y
      (hy.trans (mul_le_mul_of_nonneg_right hC hr.le))
    rw [Me.smoothed_eq]
    have e3 : |h ω (sc (Me.refl ρ) ε.1 x) - H n y ω| ≤ L m * √(n + 1) + |X| := by
      have := abs_sub (h ω (sc (Me.refl ρ) ε.1 x) + X - H n y ω) X
      rw [show h ω (sc (Me.refl ρ) ε.1 x) + X - H n y ω - X = h ω (sc (Me.refl ρ) ε.1 x) - H n y ω by ring] at this
      linarith
    have e4 : |X| ≤ |X| * √(n + 1) := le_mul_of_one_le_right (abs_nonneg X) hs1
    have e5 : 0 ≤ (∑ n ∈ Finset.range N, B n) * √((n : ℝ) + 1) := by positivity
    calc _ ≤ _ := e3
      _ ≤ _ := by rw [add_mul, add_mul]; linarith

/-- **(2.5), the stronger form**, on probability spaces in every universe. -/
theorem exists_field_band (hK : IsBandKernel K) (hj : 1 ≤ j) (ι : Space j →ᵃⁱ[ℝ] Space d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}
    (hm : RT1.Model K P W H) : ∃ h : Ω → Distribution j, IsLogField h P ∧ ∀ ρ : SmoothDensity j, ∀ᵐ ω ∂P, BandClose ι ρ (h ω) fun n x => H n x ω := by
  have : NeZero j := ⟨by omega⟩
  obtain ⟨h, hh, ht⟩ := Ne.exists_traceField hK ι hj hm.noise
  exact ⟨h, hh, fun ρ => ae_bandClose hK hj ι (Ne.memLp_traceFun_test hK ι) (HigherDimLQGMetric.theta j) hm hh ht ρ⟩

/-- **F9b.** -/
theorem main_F9b : RT1.StF9b := by
  intro d j K ι hK hj Ω _ P W H hm
  obtain ⟨h, hh, H1⟩ := exists_field_band hK hj ι hm
  refine ⟨h, hh, fun ρ => (H1 ρ).mono fun ω hω R => ?_⟩
  obtain ⟨B, hB0, hB⟩ := hω R 2⁻¹ 1 (by norm_num)
  refine ⟨B * 2, fun n hn ε h1 h2 x hx => (hB n ε x (ι x) hx (by rw [sub_self, norm_zero]; positivity) ⟨by rwa [← pow_succ'], by rwa [one_mul]⟩).trans ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h3 : √((n : ℝ) + 1) ≤ 2 * √n := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hB0

theorem tendsto_sqrt_div (B : ℝ) : Tendsto (fun n : ℕ => B * √((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => |B| * 2 * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (|B| * 2)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h3 : √((n : ℝ) + 1) ≤ 2 * √n := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hn0, div_le_iff₀ hn0]
  have h4 : (√(n : ℝ))⁻¹ * n = √n := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  rw [mul_assoc, h4, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg B)

/-- **H11 for every kernel of Section 2**, `d ≥ 1`. -/
theorem band_H11 (hd : 1 ≤ d) (hK : IsBandKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ}
    (hH : IsBandSequence P W K H) : ∃ h : Ω → Distribution d, IsLogField h P ∧ ∀ ρ : SmoothDensity d, ∀ᵐ ω ∂P, ∀ r C : ℝ, ∃ e : ℕ → ℝ,
      Tendsto (fun n => e n / n) atTop (𝓝 0) ∧ ∀ (n : ℕ) (ε : Scale) (x y : Space d), ‖x‖ ≤ r → ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n → ε.1 ∈ Icc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) →
        |smoothed ρ ε (h ω) x - H n y ω| ≤ e n := by
  obtain ⟨h, hh, H1⟩ := exists_field_band hK hd AffineIsometry.id ⟨hW, hH⟩
  refine ⟨h, hh, fun ρ => (H1 ρ).mono fun ω hω r C => ?_⟩
  obtain ⟨B, -, hB⟩ := hω r 2⁻¹ (max C 1) (by norm_num)
  refine ⟨fun n => B * √(n + 1), tendsto_sqrt_div B, fun n ε x y hx hy hε => hB n ε x y hx ?_ ⟨by rw [← pow_succ']; exact hε.1, hε.2.trans ?_⟩⟩
  · exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)

end ThickPoints.Nf
