import ThickPoints.SkelRT4
import AlmostSureLFPP.Fat0Core

/-! The steps P8 and P9: from the bands to the field, and between two densities.

P8: the block of `ε` is `level ε = ⌊log₂(1/ε)⌋`; it maps the filter `ε ↓ 0` onto `n → ∞` (`map_level`), and the two quotients differ by at most `gap e C n → 0`
(`quotient_close`), uniformly in the point. The core `liminf_eq` speaks only of the points of the family, which may have indices in any universe.
P9: `AlmostSureLFPP.Fat0.ae_of_map_eq`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pi

variable {d : ℕ}

/-! ### The blocks -/

/-- The number `n` of the block `2^{-(n+1)} < ε ≤ 2^{-n}` (for `ε ≤ 1`). -/
def level (ε : Scale) : ℕ := ⌊Real.logb 2 (1 / ε.1)⌋₊

/-- The scale `2^{-n}`. -/
def dyadic (n : ℕ) : Scale := ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩

theorem level_dyadic (n : ℕ) : level (dyadic n) = n := by
  have : Real.logb 2 (1 / (dyadic n).1) = n := by
    rw [show 1 / (dyadic n).1 = (2 : ℝ) ^ n by simp [dyadic], Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [level, this, Nat.floor_natCast]

theorem tendsto_dyadic : Tendsto dyadic atTop smallScales := by
  refine tendsto_comap_iff.2 ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem eventually_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ ε : Scale in smallScales, ε.1 < r :=
  tendsto_comap.eventually (gt_mem_nhds hr)

theorem tendsto_level : Tendsto level smallScales atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_lt (dyadic n).2] with ε hε
  refine Nat.le_floor ?_
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by have := ε.2; positivity), Real.rpow_natCast, le_div_iff₀ ε.2]
  have : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ n * ε.1 ≤ 2 ^ n * (2 : ℝ)⁻¹ ^ n := by gcongr; exact hε.le
    _ = 1 := this

theorem map_level : map level smallScales = atTop := by
  refine le_antisymm tendsto_level fun s hs => ?_
  filter_upwards [tendsto_dyadic.eventually hs] with n hn
  have : level (dyadic n) ∈ s := hn
  rwa [level_dyadic] at this

instance : NeBot smallScales := by
  have : (map level smallScales).NeBot := by rw [map_level]; infer_instance
  exact this.of_map

/-- The logarithm of `1/ε` in its block. -/
theorem level_log {ε : Scale} (hε : ε.1 < 1) :
    level ε * Real.log 2 ≤ Real.log (1 / ε.1) ∧ Real.log (1 / ε.1) ≤ (level ε + 1) * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ Real.logb 2 (1 / ε.1) := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ ε.2]; linarith)
  have e : Real.log (1 / ε.1) = Real.logb 2 (1 / ε.1) * Real.log 2 := by rw [Real.logb, div_mul_cancel₀ _ h2.ne']
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (Nat.floor_le h0) h2.le, mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le h2.le⟩

theorem level_block {ε : Scale} (hε : ε.1 < 1) : (2 : ℝ)⁻¹ ^ (level ε + 1) ≤ ε.1 ∧ ε.1 ≤ (2 : ℝ)⁻¹ ^ level ε := by
  obtain ⟨h1, h2⟩ := level_log hε
  have e : ∀ n : ℕ, Real.log ((2 : ℝ)⁻¹ ^ n) = -(n * Real.log 2) := fun n => by rw [Real.log_pow, Real.log_inv]; ring
  rw [one_div, Real.log_inv] at h1 h2
  constructor
  · rw [← Real.log_le_log_iff (by positivity) ε.2, e]; push_cast; linarith
  · rw [← Real.log_le_log_iff ε.2 (by positivity), e]; linarith

/-! ### The two quotients -/

/-- The distance of the two quotients on the block `n`. -/
def gap (e : ℕ → ℝ) (C : ℝ) (n : ℕ) : ℝ := |e n / n| / Real.log 2 + |C| / Real.log 2 * ((n + 1) / n * (1 / n))

theorem tendsto_gap {e : ℕ → ℝ} (he : RT4.Small e) (C : ℝ) : Tendsto (gap e C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => |e n / n| / Real.log 2) atTop (𝓝 0) := by simpa using he.abs.div_const (Real.log 2)
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / n) atTop (𝓝 1) := by simpa using h2.const_add 1
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have := h1.add ((h3.mul h2).const_mul (|C| / Real.log 2))
  rw [mul_zero, mul_zero, add_zero] at this
  exact this

theorem quotient_close {n : ℕ} (hn : 1 ≤ n) {A B L C : ℝ} {e : ℕ → ℝ} (hAB : |A - B| ≤ e n) (hB : |B| ≤ C * (n + 1))
    (h1 : n * Real.log 2 ≤ L) (h2 : L ≤ (n + 1) * Real.log 2) : |A / L - B / (n * Real.log 2)| ≤ gap e C n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < n * Real.log 2 := by positivity
  have hL : 0 < L := ht.trans_le h1
  have e1 : A / L - B / (n * Real.log 2) = (A - B) / L - B * ((L - n * Real.log 2) / (n * Real.log 2 * L)) := by field_simp; ring
  have i1 : |(A - B) / L| ≤ |e n / n| / Real.log 2 := by
    rw [abs_div, abs_of_pos hL, abs_div, abs_of_pos hn', div_div]
    exact div_le_div₀ (abs_nonneg _) (hAB.trans (le_abs_self _)) ht h1
  have i2 : |(L - n * Real.log 2) / (n * Real.log 2 * L)| ≤ Real.log 2 / (n * Real.log 2 * (n * Real.log 2)) := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    exact div_le_div₀ hl.le (by linarith) (by positivity) (by gcongr)
  have i3 : |B * ((L - n * Real.log 2) / (n * Real.log 2 * L))| ≤ |C| / Real.log 2 * ((n + 1) / n * (1 / n)) := by
    rw [abs_mul]
    calc _ ≤ |C| * (n + 1) * (Real.log 2 / (n * Real.log 2 * (n * Real.log 2))) :=
          mul_le_mul (hB.trans (by gcongr; exact le_abs_self C)) i2 (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  rw [e1]
  exact (abs_sub _ _).trans (add_le_add i1 i3)

/-! ### Lower limits -/

/-- A comparison of lower limits with an arbitrarily small real error. -/
theorem liminf_le_of_close {α : Type*} {l : Filter α} {u v : α → EReal} (h : ∀ η : ℝ, 0 < η → ∀ᶠ x in l, u x ≤ v x + η) : liminf u l ≤ liminf v l := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c₁, h1, h1'⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨c₂, h2, h2'⟩ := EReal.lt_iff_exists_real_btwn.1 h1'
  have h12 : c₁ < c₂ := EReal.coe_lt_coe_iff.1 h2
  refine h1.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [h (c₂ - c₁) (by linarith), eventually_lt_of_lt_liminf h2'] with x hx hx'
  by_contra hv
  have : v x + ((c₂ - c₁ : ℝ) : EReal) ≤ (c₁ : EReal) + ((c₂ - c₁ : ℝ) : EReal) := add_le_add (not_le.1 hv).le le_rfl
  rw [← EReal.coe_add, add_sub_cancel] at this
  exact absurd (hx'.trans_le (hx.trans this)) (lt_irrefl _)

theorem iInf_le_of_close {ι : Sort*} {F G : ι → ℝ} {η : ℝ} (h : ∀ i, |F i - G i| ≤ η) : (⨅ i, (F i : EReal)) ≤ (⨅ i, (G i : EReal)) + η := by
  refine EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)) |>.1 (le_iInf fun i => ?_)
  refine EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)) |>.2 ((iInf_le _ i).trans ?_)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [(abs_le.1 (h i)).2]

/-! ### P8 -/

/-- **P8, strong form**: only the points of the family are used; the index set may be empty and lie in any universe. -/
theorem liminf_eq {X : Type*} {H : ℕ → X → ℝ} {f : Scale → X → ℝ} {ι : Sort*} (P : ι → X) {e : ℕ → ℝ} (he : RT4.Small e) {n₀ : ℕ} {C : ℝ}
    (hf : ∀ n ≥ n₀, ∀ ε : Scale, (2 : ℝ)⁻¹ ^ (n + 1) ≤ ε.1 → ε.1 ≤ (2 : ℝ)⁻¹ ^ n → ∀ i, |f ε (P i) - H n (P i)| ≤ e n)
    (hH : ∀ n ≥ n₀, ∀ i, |H n (P i)| ≤ C * (n + 1)) :
    liminf (fun ε : Scale => ⨅ i, ((f ε (P i) / Real.log (1 / ε.1) : ℝ) : EReal)) smallScales =
      liminf (fun n : ℕ => ⨅ i, ((H n (P i) / (n * Real.log 2) : ℝ) : EReal)) atTop := by
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ ε : Scale in smallScales,
      ∀ i, |f ε (P i) / Real.log (1 / ε.1) - H (level ε) (P i) / (level ε * Real.log 2)| ≤ η := by
    intro η hη
    filter_upwards [eventually_lt one_pos, tendsto_level.eventually (eventually_ge_atTop (max 1 n₀)),
      tendsto_level.eventually ((tendsto_gap he C).eventually (gt_mem_nhds hη))] with ε h1 h2 h3 i
    have hb := level_block h1
    have hl := level_log h1
    have hn := (le_max_right 1 n₀).trans h2
    exact (quotient_close ((le_max_left 1 n₀).trans h2) (hf _ hn ε hb.1 hb.2 i) (hH _ hn i) hl.1 hl.2).trans h3.le
  rw [← map_level]
  change _ = liminf ((fun n : ℕ => ⨅ i, ((H n (P i) / (n * Real.log 2) : ℝ) : EReal)) ∘ level) smallScales
  refine le_antisymm (liminf_le_of_close fun η hη => ?_) (liminf_le_of_close fun η hη => ?_)
  · filter_upwards [key η hη] with ε hε using iInf_le_of_close hε
  · filter_upwards [key η hη] with ε hε using iInf_le_of_close fun i => by rw [abs_sub_comm]; exact hε i

theorem main_P8 : RT4.StP8 := by
  intro d H f hf hH ι _ P ⟨R, hR⟩
  obtain ⟨e, he, n₀, h1⟩ := hf R
  obtain ⟨C, hC⟩ := hH R
  exact liminf_eq P he (fun n hn ε h2 h3 i => h1 n hn ε h2 h3 _ (hR i)) (fun n _ i => hC n _ (hR i))

/-! ### P8 in the words of the paper -/

/-- The hypothesis of P8 between the field and the bands, up to an additive constant `c` (the pinning of the field). -/
def Close (ρ : SmoothDensity d) (h : Distribution d) (H : ℕ → Space d → ℝ) (c : ℝ) : Prop :=
  ∀ R : ℝ, ∃ e, RT4.Small e ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : Scale, (2 : ℝ)⁻¹ ^ (n + 1) ≤ ε.1 → ε.1 ≤ (2 : ℝ)⁻¹ ^ n → ∀ x, ‖x‖ ≤ R →
    |smoothed ρ ε h x - c - H n x| ≤ e n

theorem Close.zero {ρ : SmoothDensity d} {h : Distribution d} {H : ℕ → Space d → ℝ} {c : ℝ} (hc : Close ρ h H c) : Close ρ h H 0 := by
  intro R
  obtain ⟨e, he, n₀, h1⟩ := hc R
  refine ⟨fun n => e n + |c|, ?_, n₀, fun n hn ε h2 h3 x hx => ?_⟩
  · have := he.add (tendsto_const_div_atTop_nhds_zero_nat |c|)
    simp only [add_zero] at this
    exact this.congr fun n => (add_div _ _ _).symm
  · have h4 := abs_le.1 (h1 n hn ε h2 h3 x hx)
    exact abs_le.2 ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩

variable {ρ : SmoothDensity d} {h : Distribution d} {H : ℕ → Space d → ℝ} {c : ℝ}

/-- `ℓ(x)` is the lower slope of the bands. -/
theorem slope_eq_lowSlope (hc : Close ρ h H c) (hH : ∀ R : ℝ, ∃ C : ℝ, ∀ n x, ‖x‖ ≤ R → |H n x| ≤ C * (n + 1)) (x : Space d) :
    slope ρ h x = RT4.lowSlope H x := by
  have := main_P8 H (fun ε => smoothed ρ ε h) (by simpa only [Close, sub_zero] using hc.zero) hH (fun _ : Unit => x) ⟨‖x‖, fun _ => le_rfl⟩
  simp only [iInf_const] at this
  exact this

/-- The uniform lower slope along a curve is the one of the bands. -/
theorem curveSlope_eq_lowCurveSlope (hc : Close ρ h H c) (hH : ∀ R : ℝ, ∃ C : ℝ, ∀ n x, ‖x‖ ≤ R → |H n x| ≤ C * (n + 1)) (P : Curve d) :
    curveSlope ρ h P = RT4.lowCurveSlope H P := by
  obtain ⟨R, hR⟩ := (isCompact_range P.continuous).isBounded.exists_norm_le
  exact main_P8 H (fun ε => smoothed ρ ε h) (by simpa only [Close, sub_zero] using hc.zero) hH P ⟨R, fun t => hR _ (mem_range_self t)⟩

/-- `T_α` in terms of the bands. -/
theorem mem_thick_iff (hc : Close ρ h H c) (hH : ∀ R : ℝ, ∃ C : ℝ, ∀ n x, ‖x‖ ≤ R → |H n x| ≤ C * (n + 1)) (α : ℝ) (x : Space d) :
    x ∈ thick ρ h α ↔ (α : EReal) ≤ RT4.lowSlope H x := by
  rw [← slope_eq_lowSlope hc hH]; rfl

/-! ### P9 -/

/-- **P9, strong form**: finite measures, any universes, `X₁` only almost everywhere measurable, and `S` with a measurable diagonal. -/
theorem ae_transfer {Ω₁ Ω₂ S : Type*} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S] [MeasurableEq S]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {P₂ : Measure Ω₂} {X₁ : Ω₁ → S} {X₂ : Ω₂ → S} (h₁ : AEMeasurable X₁ P₁) (h₂ : AEMeasurable X₂ P₂)
    (e : P₂.map X₂ = P₁.map X₁) {q : S → Prop} (hq : ∀ᵐ ω ∂P₁, q (X₁ ω)) : ∀ᵐ ω ∂P₂, q (X₂ ω) :=
  AlmostSureLFPP.Fat0.ae_of_map_eq h₁ h₂ e hq

theorem main_P9 : RT4.StP9 := by
  intro Ω₁ Ω₂ S _ _ _ _ _ P₁ _ P₂ X₁ X₂ h₁ h₂ e q hq
  exact ae_transfer h₁.aemeasurable h₂ e hq

end ThickPoints.Pi
