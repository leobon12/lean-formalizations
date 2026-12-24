import ThickPoints.SkelRT6
import ThickPoints.LfLength
import ThickPoints.LfOrder
import ThickPoints.LgMain
import ThickPoints.LiMain

/-!
# Steps L8a, L8b: the part without probability

* `tendsto_passageHeight`: from the crossing distance of the shell `(0; 1, 2)` to `A_n^ξ / t_n`.
* `annularHeight_near`: if `A_n^ξ / t_n → -q` and the oscillation at distance `√d r_n` is `o(n)`, then `A_n / t_n` is in the end in `[-q - η, -q + d/ξ + η]`.
* `smallOsc_of_sqrt`: an oscillation `C √((n+1) log(n+2))` is `o(n)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist acrossDist_pos)
open scoped unitInterval ENNReal

namespace ThickPoints.Of

variable {d : ℕ}

/-- The oscillation at distance `√d 2^{-n}` in `Q_2` is `o(n)`. -/
def SmallOsc (f : ℕ → Space d → ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ cube (d := d) 2, ∀ w ∈ cube (d := d) 2, ‖z - w‖ ≤ √d * (2 : ℝ)⁻¹ ^ n → |f n z - f n w| ≤ δ * n

theorem bandTime_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bandTime n :=
  mul_pos (Nat.cast_pos.2 hn) (Real.log_pos one_lt_two)

theorem passageHeight_crossings (hd : 0 < d) {ξ : ℝ} {f : Space d → ℝ} (hf : Continuous f) (n : ℕ) :
    passageHeight ξ n f (crossings d) = -ξ⁻¹ * (bandTime n + Real.log (acrossDist ξ (fun z => -f z) 0 2 1)) := by
  have h0 : 0 < acrossDist ξ (fun z => -f z) 0 2 1 := acrossDist_pos hd hf.neg zero_le_one one_lt_two
  rw [passageHeight, Li.passageDist_crossings hd hf ξ, ENNReal.toReal_ofReal h0.le, Real.log_mul (by positivity) h0.ne', Real.log_pow, bandTime]

theorem tendsto_passageHeight (hd : 0 < d) {ξ q : ℝ} (hξ : 0 < ξ) {f : ℕ → Space d → ℝ} (hf : ∀ n, Continuous (f n))
    (h : Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun z => -f n z) 0 2 1) / bandTime n) atTop (𝓝 (ξ * q - 1))) :
    Tendsto (fun n : ℕ => passageHeight ξ n (f n) (crossings d) / bandTime n) atTop (𝓝 (-q)) := by
  have h1 := (h.const_add 1).const_mul (-ξ⁻¹)
  have e : -ξ⁻¹ * (1 + (ξ * q - 1)) = -q := by field_simp; ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := (bandTime_pos hn).ne'
  rw [passageHeight_crossings hd (hf n)]
  field_simp

theorem annularHeight_near (hd : 0 < d) {ξ q : ℝ} (hξ : 0 < ξ) {f : ℕ → Space d → ℝ} (hf : ∀ n, Continuous (f n)) (ho : SmallOsc f)
    (h : Tendsto (fun n : ℕ => passageHeight ξ n (f n) (crossings d) / bandTime n) atTop (𝓝 (-q))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, -q - η ≤ annularHeight (f n) / bandTime n ∧ annularHeight (f n) / bandTime n ≤ -q + d / ξ + η := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : 0 < η / 3 := by positivity
  have hc : ∀ᶠ n : ℕ in atTop, ξ⁻¹ * Real.log (√d * 4 ^ d) / bandTime n < η / 3 := (Lf.tendsto_bandTime.const_div_atTop _).eventually_lt_const h3
  filter_upwards [ho (η / 3 * Real.log 2) (by positivity), hc, h.eventually_lt_const (show -q < -q + η / 3 by linarith), h.eventually_const_lt (show -q - η / 3 < -q by linarith),
    eventually_ge_atTop 1] with n h1 h2 h4 h5 hn
  have ht := bandTime_pos hn
  have e : η / 3 * Real.log 2 * n = η / 3 * bandTime n := by rw [bandTime]; ring
  rw [e] at h1
  have hd1 : (1 : ℝ) ≤ √d := by rw [Real.one_le_sqrt]; exact_mod_cast hd
  have a1 := Lf.passageHeight_le hd hξ (hf n) hn (o := η / 3 * bandTime n) fun z hz w hw hzw =>
    h1 z hz w hw (hzw.trans (le_mul_of_one_le_left (by positivity) hd1))
  have a2 := Lg.stL7bHeight hd hξ (f n) (hf n) n _ h1
  rw [div_lt_iff₀ ht] at h2 h4
  rw [lt_div_iff₀ ht] at h5
  constructor
  · rw [le_div_iff₀ ht]; nlinarith
  · rw [div_le_iff₀ ht]; nlinarith

/-- Two limits: the bounds of L8b from an exact slope. -/
theorem slope_bounds (hd : 0 < d) {ξ q a : ℝ} (hξ : 0 < ξ) {f : ℕ → Space d → ℝ} (hf : ∀ n, Continuous (f n)) (ho : SmallOsc f)
    (h : Tendsto (fun n : ℕ => passageHeight ξ n (f n) (crossings d) / bandTime n) atTop (𝓝 (-q)))
    (ha : Tendsto (fun n : ℕ => annularHeight (f n) / bandTime n) atTop (𝓝 a)) : a - d / ξ ≤ -q ∧ -q ≤ a := by
  constructor
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have := le_of_tendsto ha ((annularHeight_near hd hξ hf ho h hη).mono fun n hn => hn.2)
    linarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have := ge_of_tendsto ha ((annularHeight_near hd hξ hf ho h hη).mono fun n hn => hn.1)
    linarith

theorem eventually_sqrt_le (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, C * √((n + 1) * Real.log (n + 2)) ≤ δ * n := by
  let c := δ / (3 * (|C| + 1))
  have hc : 0 < c := by positivity
  have h1 := (Real.isLittleO_log_id_atTop.def (by positivity : 0 < c ^ 2))
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1, eventually_ge_atTop 1] with n hn h0
  have h0' : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have hl : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hl, id, Real.norm_of_nonneg (by linarith)] at hn
  have h3 : √((n + 1) * Real.log (n + 2)) ≤ c * (n + 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ((n : ℝ) + 1) * Real.log (n + 2) ≤ (n + 2) * (c ^ 2 * (n + 2)) := by gcongr; norm_num
      _ = _ := by ring
  calc C * √((n + 1) * Real.log (n + 2)) ≤ (|C| + 1) * (c * (3 * n)) := by
        refine mul_le_mul (by linarith [le_abs_self C]) (h3.trans ?_) (Real.sqrt_nonneg _) (by positivity)
        gcongr; linarith
    _ = δ * n := by simp only [c]; field_simp

/-- The almost sure form of Lemma 2.1 gives `SmallOsc`. -/
theorem smallOsc_of_sqrt {f : ℕ → Space d → ℝ}
    (h : ∀ R κ : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (x : Space d), ‖x‖ ≤ R → ∀ y, ‖x - y‖ ≤ ((n : ℝ) + 2) ^ κ * (2 : ℝ)⁻¹ ^ n → |f n x - f n y| ≤ C * √((n + 1) * Real.log (n + 2))) :
    SmallOsc f := by
  intro δ hδ
  obtain ⟨B, hB⟩ := (ST.isCompact_cube (d := d) 2).isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge B
  obtain ⟨κ, hκ⟩ := pow_unbounded_of_one_lt (√d) (one_lt_two (α := ℝ))
  obtain ⟨C, hC⟩ := h R κ
  filter_upwards [eventually_sqrt_le C hδ] with n hn z hz w _ hzw
  refine (hC n z ((hB z hz).trans hR) w (hzw.trans ?_)).trans hn
  gcongr
  refine hκ.le.trans ?_
  gcongr
  linarith [n.cast_nonneg (α := ℝ)]

end ThickPoints.Of
