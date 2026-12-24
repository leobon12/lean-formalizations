import ThickPoints.LfLength
import ThickPoints.LgMain
import ThickPoints.LiMain
import HigherDimLQGMetric.DGZ.FunctionalsLaw

/-!
# The slope from path lengths: the deterministic part (steps S1, S2)

`A_n = annularHeight (G n)`, `t_n = bandTime n`, `A_n^ξ = passageHeight ξ n (G n) (crossings d)`. If the oscillation of `G n` at distance `√d r_n` in `Q_2` is `o(n)`, then L7a and L7b give
`A_n^ξ - o(n) ≤ A_n ≤ A_n^ξ + (d/ξ) t_n + o(n)`. So limits `-q` of `A_n^ξ / t_n` for a sequence `ξ → ∞` determine the limit of `A_n / t_n`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist)
open scoped unitInterval ENNReal

namespace ThickPoints.Nh

variable {d : ℕ}

/-- The oscillation of `G n` at distance `√d r_n` in `Q_2` is `o(n)`. -/
def SmallOsc (G : ℕ → Space d → ℝ) : Prop :=
  ∃ o : ℕ → ℝ, Tendsto (fun n => o n / bandTime n) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ cube (d := d) 2, ∀ w ∈ cube (d := d) 2, ‖z - w‖ ≤ √d * (2 : ℝ)⁻¹ ^ n → |G n z - G n w| ≤ o n

theorem bandTime_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bandTime n :=
  mul_pos (by exact_mod_cast hn) (Real.log_pos one_lt_two)

theorem tendsto_bandTime : Tendsto bandTime atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)

/-- `A_n / t_n` lies between `-q` and `-q + d/ξ`, up to `ε`. -/
theorem sandwich (hd : 1 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {G : ℕ → Space d → ℝ} (hG : ∀ n, Continuous (G n)) (ho : SmallOsc G)
    (hp : Tendsto (fun n : ℕ => passageHeight ξ n (G n) (crossings d) / bandTime n) atTop (𝓝 (-q))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -q - ε ≤ annularHeight (G n) / bandTime n ∧ annularHeight (G n) / bandTime n ≤ -q + d / ξ + ε := by
  obtain ⟨o, ho0, ho⟩ := ho
  have hc : Tendsto (fun n : ℕ => ξ⁻¹ * Real.log (√d * 4 ^ d) / bandTime n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_bandTime
  have e : 0 < ε / 3 := by positivity
  filter_upwards [ho, eventually_ge_atTop 1, Metric.tendsto_nhds.1 ho0 _ e, Metric.tendsto_nhds.1 hc _ e, Metric.tendsto_nhds.1 hp _ e] with n hn h1 h2 h3 h4
  have ht := bandTime_pos h1
  rw [Real.dist_eq, abs_lt] at h2 h3 h4
  have hd1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hlow := Lf.passageHeight_le hd hξ (hG n) h1 (o := o n) fun z hz w hw h => hn z hz w hw (h.trans (le_mul_of_one_le_left (by positivity) hd1))
  have hup := Lg.stL7bHeight hd hξ (G n) (hG n) n (o n) hn
  have hlow' := div_le_div_of_nonneg_right hlow ht.le
  have hup' := div_le_div_of_nonneg_right hup ht.le
  rw [add_div] at hlow'
  rw [sub_div, sub_div, sub_div, mul_div_cancel_right₀ _ ht.ne'] at hup'
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- If `A_n / t_n → a` and `A_n^ξ / t_n → -q`, then `a - d/ξ ≤ -q ≤ a`. -/
theorem bounds (hd : 1 ≤ d) {ξ q a : ℝ} (hξ : 0 < ξ) {G : ℕ → Space d → ℝ} (hG : ∀ n, Continuous (G n)) (ho : SmallOsc G)
    (hp : Tendsto (fun n : ℕ => passageHeight ξ n (G n) (crossings d) / bandTime n) atTop (𝓝 (-q)))
    (ha : Tendsto (fun n : ℕ => annularHeight (G n) / bandTime n) atTop (𝓝 a)) : a - d / ξ ≤ -q ∧ -q ≤ a := by
  constructor
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    linarith [le_of_tendsto ha ((sandwich hd hξ hG ho hp hε).mono fun _ h => h.2)]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    linarith [ge_of_tendsto ha ((sandwich hd hξ hG ho hp hε).mono fun _ h => h.1)]

/-- The numbers `-q` for two values of `ξ` are close: `-q' ≤ -q + d/ξ`. -/
theorem charge_le (hd : 1 ≤ d) {ξ ξ' q q' : ℝ} (hξ : 0 < ξ) (hξ' : 0 < ξ') {G : ℕ → Space d → ℝ} (hG : ∀ n, Continuous (G n)) (ho : SmallOsc G)
    (hp : Tendsto (fun n : ℕ => passageHeight ξ n (G n) (crossings d) / bandTime n) atTop (𝓝 (-q)))
    (hp' : Tendsto (fun n : ℕ => passageHeight ξ' n (G n) (crossings d) / bandTime n) atTop (𝓝 (-q'))) : -q' ≤ -q + d / ξ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, h1, h2⟩ := ((sandwich hd hξ hG ho hp (half_pos hε)).and (sandwich hd hξ' hG ho hp' (half_pos hε))).exists
  linarith [h1.2, h2.1]

/-- The limit of `A_n / t_n` from the limits of `A_n^ξ / t_n` for a sequence `ξ → ∞`. -/
theorem tendsto_of_charges (hd : 1 ≤ d) {a : ℝ} {ξ q : ℕ → ℝ} (hξ : ∀ k, 0 < ξ k) (hξ' : Tendsto ξ atTop atTop) (haq : ∀ k, a - d / ξ k ≤ -q k ∧ -q k ≤ a)
    {G : ℕ → Space d → ℝ} (hG : ∀ n, Continuous (G n)) (ho : SmallOsc G)
    (hp : ∀ k, Tendsto (fun n : ℕ => passageHeight (ξ k) n (G n) (crossings d) / bandTime n) atTop (𝓝 (-q k))) :
    Tendsto (fun n : ℕ => annularHeight (G n) / bandTime n) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 (tendsto_const_nhds.div_atTop hξ' : Tendsto (fun k => (d : ℝ) / ξ k) atTop (𝓝 0)) (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq, abs_lt] at hk
  filter_upwards [sandwich hd (hξ k) hG ho (hp k) (show 0 < ε / 4 by positivity)] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2, (haq k).1, (haq k).2, hk.1, hk.2]

/-- The exponent of the shell `(c; r, 2r)` of `f_n` is the one of the standard annulus for `z ↦ f_n(c + r z)`. -/
theorem tendsto_passageHeight_shell (hd : 1 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {f : ℕ → Space d → ℝ} (hf : ∀ n, Continuous (f n)) (c : Space d) {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => Real.log (acrossDist ξ (fun x => -f n x) c (2 * r) r) / bandTime n) atTop (𝓝 (ξ * q - 1))) :
    Tendsto (fun n : ℕ => passageHeight ξ n (fun x => f n (c + r • x)) (crossings d) / bandTime n) atTop (𝓝 (-q)) := by
  have hc : Tendsto (fun n : ℕ => Real.log r / bandTime n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_bandTime
  have h1 := ((h.sub hc).const_add 1).const_mul (-ξ⁻¹)
  have h2 : -ξ⁻¹ * (1 + (ξ * q - 1 - 0)) = -q := by field_simp; ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ht := bandTime_pos hn
  have hg : Continuous fun x : Space d => f n (c + r • x) := (hf n).comp (by fun_prop)
  obtain ⟨hpos, -⟩ := ST2.passageDist_crossings_pos_lt_top hd hg ξ
  rw [Li.passageDist_crossings hd hg ξ, ENNReal.ofReal_pos] at hpos
  have hs := HigherDimLQGMetric.DGZ.acrossDist_smul_add (ξ := ξ) (φ := fun x : Space d => -f n x) (x₀ := c) hr 0 2 1
  rw [smul_zero, add_zero, mul_one, mul_comm r 2] at hs
  rw [passageHeight, Li.passageDist_crossings hd hg ξ, ENNReal.toReal_ofReal hpos.le, hs, Real.log_mul hr.ne' hpos.ne',
    Real.log_mul (by positivity) hpos.ne', Real.log_pow, show (n : ℝ) * Real.log 2 = bandTime n from rfl]
  field_simp
  ring

/-- `√((n+1) log(n+2)) = o(n)`. -/
theorem tendsto_err (C : ℝ) : Tendsto (fun n : ℕ => C * √((n + 1) * Real.log (n + 2)) / bandTime n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => √(Real.log ((n : ℝ) + 2) / (n + 2))) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h1).sqrt
  have h3 := (h2.const_mul (3 * |C| / Real.log 2))
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_pos one_lt_two
  have hL : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h4 : √(((n : ℝ) + 1) * Real.log (n + 2)) ≤ (n + 2) * √(Real.log ((n : ℝ) + 2) / (n + 2)) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ n + 2 by linarith), ← Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    rw [show ((n : ℝ) + 2) ^ 2 * (Real.log (n + 2) / (n + 2)) = (n + 2) * Real.log (n + 2) by field_simp]
    gcongr; norm_num
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (bandTime_pos hn), div_le_iff₀ (bandTime_pos hn)]
  calc |C| * √(((n : ℝ) + 1) * Real.log (n + 2)) ≤ |C| * ((n + 2) * √(Real.log ((n : ℝ) + 2) / (n + 2))) := by gcongr
    _ ≤ |C| * ((3 * n) * √(Real.log ((n : ℝ) + 2) / (n + 2))) := by gcongr; linarith
    _ = _ := by unfold bandTime; field_simp

/-- The bound of F8 (iv) on one outcome gives the small oscillation of `x ↦ f_n(c + r x)`. -/
theorem smallOsc_of_modulus {f : ℕ → Space d → ℝ}
    (hf : ∀ R κ : ℕ, ∃ C : ℝ, ∀ (n : ℕ) (x : Space d), ‖x‖ ≤ R → ∀ y, ‖x - y‖ ≤ ((n : ℝ) + 2) ^ κ * (2 : ℝ)⁻¹ ^ n → |f n x - f n y| ≤ C * √((n + 1) * Real.log (n + 2)))
    (c : Space d) {r : ℝ} (hr : 0 ≤ r) : SmallOsc fun n x => f n (c + r • x) := by
  obtain ⟨B, hB⟩ := (ST.isCompact_cube (d := d) 2).isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge (‖c‖ + r * B)
  obtain ⟨C, hC⟩ := hf R 1
  refine ⟨_, tendsto_err C, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (r * √d)
  filter_upwards [eventually_ge_atTop N] with n hn z hz w _ hzw
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  refine hC n _ ?_ _ ?_
  · refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul, Real.norm_of_nonneg hr]
    gcongr
    exact hB z hz
  · rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr, pow_one]
    calc r * ‖z - w‖ ≤ r * (√d * (2 : ℝ)⁻¹ ^ n) := by gcongr
      _ = r * √d * (2 : ℝ)⁻¹ ^ n := by ring
      _ ≤ _ := by gcongr; linarith

end ThickPoints.Nh
