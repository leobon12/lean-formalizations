import ThickPoints.QpNet
import ThickPoints.NcFinal
import ThickPoints.NdMain
import ThickPoints.NhLimit

/-!
# Step M18: the flat path

If the trace of the bands on `{t = 0}` has crossings of slope `a'`, then the multiple `κ H_{0,T}`, `T = n log₂ lam`, `κ² = log S / log lam`, `S = 2^M₀`, has with probability at least `3/4` a chain of points of the net with height at least `a' n log S - o(n)`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Qp
open RT8 (pt)
open RT1 (errE)

theorem errE_mono : Monotone errE := fun i j h => by
  have h' : (i : ℝ) ≤ j := by exact_mod_cast h
  have : 0 ≤ Real.log ((i : ℝ) + 2) := Real.log_nonneg (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  unfold errE; gcongr

/-- `E_k = o(n)`, uniformly for `k ≤ D n`. -/
theorem errE_small (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ k ≤ D * n, errE k ≤ ε * n := by
  have h1 : Tendsto (fun n : ℕ => (D + 1) * n) atTop atTop := tendsto_id.const_mul_atTop' (Nat.succ_pos D)
  have h2 := ((Nh.tendsto_err 1).comp h1).eventually (gt_mem_nhds (show (0 : ℝ) < ε / (D + 1) by positivity))
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hn1 k hk
  have hj : 1 ≤ (D + 1) * n := Nat.mul_pos (Nat.succ_pos D) hn1
  have h3 : errE k ≤ errE ((D + 1) * n) := errE_mono (hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ D)))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Function.comp] at hn
  rw [div_lt_iff₀ (Nh.bandTime_pos hj), one_mul] at hn
  have hl : 0 ≤ Real.log ((((D + 1) * n : ℕ) : ℝ) + 2) := Real.log_nonneg (by linarith [(((D + 1) * n).cast_nonneg : (0 : ℝ) ≤ (((D + 1) * n : ℕ) : ℝ))])
  have h4 : errE ((D + 1) * n) ≤ √(((((D + 1) * n : ℕ) : ℝ) + 1) * Real.log ((((D + 1) * n : ℕ) : ℝ) + 2)) := by unfold errE; gcongr; linarith
  refine h3.trans (h4.trans (hn.le.trans ?_))
  have h5 : bandTime ((D + 1) * n) ≤ (D + 1) * n := by
    change (((D + 1) * n : ℕ) : ℝ) * Real.log 2 ≤ _
    have := Nc.log_two_le
    push_cast; nlinarith [mul_pos (show (0 : ℝ) < D + 1 by positivity) hn']
  calc ε / (D + 1) * bandTime ((D + 1) * n) ≤ ε / (D + 1) * ((D + 1) * n) := by gcongr
    _ = _ := by field_simp

/-- Events of probability `≤ C e^{-N}` are small. -/
theorem small_real (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : Set Ω),
    P B ≤ ENNReal.ofReal (C * Real.exp (-((1 : ℕ) * N))) → P.real B ≤ δ := by
  have h : Tendsto (fun N : ℕ => C * Real.exp (-((1 : ℕ) * N : ℝ))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    simpa [Function.comp_def] using this
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with N hN Ω _ P B hB
  exact ENNReal.toReal_le_of_le_ofReal hδ.le (hB.trans (ENNReal.ofReal_le_ofReal hN.le))

/-- The numbers: `s = log S`, `l = log lam`, `κ = √(s/l)`, `u = T' log 2`. -/
theorem numbers {s l n u a' ζ κ x e : ℝ} (hs : 0 < s) (hsl : s ≤ l) (hl : l ≤ 2 * s) (hn : 0 ≤ n) (ha : 0 ≤ a') (hζ : 0 ≤ ζ) (hκ : κ = √(s / l)) (hu : u ≤ n * l) (hu' : n * l - 1 ≤ u)
    (he : 0 ≤ e) (hx : (a' - ζ) * u - 1 - e ≤ x) : a' * (n * s) - 2 * ζ * (n * s) - (a' + 1 + e) ≤ κ * x := by
  have hl0 : 0 < l := hs.trans_le hsl
  have h1 : s / l ≤ 1 := (div_le_one hl0).2 hsl
  have hq : 0 ≤ s / l := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ]; exact Real.sqrt_le_one.2 h1
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ2 : s / l ≤ κ := by rw [hκ]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : s ≤ κ * l := by rwa [div_le_iff₀ hl0] at hκ2
  have h3 : n * s - 1 ≤ κ * u := by nlinarith [mul_le_mul_of_nonneg_left h2 hn, mul_le_mul_of_nonneg_left hu' hκ0]
  have h4 : κ * u ≤ 2 * (n * s) := by nlinarith [mul_le_mul_of_nonneg_left hu hκ0, mul_le_mul_of_nonneg_left hl hn, mul_nonneg hn hl0.le, mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hn hl0.le)]
  have h5 := mul_le_mul_of_nonneg_left hx hκ0
  have h6 := mul_le_mul_of_nonneg_left h3 ha
  have h7 := mul_le_mul_of_nonneg_left h4 hζ
  have h8 := mul_le_mul_of_nonneg_right hκ1 (show 0 ≤ 1 + e by linarith)
  nlinarith

/-- The number of net points per unit: `(4S)^n`, `S = 2^M₀`. -/
def mesh (M₀ n : ℕ) : ℕ := (2 ^ (M₀ + 2)) ^ n

theorem mesh_eq (M₀ n : ℕ) : (mesh M₀ n : ℝ) = 2 ^ (n * M₀) * 4 ^ n := by
  unfold mesh
  push_cast
  rw [pow_add, mul_pow, ← pow_mul, mul_comm M₀ n]; norm_num

theorem one_le_mesh (M₀ n : ℕ) : 1 ≤ mesh M₀ n := Nat.one_le_pow _ _ (by positivity)

variable {m : ℕ}

/-- **The flat path.** -/
theorem flat (hm : 1 ≤ m) {K : Space (m + 1) → ℝ} (hK : IsBandKernel K) {a' : ℝ} (ha : 0 ≤ a') (hT : RT8.TraceSlope m K a') {M₀ : ℕ} (hM₀ : 1 ≤ M₀) {lam : ℝ} (h1 : 2 ^ M₀ ≤ lam) (h2 : lam ≤ 2 * 2 ^ M₀)
    {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 < ε) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex (m + 1) → Ω → ℝ} {H : ℕ → Space (m + 1) → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᶠ n : ℕ in atTop, ∀ HT : Space (m + 1) → Ω → ℝ, IsBand P W K 0 (n * Real.logb 2 lam) HT →
      3 / 4 ≤ P.real {ω | IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ a' * (n * Real.log (2 ^ M₀)) - 2 * ζ * (n * Real.log (2 ^ M₀)) - ε * n ≤ √(Real.log (2 ^ M₀) / Real.log lam) * HT (pt v 0) ω}} := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := Nc.main_F8 K hK 2 1
  have hl2 := Real.log_pos one_lt_two
  have hS : (0 : ℝ) < 2 ^ M₀ := by positivity
  have hS2 : (2 : ℝ) ≤ 2 ^ M₀ := by calc (2 : ℝ) = 2 ^ 1 := by norm_num
                                       _ ≤ _ := pow_le_pow_right₀ one_le_two hM₀
  have hlam : 0 < lam := hS.trans_le h1
  set s := Real.log ((2 : ℝ) ^ M₀) with hs
  set l := Real.log lam with hl
  have hs2 : Real.log 2 ≤ s := Real.log_le_log two_pos hS2
  have hsl : s ≤ l := Real.log_le_log hS h1
  have hl' : l ≤ 2 * s := by
    have := Real.log_le_log hlam h2
    rw [Real.log_mul two_ne_zero hS.ne'] at this; linarith
  set b := Real.logb 2 lam with hb
  have hbl : b * Real.log 2 = l := by rw [hb, Real.logb, div_mul_cancel₀ _ hl2.ne']
  have hsM : s = M₀ * Real.log 2 := by rw [hs, Real.log_pow]
  have hb1 : 1 ≤ b := le_of_mul_le_mul_right (by rw [hbl, one_mul]; linarith) hl2
  have hbM : b ≤ M₀ + 1 := by
    refine le_of_mul_le_mul_right (?_ : b * Real.log 2 ≤ (M₀ + 1) * Real.log 2) hl2
    have := Real.log_le_log hlam h2
    rw [Real.log_mul two_ne_zero hS.ne'] at this
    rw [hbl, add_mul, ← hsM]; linarith
  let T : ℕ → ℕ := fun n => ⌊n * b⌋₊
  have hTn : ∀ n : ℕ, n ≤ T n := fun n => Nat.le_floor (le_mul_of_one_le_right n.cast_nonneg hb1)
  have hTt : Tendsto T atTop atTop := tendsto_atTop_mono hTn tendsto_id
  have e1 := (hT P W H hW hH ζ hζ).comp hTt
  have e2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp e1
  have e3 := e2.eventually (lt_mem_nhds (show (7 / 8 : ℝ) < ENNReal.toReal 1 by norm_num))
  have e4 := hTt.eventually (small_real C (show (0 : ℝ) < 1 / 16 by norm_num))
  have e5 := errE_small (M₀ + 1) (show 0 < ε / 2 / (3 * |C| + 1) by positivity)
  have e6 : ∀ᶠ n : ℕ in atTop, a' + 1 ≤ ε / 2 * n := (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε / 2 by positivity)).eventually_ge_atTop _
  filter_upwards [e3, e4, e5, e6, eventually_ge_atTop 2] with n e3 e4 e5 e6 hn2 HT hHT
  have hn0 : (0 : ℝ) ≤ n * b := by positivity
  have hT1 : (T n : ℝ) ≤ n * b := Nat.floor_le hn0
  have hT2 : n * b < T n + 1 := Nat.lt_floor_add_one _
  have hTD : T n ≤ (M₀ + 1) * n := by
    have h : (T n : ℝ) ≤ ((M₀ + 1) * n : ℕ) := by push_cast; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact_mod_cast h
  have hT3 : 2 ≤ T n := hn2.trans (hTn n)
  have hT3' : (2 : ℝ) ≤ T n := by exact_mod_cast hT3
  obtain ⟨G, hG⟩ := ST.exists_isBand hK hW (T n) (n * b)
  obtain ⟨c1, c2, -⟩ := hC P W H ⟨hW, hH⟩ (T n) (by omega)
  have c1' := e4 P _ c1
  have c2' := e4 P _ (c2 (T n) (n * b) G (by push_cast; linarith) hT1 (by push_cast; linarith) hG)
  have c3 := Nd.sum hK hW (T n).cast_nonneg hT1 (hH (T n)) hG hHT
  have c3' : P.real {ω | ¬ ∀ x, HT x ω = H (T n) x ω + G x ω} = 0 := by rw [measureReal_def, ae_iff.1 c3]; rfl
  set B1 := {ω | ∃ k ≤ T n, ∃ x ∈ cube ((T n : ℝ) ^ 2), ∃ y ∈ cube ((T n : ℝ) ^ 2), (∀ i, |x i - y i| ≤ (T n : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ k) ∧ C * errE (T n) < |H k x ω - H k y ω|} with hB1
  set B2 := {ω | ∃ x ∈ cube ((T n : ℝ) ^ 2), C * √(T n * (1 + n * b - T n)) < |G x ω|} with hB2
  set B3 := {ω | ¬ ∀ x, HT x ω = H (T n) x ω + G x ω} with hB3
  set A := {ω | (a' - ζ) * (T n * Real.log 2) ≤ annularHeight fun v : Space m => H (T n) (pt v 0) ω} with hA
  have c0 : 7 / 8 < P.real A := e3
  suffices hsub : A ⊆ ({ω | IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ a' * (n * s) - 2 * ζ * (n * s) - ε * n ≤ √(s / l) * HT (pt v 0) ω}} ∪ B1) ∪ (B2 ∪ B3) by
    have d1 := measureReal_mono (μ := P) hsub
    have d2 := measureReal_union_le (μ := P) ({ω | IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ a' * (n * s) - 2 * ζ * (n * s) - ε * n ≤ √(s / l) * HT (pt v 0) ω}} ∪ B1) (B2 ∪ B3)
    have d3 := measureReal_union_le (μ := P) {ω | IsChain (mesh M₀ n) {v | v ∈ net m (mesh M₀ n) ∧ a' * (n * s) - 2 * ζ * (n * s) - ε * n ≤ √(s / l) * HT (pt v 0) ω}} B1
    have d4 := measureReal_union_le (μ := P) B2 B3
    linarith
  intro ω hω
  by_cases w1 : ω ∈ B1
  · exact Or.inl (Or.inr w1)
  by_cases w2 : ω ∈ B2
  · exact Or.inr (Or.inl w2)
  by_cases w3 : ω ∈ B3
  · exact Or.inr (Or.inr w3)
  refine Or.inl (Or.inl ?_)
  have w3' : ∀ x, HT x ω = H (T n) x ω + G x ω := not_not.1 w3
  have hc : Continuous fun v : Space m => H (T n) (pt v 0) ω := ((hH (T n)).continuous ω).comp continuous_pt
  obtain ⟨p, hp, hpt⟩ := (ST.lt_annularHeight_iff (by omega) hc).1 ((sub_one_lt _).trans_le hω)
  refine exists_chain (one_le_mesh M₀ n) hp fun v hv t hvt => ⟨hv, ?_⟩
  have hcube : (2 : ℝ) ≤ (T n : ℝ) ^ 2 := by nlinarith
  have hv2 : pt v 0 ∈ cube ((T n : ℝ) ^ 2) := On.cube_mono hcube (pt_mem_cube zero_le_two (net_subset_cube (one_le_mesh M₀ n) hv))
  have hp2 : pt (p t) 0 ∈ cube ((T n : ℝ) ^ 2) := On.cube_mono hcube (pt_mem_cube zero_le_two (hp.1 t))
  have hmesh : 1 / (mesh M₀ n : ℝ) ≤ (T n : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ T n := by
    have hle : (2 : ℝ) ^ T n ≤ mesh M₀ n := by
      calc (2 : ℝ) ^ T n ≤ 2 ^ ((M₀ + 1) * n) := pow_le_pow_right₀ one_le_two hTD
        _ ≤ 2 ^ ((M₀ + 2) * n) := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by unfold mesh; push_cast; rw [← pow_mul]
    have h3 : 1 / (mesh M₀ n : ℝ) ≤ (2 : ℝ)⁻¹ ^ T n := by rw [inv_pow, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hle
    have h4 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ T n := by positivity
    nlinarith
  have q1 : |H (T n) (pt v 0) ω - H (T n) (pt (p t) 0) ω| ≤ C * errE (T n) :=
    not_lt.1 fun h => w1 ⟨T n, le_rfl, _, hv2, _, hp2, fun i => (pt_sub_coord (by positivity) hvt i).trans hmesh, h⟩
  have q2 : |G (pt v 0) ω| ≤ C * √(T n * (1 + n * b - T n)) := not_lt.1 fun h => w2 ⟨_, hv2, h⟩
  have q3 : √(T n * (1 + n * b - T n)) ≤ 2 * errE (T n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nc.sqrt_le_errE (N := T n) (by omega)) zero_le_two)
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hE : 0 ≤ errE (T n) := Real.sqrt_nonneg _
  have q1' : C * errE (T n) ≤ |C| * errE (T n) := mul_le_mul_of_nonneg_right (le_abs_self C) hE
  have q2' : C * √(T n * (1 + n * b - T n)) ≤ |C| * (2 * errE (T n)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left q3 (abs_nonneg C))
  have q4 := hpt t
  have q5 : (a' - ζ) * (T n * Real.log 2) - 1 - 3 * |C| * errE (T n) ≤ HT (pt v 0) ω := by
    rw [w3']
    have := (abs_le.1 q1).1
    have := (abs_le.1 q2).1
    linarith
  have hu : (T n : ℝ) * Real.log 2 ≤ n * l := by rw [← hbl, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hT1 hl2.le
  have hu' : (n : ℝ) * l - 1 ≤ T n * Real.log 2 := by
    rw [← hbl, ← mul_assoc]
    have := mul_le_mul_of_nonneg_right hT2.le hl2.le
    linarith [Nc.log_two_le]
  have q6 := numbers (hl2.trans_le hs2) hsl hl' n.cast_nonneg ha hζ.le rfl hu hu' (by positivity) q5
  have q7 : 3 * |C| * errE (T n) ≤ ε / 2 * n := by
    have h3 := e5 (T n) hTD
    have h4 : 0 ≤ |C| := abs_nonneg C
    calc 3 * |C| * errE (T n) ≤ (3 * |C| + 1) * errE (T n) := by gcongr; linarith
      _ ≤ (3 * |C| + 1) * (ε / 2 / (3 * |C| + 1) * n) := by gcongr
      _ = _ := by field_simp
  refine le_trans ?_ q6
  linarith

end ThickPoints.Qp
