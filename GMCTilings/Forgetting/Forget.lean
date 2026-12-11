import GMCTilings.Forgetting.Memory

/-!
# Lemma 2.1: full-future state forgetting, in both parities (Remark 2.H)

A state is a height and a past path. For two states at height distance `c` and with past paths at distance `η`, and `u ≥ 3`, the laws of
`(m(s) + Λ_{u+s}(W))_{s ≥ 0}`, where `m₁ - m₂ = c + ∫ q_d(u+s+v) η(v) dv`, are within `Delta d u (|c| + ‖η‖)` in total variation (`tv_future`).

The shift is `H = invH d (phiSeq …) 0`, with `Φ(w) = c χ(w/u) + χ(w-u+1) ∫ q_d(w+v) η(v) dv`, the function of Remark 2.H.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-- The derivatives of `c χ(w/u)`. -/
noncomputable def constSeq (c u : ℝ) (i : ℕ) (w : ℝ) : ℝ := c * (1 / u) ^ i * chiD i (w / u)

lemma hasDerivAt_constSeq (c u : ℝ) (i : ℕ) (w : ℝ) : HasDerivAt (constSeq c u i) (constSeq c u (i + 1) w) w := by
  have h : HasDerivAt (fun w => chiD i (w / u)) (chiD (i + 1) (w / u) * (1 / u)) w := by
    have := (hasDerivAt_chiD i (w / u)).comp w ((hasDerivAt_id w).div_const u)
    simpa [Function.comp_def] using this
  have := h.const_mul (c * (1 / u) ^ i)
  refine this.congr_deriv ?_
  simp only [constSeq, pow_succ]
  ring

/-- The derivatives of `Φ`. -/
noncomputable def phiSeq (d : ℕ) (u c : ℝ) (η : ℝ → ℝ) (i : ℕ) (w : ℝ) : ℝ := constSeq c u i w + memSeq d u η i w

lemma dSeq_phiSeq {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {η : ℝ → ℝ} (hη : IsPast η) : DSeq (phiSeq d u c η) where
  hasDeriv i w := (hasDerivAt_constSeq c u i w).add (hasDerivAt_memSeq hu hη i w)
  zero i w hw := by
    have hu0 : 0 < u := by linarith
    have : w / u ≤ 1 / 3 := (div_nonpos_of_nonpos_of_nonneg hw hu0.le).trans (by norm_num)
    simp [phiSeq, constSeq, chiD_of_le i this, memSeq_of_le i η (by linarith : w ≤ u - 2 / 3)]

lemma phiSeq_zero_of_le {u : ℝ} (hu : 3 ≤ u) (c : ℝ) (η : ℝ → ℝ) {w : ℝ} (hw : u ≤ w) :
    phiSeq d u c η 0 w = c + ∫ v in Ioi 0, qd d (w + v) * η v := by
  have hu0 : 0 < u := by linarith
  have e0 : chiD 0 = chi := by funext x; simp [chiD]
  have h1 : chi (w / u) = 1 := chi_of_ge (by
    rw [le_div_iff₀ hu0]
    linarith)
  have h2 : chi (w - u + 1) = 1 := chi_of_ge (by linarith)
  simp only [phiSeq, constSeq, memSeq, Function.iterate_zero, id, pow_zero, mul_one, e0, h1]
  rw [evalL_listD, h2, one_mul]

/-- The constant of the envelope. -/
noncomputable def bEnv (d : ℕ) : ℝ := ∑ i ∈ Finset.range (d + 2), (cChi i + bMem d i)

lemma le_bEnv (i : ℕ) (hi : i ≤ d + 1) : cChi i + bMem d i ≤ bEnv d := by
  have : i ∈ Finset.range (d + 2) := Finset.mem_range.2 (by omega)
  exact Finset.single_le_sum (f := fun i => cChi i + bMem d i)
    (fun i _ => add_nonneg (cChi_nonneg i) (boundL_nonneg _)) this

lemma bEnv_nonneg : 0 ≤ bEnv d := Finset.sum_nonneg fun i _ => add_nonneg (cChi_nonneg i) (boundL_nonneg _)

/-- The envelope of `Φ', …, Φ^{(d+1)}`. -/
noncomputable def env (d : ℕ) (u c N w : ℝ) : ℝ :=
  bEnv d * ((Icc (u / 3) (2 * u / 3)).indicator (fun _ => |c| / u) w + (Ici (u - 1)).indicator (fun w => exp (-2 * w) * N) w)

lemma abs_constSeq_le {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {i : ℕ} (hi : 1 ≤ i) (w : ℝ) :
    |constSeq c u i w| ≤ cChi i * (Icc (u / 3) (2 * u / 3)).indicator (fun _ => |c| / u) w := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have hu2 : 0 ≤ 1 / u := by positivity
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  by_cases hw : w ∈ Icc (u / 3) (2 * u / 3)
  · rw [indicator_of_mem hw, constSeq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu2 _)]
    have h1 : (1 / u) ^ (j + 1) ≤ 1 / u := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hu2 (pow_le_one₀ hu2 hu1)
    have h2 := abs_chiD_le (j + 1) (w / u)
    calc |c| * (1 / u) ^ (j + 1) * |chiD (j + 1) (w / u)| ≤ |c| * (1 / u) * cChi (j + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [indicator_of_notMem hw, mul_zero, constSeq]
    have : chiD (j + 1) (w / u) = 0 := by
      rcases not_and_or.1 hw with h | h
      · refine chiD_of_le _ ?_
        rw [div_le_iff₀ hu0]
        have : w < u / 3 := not_le.1 h
        linarith
      · refine chiD_of_ge _ ?_
        rw [le_div_iff₀ hu0]
        have : 2 * u / 3 < w := not_le.1 h
        linarith
    simp [this]

lemma abs_phiSeq_le_env {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {η : ℝ → ℝ} (hη : IsPast η) (w : ℝ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ d + 1) :
    |phiSeq d u c η i w| ≤ env d u c (pastNorm η) w := by
  have hb := le_bEnv (d := d) i h2
  have hN := pastNorm_nonneg η
  have ha : 0 ≤ (Icc (u / 3) (2 * u / 3)).indicator (fun _ => |c| / u) w :=
    indicator_nonneg (fun _ _ => by
      have : 0 < u := by linarith
      positivity) _
  have hd : 0 ≤ (Ici (u - 1)).indicator (fun w => exp (-2 * w) * pastNorm η) w :=
    indicator_nonneg (fun _ _ => by positivity) _
  refine (abs_add_le _ _).trans ?_
  have h3 := abs_constSeq_le hu c h1 w
  have h4 := abs_memSeq_le (d := d) hu hη i w
  have h5 : cChi i ≤ bEnv d := by linarith [boundL_nonneg (derivL^[i] (listD d)), show 0 ≤ bMem d i from boundL_nonneg _]
  have h6 : bMem d i ≤ bEnv d := by linarith [cChi_nonneg i]
  unfold env
  rw [mul_add]
  exact add_le_add (h3.trans (mul_le_mul_of_nonneg_right h5 ha)) (h4.trans (mul_le_mul_of_nonneg_right h6 hd))

lemma bddSeq_phiSeq {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {η : ℝ → ℝ} (hη : IsPast η) : BddSeq (phiSeq d u c η) := fun i => by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have hu2 : 0 ≤ 1 / u := by positivity
  have hN := pastNorm_nonneg η
  refine ⟨|c| * cChi i + bMem d i * pastNorm η, fun w => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [constSeq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu2 _)]
    have h1 : (1 / u) ^ i ≤ 1 := pow_le_one₀ hu2 hu1
    calc |c| * (1 / u) ^ i * |chiD i (w / u)| ≤ |c| * 1 * cChi i :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) (abs_chiD_le _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · refine (abs_memSeq_le hu hη i w).trans (mul_le_mul_of_nonneg_left ?_ (boundL_nonneg _))
    by_cases hw : w ∈ Ici (u - 1)
    · rw [indicator_of_mem hw]
      have : exp (-2 * w) ≤ 1 := exp_le_one_iff.2 (by
        have : u - 1 ≤ w := hw
        linarith)
      exact mul_le_of_le_one_left hN this
    · rw [indicator_of_notMem hw]; exact hN

lemma expDecay_phiSeq {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {η : ℝ → ℝ} (hη : IsPast η) (i : ℕ) (hi : 1 ≤ i) : ExpDecay (phiSeq d u c η i) := by
  have hu0 : 0 < u := by linarith
  have hN := pastNorm_nonneg η
  refine ⟨|c| / u * cChi i * exp (4 * u / 3) + bMem d i * pastNorm η, fun w => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (abs_constSeq_le hu c hi w).trans ?_
    by_cases hw : w ∈ Icc (u / 3) (2 * u / 3)
    · rw [indicator_of_mem hw]
      have h1 : exp (4 * u / 3) * exp (-2 * w) ≥ 1 := by
        rw [← exp_add]
        exact one_le_exp (by linarith [hw.2])
      have h2 : 0 ≤ |c| / u * cChi i := mul_nonneg (by positivity) (cChi_nonneg i)
      calc cChi i * (|c| / u) = |c| / u * cChi i * 1 := by ring
        _ ≤ |c| / u * cChi i * (exp (4 * u / 3) * exp (-2 * w)) := mul_le_mul_of_nonneg_left h1 h2
        _ = _ := by ring
    · rw [indicator_of_notMem hw, mul_zero]
      have := cChi_nonneg i
      positivity
  · refine (abs_memSeq_le hu hη i w).trans ?_
    have hb : 0 ≤ bMem d i := boundL_nonneg _
    by_cases hw : w ∈ Ici (u - 1)
    · rw [indicator_of_mem hw]
      exact le_of_eq (by ring)
    · rw [indicator_of_notMem hw, mul_zero]
      positivity

/-! ### The energy of the shift -/

lemma integral_env_sq {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    Integrable (fun w => env d u c N w ^ 2) ∧ ∫ w, env d u c N w ^ 2 ≤ 2 * bEnv d ^ 2 * (|c| + N) ^ 2 / u := by
  have hu0 : 0 < u := by linarith
  set a : ℝ → ℝ := (Icc (u / 3) (2 * u / 3)).indicator fun _ => |c| / u with ha
  set b : ℝ → ℝ := (Ici (u - 1)).indicator fun w => exp (-2 * w) * N with hb
  have ha2 : (fun w => a w ^ 2) = (Icc (u / 3) (2 * u / 3)).indicator fun _ => (|c| / u) ^ 2 := by
    funext w
    by_cases hw : w ∈ Icc (u / 3) (2 * u / 3) <;> simp [ha, hw]
  have hb2 : (fun w => b w ^ 2) = (Ici (u - 1)).indicator fun w => N ^ 2 * exp (-4 * w) := by
    funext w
    by_cases hw : w ∈ Ici (u - 1)
    · simp only [hb, indicator_of_mem hw]
      rw [mul_pow, ← exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (-2 * w) = -4 * w := by push_cast; ring
      rw [this]
      ring
    · simp [hb, hw]
  have hia : Integrable fun w => a w ^ 2 := by
    rw [ha2, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp) (by simp)
  have hib : Integrable fun w => b w ^ 2 := by
    rw [hb2, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) _).const_mul _
  have hcont : Measurable a := measurable_const.indicator measurableSet_Icc
  have hconb : Measurable b := (by fun_prop : Measurable fun w => exp (-2 * w) * N).indicator measurableSet_Ici
  have hle : ∀ w, env d u c N w ^ 2 ≤ bEnv d ^ 2 * (2 * a w ^ 2 + 2 * b w ^ 2) := fun w => by
    have : env d u c N w = bEnv d * (a w + b w) := rfl
    rw [this, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (a w - b w)]
  have hdom : Integrable fun w => bEnv d ^ 2 * (2 * a w ^ 2 + 2 * b w ^ 2) :=
    ((hia.const_mul 2).add (hib.const_mul 2)).const_mul _
  have hint : Integrable fun w => env d u c N w ^ 2 := by
    refine hdom.mono' ?_ (ae_of_all _ fun w => ?_)
    · exact ((measurable_const.mul (hcont.add hconb)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle w
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  have e1 : ∫ w, a w ^ 2 = (|c| / u) ^ 2 * (u / 3) := by
    rw [ha2, integral_indicator measurableSet_Icc, setIntegral_const]
    have hle : u / 3 ≤ 2 * u / 3 := by linarith
    simp only [Measure.real, Real.volume_Icc, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  have e2 : ∫ w, b w ^ 2 = N ^ 2 * (exp (-4 * (u - 1)) / 4) := by
    rw [hb2, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0)]
    congr 1
    ring
  have e3 : exp (-4 * (u - 1)) ≤ 1 / u := by
    rw [le_div_iff₀ hu0, show -4 * (u - 1) = -(4 * (u - 1)) by ring, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    have := add_one_le_exp (4 * (u - 1))
    linarith
  rw [integral_const_mul, integral_add (hia.const_mul 2) (hib.const_mul 2), integral_const_mul, integral_const_mul, e1, e2]
  have h2 : (|c| / u) ^ 2 * (u / 3) = c ^ 2 / (3 * u) := by
    rw [div_pow, sq_abs]
    field_simp
  rw [h2]
  have h3 : N ^ 2 * (exp (-4 * (u - 1)) / 4) ≤ N ^ 2 * (1 / u / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h4 : 2 * (c ^ 2 / (3 * u)) + 2 * (N ^ 2 * (1 / u / 4)) ≤ 2 * (|c| + N) ^ 2 / u := by
    have h5 : (|c| + N) ^ 2 = c ^ 2 + 2 * |c| * N + N ^ 2 := by
      rw [add_sq, sq_abs]
    rw [h5]
    have h6 : 0 ≤ |c| * N := mul_nonneg (abs_nonneg _) hN
    have e : 2 * (c ^ 2 / (3 * u)) + 2 * (N ^ 2 * (1 / u / 4)) = (2 * c ^ 2 / 3 + N ^ 2 / 2) / u := by
      field_simp
      ring
    rw [e, div_le_div_iff_of_pos_right hu0]
    nlinarith [sq_nonneg c, sq_nonneg N]
  calc bEnv d ^ 2 * (2 * (c ^ 2 / (3 * u)) + 2 * (N ^ 2 * (exp (-4 * (u - 1)) / 4)))
      ≤ bEnv d ^ 2 * (2 * (c ^ 2 / (3 * u)) + 2 * (N ^ 2 * (1 / u / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ bEnv d ^ 2 * (2 * (|c| + N) ^ 2 / u) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = _ := by ring

/-- The constant of the energy. -/
noncomputable def cV (d : ℕ) : ℝ := cInv d ^ 2 * (1 / 9) * cG d ^ 2 * (2 * bEnv d ^ 2)

lemma cV_nonneg (d : ℕ) : 0 ≤ cV d := by unfold cV; positivity

theorem energy_phi_le (hd : 3 ≤ d) {u : ℝ} (hu : 3 ≤ u) (c : ℝ) {η : ℝ → ℝ} (hη : IsPast η) :
    ∫ s in Ioi 0, invH d (phiSeq d u c η) 1 s ^ 2 ≤ cV d * ((|c| + pastNorm η) ^ 2 / u) := by
  have hN := pastNorm_nonneg η
  obtain ⟨hi, hle⟩ := integral_env_sq (d := d) hu c hN
  have h1 := energy_invH_le hd (dSeq_phiSeq hu c hη) (bddSeq_phiSeq hu c hη)
    (fun x i h1 h2 => abs_phiSeq_le_env hu c hη x i h1 h2) hi
  refine h1.trans ?_
  have h2 : 0 ≤ cInv d ^ 2 * (1 / 9) * cG d ^ 2 := by positivity
  calc _ ≤ cInv d ^ 2 * (1 / 9) * cG d ^ 2 * (2 * bEnv d ^ 2 * (|c| + pastNorm η) ^ 2 / u) :=
        mul_le_mul_of_nonneg_left hle h2
    _ = _ := by unfold cV; ring

/-! ### The forgetting bound -/

/-- **The bound `Δ_d(u, L)` of (2.1).** -/
noncomputable def Delta (d : ℕ) (u L : ℝ) : ℝ :=
  if 3 ≤ u then min 1 (Real.sqrt (exp (cV d * (L ^ 2 / u)) - 1)) else 1

lemma Delta_le_one (d : ℕ) (u L : ℝ) : Delta d u L ≤ 1 := by
  unfold Delta
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma Delta_nonneg (d : ℕ) (u L : ℝ) : 0 ≤ Delta d u L := by
  unfold Delta
  split_ifs
  · exact le_min zero_le_one (Real.sqrt_nonneg _)
  · exact zero_le_one

lemma Delta_mono_right (d : ℕ) (u : ℝ) {L L' : ℝ} (h0 : 0 ≤ L) (h : L ≤ L') : Delta d u L ≤ Delta d u L' := by
  unfold Delta
  split_ifs with hu
  · refine min_le_min le_rfl (Real.sqrt_le_sqrt ?_)
    have hu0 : 0 < u := by linarith
    have : L ^ 2 / u ≤ L' ^ 2 / u := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h 2) hu0.le
    have := mul_le_mul_of_nonneg_left this (cV_nonneg d)
    linarith [exp_le_exp.2 this]
  · exact le_rfl

lemma Delta_anti_left (d : ℕ) {u u' : ℝ} (L : ℝ) (h : u ≤ u') : Delta d u' L ≤ Delta d u L := by
  unfold Delta
  by_cases hu : 3 ≤ u
  · have hu' : 3 ≤ u' := hu.trans h
    simp only [hu, hu', ↓reduceIte]
    refine min_le_min le_rfl (Real.sqrt_le_sqrt ?_)
    have hu0 : 0 < u := by linarith
    have : L ^ 2 / u' ≤ L ^ 2 / u := div_le_div_of_nonneg_left (sq_nonneg _) hu0 h
    have := mul_le_mul_of_nonneg_left this (cV_nonneg d)
    linarith [exp_le_exp.2 this]
  · simp only [hu, ↓reduceIte]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

lemma tendsto_Delta (d : ℕ) (L : ℝ) : Tendsto (fun u => Delta d u L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => cV d * (L ^ 2 / u)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (cV d * L ^ 2)
    simp only [mul_zero] at this
    refine this.congr fun u => ?_
    rw [div_eq_mul_inv]
    ring
  have h2 : Tendsto (fun u : ℝ => Real.sqrt (exp (cV d * (L ^ 2 / u)) - 1)) atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
    simp only [exp_zero, sub_self] at this
    have h4 := (Real.continuous_sqrt.tendsto 0).comp this
    rw [Real.sqrt_zero] at h4
    exact h4
  have h3 : Tendsto (fun u : ℝ => min 1 (Real.sqrt (exp (cV d * (L ^ 2 / u)) - 1))) atTop (𝓝 0) := by
    have := h2.min (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] at this
    refine this.congr fun u => min_comm _ _
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with u hu
  simp only [Delta, hu, ↓reduceIte]

lemma measurable_Lam (w : ℝ) : Measurable fun y : C(ℝ, ℝ) => Lam d w y := by
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => qd d (w - p.2) * p.1 p.2 :=
    (measurable_qd.comp (measurable_const.sub measurable_snd)).mul continuous_eval.measurable
  unfold Lam intervalIntegral
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 w))).measurable.sub
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc w 0))).measurable

lemma Lam_add (hd : 3 ≤ d) {w : ℝ} (hw : 0 ≤ w) {y z : ℝ → ℝ} (hy : Continuous y) (hz : Continuous z) :
    Lam d w (fun s => y s + z s) = Lam d w y + Lam d w z := by
  unfold Lam
  rw [← intervalIntegral.integral_add (intervalIntegrable_Lam hd hy hw) (intervalIntegrable_Lam hd hz hw)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only
  ring

/-- **Lemma 2.1, (2.1).** Full-future state forgetting. -/
theorem tv_future (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → C(ℝ, ℝ)} {P : Measure Ω} (hY : IsFutBM Y P) {u : ℝ} (hu : 3 ≤ u)
    (c : ℝ) {η : ℝ → ℝ} (hη : IsPast η) (m₁ m₂ : ℝ≥0 → ℝ) (hm : ∀ s : ℝ≥0, m₁ s = m₂ s + (c + ∫ v in Ioi 0, qd d (u + s + v) * η v))
    {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) :
    |P.real {ω | (fun s : ℝ≥0 => m₁ s + Lam d (u + s) (Y ω)) ∈ B} - P.real {ω | (fun s : ℝ≥0 => m₂ s + Lam d (u + s) (Y ω)) ∈ B}| ≤
      Delta d u (|c| + pastNorm η) := by
  have := hY.isProbabilityMeasure
  have hu0 : 0 ≤ u := by linarith
  have hF := dSeq_phiSeq (d := d) hu c hη
  have hb := bddSeq_phiSeq (d := d) hu c hη
  have hdec : ∀ i, 1 ≤ i → ExpDecay (phiSeq d u c η i) := expDecay_phiSeq hu c hη
  set H : C(ℝ, ℝ) := ⟨invH d (phiSeq d u c η) 0, (hF.invH hd hb).continuous 0⟩ with hH
  let A : Set C(ℝ, ℝ) := {y | (fun s : ℝ≥0 => m₂ s + Lam d (u + s) y) ∈ B}
  have hA : MeasurableSet A := by
    have : Measurable fun (y : C(ℝ, ℝ)) (s : ℝ≥0) => m₂ s + Lam d (u + s) y :=
      measurable_pi_iff.2 fun s => (measurable_Lam _).const_add _
    exact this hB
  have hshift := tv_shift_invH hd hY hF hb hdec hA
  have e1 : {ω | Y ω + H ∈ A} = {ω | (fun s : ℝ≥0 => m₁ s + Lam d (u + s) (Y ω)) ∈ B} := by
    ext ω
    have : (fun s : ℝ≥0 => m₂ s + Lam d (u + s) (Y ω + H : C(ℝ, ℝ))) = fun s : ℝ≥0 => m₁ s + Lam d (u + s) (Y ω) := by
      funext s
      have hs : 0 ≤ u + s := by positivity
      have e2 := Lam_add hd hs (Y ω).continuous H.continuous
      have e3 : Lam d (u + s) H = phiSeq d u c η 0 (u + s) := lam_invH hd hF hb hs
      have e4 : Lam d (u + s) (Y ω + H : C(ℝ, ℝ)) = Lam d (u + s) (Y ω) + Lam d (u + s) H := e2
      rw [e4, e3, phiSeq_zero_of_le hu c η (by linarith [NNReal.coe_nonneg s]), hm s]
      ring
    show (fun s : ℝ≥0 => m₂ s + Lam d (u + s) (Y ω + H : C(ℝ, ℝ))) ∈ B ↔ _
    rw [this]
    rfl
  rw [e1] at hshift
  have hupper : |P.real {ω | (fun s : ℝ≥0 => m₁ s + Lam d (u + s) (Y ω)) ∈ B} -
      P.real {ω | (fun s : ℝ≥0 => m₂ s + Lam d (u + s) (Y ω)) ∈ B}| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [measureReal_le_one (μ := P) (s := {ω | (fun s : ℝ≥0 => m₁ s + Lam d (u + s) (Y ω)) ∈ B}),
      measureReal_le_one (μ := P) (s := {ω | (fun s : ℝ≥0 => m₂ s + Lam d (u + s) (Y ω)) ∈ B}),
      measureReal_nonneg (μ := P) (s := {ω | (fun s : ℝ≥0 => m₁ s + Lam d (u + s) (Y ω)) ∈ B}),
      measureReal_nonneg (μ := P) (s := {ω | (fun s : ℝ≥0 => m₂ s + Lam d (u + s) (Y ω)) ∈ B})]
  simp only [Delta, hu, ↓reduceIte]
  refine le_min hupper (hshift.trans (Real.sqrt_le_sqrt ?_))
  have := energy_phi_le hd hu c hη
  linarith [exp_le_exp.2 this]

end GMCTilings.Forgetting
