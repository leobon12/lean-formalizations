import LBMHigherDim.GMC.Moments.Positive

/-!
# Multifractal scaling of the approximations (blueprint L1, Prop L1.18, upper bound, uniform in `ε`)

For a log-correlated family (`IsLogCorrFamily P X C β`), `1 ≤ q`, `βq < 2d`, and `ξ(q) = (d + β/2) q − β q²/2`:
`E M_ε(B(z,r))^q ≤ K r^{ξ(q)}` for all `z ∈ B̄(0,R)`, `r ∈ (0,1]`, `ε ∈ (0,1]`
(`IsLogCorrFamily.exists_lintegral_chaosMass_ball_rpow_le`), where `M_ε(A) = ∫_A e^{X_ε − C_ε/2}`.
* `ε ≤ r`: Lemma L1.15 (`lintegral_chaosMass_map_rpow_le`) and Thm L1.17 on `B(0,1)` (covered by `2^d` unit cubes);
* `ε > r`: Kahane against the field `0` (covariance `≤ β log(1/r) + c` on `B̄(z,r)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {d : ℕ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- The multifractal exponent `ξ(q) = (d + β/2) q − β q²/2`. -/
noncomputable def xiExp (d : ℕ) (β q : ℝ) : ℝ := (d + β / 2) * q - β * q ^ 2 / 2

theorem chaosMass_mono_measure {E : Type*} [MeasurableSpace E] {ν ν' : Measure E} (h : ν ≤ ν')
    (C : E → E → ℝ) (x : E → ℝ) : chaosMass ν C x ≤ chaosMass ν' C x :=
  lintegral_mono' h le_rfl

/-- `M(B(z,r)) = r^d I(φ_{z,r*} vol|_{B(0,1)})`. -/
theorem chaosMass_ball_eq (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {Cε : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} (hCm : Measurable fun t => Cε t t) {x : EuclideanSpace ℝ (Fin d) → ℝ}
    (hx : Measurable x) :
    chaosMass (volume.restrict (ball z r)) Cε x = ENNReal.ofReal (r ^ d) *
      chaosMass ((volume.restrict (ball 0 1)).map (affMap z r)) Cε x := by
  have hf : Measurable fun t => ENNReal.ofReal (wick Cε x t) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hx.sub (hCm.div_const 2)))
  unfold chaosMass chaosMassAt
  simp only [id]
  rw [lintegral_map hf (measurable_affMap z r), ← lintegral_indicator measurableSet_ball,
    lintegral_comp_affMap z hr (hf.indicator measurableSet_ball), ← lintegral_indicator measurableSet_ball]
  congr 1
  refine lintegral_congr fun u => ?_
  have hmem : affMap z r u ∈ ball z r ↔ u ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp only [mem_ball, affMap, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
      sub_zero]
    constructor
    · intro h; nlinarith [norm_nonneg u]
    · intro h; nlinarith [norm_nonneg u]
  simp only [indicator]
  by_cases hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
  · rw [if_pos (hmem.2 hu), if_pos hu]
  · rw [if_neg (mt hmem.1 hu), if_neg hu]

/-- The corner `j − 1` of the `j`-th unit cube covering `B(0,1)`. -/
noncomputable def ballCorner (j : Fin d → Fin 2) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => ((j i : ℕ) : ℝ) - 1

/-- `B(0,1)` is covered by the `2^d` cubes `j − 1 + [0,1)^d`. -/
theorem indicator_ball_le_sum (x : EuclideanSpace ℝ (Fin d)) (f : ℝ≥0∞) :
    (ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ => f) x ≤
      ∑ j : Fin d → Fin 2, (unitCube d).indicator (fun _ => f) (x - ballCorner j) := by
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
  · rw [indicator_of_mem hx]
    let j : Fin d → Fin 2 := fun i => if x i < 0 then 0 else 1
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ j))
    rw [indicator_of_mem]
    intro i
    have hxi : |x i| < 1 := lt_of_le_of_lt (abs_coord_le_norm x i) (by simpa using hx)
    have := abs_lt.1 hxi
    simp only [ballCorner, PiLp.sub_apply, j]
    by_cases h : x i < 0
    · simp only [h, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_sub, sub_neg_eq_add]
      constructor <;> linarith
    · simp only [h, ↓reduceIte, Fin.val_one, Nat.cast_one, sub_self, sub_zero]
      push Not at h
      constructor <;> linarith
  · rw [indicator_of_notMem hx]; exact zero_le

/-- `I(vol|_{B(0,1)}) ≤ Σ_j I(φ_{j−1,1*} vol|_{[0,1)^d})`. -/
theorem chaosMass_ball_one_le {Cε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hCm : Measurable fun t => Cε t t) {x : EuclideanSpace ℝ (Fin d) → ℝ} (hx : Measurable x) :
    chaosMass (volume.restrict (ball 0 1)) Cε x ≤
      ∑ j : Fin d → Fin 2, chaosMass ((cubeVol d).map (affMap (ballCorner j) 1)) Cε x := by
  have hf : Measurable fun t => ENNReal.ofReal (wick Cε x t) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hx.sub (hCm.div_const 2)))
  unfold chaosMass chaosMassAt
  simp only [id]
  rw [← lintegral_indicator measurableSet_ball]
  calc ∫⁻ t, (ball 0 1).indicator (fun t => ENNReal.ofReal (wick Cε x t)) t
      ≤ ∫⁻ t, ∑ j : Fin d → Fin 2, (unitCube d).indicator (fun _ => ENNReal.ofReal (wick Cε x t))
          (t - ballCorner j) := lintegral_mono fun t => by
        have := indicator_ball_le_sum t (ENNReal.ofReal (wick Cε x t))
        simpa [indicator] using this
    _ = ∑ j : Fin d → Fin 2, ∫⁻ t, (unitCube d).indicator (fun _ => ENNReal.ofReal (wick Cε x t))
          (t - ballCorner j) := by
        refine lintegral_finset_sum _ fun j _ => ?_
        have : (fun t => (unitCube d).indicator (fun _ => ENNReal.ofReal (wick Cε x t)) (t - ballCorner j)) =
            fun t => (unitCube d).indicator (fun _ => (1 : ℝ≥0∞)) (t - ballCorner j) * ENNReal.ofReal (wick Cε x t) := by
          funext t; simp [indicator]
        rw [this]
        exact ((measurable_const.indicator (measurableSet_unitCube d)).comp (measurable_sub_const _)).mul hf
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_map hf (measurable_affMap _ 1), ← lintegral_indicator (measurableSet_unitCube d)]
        have hg : Measurable fun t => (unitCube d).indicator (fun _ => ENNReal.ofReal (wick Cε x t))
            (t - ballCorner j) := by
          have : (fun t => (unitCube d).indicator (fun _ => ENNReal.ofReal (wick Cε x t)) (t - ballCorner j)) =
              fun t => (unitCube d).indicator (fun _ => (1 : ℝ≥0∞)) (t - ballCorner j) *
                ENNReal.ofReal (wick Cε x t) := by funext t; simp [indicator]
          rw [this]
          exact ((measurable_const.indicator (measurableSet_unitCube d)).comp (measurable_sub_const _)).mul hf
        rw [lintegral_comp_affMap (ballCorner j) one_pos hg, one_pow, ENNReal.ofReal_one, one_mul]
        refine lintegral_congr fun u => ?_
        have h1 : affMap (ballCorner j) 1 u - ballCorner j = u := by
          rw [affMap, one_smul, add_sub_cancel_left]
        simp only [h1]
        by_cases hu : u ∈ unitCube d
        · rw [indicator_of_mem hu, indicator_of_mem hu]
        · rw [indicator_of_notMem hu, indicator_of_notMem hu]

theorem norm_le_sqrt_of_abs_le_one {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i, |v i| ≤ 1) :
    ‖v‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; nlinarith [hv i, abs_nonneg (v i)]
    _ = d := by simp

theorem pow_rpow_mul_exp_log_eq {r : ℝ} (hr : 0 < r) (q c : ℝ) :
    (r ^ d) ^ q * Real.exp (q * (q - 1) * (β * Real.log (1 / r) + c) / 2) =
      Real.exp (q * (q - 1) * c / 2) * r ^ xiExp d β q := by
  have e1 : (r ^ d) ^ q = Real.exp (d * q * Real.log r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.rpow_def_of_pos hr]; ring_nf
  rw [e1, Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add, one_div, Real.log_inv]
  congr 1; unfold xiExp; ring

/-- **Prop L1.18 (upper bound) for the approximations**: `E M_ε(B(z,r))^q ≤ K r^{ξ(q)}` uniformly in
`ε ∈ (0,1]`, `z ∈ B̄(0,R)`, `r ∈ (0,1]` (`1 ≤ q`, `βq < 2d`). -/
theorem IsLogCorrFamily.exists_lintegral_chaosMass_ball_rpow_le (hX : IsLogCorrFamily P X C β) {q : ℝ}
    (hq : 1 ≤ q) (hqβ : β * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 → ∀ ε, 0 < ε → ε ≤ 1 →
      ∫⁻ ω, chaosMass (volume.restrict (ball z r)) (C ε) (X ε ω) ^ q ∂P ≤
        ENNReal.ofReal (K * r ^ xiExp d β q) := by
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hq0 : 0 ≤ q := by linarith
  -- the unit ball, uniformly in `ε`
  obtain ⟨Kc, hKc, hcube⟩ := hX.exists_lintegral_chaosMass_unitCube_rpow_le hq hqβ
  obtain ⟨c₃, hc₃, hmap₃⟩ := hX.lintegral_chaosMass_map_rpow_le (Real.sqrt d + 1) (Real.sqrt d)
  set Kb : ℝ≥0∞ := (2 ^ d : ℝ≥0∞) ^ (q - 1) * ((2 ^ d : ℝ≥0∞) *
    (ENNReal.ofReal (Real.exp (q * (q - 1) * c₃ / 2)) * Kc))
  have hKb : Kb < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc)
  have hball : ∀ ε, 0 < ε → ε ≤ 1 →
      ∫⁻ ω, chaosMass (volume.restrict (ball 0 1)) (C ε) (X ε ω) ^ q ∂P ≤ Kb := by
    intro ε hε hε1
    have hF := hX.field ε hε hε1
    have hcorner : ∀ j : Fin d → Fin 2, ‖ballCorner j‖ ≤ Real.sqrt d + 1 := fun j => by
      refine (norm_le_sqrt_of_abs_le_one fun i => ?_).trans (by linarith)
      have := (j i).2
      simp only [ballCorner, PiLp.toLp_apply]
      have h1 : ((j i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show (j i : ℕ) ≤ 1 by omega)
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (j i : ℕ) : (0 : ℝ) ≤ _)]
    have hcov : (cubeVol d) (closedBall 0 (Real.sqrt d))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (closedCube_subset_closedBall d))
        (restrict_unitCube_compl_closedCube d)
    have hW : ∀ j : Fin d → Fin 2, ∫⁻ ω, chaosMass ((cubeVol d).map (affMap (ballCorner j) 1)) (C ε) (X ε ω) ^ q ∂P
        ≤ ENNReal.ofReal (Real.exp (q * (q - 1) * c₃ / 2)) * Kc := fun j => by
      have h := hmap₃ hq (cubeVol d) hcov (ballCorner j) (hcorner j) 1 one_pos le_rfl ε hε hε1
      simp only [div_one, Real.log_one, mul_zero, zero_add] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hcube ε hε hε1) zero_le)
    calc ∫⁻ ω, chaosMass (volume.restrict (ball 0 1)) (C ε) (X ε ω) ^ q ∂P
        ≤ ∫⁻ ω, (∑ j : Fin d → Fin 2, chaosMass ((cubeVol d).map (affMap (ballCorner j) 1)) (C ε) (X ε ω)) ^ q ∂P :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (chaosMass_ball_one_le hF.measurable_C_diag
            (hF.measurable.comp (measurable_const.prodMk measurable_id))) hq0
      _ ≤ ∫⁻ ω, (2 ^ d : ℝ≥0∞) ^ (q - 1) * ∑ j : Fin d → Fin 2,
            chaosMass ((cubeVol d).map (affMap (ballCorner j) 1)) (C ε) (X ε ω) ^ q ∂P := lintegral_mono fun ω => by
          have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d → Fin 2))
            (fun j => chaosMass ((cubeVol d).map (affMap (ballCorner j) 1)) (C ε) (X ε ω)) hq
          simpa using this
      _ = (2 ^ d : ℝ≥0∞) ^ (q - 1) * ∑ j : Fin d → Fin 2,
            ∫⁻ ω, chaosMass ((cubeVol d).map (affMap (ballCorner j) 1)) (C ε) (X ε ω) ^ q ∂P := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
            lintegral_finsetSum']
          intro j _
          exact ((hF.measurable_chaosMassAt (ν := (cubeVol d).map (affMap (ballCorner j) 1))
            measurable_id).pow_const q).aemeasurable
      _ ≤ (2 ^ d : ℝ≥0∞) ^ (q - 1) * ∑ _j : Fin d → Fin 2,
            ENNReal.ofReal (Real.exp (q * (q - 1) * c₃ / 2)) * Kc :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hW j) zero_le
      _ = Kb := by simp [Kb, Finset.card_univ]
  -- the two regimes
  obtain ⟨c₁, hc₁, hmap₁⟩ := hX.lintegral_chaosMass_map_rpow_le R 1
  obtain ⟨c₂, hc₂, hlog₂⟩ := hX.logBound (R + 1)
  set V₁ := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  set K := max (Real.exp (q * (q - 1) * c₁ / 2) * Kb.toReal) (Real.exp (q * (q - 1) * c₂ / 2) * V₁ ^ q)
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), fun z hz r hr hr1 ε hε hε1 => ?_⟩
  have hF := hX.field ε hε hε1
  have hrpow : 0 ≤ r ^ xiExp d β q := Real.rpow_nonneg hr.le _
  rcases le_or_gt ε r with hεr | hεr
  · -- `ε ≤ r`: scaling
    have hν : (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) (closedBall 0 1)ᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_ball, inter_comm, ← sdiff_eq,
        sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
    have hfinB : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h := hmap₁ hq (volume.restrict (ball 0 1)) hν z hz r hr hr1 ε hε hεr
    have hb := hball (ε / r) (div_pos hε hr) ((div_le_one hr).2 hεr)
    calc ∫⁻ ω, chaosMass (volume.restrict (ball z r)) (C ε) (X ε ω) ^ q ∂P
        = ∫⁻ ω, (ENNReal.ofReal (r ^ d) *
            chaosMass ((volume.restrict (ball 0 1)).map (affMap z r)) (C ε) (X ε ω)) ^ q ∂P :=
          lintegral_congr fun ω => by
            rw [chaosMass_ball_eq z hr hF.measurable_C_diag (x := X ε ω)
              (show Measurable (X ε ω) from hF.measurable.comp (measurable_const.prodMk measurable_id))]
      _ = ENNReal.ofReal (r ^ d) ^ q *
            ∫⁻ ω, chaosMass ((volume.restrict (ball 0 1)).map (affMap z r)) (C ε) (X ε ω) ^ q ∂P := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (r ^ d) ^ q * (ENNReal.ofReal (Real.exp (q * (q - 1) * (β * Real.log (1 / r) + c₁) / 2)) *
            Kb) := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hb zero_le)) zero_le
      _ = ENNReal.ofReal (Real.exp (q * (q - 1) * c₁ / 2) * r ^ xiExp d β q) * Kb := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            pow_rpow_mul_exp_log_eq hr]
      _ ≤ ENNReal.ofReal (K * r ^ xiExp d β q) := by
          rw [← ENNReal.ofReal_toReal hKb.ne, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.exp (q * (q - 1) * c₁ / 2) * r ^ xiExp d β q * Kb.toReal
              = Real.exp (q * (q - 1) * c₁ / 2) * Kb.toReal * r ^ xiExp d β q := by ring
            _ ≤ K * r ^ xiExp d β q := mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow
  · -- `ε > r`: comparison with the field `0`
    have hZ := hF.const_mul 0
    have hCZ : Continuous (Function.uncurry fun s t : EuclideanSpace ℝ (Fin d) => (0 : ℝ) ^ 2 * C ε s t) := by
      exact continuous_const.mul (hX.cont ε hε hε1)
    have hfinB : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hνK : (volume.restrict (ball z r)) (closedBall z r)ᶜ = 0 := by
      rw [Measure.restrict_apply' measurableSet_ball, inter_comm, ← sdiff_eq,
        sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]
    have hlogr : 0 ≤ β * Real.log (1 / r) + c₂ :=
      add_nonneg (mul_nonneg hX.nonneg (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))) hc₂
    set cc : ℝ≥0 := ⟨_, hlogr⟩
    have hcc : (cc : ℝ) = β * Real.log (1 / r) + c₂ := rfl
    have hcomp : ∀ s ∈ closedBall z r, ∀ t ∈ closedBall z r,
        C ε s t ≤ (0 : ℝ) ^ 2 * C ε s t + (cc : ℝ) := by
      intro s hs t ht
      rw [hcc]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
      have hsR : ‖s‖ ≤ R + 1 := by
        have := norm_le_of_mem_closedBall hs; linarith [norm_sub_norm_le s z, mem_closedBall.1 hs,
          dist_eq_norm s z]
      have htR : ‖t‖ ≤ R + 1 := by
        have := norm_le_of_mem_closedBall ht; linarith [norm_sub_norm_le t z, mem_closedBall.1 ht,
          dist_eq_norm t z]
      have h := (abs_le.1 (hlog₂ ε hε hε1 s t hsR htR)).2
      have hl : Real.log (1 / max ε ‖s - t‖) ≤ Real.log (1 / r) := by
        refine Real.log_le_log (by positivity) ?_
        exact one_div_le_one_div_of_le hr (le_trans hεr.le (le_max_left _ _))
      have := mul_le_mul_of_nonneg_left hl hX.nonneg
      linarith
    have hK := lintegral_chaosMass_rpow_le hq (isCompact_closedBall z r) hνK hF hZ (hX.cont ε hε hε1) hCZ _ hcomp
    have hzero : ∀ ω, chaosMass (volume.restrict (ball z r)) (fun s t => (0 : ℝ) ^ 2 * C ε s t)
        (fun t => 0 * X ε ω t) = volume (ball z r) := fun ω => by
      unfold chaosMass chaosMassAt wick
      simp
    simp_rw [hzero] at hK
    rw [lintegral_const, measure_univ, mul_one] at hK
    refine hK.trans ?_
    have hd : 0 < d := by
      by_contra h0; push Not at h0
      have : d = 0 := by omega
      subst this; simp at hqβ; nlinarith [hX.nonneg]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [hcc, Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin,
      ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm (Real.exp _), pow_rpow_mul_exp_log_eq hr]
    calc Real.exp (q * (q - 1) * c₂ / 2) * r ^ xiExp d β q * V₁ ^ q
        = Real.exp (q * (q - 1) * c₂ / 2) * V₁ ^ q * r ^ xiExp d β q := by ring
      _ ≤ K * r ^ xiExp d β q := mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow

end LBMHigherDim
