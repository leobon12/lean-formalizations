import ParameterizedWalk.Analysis.DecayBound

/-!
# Kernel integrals against measures with the decay bound (Paper Lemma 9.6)

For `σ` with (9.1) (`HasDecayBound σ δ A`, `A ≥ 0`), with `s = d - δ - α`:

* **(9.10)** `∫_{B_ε(x)} |x - y|^{-α} dσ(y) ≤ 2^α A/(1 - 2^{-s}) ε^{s}` for `0 ≤ α < d - δ`
  (`HasDecayBound.lintegral_ball_rpow_le`, Bochner form `integral_ball_rpow_le`, integrability
  `integrableOn_ball_rpow`);
* **(9.11)** `∫_{ℝ^d ∖ B_ε(x)} |x - y|^{-α} dσ(y) ≤ 2^{d-δ} A/(1 - 2^{s}) ε^{s}` for `α > d - δ`
  (`lintegral_compl_ball_rpow_le`, `integral_compl_ball_rpow_le`, `integrableOn_compl_ball_rpow`);
  the blueprint's constant `2^α A/(2^{α-d+δ} - 1)` is the same number.

Proof: dyadic majorants `|x-y|^{-α} ≤ Σ_n (ε 2^{-n-1})^{-α} 1_{B̄(x, ε 2^{-n})}(y)` (resp.
`Σ_n (ε 2^n)^{-α} 1_{B(x, ε 2^{n+1})}(y)`), `lintegral_tsum` and a geometric series.
-/

open MeasureTheory Metric Filter Set Function
open scoped Topology NNReal ENNReal

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- Measurability of `y ↦ ‖x - y‖^{-α}`. -/
theorem measurable_norm_sub_rpow (x : Euc d) (α : ℝ) : Measurable fun y : Euc d => ‖x - y‖ ^ (-α) :=
  (measurable_const.sub measurable_id).norm.pow_const _

/-- The term of the inner dyadic sum. -/
theorem dyadic_inner_term {ε : ℝ} (hε : 0 < ε) (α t A : ℝ) (n : ℕ) :
    (ε / 2 ^ (n + 1)) ^ (-α) * (A * (ε / 2 ^ n) ^ t) =
      2 ^ α * A * ε ^ (t - α) * ((2 : ℝ) ^ (-(t - α))) ^ n := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hεn : 0 < ε / 2 ^ n := div_pos hε h2n
  have h1 : ε / 2 ^ (n + 1) = ε / 2 ^ n / 2 := by rw [pow_succ, div_div]
  rw [h1, Real.div_rpow hεn.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (ε / 2 ^ n) ^ (-α) * (ε / 2 ^ n) ^ t = (ε / 2 ^ n) ^ (t - α) := by
    rw [← Real.rpow_add hεn]; ring_nf
  have h4 : (ε / 2 ^ n) ^ (t - α) = ε ^ (t - α) * ((2 : ℝ) ^ (-(t - α))) ^ n := by
    rw [Real.div_rpow hε.le h2n.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_eq_mul_inv]
  have h2α : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos (by norm_num) _
  calc (ε / 2 ^ n) ^ (-α) / (2 ^ α)⁻¹ * (A * (ε / 2 ^ n) ^ t)
      = 2 ^ α * A * ((ε / 2 ^ n) ^ (-α) * (ε / 2 ^ n) ^ t) := by
        field_simp
    _ = 2 ^ α * A * ε ^ (t - α) * ((2 : ℝ) ^ (-(t - α))) ^ n := by rw [h3, h4]; ring

/-- The term of the outer dyadic sum. -/
theorem dyadic_outer_term {ε : ℝ} (hε : 0 < ε) (α t A : ℝ) (n : ℕ) :
    (ε * 2 ^ n) ^ (-α) * (A * (ε * 2 ^ (n + 1)) ^ t) =
      2 ^ t * A * ε ^ (t - α) * ((2 : ℝ) ^ (t - α)) ^ n := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hεn : 0 < ε * 2 ^ n := mul_pos hε h2n
  have h1 : ε * 2 ^ (n + 1) = ε * 2 ^ n * 2 := by rw [pow_succ, mul_assoc]
  rw [h1, Real.mul_rpow hεn.le (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (ε * 2 ^ n) ^ (-α) * (ε * 2 ^ n) ^ t = (ε * 2 ^ n) ^ (t - α) := by
    rw [← Real.rpow_add hεn]; ring_nf
  have h4 : (ε * 2 ^ n) ^ (t - α) = ε ^ (t - α) * ((2 : ℝ) ^ (t - α)) ^ n := by
    rw [Real.mul_rpow hε.le h2n.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (n : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  calc (ε * 2 ^ n) ^ (-α) * (A * ((ε * 2 ^ n) ^ t * 2 ^ t))
      = 2 ^ t * A * ((ε * 2 ^ n) ^ (-α) * (ε * 2 ^ n) ^ t) := by ring
    _ = 2 ^ t * A * ε ^ (t - α) * ((2 : ℝ) ^ (t - α)) ^ n := by rw [h3, h4]; ring

/-- A geometric series in `ℝ≥0∞`: `Σ ofReal(K qⁿ) = ofReal(K/(1 - q))` for `K ≥ 0`, `0 ≤ q < 1`. -/
theorem tsum_ofReal_mul_geometric {K q : ℝ} (hK : 0 ≤ K) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, ENNReal.ofReal (K * q ^ n) = ENNReal.ofReal (K / (1 - q)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hK (pow_nonneg hq0 n))
    ((summable_geometric_of_lt_one hq0 hq1).mul_left K), tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

namespace HasDecayBound

variable {σ : Measure (Euc d)} {δ A : ℝ}

/-- **(9.10)** (Paper Lemma 9.6), lower-integral form. -/
theorem lintegral_ball_rpow_le (h : HasDecayBound σ δ A) (hA : 0 ≤ A) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < (d : ℝ) - δ) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y in ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ ≤
      ENNReal.ofReal (2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * ε ^ ((d : ℝ) - δ - α)) := by
  set s := (d : ℝ) - δ - α with hsdef
  have hs : 0 < s := by rw [hsdef]; linarith
  set q : ℝ := 2 ^ (-s) with hqdef
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hatom : σ {x} = 0 := h.measure_singleton (by linarith) x
  -- the dyadic majorant
  set g : ℕ → Euc d → ℝ≥0∞ := fun n => (closedBall x (ε / 2 ^ n)).indicator
    fun _ => ENNReal.ofReal ((ε / 2 ^ (n + 1)) ^ (-α)) with hg
  have hmaj : ∀ y ∈ ball x ε, y ≠ x → ENNReal.ofReal (‖x - y‖ ^ (-α)) ≤ ∑' n, g n y := by
    intro y hy hyx
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyx))
    have hlt : ‖x - y‖ < ε := by rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy; exact hy
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ ε / ‖x - y‖ by
      rw [le_div_iff₀ hpos]; linarith) (show (1 : ℝ) < 2 by norm_num)
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hle : ‖x - y‖ ≤ ε / 2 ^ n := by
      rw [le_div_iff₀ h2n]; rw [le_div_iff₀ hpos] at hn1; linarith
    have hgt : ε / 2 ^ (n + 1) < ‖x - y‖ := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hpos] at hn2; linarith
    refine le_trans ?_ (ENNReal.le_tsum n)
    have hmem : y ∈ closedBall x (ε / 2 ^ n) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hle
    rw [hg]
    simp only [indicator_of_mem hmem]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le (by linarith))
  have hgm : ∀ n, Measurable (g n) := fun n => measurable_const.indicator measurableSet_closedBall
  calc ∫⁻ y in ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ
      ≤ ∫⁻ y in ball x ε, ∑' n, g n y ∂σ := by
        refine lintegral_mono_ae ?_
        have hae : ∀ᵐ y ∂(σ.restrict (ball x ε)), y ≠ x := by
          rw [ae_iff]
          simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
          exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hatom.le)
        filter_upwards [hae, ae_restrict_mem measurableSet_ball] with y hyx hy
        exact hmaj y hy hyx
    _ ≤ ∫⁻ y, ∑' n, g n y ∂σ := setLIntegral_le_lintegral _ _
    _ = ∑' n, ∫⁻ y, g n y ∂σ := lintegral_tsum fun n => (hgm n).aemeasurable
    _ = ∑' n, ENNReal.ofReal ((ε / 2 ^ (n + 1)) ^ (-α)) * σ (closedBall x (ε / 2 ^ n)) := by
        congr 1; funext n
        rw [hg, lintegral_indicator_const measurableSet_closedBall]
    _ ≤ ∑' n, ENNReal.ofReal ((ε / 2 ^ (n + 1)) ^ (-α)) *
          ENNReal.ofReal (A * (ε / 2 ^ n) ^ ((d : ℝ) - δ)) := by
        gcongr with n
        exact h.measure_closedBall_le x (by positivity)
    _ = ∑' n : ℕ, ENNReal.ofReal (2 ^ α * A * ε ^ s * q ^ n) := by
        congr 1; funext n
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), dyadic_inner_term hε]
    _ = ENNReal.ofReal (2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * ε ^ ((d : ℝ) - δ - α)) := by
        rw [tsum_ofReal_mul_geometric (by positivity) hq0 hq1]
        congr 1
        rw [hqdef, hsdef]
        ring

/-- **(9.11)** (Paper Lemma 9.6), lower-integral form, for `α > d - δ`. -/
theorem lintegral_compl_ball_rpow_le (h : HasDecayBound σ δ A) (hA : 0 ≤ A) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : (d : ℝ) - δ < α) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y in (ball x ε)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ ((d : ℝ) - δ - α)) *
        ε ^ ((d : ℝ) - δ - α)) := by
  set t := (d : ℝ) - δ with htdef
  set q : ℝ := 2 ^ (t - α) with hqdef
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set g : ℕ → Euc d → ℝ≥0∞ := fun n => (ball x (ε * 2 ^ (n + 1))).indicator
    fun _ => ENNReal.ofReal ((ε * 2 ^ n) ^ (-α)) with hg
  have hmaj : ∀ y ∈ (ball x ε)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-α)) ≤ ∑' n, g n y := by
    intro y hy
    have hge : ε ≤ ‖x - y‖ := by
      rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy; exact hy
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ ‖x - y‖ / ε by
      rw [le_div_iff₀ hε]; linarith) (show (1 : ℝ) < 2 by norm_num)
    have hle : ε * 2 ^ n ≤ ‖x - y‖ := by rw [le_div_iff₀ hε] at hn1; linarith
    have hlt : ‖x - y‖ < ε * 2 ^ (n + 1) := by rw [div_lt_iff₀ hε] at hn2; linarith
    refine le_trans ?_ (ENNReal.le_tsum n)
    have hmem : y ∈ ball x (ε * 2 ^ (n + 1)) := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
    rw [hg]
    simp only [indicator_of_mem hmem]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith))
  have hgm : ∀ n, Measurable (g n) := fun n => measurable_const.indicator measurableSet_ball
  calc ∫⁻ y in (ball x ε)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ
      ≤ ∫⁻ y in (ball x ε)ᶜ, ∑' n, g n y ∂σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        exact hmaj y hy
    _ ≤ ∫⁻ y, ∑' n, g n y ∂σ := setLIntegral_le_lintegral _ _
    _ = ∑' n, ∫⁻ y, g n y ∂σ := lintegral_tsum fun n => (hgm n).aemeasurable
    _ = ∑' n, ENNReal.ofReal ((ε * 2 ^ n) ^ (-α)) * σ (ball x (ε * 2 ^ (n + 1))) := by
        congr 1; funext n
        rw [hg, lintegral_indicator_const measurableSet_ball]
    _ ≤ ∑' n, ENNReal.ofReal ((ε * 2 ^ n) ^ (-α)) * ENNReal.ofReal (A * (ε * 2 ^ (n + 1)) ^ t) := by
        gcongr with n
        exact h x _ (by positivity)
    _ = ∑' n : ℕ, ENNReal.ofReal (2 ^ t * A * ε ^ (t - α) * q ^ n) := by
        congr 1; funext n
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), dyadic_outer_term hε]
    _ = ENNReal.ofReal (2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ ((d : ℝ) - δ - α)) *
          ε ^ ((d : ℝ) - δ - α)) := by
        rw [tsum_ofReal_mul_geometric (by positivity) hq0 hq1]
        congr 1
        rw [hqdef, htdef]
        ring

theorem integrableOn_ball_rpow (h : HasDecayBound σ δ A) (hA : 0 ≤ A) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < (d : ℝ) - δ) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => ‖x - y‖ ^ (-α)) (ball x ε) σ := by
  refine ⟨(measurable_norm_sub_rpow x α).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  exact (h.lintegral_ball_rpow_le hA hα0 hα x hε).trans_lt ENNReal.ofReal_lt_top

theorem integrableOn_compl_ball_rpow (h : HasDecayBound σ δ A) (hA : 0 ≤ A) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : (d : ℝ) - δ < α) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => ‖x - y‖ ^ (-α)) (ball x ε)ᶜ σ := by
  refine ⟨(measurable_norm_sub_rpow x α).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  exact (h.lintegral_compl_ball_rpow_le hA hα0 hα x hε).trans_lt ENNReal.ofReal_lt_top

/-- **(9.10)**, Bochner form. -/
theorem integral_ball_rpow_le (h : HasDecayBound σ δ A) (hA : 0 ≤ A) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < (d : ℝ) - δ) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in ball x ε, ‖x - y‖ ^ (-α) ∂σ ≤
      2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * ε ^ ((d : ℝ) - δ - α) := by
  have hq1 : (2 : ℝ) ^ (-((d : ℝ) - δ - α)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 ≤ 2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * ε ^ ((d : ℝ) - δ - α) :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hA) (by linarith))
      (Real.rpow_nonneg hε.le _)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)
    (measurable_norm_sub_rpow x α).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hK (h.lintegral_ball_rpow_le hA hα0 hα x hε)

/-- **(9.11)**, Bochner form. -/
theorem integral_compl_ball_rpow_le (h : HasDecayBound σ δ A) (hA : 0 ≤ A) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : (d : ℝ) - δ < α) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in (ball x ε)ᶜ, ‖x - y‖ ^ (-α) ∂σ ≤
      2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ ((d : ℝ) - δ - α)) * ε ^ ((d : ℝ) - δ - α) := by
  have hq1 : (2 : ℝ) ^ ((d : ℝ) - δ - α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 ≤ 2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ ((d : ℝ) - δ - α)) * ε ^ ((d : ℝ) - δ - α) :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hA) (by linarith))
      (Real.rpow_nonneg hε.le _)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)
    (measurable_norm_sub_rpow x α).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hK (h.lintegral_compl_ball_rpow_le hA hα0 hα x hε)

end HasDecayBound

end ParameterizedWalk
