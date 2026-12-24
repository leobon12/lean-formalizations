import ChargeContinuity.C7Log
import ChargeContinuity.C7Mass
import ChargeContinuity.SkelCB

/-!
# The energy of the mass part of the gradient is `O(log R + 1)`

`main : Skel.StC7 d`. The radius factor is `C' =` a radius of the support of `K`. At the scale `σ ∈ (2^{-(i+1)}, 2^{-i}]` the bound is trivial for `i < C(m+1)`, `C/i` for `i < Ce^{log R + 1}`, and beyond this the hypothesis on small balls is used with `k = i`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open NonposCharge.Proofs (scale_pos)
open NonposCharge.Proofs.Mean (hypInt hyp_zero dy bsc bsc_nonneg sum_bsc k0 kT beta_le Ki Ki_nonneg scale_le lint_scales exists_kernel_bound)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped NNReal ENNReal

namespace ChargeContinuity.C7

theorem msh_eq (k : ℕ) : msh k = (2 : ℝ) ^ (-(k : ℝ)) := by rw [msh, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]

/-- An event off probability `p` gives a function `T`, `β` on the event and `1` outside, with mean `≤ β + p`. The event need not be measurable. -/
theorem exists_T {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {A : Y → Prop} {p β : ℝ} (hp : 0 ≤ p) (hβ : 0 ≤ β) (h : Off μ p A) :
    ∃ T : Y → ℝ, (∀ y, 0 ≤ T y) ∧ (∀ y, T y = 1 ∨ (T y = β ∧ A y)) ∧ ∫⁻ y, ENNReal.ofReal (T y) ∂μ ≤ ENNReal.ofReal (β + p) := by
  classical
  set E := toMeasurable μ {y | ¬ A y} with hE
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  refine ⟨fun y => if y ∈ E then 1 else β, fun y => by beta_reduce; split_ifs <;> positivity, fun y => ?_, ?_⟩
  · by_cases hy : y ∈ E
    · exact Or.inl (ite_eq_left hy)
    · exact Or.inr ⟨ite_eq_right hy, by_contra fun h2 => hy (subset_toMeasurable _ _ h2)⟩
  · refine (lintegral_mono (g := fun y => ENNReal.ofReal β + E.indicator (fun _ => 1) y) fun y => ?_).trans ?_
    · by_cases hy : y ∈ E
      · simp [hy]
      · simp [hy]
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_const hEm, one_mul, hE, measure_toMeasurable, ENNReal.ofReal_add hβ hp]
      exact add_le_add le_rfl h

/-- the condition for the gain from the logarithm -/
theorem log_cond {d b m i : ℕ} {y : ℝ} (hy : y ≤ (2 : ℝ) ^ b) (hi : k0 (2 * d) (2 * b) m ≤ i) : (2 : ℝ) ^ (d * m) * y ≤ (2 : ℝ) ^ ((i : ℝ) / 8) := by
  have h2 : 8 * (d * m + b) ≤ i := by
    rw [k0] at hi
    have : 4 * ((m + 3) * (2 * d) + 2 * b) = 8 * (d * m + b) + 24 * d := by ring
    omega
  have h3 : 8 * (((d * m + b : ℕ) : ℝ)) ≤ i := by exact_mod_cast h2
  calc _ ≤ (2 : ℝ) ^ (d * m) * (2 : ℝ) ^ b := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = (2 : ℝ) ^ ((d * m + b : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_add]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

variable {d : ℕ} [NeZero d]

/-- **One dyadic scale.** -/
theorem one_scale {K : NoiseKernel d} {Rk B b c C : ℝ} (hRk : IsKernelRadius K Rk) (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B) (hc : 0 < c) (hC : 0 < C) {b₁ : ℕ} (hb₁ : (vb d)⁻¹ * (b * Ki K) ≤ (2 : ℝ) ^ b₁)
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {ν : Y → Measure (Space d)} (hν : Measurable ν) (hν1 : ∀ y, ν y univ ≤ 1) (hνV : ∀ y, ν y (V3c d)ᶜ = 0)
    {t lam R : ℝ} {m : ℕ} (ht : 0 < t) (htb : t ≤ b) (hR : 1 ≤ R) (hl : 1 ≤ lam) (hm : (m : ℝ) ≤ Real.log R + 1) (hls : lam ≤ Real.log R + 1)
    (hocc : ∀ k : ℕ, C * (Real.log R + 1) ≤ k → Off μ (C * Real.exp (-(c * k))) fun y => ∀ x : Space d, ν y (Metric.closedBall x (Rk * msh k)) ≤ ENNReal.ofReal (C * R / k + C * lam * m * (2 : ℝ) ^ ((m : ℝ) - c * k)))
    (L i : ℕ) :
    ∫⁻ σ in dy i, ∫⁻ y, hypInt ((tru d m).prod μ) (fun p => Mden K t L p.1 (ν p.2) (σ, y)) ≤
      ENNReal.ofReal (bsc (2 * d) (2 * b₁) 0 0 m L (2 * (b ^ 2 * (B * Ki K))) C 0 ((2 : ℝ) ^ (-(c / 2))) (Real.log R + 1) i +
        2 * (volume (Metric.closedBall (0 : Space d) (6 * √d + 1 + Rk))).toReal * ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ i) := by
  have hKi := Ki_nonneg K
  set A := b ^ 2 * (B * Ki K) with hA
  have hA0 : 0 ≤ A := by positivity
  set s := Real.log R + 1 with hs
  have hs1 : 1 ≤ s := by linarith [Real.log_nonneg hR]
  set v := (volume (Metric.closedBall (0 : Space d) (6 * √d + 1 + Rk))).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hv' : volume (Metric.closedBall (0 : Space d) (6 * √d + 1 + Rk)) = ENNReal.ofReal v := (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  set ρ : ℝ := (2 : ℝ) ^ (-(c / 2)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hp6 : 0 ≤ ((i : ℝ) ^ 3 + 1) * ρ ^ i := by positivity
  have hp7 : 0 ≤ 2 * v * r ^ i := by positivity
  have hs0 : ∀ σ ∉ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1, ∀ (y : Space d) (p : Space d × Y), Mden K t L p.1 (ν p.2) (σ, y) = 0 := fun σ hσ y p => M_zero_scale _ _ hσ
  -- the energy with a bound `T` for the balls
  have hE : ∀ T : Y → ℝ, (∀ y, 0 ≤ T y) → (∀ y x, ν y (Metric.closedBall x (Rk * msh i)) ≤ ENNReal.ofReal (T y)) → ∀ σ ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1, σ ∈ dy i →
      ∫⁻ y, ∫⁻ p, ENNReal.ofReal (Mden K t L p.1 (ν p.2) (σ, y) ^ 2) ∂((tru d m).prod μ) ≤ ENNReal.ofReal (A / σ) * ∫⁻ y, ENNReal.ofReal (T y) ∂μ := fun T hT0 hT σ hσ hσi => by
    have h0 : 0 < σ := (scale_pos _).trans hσ.1
    refine (lint_band μ hν hν1 ht.le m hRk hB0 hB hT0 hσ fun y x => (measure_mono (Metric.closedBall_subset_closedBall ?_)).trans (hT y x)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    · rw [msh_eq]; exact mul_le_mul_of_nonneg_left hσi.2 (zero_le_one.trans hRk.1)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le htb 2) (by positivity)) h0.le
  have hE1 : ∀ σ ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1, σ ∈ dy i → ∫⁻ y, ∫⁻ p, ENNReal.ofReal (Mden K t L p.1 (ν p.2) (σ, y) ^ 2) ∂((tru d m).prod μ) ≤ ENNReal.ofReal (A / σ) * 1 := fun σ hσ hσi => by
    refine (hE (fun _ => 1) (fun _ => zero_le_one) (fun y x => ?_) σ hσ hσi).trans_eq (by simp)
    rw [ENNReal.ofReal_one]; exact (measure_mono (subset_univ _)).trans (hν1 y)
  by_cases hi : i < k0 (2 * d) (2 * b₁) m
  · refine (scale_le volume _ hA0 (memLp_M μ hν hν1 ht.le m) hE1 hs0).trans ?_
    rw [mul_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold bsc
    rw [ite_eq_left hi]
    have q3 : 0 ≤ if i < kT (2 * d) (2 * b₁) 0 m C s then 12 * (2 * A) * (i : ℝ)⁻¹ else 0 := by split_ifs <;> positivity
    have q4 : 0 ≤ if kT (2 * d) (2 * b₁) 0 m C s ≤ i then 24 * (2 * A) * C * Real.exp s * ((i : ℝ) ^ 2)⁻¹ else 0 := by split_ifs <;> positivity
    have q5 : 0 ≤ if L ≤ i + 0 then 2 * (2 * A) else 0 := by split_ifs <;> positivity
    have q6 : 0 ≤ 36 * (2 * A) * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) := by positivity
    linarith
  · have hi' := not_lt.1 hi
    have hi1 : 1 ≤ i := by rw [k0] at hi'; omega
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
    have q5 : 0 ≤ if L ≤ i + 0 then 2 * (2 * A) else 0 := by split_ifs <;> positivity
    have h24 : 24 / (i : ℝ) ≤ 24 := div_le_self (by norm_num) (by exact_mod_cast hi1)
    have fine : ∀ x : ℝ, 0 ≤ x → (∀ σ ∈ Ioo ((2 : ℝ) ^ (-(L : ℝ))) 1, σ ∈ dy i → ∫⁻ y, ∫⁻ p, ENNReal.ofReal (Mden K t L p.1 (ν p.2) (σ, y) ^ 2) ∂((tru d m).prod μ) ≤ ENNReal.ofReal (A / σ) * ENNReal.ofReal x) →
        ∫⁻ σ in dy i, ∫⁻ y, hypInt ((tru d m).prod μ) (fun p => Mden K t L p.1 (ν p.2) (σ, y)) ≤ ENNReal.ofReal (24 / i * (A * x) + 2 * v * r ^ i) := fun x hx hxE => by
      refine (scale_le_log volume ((tru d m).prod μ) hA0 hi1 (memLp_M μ hν hν1 ht.le m) hxE (fun σ hσ y => ae_of_all _ (hs0 σ hσ y))
        (Metric.isClosed_closedBall (x := (0 : Space d)) (ε := 6 * √d + 1 + Rk)).measurableSet (fun σ _ y hy => ?_) (log_cond hb₁ hi') fun σ hσ y => ?_).trans_eq ?_
      · have h1 : ∀ᵐ p ∂((tru d m).prod μ), ‖p.1‖ ≤ 1 := Measure.quasiMeasurePreserving_fst.ae (tru_norm m)
        filter_upwards [h1] with p hp
        exact M_zero_space (ν p.2) hRk (hνV p.2) hp hy
      · refine (eLpNorm_M μ hν hν1 ht.le m (q := (σ, y)) hσ).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc]
        have := (vb_pos (d := d)).le
        gcongr
      · rw [hv', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have : (2 : ℝ) ^ (-(i : ℝ) / 2) = r ^ i := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
        rw [this]; ring
    by_cases hT : i < kT (2 * d) (2 * b₁) 0 m C s
    · refine (fine 1 zero_le_one (by simpa using hE1)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [bsc, ite_eq_right hi, ite_eq_left hT, ite_eq_right (not_le.2 hT)]
      have q6 : 0 ≤ 36 * (2 * A) * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) := by positivity
      have : 24 / (i : ℝ) * (A * 1) = 12 * (2 * A) * (i : ℝ)⁻¹ := by ring
      linarith
    · have hT' := not_lt.1 hT
      have hRe : R ≤ Real.exp s := by
        rw [hs, Real.exp_add, Real.exp_log (one_pos.trans_le hR)]
        exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp zero_le_one)
      obtain ⟨-, hk1, hβ⟩ := beta_le (c := c) hC.le hc hs1 hm hl hls hRe hT'
      rw [Nat.sub_zero] at hk1 hβ
      have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
      have hl0 : 0 ≤ Real.log (lam + 1) := Real.log_nonneg (by linarith)
      have hoc := hocc i (le_trans (mul_le_mul_of_nonneg_left (by linarith) hC.le) hk1)
      set β := C * R / (i : ℝ) + C * lam * m * (2 : ℝ) ^ ((m : ℝ) - c * i) with hβd
      have hβ0 : 0 ≤ β := by positivity
      obtain ⟨T, hT0, hT1, hTi⟩ := exists_T μ (by positivity) hβ0 hoc
      have hx : β + C * Real.exp (-(c * i)) ≤ 2 * C * Real.exp s * (i : ℝ)⁻¹ + 3 * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) := by
        refine le_trans ?_ hβ
        rw [neg_mul]
        refine add_le_add (add_le_add le_rfl ?_) le_rfl
        rw [mul_right_comm (C * lam)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine (fine (β + C * Real.exp (-(c * i))) (by positivity) fun σ hσ hσi => (hE T hT0 (fun y x => ?_) σ hσ hσi).trans (mul_le_mul_right hTi _)).trans (ENNReal.ofReal_le_ofReal ?_)
      · rcases hT1 y with h | ⟨h, h2⟩
        · rw [h, ENNReal.ofReal_one]; exact (measure_mono (subset_univ _)).trans (hν1 y)
        · rw [h]; exact h2 x
      · rw [bsc, ite_eq_right hi, ite_eq_right hT, ite_eq_left hT']
        have h1 : 24 / (i : ℝ) * (A * (β + C * Real.exp (-(c * i)))) ≤ 24 / (i : ℝ) * (A * (2 * C * Real.exp s * (i : ℝ)⁻¹)) + 24 / (i : ℝ) * (A * (3 * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i))) := by
          rw [← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hA0) (by positivity)
        have h2 : 24 / (i : ℝ) * (A * (3 * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i))) ≤ 36 * (2 * A) * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) :=
          (mul_le_mul_of_nonneg_right h24 (by positivity)).trans_eq (by ring)
        have h3 : 24 / (i : ℝ) * (A * (2 * C * Real.exp s * (i : ℝ)⁻¹)) = 24 * (2 * A) * C * Real.exp s * ((i : ℝ) ^ 2)⁻¹ := by field_simp
        linarith

/-- **`StC7`.** The energy of the mass part of the gradient is `≤ C(log R + 1)`, uniformly in `L`. -/
theorem main : Skel.StC7 d := by
  intro K
  obtain ⟨Rk, hRk⟩ := exists_isKernelRadius K
  obtain ⟨B, hB0, hB⟩ := exists_kernel_bound K
  refine ⟨Rk, one_pos.trans_le hRk.1, fun b c C hb hc hC => ?_⟩
  have hKi := Ki_nonneg K
  obtain ⟨b₁, hb₁⟩ := pow_unbounded_of_one_lt ((vb d)⁻¹ * (b * Ki K)) (one_lt_two (α := ℝ))
  set v := (volume (Metric.closedBall (0 : Space d) (6 * √d + 1 + Rk))).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hρ1 : (2 : ℝ) ^ (-(c / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hA0 : 0 ≤ 2 * (b ^ 2 * (B * Ki K)) := by positivity
  obtain ⟨A, hA, hsum⟩ := sum_bsc (2 * d) (2 * b₁) 0 0 hA0 hC.le le_rfl (by positivity) hρ1
  have hG0 : 0 ≤ 2 * v * (1 - r)⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
  refine ⟨2 * A + 2 * v * (1 - r)⁻¹, by positivity, fun {Y _} μ _ ν hν hν1 hνV t lam R m ht htb hR hm hl hlm hocc L => ?_⟩
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ Real.log R + 1 := by linarith [Real.log_nonneg hR]
  have hms : (m : ℝ) ≤ Real.log R + 1 := by nlinarith
  have hls : lam ≤ Real.log R + 1 := by nlinarith
  refine (lint_scales (n := L) (volume : Measure (Space d)) (fun q => hypInt ((tru d m).prod μ) (fun p => Mden K t L p.1 (ν p.2) q)) fun σ hσ y =>
    hyp_zero _ (ae_of_all _ fun p => M_zero_scale _ _ hσ)).trans ?_
  refine (Finset.sum_le_sum fun i _ => one_scale hRk hB0.le hB hc hC hb₁.le μ hν hν1 hνV ht htb hR hl hms hls hocc L i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (bsc_nonneg _ _ _ _ _ _ hA0 hC.le le_rfl (by positivity) _ i) (by positivity), Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hsum m L (Real.log R + 1) hs1 hms
  have h2 : ∑ i ∈ Finset.range L, r ^ i ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun i _ => by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * v)
  have h4 : 2 * v * (1 - r)⁻¹ ≤ 2 * v * (1 - r)⁻¹ * (Real.log R + 1) := le_mul_of_one_le_right hG0 hs1
  have h5 : A * (Real.log R + 1 + 1) ≤ A * (2 * (Real.log R + 1)) := mul_le_mul_of_nonneg_left (by linarith) hA.le
  linarith

end ChargeContinuity.C7
