import NonposCharge.Proofs.S08MeanVol
import NonposCharge.Proofs.S08MeanNum

/-!
# Proposition 8.5 (`prop:conc`), part 18: the bound for `V`

`one_scale`: the bound for one dyadic scale. `exists_V_bound`: `V ≤ A (s+1) + A' n E[dl]`, with `A` which does not depend on `η`, `n`, `m`, `λ`, the targets and the graphs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

/-- The arithmetic of the bound of Proposition 8.2 at the scale `2^{-(i-j)}`, for `i` beyond `kT`. -/
theorem beta_le {d b j m i : ℕ} {C c s lam Rn : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hs : 1 ≤ s) (hm : (m : ℝ) ≤ s) (hl1 : 1 ≤ lam) (hl : lam ≤ s) (hR : Rn ≤ Real.exp s)
    (hi : kT d b j m C s ≤ i) :
    j ≤ i ∧ C * (m + s + Real.log (lam + 1) + 1) ≤ ((i - j : ℕ) : ℝ) ∧
      C * Rn / ((i - j : ℕ) : ℝ) + C * lam * (2 : ℝ) ^ ((m : ℝ) - c * ((i - j : ℕ) : ℝ)) * (((i - j : ℕ) : ℝ) + s + 1) + C * Real.exp (-c * ((i - j : ℕ) : ℝ)) ≤
        2 * C * Real.exp s * (i : ℝ)⁻¹ + 3 * C * (((i : ℝ) ^ 3 + 1) * ((2 : ℝ) ^ (-(c / 2))) ^ i) := by
  have hes : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have hceil := Nat.le_ceil (4 * (C + 1) * Real.exp s)
  have h2j : 2 * j + ⌈4 * (C + 1) * Real.exp s⌉₊ ≤ i := by rw [kT] at hi; omega
  have hji : j ≤ i := by omega
  have h3 : 2 * (j : ℝ) + ⌈4 * (C + 1) * Real.exp s⌉₊ ≤ i := by exact_mod_cast h2j
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  set k : ℝ := ((i - j : ℕ) : ℝ) with hk
  have hk' : k = i - j := by rw [hk, Nat.cast_sub hji]
  have hCe : 0 ≤ C * Real.exp s := by positivity
  have hki : (i : ℝ) / 2 ≤ k := by nlinarith
  have hkle : k ≤ i := by linarith
  have he : Real.exp s ≤ i := by nlinarith
  have hk4 : 4 * C * Real.exp s ≤ k := by nlinarith [Real.exp_pos s]
  have hi0 : (0 : ℝ) < i := (Real.exp_pos s).trans_le he
  have hk0 : 0 < k := by linarith
  refine ⟨hji, ?_, ?_⟩
  · have h1 : Real.log (lam + 1) ≤ lam := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < lam + 1)]
    refine le_trans ?_ hk4
    rw [mul_comm 4 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  · set ρ : ℝ := (2 : ℝ) ^ (-(c / 2)) with hρ
    have hρi : ρ ^ i = (2 : ℝ) ^ (-(c / 2) * i) := by rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    have hck : c / 2 * i ≤ c * k := by nlinarith
    have t1 : C * Rn / k ≤ 2 * C * Real.exp s * (i : ℝ)⁻¹ := by
      rw [div_le_iff₀ hk0]
      have e1 : C * Rn ≤ C * Real.exp s := mul_le_mul_of_nonneg_left hR hC
      have e2 : 1 ≤ 2 * (i : ℝ)⁻¹ * k := by rw [mul_assoc, mul_comm (i : ℝ)⁻¹, ← div_eq_mul_inv, ← mul_div_assoc, one_le_div hi0]; linarith
      nlinarith [mul_le_mul_of_nonneg_left e2 hCe]
    have t2 : (2 : ℝ) ^ ((m : ℝ) - c * k) ≤ i * ρ ^ i := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, hρi]
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity) hi0.le
      refine le_trans ?_ he
      rw [Real.rpow_def_of_pos two_pos]
      exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])
    have t3 : Real.exp (-c * k) ≤ ρ ^ i := by
      rw [hρi, Real.rpow_def_of_pos two_pos]
      have : 0 ≤ c / 2 * i := by positivity
      exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])
    have hρ0 : 0 ≤ ρ ^ i := by positivity
    have t4 : C * lam * (2 : ℝ) ^ ((m : ℝ) - c * k) * (k + s + 1) ≤ 3 * C * ((i : ℝ) ^ 3 * ρ ^ i) := by
      calc C * lam * (2 : ℝ) ^ ((m : ℝ) - c * k) * (k + s + 1) ≤ C * i * (i * ρ ^ i) * (3 * i) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC) t2 (by positivity) (by positivity)) (by linarith) (by linarith) (by positivity)
        _ = _ := by ring
    have t5 : C * Real.exp (-c * k) ≤ 3 * C * ρ ^ i := (mul_le_mul_of_nonneg_left t3 hC).trans (by nlinarith [mul_nonneg hC hρ0])
    calc _ ≤ 2 * C * Real.exp s * (i : ℝ)⁻¹ + 3 * C * ((i : ℝ) ^ 3 * ρ ^ i) + 3 * C * ρ ^ i := add_le_add (add_le_add t1 t4) t5
      _ = _ := by ring

/-- the condition for the gain from the logarithm -/
theorem log_cond {d b m i : ℕ} {y : ℝ} (hy : y ≤ (2 : ℝ) ^ (b : ℝ)) (hi : k0 d b m ≤ i) : ((8 * 2 ^ m) ^ d : ℕ) * y * (2 : ℝ) ^ (-(i : ℝ) / 4) ≤ 1 := by
  have h1 : (((8 * 2 ^ m) ^ d : ℕ) : ℝ) = (2 : ℝ) ^ (((m + 3) * d : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]; push_cast; rw [pow_add]; norm_num [mul_comm]
  have h2 : (4 * ((m + 3) * d + b) : ℕ) ≤ i := by rw [k0] at hi; omega
  have h3 : 4 * ((((m + 3) * d : ℕ) : ℝ) + b) ≤ i := by exact_mod_cast h2
  calc _ ≤ (2 : ℝ) ^ (((m + 3) * d : ℕ) : ℝ) * (2 : ℝ) ^ (b : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / 4) := by
        rw [h1]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ ((((m + 3) * d : ℕ) : ℝ) + b + -(i : ℝ) / 4) := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

variable {d : ℕ} {K : NoiseKernel d}
variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {S : Setup K P} {ξ η : ℝ} {a : ℕ} {M : MarkData d} {G : ℕ → Set (Space d)} {k : ℕ}

/-- **One dyadic scale.** -/
theorem one_scale (hd : 3 ≤ d) (hξ : 0 < ξ) (hM : M.Valid) (hms : (M.m : ℝ) ≤ S.sN ξ η M.n) (hls : M.lam ≤ S.sN ξ η M.n) (hG : ∀ l, G l ∈ segGraphs d)
    {R : ℝ} (hR : IsKernelRadius K R) {j : ℕ} (hRj : R ≤ (2 : ℝ) ^ (j : ℝ)) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B) {b : ℕ} (hb : ξ * Ki K ≤ (2 : ℝ) ^ (b : ℝ))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {q : ℕ} (hq : C ≤ q) {v : ℝ} (hv : 0 ≤ v) (hv' : volume (Metric.closedBall (0 : Space d) (√d * 9 + R)) = ENNReal.ofReal v)
    (hocc : ∀ k : ℕ, C * (M.m + S.sN ξ η M.n + Real.log (M.lam + 1) + 1) ≤ k → (k : ℝ) ≤ M.n - C →
      P {ω | ¬ Good S ξ η a M (C * S.envR ξ η M.n / k + C * M.lam * (2 : ℝ) ^ ((M.m : ℝ) - c * k) * (k + S.sN ξ η M.n + 1)) C ((2 : ℝ) ^ (-(k : ℝ))) (lev S ω)} ≤
        ENNReal.ofReal (C * Real.exp (-c * k))) (i : ℕ) :
    ∫⁻ σ in dy i, ∫⁻ y, hypInt ((uni d M.m).prod (P.map (lev S))) (fun p => M0 S ξ η a M G k p (σ, y)) ≤
      ENNReal.ofReal (bsc d b j q M.m M.n (ξ ^ 2 * (B * Ki K)) C v ((2 : ℝ) ^ (-(c / 2))) (S.sN ξ η M.n) i) +
        ENNReal.ofReal (12 * (ξ ^ 2 * (B * Ki K)) * (C + 1)) * ∫⁻ ω, ENNReal.ofReal (dl S ξ η a M G k (lev S ω)) ∂P := by
  have hP := S.whiteNoise.isProbabilityMeasure
  have hΛ : IsProbabilityMeasure (P.map (lev S)) := by
    rw [isProbabilityMeasure_iff, Measure.map_apply (measurable_lev S) .univ, preimage_univ, measure_univ]
  have hKi := Ki_nonneg K
  set C₀ := ξ ^ 2 * (B * Ki K) with hC₀d
  have hC₀ : 0 ≤ C₀ := by positivity
  set s := S.sN ξ η M.n with hsd
  have hs : 1 ≤ s := S.one_le_sN ξ η M.n
  set ρ : ℝ := (2 : ℝ) ^ (-(c / 2)) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set μ := (uni d M.m).prod (P.map (lev S)) with hμ
  have hs0 : ∀ σ ∉ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1, ∀ (y : Space d) p, M0 S ξ η a M G k p (σ, y) = 0 := fun σ hσ y p =>
    M0_region hR hG p fun h => hσ h.1
  have hsD : ∀ σ, ∀ y ∉ Metric.closedBall (0 : Space d) (√d * 9 + R), ∀ p, M0 S ξ η a M G k p (σ, y) = 0 := fun σ y hy p =>
    M0_region hR hG p fun h => hy h.2
  -- the energy with the trivial bound for `θ`
  have hE1 : ∀ σ ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1, σ ∈ dy i → ∫⁻ y, ∫⁻ p, ENNReal.ofReal (M0 S ξ η a M G k p (σ, y) ^ 2) ∂μ ≤ ENNReal.ofReal (C₀ / σ) * 1 := fun σ hσ _ => by
    refine (lint_band hξ hM hG hR hB0 hB (uni d M.m) (P.map (lev S)) (T := fun _ => 1) (fun _ => zero_le_one) hσ fun f l _ _ x => ?_).trans_eq (by simp [hC₀d])
    rw [ENNReal.ofReal_one]; exact Occ.theta_le_one S ξ η a M _ _ _
  have coarse := scale_le volume μ hC₀ (memLp_M0 hξ hM hG μ) hE1 hs0
  have hf1 : 0 ≤ bsc d b j q M.m M.n C₀ C v ρ s i := bsc_nonneg d b j q M.m M.n hC₀ hC.le hv hρ0 s i
  by_cases hA : i < k0 d b M.m ∨ M.n ≤ i + q
  · refine le_add_right (coarse.trans ?_)
    rw [mul_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : 0 ≤ 36 * C₀ * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) := by positivity
    have hp2 : 0 ≤ 2 * v * (1 / 2 : ℝ) ^ i := by positivity
    have hp3 : 0 ≤ if i < kT d b j M.m C s then 12 * C₀ * (i : ℝ)⁻¹ else 0 := by split_ifs <;> positivity
    have hp4 : 0 ≤ if kT d b j M.m C s ≤ i then 24 * C₀ * C * Real.exp s * ((i : ℝ) ^ 2)⁻¹ else 0 := by split_ifs <;> positivity
    unfold bsc
    rcases hA with hA | hA
    · rw [ite_eq_left hA]
      have hp5 : 0 ≤ if M.n ≤ i + q then 2 * C₀ else 0 := by split_ifs <;> positivity
      linarith
    · rw [ite_eq_left hA]
      have hp5 : 0 ≤ if i < k0 d b M.m then 2 * C₀ else 0 := by split_ifs <;> positivity
      linarith
  · push Not at hA
    have hi1 : 1 ≤ i := by have := hA.1; rw [k0] at this; omega
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
    have fine : ∀ t : ℝ≥0∞, (∀ σ ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1, σ ∈ dy i → ∫⁻ y, ∫⁻ p, ENNReal.ofReal (M0 S ξ η a M G k p (σ, y) ^ 2) ∂μ ≤ ENNReal.ofReal (C₀ / σ) * t) →
        ∫⁻ σ in dy i, ∫⁻ y, hypInt μ (fun p => M0 S ξ η a M G k p (σ, y)) ≤ ENNReal.ofReal (2 * v * (1 / 2) ^ i) + ENNReal.ofReal (12 / i) * (ENNReal.ofReal C₀ * t) := fun t ht => by
      refine (scale_le_log volume μ hC₀ hi1 (memLp_M0 hξ hM hG μ) ht hs0 Metric.isClosed_closedBall.measurableSet hsD (B' := ((8 * 2 ^ M.m) ^ d : ℕ) * (ξ * Ki K)) (by positivity)
        (log_cond hb hA.1) fun σ hσ y => eLpNorm_M0 hd hξ hM hG _ hσ).trans_eq ?_
      rw [hv', ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]; ring
    have hn1 : ¬ i < k0 d b M.m := not_lt.2 hA.1
    have hn2 : ¬ M.n ≤ i + q := not_le.2 hA.2
    by_cases hT : i < kT d b j M.m C s
    · refine le_add_right ((fine 1 hE1).trans ?_)
      rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp : 0 ≤ 36 * C₀ * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) := by positivity
      rw [bsc, ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hT, ite_eq_right (not_le.2 hT)]
      have : 12 / (i : ℝ) * C₀ = 12 * C₀ * (i : ℝ)⁻¹ := by ring
      linarith
    · have hT' := not_lt.1 hT
      have hRn : S.envR ξ η M.n ≤ Real.exp s := by
        rw [hsd, Setup.sN, Real.exp_add, Real.exp_log (one_pos.trans_le (S.one_le_envR ξ η _))]
        exact le_mul_of_one_le_left (zero_le_one.trans (S.one_le_envR ξ η _)) (Real.one_le_exp zero_le_one)
      obtain ⟨hji, hk1, hβ⟩ := beta_le (c := c) hC.le hc hs hms hM.one_le hls hRn hT'
      set k' := i - j with hk'
      set β := C * S.envR ξ η M.n / (k' : ℝ) + C * M.lam * (2 : ℝ) ^ ((M.m : ℝ) - c * (k' : ℝ)) * ((k' : ℝ) + s + 1) with hβd
      have hβ0 : 0 ≤ β := by
        have := S.one_le_envR ξ η M.n
        have := hM.one_le
        positivity
      have hk2 : (k' : ℝ) ≤ M.n - C := by
        have : ((k' + q : ℕ) : ℝ) ≤ M.n := by exact_mod_cast (by omega : k' + q ≤ M.n)
        push_cast at this; linarith
      have hbad := hocc k' hk1 hk2
      set e := ∫⁻ ω, ENNReal.ofReal (dl S ξ η a M G k (lev S ω)) ∂P with he
      have hE2 : ∀ σ ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1, σ ∈ dy i → ∫⁻ y, ∫⁻ p, ENNReal.ofReal (M0 S ξ η a M G k p (σ, y) ^ 2) ∂μ ≤
          ENNReal.ofReal (C₀ / σ) * (ENNReal.ofReal (β + C * Real.exp (-c * k')) + ENNReal.ofReal (C + 1) * e) := fun σ hσ hσi => by
        have h0 : 0 < σ := (scale_pos _).trans hσ.1
        have hr : R * σ ≤ (2 : ℝ) ^ (-(k' : ℝ)) := by
          refine (mul_le_mul hRj hσi.2 h0.le (by positivity)).trans_eq ?_
          rw [← Real.rpow_add two_pos, hk', Nat.cast_sub hji]; congr 1; ring
        refine (lint_band hξ hM hG hR hB0 hB (uni d M.m) (P.map (lev S)) (T := Th S ξ η a M G k β C ((2 : ℝ) ^ (-(k' : ℝ)))) (fun f => Th_nonneg hξ hM hG hβ0 hC.le _ f) hσ
          fun f l _ hl x => theta_Th hξ hM hG hr hβ0 hC.le f hl x).trans (mul_le_mul_right ((lint_Th hξ hM hG hβ0 hC.le _).trans ?_) _)
        rw [ENNReal.ofReal_add hβ0 (by positivity), add_right_comm]
        exact add_le_add (add_le_add le_rfl hbad) le_rfl
      refine (fine _ hE2).trans ?_
      rw [mul_add, mul_add, ← add_assoc]
      refine add_le_add ?_ ?_
      · have hb0 : 0 ≤ β + C * Real.exp (-c * k') := by positivity
        rw [← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [bsc, ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hT, ite_eq_left hT']
        have h1 : 12 / (i : ℝ) * (C₀ * (β + C * Real.exp (-c * k'))) ≤ 12 / (i : ℝ) * (C₀ * (2 * C * Real.exp s * (i : ℝ)⁻¹ + 3 * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ hC₀) (by positivity)
        have h2 : 12 / (i : ℝ) * (C₀ * (3 * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i))) ≤ 36 * C₀ * C * (((i : ℝ) ^ 3 + 1) * ρ ^ i) := by
          have h3 : 12 / (i : ℝ) ≤ 12 := div_le_self (by norm_num) (by exact_mod_cast hi1)
          refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring)
        have h4 : 12 / (i : ℝ) * (C₀ * (2 * C * Real.exp s * (i : ℝ)⁻¹)) = 24 * C₀ * C * Real.exp s * ((i : ℝ) ^ 2)⁻¹ := by field_simp; ring
        rw [mul_add C₀ (2 * C * Real.exp s * (i : ℝ)⁻¹), mul_add (12 / (i : ℝ)) (C₀ * (2 * C * Real.exp s * (i : ℝ)⁻¹)), h4] at h1
        linarith
      · rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h3 : 12 / (i : ℝ) ≤ 12 := div_le_self (by norm_num) (by exact_mod_cast hi1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hC₀) (by linarith)

/-- **The bound for `V`.** -/
theorem exists_V_bound (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cpp : ℝ} (hC : IsFloorConst K Cpp) :
    ∃ A A' : ℝ, 0 < A ∧ 0 ≤ A' ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (M : MarkData d), M.Valid →
      (M.m : ℝ) ≤ S.sN ξ η M.n → M.lam ≤ S.sN ξ η M.n → ∀ (G : ℕ → Set (Space d)) (k : ℕ), (∀ l, G l ∈ segGraphs d) →
        ∫⁻ q, hypInt ((uni d M.m).prod (P.map (lev S))) (fun p => M0 S ξ η (expA ξ Cpp) M G k p q) ≤
          ENNReal.ofReal (A * (S.sN ξ η M.n + 1)) + ENNReal.ofReal (A' * M.n) * ∫⁻ ω, ENNReal.ofReal (dl S ξ η (expA ξ Cpp) M G k (lev S ω)) ∂P := by
  obtain ⟨c, C, hc, hC0, hocc⟩ := occupation_estimate hd K hξ hq hC
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨B, hB0, hB⟩ := exists_kernel_bound K
  have hKi := Ki_nonneg K
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (ξ * Ki K) (one_lt_two (α := ℝ))
  obtain ⟨q, hq'⟩ := exists_nat_ge C
  set C₀ := ξ ^ 2 * (B * Ki K) with hC₀d
  have hC₀ : 0 ≤ C₀ := by positivity
  set v := (volume (Metric.closedBall (0 : Space d) (√d * 9 + R))).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  have hρ1 : (2 : ℝ) ^ (-(c / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨A, hA, hsum⟩ := sum_bsc d b j q (ρ := (2 : ℝ) ^ (-(c / 2))) hC₀ hC0.le hv0 (by positivity) hρ1
  refine ⟨A, 12 * C₀ * (C + 1), hA, by positivity, fun η hη {Ω _ P} S M hM hms hls G k hG => ?_⟩
  have hs0 : ∀ σ ∉ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1, ∀ y : Space d, hypInt ((uni d M.m).prod (P.map (lev S))) (fun p => M0 S ξ η (expA ξ Cpp) M G k p (σ, y)) = 0 := fun σ hσ y =>
    hyp_zero _ (ae_of_all _ fun p => M0_region hR hG p fun h => hσ h.1)
  refine (lint_scales (n := M.n) (volume : Measure (Space d)) (fun q => hypInt ((uni d M.m).prod (P.map (lev S))) (fun p => M0 S ξ η (expA ξ Cpp) M G k p q)) hs0).trans ?_
  refine (Finset.sum_le_sum fun i _ => one_scale hd hξ hM hms hls hG hR (by rw [Real.rpow_natCast]; exact hj.le) hB0.le hB (by rw [Real.rpow_natCast]; exact hb.le) hc hC0 hq' hv0
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm (fun k hk hk' => ?_) i).trans ?_
  · refine le_trans (le_of_eq ?_) (hocc η hη S M hM k hk hk')
    simp only [Good, co_lev]
  · rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun i _ => bsc_nonneg d b j q M.m M.n hC₀ hC0.le hv0 (by positivity) _ i, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm (M.n : ℝ)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hsum M.m M.n _ (S.one_le_sN ξ η M.n) hms)) le_rfl

end NonposCharge.Proofs.Mean
