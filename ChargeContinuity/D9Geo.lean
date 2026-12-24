import ChargeContinuity.SkelDDef
import ChargeContinuity.A2Main

/-!
# `StD9`, part 2: tails of the averages, the trial balls, finite unions

* `avg_tail`: `|h_k(x)| ≤ M(k+1)` for all `|x| ≤ R`, off a given probability, with one `M` for all `k`.
* `exists_balls`: `J` balls of a dyadic radius `2^{-k} ≥ 1/(G(J+1)²)` in `B(z₀,r₀)` with the distances of `Sep.lemma12_balls`.
* `off_finset`: a finite union bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.D9
variable {d : ℕ}

/-! ### Finite unions -/

theorem off_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι) {A : ι → Ω → Prop} {p : ℝ} (h : ∀ i ∈ s, Off P p (A i)) : Off P (s.card * p) fun ω => ∀ i ∈ s, A i ω := by
  rw [Off, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h1 : {ω | ¬ ∀ i ∈ s, A i ω} ⊆ ⋃ i ∈ s, {ω | ¬ A i ω} := fun ω hω => by
    obtain ⟨i, hi, h2⟩ := by simpa only [mem_ofPred_eq, not_forall, exists_prop] using hω
    exact mem_biUnion hi h2
  refine (measure_mono h1).trans ((measure_biUnion_finset_le s _).trans ((Finset.sum_le_sum h).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Tails -/

theorem exists_small {c C ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ B : ℝ, 0 < B ∧ C * Real.exp (C - c * B ^ 2) ≤ ε := by
  have h1 : Tendsto (fun u : ℝ => C * Real.exp (C + -c * u ^ 2)) atTop (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact tendsto_atBot_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_neg_of_pos hc))
  rw [mul_zero] at h1
  obtain ⟨u, h2, h3⟩ := ((h1.eventually_le_const hε).and (eventually_gt_atTop 0)).exists
  exact ⟨u, h3, by simpa [sub_eq_add_neg] using h2⟩

variable [NeZero d]

theorem avg_tail (K : NoiseKernel d) (hd : 2 ≤ d) (φ : PinDensity (Space d)) (R : ℝ) {p : ℝ} (hp : 0 < p) : ∃ M : ℝ, 0 < M ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ),
    Off P p fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R, |smoothAvg φ (S.h ω) k x| ≤ M * (k + 1) := by
  have hF : Bornology.IsBounded (Metric.closedBall (0 : Space d) R) := Metric.isBounded_closedBall
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := A2.H_sup_tail K hF
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := A2.avg_sub_tail K hd φ hF
  obtain ⟨B₁, hB₁, hB₁'⟩ := exists_small (C := C₁) hc₁ (half_pos hp)
  obtain ⟨B₂, hB₂, hB₂'⟩ := exists_small (C := C₂) hc₂ (half_pos hp)
  -- a larger `B₂`, so that the exponent is negative
  obtain ⟨B, hB, hB2, hBc⟩ : ∃ B : ℝ, 0 < B ∧ B₂ ≤ B ∧ C₂ ≤ c₂ * B ^ 2 := by
    refine ⟨max B₂ (√(C₂ / c₂)), lt_max_of_lt_left hB₂, le_max_left _ _, ?_⟩
    have h3 : C₂ / c₂ ≤ (max B₂ (√(C₂ / c₂))) ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ C₂ / c₂ by positivity)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]; exact le_max_right _ _) 2
    rw [div_le_iff₀ hc₂] at h3; linarith
  refine ⟨C₁ + B₁ + B, by positivity, fun {Ω _ P} S k => ?_⟩
  have hk : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have a1 : Off P (p / 2) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R, |S.H 0 k x ω| ≤ C₁ * (k + 1) + B₁ * (k + 1) := by
    refine (measure_mono fun ω hω => ?_).trans ((h₁ S k (B₁ * (k + 1)) (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hB₁')))
    · simpa only [mem_ofPred_eq, not_forall, not_le, exists_prop] using hω
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le
      have e : -c₁ * (B₁ * (k + 1)) ^ 2 / (k + 1) = -(c₁ * B₁ ^ 2 * (k + 1)) := by field_simp
      rw [e]
      have : c₁ * B₁ ^ 2 * 1 ≤ c₁ * B₁ ^ 2 * (k + 1) := by gcongr
      linarith
  have a2 : Off P (p / 2) fun ω => ∀ x ∈ Metric.closedBall (0 : Space d) R, |smoothAvg φ (S.h ω) k x - S.H 0 k x ω| ≤ B * (k + 1) := by
    refine (measure_mono fun ω hω => ?_).trans ((h₂ S k (B * (k + 1)) (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hB₂')))
    · simpa only [mem_ofPred_eq, not_forall, not_le, exists_prop] using hω
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le
      have h3 : B₂ ^ 2 ≤ B ^ 2 := by gcongr
      have h4 : c₂ * B₂ ^ 2 ≤ c₂ * B ^ 2 := by gcongr
      have h5 : (0 : ℝ) ≤ k := k.cast_nonneg
      have h6 : c₂ * (B * (k + 1)) ^ 2 = c₂ * B ^ 2 + c₂ * B ^ 2 * k + c₂ * B ^ 2 * k * (k + 1) := by ring
      have h7 : C₂ * k ≤ c₂ * B ^ 2 * k := by gcongr
      have h8 : 0 ≤ c₂ * B ^ 2 * k * (k + 1) := by positivity
      rw [h6]; linarith
  refine ((a1.and a2 (half_pos hp).le (half_pos hp).le).le (add_halves p).le).mono fun ω h x hx => ?_
  have h1 := h.1 x hx
  have h2 := h.2 x hx
  have h3 := abs_add_le (smoothAvg φ (S.h ω) k x - S.H 0 k x ω) (S.H 0 k x ω)
  rw [sub_add_cancel] at h3
  linarith

/-! ### The trial balls -/

omit [NeZero d] in
theorem msh_inv (k : ℕ) : (msh k)⁻¹ = 2 ^ k := by rw [msh, inv_pow, inv_inv]

/-- a dyadic number just above `y` -/
theorem exists_dyadic {y : ℝ} (hy : 0 < y) : ∃ k : ℕ, y < 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * y + 1 := by
  classical
  have hex : ∃ k : ℕ, y < 2 ^ k := pow_unbounded_of_one_lt y one_lt_two
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, pow_zero]; linarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have h1 := not_lt.1 (Nat.find_min hex (show j < Nat.find hex by omega))
    rw [hj, pow_succ]; linarith

/-- **The trial balls.** -/
theorem exists_balls {C₀ r₀ : ℝ} (hC₀ : 0 < C₀) (hr₀ : 0 < r₀) (z₀ : Space d) : ∃ G : ℝ, 1 ≤ G ∧ ∀ J : ℕ, ∃ (k : ℕ) (o : Fin J → Space d), (msh k)⁻¹ ≤ G * ((J : ℝ) + 1) ^ 2 ∧ (∀ l, Metric.closedBall (o l) (msh k) ⊆ Metric.ball z₀ r₀) ∧
    ∀ l l', l ≠ l' → (C₀ * √J + 3) * msh k ≤ ‖o l - o l'‖ := by
  refine ⟨2 * (C₀ + 3) / r₀ + 1, by have : 0 ≤ 2 * (C₀ + 3) / r₀ := by positivity
                                    linarith, fun J => ?_⟩
  have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
  set W : ℝ := (C₀ + 3) * ((J : ℝ) + 1) ^ 2 with hW
  have hW0 : 0 < W := by positivity
  obtain ⟨k, h1, h2⟩ := exists_dyadic (div_pos hW0 hr₀)
  have hm := msh_pos k
  have h3 : W * msh k < r₀ := by
    rw [← msh_inv, div_lt_iff₀ hr₀] at h1
    calc W * msh k < (msh k)⁻¹ * r₀ * msh k := by gcongr
      _ = r₀ := by field_simp
  have hsq : √(J : ℝ) ≤ J := by
    rcases J.eq_zero_or_pos with h | h
    · rw [h]; simp
    · exact Real.sqrt_le_self_iff.2 (Or.inr (by exact_mod_cast h))
  set A : ℝ := C₀ * √J + 3 with hA
  have hA0 : 0 < A := by positivity
  have hJA : J * A + 1 ≤ W := by
    have h4 : A ≤ C₀ * J + 3 := by rw [hA]; gcongr
    have h5 : J * A ≤ J * (C₀ * J + 3) := by gcongr
    rw [hW]; nlinarith [mul_nonneg hC₀.le hJ]
  let e : Space d := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨k, fun l => z₀ + ((l : ℕ) * A * msh k) • e, ?_, fun l x hx => ?_, fun l l' hl => ?_⟩
  · rw [msh_inv]
    refine h2.trans ?_
    have h6 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc 2 * (W / r₀) + 1 = 2 * (C₀ + 3) / r₀ * ((J : ℝ) + 1) ^ 2 + 1 := by rw [hW]; ring
      _ ≤ _ := by rw [add_mul, one_mul]; linarith
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_eq_norm]
    have h7 : (l : ℕ) * A * msh k ≤ J * A * msh k := by gcongr; exact l.2.le
    have h8 : ‖((l : ℕ) * A * msh k) • e‖ = (l : ℕ) * A * msh k := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    calc ‖x - z₀‖ = ‖(x - (z₀ + ((l : ℕ) * A * msh k) • e)) + ((l : ℕ) * A * msh k) • e‖ := by congr 1; abel
      _ ≤ msh k + J * A * msh k := (norm_add_le _ _).trans (add_le_add hx (h8.le.trans h7))
      _ = (J * A + 1) * msh k := by ring
      _ ≤ W * msh k := by gcongr
      _ < r₀ := h3
  · have h9 : (1 : ℝ) ≤ |((l : ℕ) : ℝ) - (l' : ℕ)| := by
      have h10 : ((l : ℕ) : ℤ) - (l' : ℕ) ≠ 0 := fun h => hl (Fin.ext (by omega))
      exact_mod_cast Int.one_le_abs h10
    have e1 : z₀ + ((l : ℕ) * A * msh k) • e - (z₀ + ((l' : ℕ) * A * msh k) • e) = ((((l : ℕ) : ℝ) - (l' : ℕ)) * (A * msh k)) • e := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    rw [e1, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hA0 hm)]
    exact le_mul_of_one_le_left (mul_pos hA0 hm).le h9

end ChargeContinuity.D9
