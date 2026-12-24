import SubcriticalLimit.MxBallot
import SubcriticalLimit.MxGrid

/-! # Lemma 2.2: the height of the field on the mesh -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

namespace SubcriticalLimit.Mx

variable {d : ℕ}

theorem isWalk_hvec (K : NoiseKernel d) (z : Space d) (n : ℕ) : IsWalk (fun k : ℕ => hvec K k z) n := fun j _ k _ => by
  rw [inner_hvec_self K j.cast_nonneg k.cast_nonneg, Nat.cast_min]

theorem exists_radius {J : Set (Space d)} (hJ : Bornology.IsBounded J) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x ∈ J, ‖x‖ ≤ ρ := by
  obtain ⟨ρ, hρ⟩ := hJ.exists_norm_le
  exact ⟨max ρ 0, le_max_right _ _, fun x hx => (hρ x hx).trans (le_max_left _ _)⟩

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (Nat.cast_pos.2 (by omega))]
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.exp_one_lt_d9]

variable [NeZero d]

theorem qd_pos (d : ℕ) [NeZero d] : 0 < qd d := Real.sqrt_pos.2 (mul_pos two_pos (Nat.cast_pos.2 (NeZero.pos d)))

omit [NeZero d] in
theorem qd_sq (d : ℕ) : qd d ^ 2 / 2 = d := by rw [qd, Real.sq_sqrt (by positivity)]; ring

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_walk (S : Setup K P) (z : Space d) : ∀ᵐ ω ∂P, ∀ k : ℕ, Ht S k z ω = S.W (hvec K k z) ω :=
  ae_all_iff.2 fun k => Ht_ae S k.cast_nonneg z

/-- one point: the path below the line `q k + L`, the end above `q n - l` -/
theorem point_ballot (S : Setup K P) (z : Space d) {n : ℕ} (hn : 3 ≤ n) {L l : ℝ} (hl : 0 ≤ l) (hA : 2 * Real.log n ≤ L + l) :
    P.real {ω | (∀ k : ℕ, k ≤ n → Ht S k z ω ≤ qd d * k + L) ∧ qd d * n - l < Ht S n z ω} ≤
      7680 * (L + l) ^ 4 / (n * √n) * Real.exp (-d * n + qd d * l) := by
  have := S.isProbabilityMeasure
  have h := line_ballot S.whiteNoise (isWalk_hvec K z n) hn (qd_pos d).le hl (by linarith [one_le_log hn]) hA
  rw [qd_sq] at h
  refine (real_le_of_ae ?_).trans h
  filter_upwards [ae_walk S z] with ω a ⟨b1, b2⟩
  exact ⟨fun k hk => by rw [← a]; exact b1 k hk, by rw [← a]; exact b2⟩

theorem height_prob (d : ℕ) [NeZero d] : HeightProbStatement d := by
  intro K κ hκ J hJ a₀ ha₀
  obtain ⟨ρ, hρ, hJρ⟩ := exists_radius hJ
  have hq := qd_pos d
  obtain ⟨C₁, hC₁, h₁⟩ := upper_line K hq hρ
  set b : ℝ := 3 / qd d + 2 with hb
  have hb0 : 0 < b := by positivity
  set C₂ : ℝ := (2 * (ρ / κ) + 3) ^ d with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨2 * C₁ + C₂ * (7680 * (b + a₀) ^ 4), by positivity, fun {Ω _ P} S n hn => ?_⟩
  have := S.isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (by omega)
  have hlog := one_le_log hn
  set ℓ : ℝ := Real.log n with hℓ
  have hL : 0 ≤ b * ℓ := by positivity
  have hl : 0 ≤ a₀ * ℓ := by positivity
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ?_
  change P.real _ ≤ _
  set U : ℕ → Set Ω := fun k => {ω | ∃ x : Space d, ‖x‖ ≤ ρ ∧ qd d * k + b * ℓ < Ht S k x ω} with hU
  set E : Space d → Set Ω := fun z => {ω | (∀ k : ℕ, k ≤ n → Ht S k z ω ≤ qd d * k + b * ℓ) ∧ qd d * n - a₀ * ℓ < Ht S n z ω} with hE
  have hsub : {ω | ∃ z ∈ mesh κ n J, V S n z ω < a₀ * Real.log n} ⊆ (⋃ k ∈ Finset.Icc 1 n, U k) ∪ ⋃ z ∈ gridF d κ ρ n, E z := by
    rintro ω ⟨z, hz, hV⟩
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    refine hcon.2 z (mesh_subset hκ hJρ n hz) ⟨fun k hk => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.cast_zero, Ht_zero, mul_zero, zero_add]; exact hL
      · by_contra hlt
        exact hcon.1 k (Finset.mem_Icc.2 ⟨hk0, hk⟩) ⟨z, hJρ z hz.1, not_le.1 hlt⟩
    · rw [V] at hV; linarith
  have hU1 : ∀ k ∈ Finset.Icc 1 n, P.real (U k) ≤ C₁ * (n : ℝ) ^ (-3 : ℝ) := fun k hk => by
    have h := h₁ S k (Finset.mem_Icc.1 hk).1 (b * ℓ)
    rw [qd_sq, sub_self, zero_mul, Real.exp_zero, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    rw [Real.rpow_def_of_pos hn0]
    refine Real.exp_le_exp.2 ?_
    have e : -qd d * (b * ℓ) = ℓ * (-3) - 2 * qd d * ℓ := by rw [hb]; field_simp; ring
    rw [e]
    have : 0 ≤ 2 * qd d * ℓ := by positivity
    linarith
  have hE1 : ∀ z ∈ gridF d κ ρ n, P.real (E z) ≤ 7680 * (b * ℓ + a₀ * ℓ) ^ 4 / (n * √n) * Real.exp (-d * n + qd d * (a₀ * ℓ)) := fun z _ =>
    point_ballot S z hn hl (by
      have : 2 * ℓ ≤ b * ℓ := mul_le_mul_of_nonneg_right (by rw [hb]; linarith [div_pos three_pos hq]) (by linarith)
      linarith)
  have hsum1 : P.real (⋃ k ∈ Finset.Icc 1 n, U k) ≤ C₁ * (n : ℝ) ^ (-2 : ℝ) := by
    refine ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hU1)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, show (-2 : ℝ) = 1 + -3 by norm_num, Real.rpow_add hn0, Real.rpow_one]
    ring
  have hsum2 : P.real (⋃ z ∈ gridF d κ ρ n, E z) ≤ C₂ * (7680 * (b + a₀) ^ 4) * ℓ ^ 4 * (n : ℝ) ^ (-(3 / 2 - qd d * a₀)) := by
    refine ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hE1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (card_gridF hκ hρ n) (by positivity)).trans (le_of_eq ?_)
    have e1 : (n : ℝ) ^ (-(3 / 2 - qd d * a₀)) = (n * √n)⁻¹ * Real.exp (qd d * (a₀ * ℓ)) := by
      rw [show -(3 / 2 - qd d * a₀) = -(1 + 1 / 2) + qd d * a₀ by ring, Real.rpow_add hn0, Real.rpow_neg hn0.le, Real.rpow_add hn0, Real.rpow_one, ← Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos hn0 (qd d * a₀)]
      congr 2; ring
    have e2 : Real.exp (d * n) * Real.exp (-d * n + qd d * (a₀ * ℓ)) = Real.exp (qd d * (a₀ * ℓ)) := by rw [← Real.exp_add]; congr 1; ring
    calc C₂ * Real.exp (d * n) * (7680 * (b * ℓ + a₀ * ℓ) ^ 4 / (n * √n) * Real.exp (-d * n + qd d * (a₀ * ℓ)))
        = C₂ * (7680 * (b * ℓ + a₀ * ℓ) ^ 4 / (n * √n)) * (Real.exp (d * n) * Real.exp (-d * n + qd d * (a₀ * ℓ))) := by ring
      _ = _ := by rw [e1, e2]; ring
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ((add_le_add hsum1 hsum2).trans ?_))
  have p1 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := by positivity
  have p2 : 0 ≤ ℓ ^ 4 * (n : ℝ) ^ (-(3 / 2 - qd d * a₀)) := by positivity
  have p3 : 0 ≤ C₂ * (7680 * (b + a₀) ^ 4) := by positivity
  nlinarith [mul_nonneg p3 p1, mul_nonneg hC₁.le p1, mul_nonneg hC₁.le p2]

/-! ### Borel–Cantelli -/

omit [NeZero d] in
/-- Borel–Cantelli for bounds which hold from some `n₀` on -/
theorem ae_eventually_not {E : ℕ → Set Ω} {f : ℕ → ℝ} (hf : Summable f) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → P (E n) ≤ ENNReal.ofReal (f n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  have h1 : ∑' n, P (E (n + n₀)) ≠ ∞ := by
    have h2 : Summable fun n => |f (n + n₀)| := ((summable_nat_add_iff n₀).2 hf).abs
    refine ne_top_of_le_ne_top (b := ∑' n, ENNReal.ofReal |f (n + n₀)|) (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h2]; exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun n => ?_)
    exact (h _ (Nat.le_add_left _ _)).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  filter_upwards [ae_eventually_notMem h1] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N + n₀, fun n hn => ?_⟩
  have := hN (n - n₀) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

theorem summable_log_pow_rpow {p : ℝ} (hp : 1 < p) : Summable fun n : ℕ => Real.log n ^ 4 * (n : ℝ) ^ (-p) := by
  set ε : ℝ := (p - 1) / 8 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h1 : Summable fun n : ℕ => (1 / ε ^ 4) * (n : ℝ) ^ (-(p - 4 * ε)) := (Real.summable_nat_rpow.2 (by rw [hε]; linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h1
  · exact mul_nonneg (by positivity) (by positivity)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.log_zero]
      rw [zero_pow (by norm_num), zero_mul]; positivity
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h2 := Real.log_le_rpow_div hn0.le hε0
      have h3 := pow_le_pow_left₀ (Real.log_nonneg (Nat.one_le_cast.2 hn)) h2 4
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε) 4, ← Real.rpow_mul hn0.le, show -(p - 4 * ε) = ε * (4 : ℕ) + -p by push_cast; ring, Real.rpow_add hn0]
      ring

/-- **Lemma 2.2, (2.5)** -/
theorem height (d : ℕ) [NeZero d] : HeightStatement d := by
  intro K Ω _ P S κ hκ J hJ a₀ ha
  have hq := qd_pos d
  set a := max a₀ 0 with haa
  have ha0 : 0 ≤ a := le_max_right _ _
  have ha1 : a < 1 / (2 * qd d) := max_lt ha (by positivity)
  have ha2 : qd d * a < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at ha1; linarith
  obtain ⟨C, hC, h⟩ := height_prob d K κ hκ J hJ a ha0
  have hs : Summable fun n : ℕ => C * Real.log n ^ 4 * (n : ℝ) ^ (-(3 / 2 - qd d * a)) + C * (n : ℝ) ^ (-2 : ℝ) := by
    refine Summable.add ?_ ((Real.summable_nat_rpow.2 (by norm_num)).mul_left C)
    exact ((summable_log_pow_rpow (p := 3 / 2 - qd d * a) (by linarith)).mul_left C).congr fun n => by ring
  filter_upwards [ae_eventually_not hs 3 fun n hn => h S n hn] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1 z hz
  have h1 : a * Real.log n ≤ V S n z ω := not_lt.1 fun hlt => hn ⟨z, hz, hlt⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg (Nat.one_le_cast.2 hn1))).trans h1

/-- **Lemma 2.2, second assertion** -/
theorem height_abs (d : ℕ) [NeZero d] : HeightAbsStatement d := by
  intro K Ω _ P S κ hκ J hJ M hM
  have := S.isProbabilityMeasure
  have hq := qd_pos d
  have hM0 : 0 < M := hq.trans hM
  obtain ⟨ρ, hρ, hJρ⟩ := exists_radius hJ
  have hδ : (d : ℝ) - M ^ 2 / 2 < 0 := by
    have := qd_sq d
    nlinarith
  have hs : Summable fun n : ℕ => (2 * (ρ / κ) + 3) ^ d * 2 * Real.exp ((d - M ^ 2 / 2) * n) :=
    ((Real.summable_exp_nat_mul_iff.2 hδ).congr fun n => by rw [mul_comm]).mul_left _
  have hb : ∀ n : ℕ, 1 ≤ n → P {ω | ∃ z ∈ mesh κ n J, M * n < |Ht S n z ω|} ≤ ENNReal.ofReal ((2 * (ρ / κ) + 3) ^ d * 2 * Real.exp ((d - M ^ 2 / 2) * n)) := fun n hn => by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hz : ∀ z ∈ gridF d κ ρ n, P {ω | M * n < |Ht S n z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(M ^ 2 / 2) * n)) := fun z _ => by
      have h1 := noise_tail S.whiteNoise (f := hvec K n z) (A := √n) (Real.sqrt_pos.2 hn0) (Real.le_sqrt_of_sq_le (norm_hvec_sq K hn0.le z).le) (t := M * n) (by positivity)
      refine (measure_mono_ae ?_).trans (h1.trans_eq ?_)
      · filter_upwards [Ht_ae S hn0.le z] with ω hω (h : M * n < |Ht S n z ω|)
        rwa [hω] at h
      · congr 3; rw [Real.sq_sqrt hn0.le]; field_simp
    calc P {ω | ∃ z ∈ mesh κ n J, M * n < |Ht S n z ω|} ≤ P (⋃ z ∈ gridF d κ ρ n, {ω | M * n < |Ht S n z ω|}) :=
          measure_mono fun ω ⟨z, hz, h⟩ => mem_iUnion₂.2 ⟨z, mesh_subset hκ hJρ n hz, h⟩
      _ ≤ ∑ z ∈ gridF d κ ρ n, ENNReal.ofReal (2 * Real.exp (-(M ^ 2 / 2) * n)) := (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hz)
      _ = ENNReal.ofReal ((gridF d κ ρ n).card * (2 * Real.exp (-(M ^ 2 / 2) * n))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_gridF hκ hρ n) (by positivity)).trans (le_of_eq ?_))
          rw [show ((d : ℝ) - M ^ 2 / 2) * n = d * n + -(M ^ 2 / 2) * n by ring, Real.exp_add]; ring
  filter_upwards [ae_eventually_not hs 1 hb] with ω hω
  filter_upwards [hω] with n hn z hz
  exact not_lt.1 fun hlt => hn ⟨z, hz, hlt⟩

end SubcriticalLimit.Mx
