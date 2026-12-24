import ChargeContinuity.A2Avg

/-!
# `StA2`, (c) second half: the oscillation of `H_k` at distance `Π(k) 2^{-k}`

`H_osc_tail`: `P{sup_{x ∈ F, |x-y| ≤ Π(k)2^{-k}} (|H_k(x) - H_k(y)| + |h_k(x) - H_k(x)|) > u} ≤ C e^{Ck - cu²/log(k+2)}`, for every polynomial `Π`, every density of `h_k` and every `u ≥ 0`.

Proof. Take `j ≤ k` with `k - j ≤ C log(k+2)` and `Π(k) 2^{-k} ≤ C 2^{-j}`. In each cell of size `2^{-j}`, in the coordinates `z + 2^{-j}·`, the difference of `H_j` is a difference of the smooth field `g`, and `H_{j,k}` is `H_{0,k-j}`;
its maximum has a Gaussian tail with variance `C(k-j+1)`. There are `C 2^{dj}` cells.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge.Proofs StrongConfluence
open NonposCharge (Setup)
open HigherDimLFPP.DGZ (cbox latPt)
open NonposCharge.Proofs.S05Mta (bigBox card_bigBox poly_bound)
open StrongConfluence.Gbd (sup_g_tail exists_cell exists_cbox_of_isBounded band_sup_tail exists_poly_geo_bound)
open StrongConfluence.Noi (zoom)
open scoped ENNReal NNReal

namespace ChargeContinuity.A2

/-- `C e^{Ck - cu²/log(k+2)}` -/
def oscB (c C : ℝ) (k : ℕ) (u : ℝ) : ℝ := C * Real.exp (C * k - c * u ^ 2 / Real.log (k + 2))

theorem log_ge (k : ℕ) : 1 / 2 ≤ Real.log ((k : ℝ) + 2) := S05Mta.log_pos' k

theorem oscB_mono {c c' C C' : ℝ} (hc : c ≤ c') (h0 : 0 ≤ C') (hC : C' ≤ C) (k : ℕ) (u : ℝ) : oscB c' C' k u ≤ oscB c C k u := by
  have hl := log_ge k
  refine mul_le_mul hC (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (h0.trans hC)
  have h1 := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) k)
  have h2 : c * u ^ 2 / Real.log (k + 2) ≤ c' * u ^ 2 / Real.log (k + 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg u)) (by linarith)
  linarith

theorem oscB_union {c₁ c₂ C₁ C₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) (k : ℕ) (u : ℝ) {p p₁ p₂ : ℝ≥0∞} (hp : p ≤ p₁ + p₂) (hp₁ : p₁ ≤ ENNReal.ofReal (oscB c₁ C₁ k u))
    (hp₂ : p₂ ≤ ENNReal.ofReal (oscB c₂ C₂ k u)) : p ≤ ENNReal.ofReal (oscB (min c₁ c₂) (C₁ + C₂) k u) := by
  refine hp.trans ((add_le_add hp₁ hp₂).trans ?_)
  have hpos : ∀ {c C : ℝ}, 0 < C → 0 ≤ oscB c C k u := fun h => mul_nonneg h.le (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add (hpos h₁) (hpos h₂)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hl := log_ge k
  have aux : ∀ {c C : ℝ}, 0 < C → C ≤ C₁ + C₂ → min c₁ c₂ ≤ c → oscB c C k u ≤ C * Real.exp ((C₁ + C₂) * k - min c₁ c₂ * u ^ 2 / Real.log (k + 2)) := fun {c C} h h' h'' => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.le
    have a1 := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) k)
    have a2 : min c₁ c₂ * u ^ 2 / Real.log (k + 2) ≤ c * u ^ 2 / Real.log (k + 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h'' (sq_nonneg u)) (by linarith)
    linarith
  have e : oscB (min c₁ c₂) (C₁ + C₂) k u = C₁ * Real.exp ((C₁ + C₂) * k - min c₁ c₂ * u ^ 2 / Real.log (k + 2)) + C₂ * Real.exp ((C₁ + C₂) * k - min c₁ c₂ * u ^ 2 / Real.log (k + 2)) := add_mul _ _ _
  rw [e]
  exact add_le_add (aux h₁ (by linarith) (min_le_left _ _)) (aux h₂ (by linarith) (min_le_right _ _))

/-- `C e^{ak} e^{-cu²}` is below such a bound -/
theorem le_oscB {c C a : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (ha : 0 ≤ a) (k : ℕ) (u : ℝ) : C * Real.exp (a * k) * Real.exp (-c * u ^ 2) ≤ oscB (c / 2) (C + a) k u := by
  have hl := log_ge k
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
  have h1 : c / 2 * u ^ 2 / Real.log (k + 2) ≤ c * u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hc (sq_nonneg u)]
  have h2 : 0 ≤ C * k := by positivity
  linarith

/-- the level `j = k - L(k)` -/
theorem exists_level (Q : Polynomial ℝ) : ∃ (L : ℕ → ℕ) (A M : ℝ), 0 < A ∧ 0 ≤ M ∧ (∀ k, (L k : ℝ) + 1 ≤ A * Real.log (k + 2)) ∧ ∀ k : ℕ, Q.eval (k : ℝ) * 2⁻¹ ^ k ≤ M * 2⁻¹ ^ (k - L k) := by
  obtain ⟨b, hb, hP⟩ := poly_bound Q
  obtain ⟨M, hM⟩ := exists_poly_geo_bound Q
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt b (one_lt_two (α := ℝ))
  set n := Q.natDegree
  refine ⟨fun k => n * (Nat.log 2 (k + 1) + 1) + B, 4 * n + 2 * (B + 1), M + 1, by positivity, by positivity, fun k => ?_, fun k => ?_⟩
  · have hl := log_ge k
    have h1 : (Nat.log 2 (k + 1) : ℝ) ≤ 2 * Real.log (k + 2) := by
      have h2 : ((2 : ℝ) ^ Nat.log 2 (k + 1)) ≤ k + 1 := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      have h4 : Real.log ((k : ℝ) + 1) ≤ Real.log (k + 2) := Real.log_le_log (by positivity) (by linarith)
      have h5 : 1 / 2 ≤ Real.log 2 := by have := log_ge 0; simpa using this
      have h6 : (Nat.log 2 (k + 1) : ℝ) * (1 / 2) ≤ Nat.log 2 (k + 1) * Real.log 2 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      linarith
    push_cast
    have h7 : (n : ℝ) * (Nat.log 2 (k + 1) + 1) ≤ n * (4 * Real.log (k + 2)) := mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg
    have h8 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * (2 * Real.log (k + 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · change _ ≤ (M + 1 : ℝ) * 2⁻¹ ^ (k - (n * (Nat.log 2 (k + 1) + 1) + B))
    generalize hL : n * (Nat.log 2 (k + 1) + 1) + B = L
    have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
    rcases le_or_gt L k with h | h
    · have h1 : Q.eval (k : ℝ) ≤ 2 ^ L := by
        have h2 : (1 + (k : ℝ)) ≤ 2 ^ (Nat.log 2 (k + 1) + 1) := by
          have := (Nat.lt_pow_succ_log_self one_lt_two (k + 1)).le
          have h3 : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 (k + 1) + 1) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at h3; linarith
        calc Q.eval (k : ℝ) ≤ b * (1 + (k : ℝ)) ^ n := hP k k.cast_nonneg
          _ ≤ 2 ^ B * (2 ^ (Nat.log 2 (k + 1) + 1)) ^ n := mul_le_mul hB.le (pow_le_pow_left₀ (by positivity) h2 n) (by positivity) (by positivity)
          _ = 2 ^ L := by rw [← pow_mul, ← pow_add, ← hL]; congr 1; ring
      have h4 : (2 : ℝ)⁻¹ ^ (k - L) = 2 ^ L * 2⁻¹ ^ k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      rw [h4]
      have h5 : (0 : ℝ) < 2⁻¹ ^ k := by positivity
      have h6 : (0 : ℝ) ≤ 2 ^ L * 2⁻¹ ^ k := by positivity
      have h7 := mul_le_mul_of_nonneg_right h1 h5.le
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h.le, pow_zero, mul_one]; linarith [hM k]

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

/-- the oscillation of `H_k` -/
theorem osc_only {F : Set (Space d)} (hF : Bornology.IsBounded F) (Q : Polynomial ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ F, ∃ y : Space d, ‖x - y‖ ≤ Q.eval (k : ℝ) * 2⁻¹ ^ k ∧ u < |S.H 0 k x ω - S.H 0 k y ω|} ≤ ENNReal.ofReal (oscB c C k u) := by
  obtain ⟨N, hN, -⟩ := exists_cbox_of_isBounded hF
  obtain ⟨L, A, M, hA, hM, hL, hLQ⟩ := exists_level Q
  obtain ⟨M', hM'⟩ := exists_nat_ge M
  set N' : ℕ := M' + 1 with hN'
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := sup_g_tail K (Nat.cast_nonneg (α := ℝ) N')
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := band_sup_tail K N'
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := sup_g_tail K (Nat.cast_nonneg (α := ℝ) (N + M'))
  have hlog := Real.log_nonneg one_le_two
  set D : ℝ := (2 * N + 5) ^ d with hD
  have hD0 : 0 < D := by positivity
  have hdl : 0 ≤ d * Real.log 2 := by positivity
  set a₁ : ℝ := c₁ * (1 / 6) ^ 2 / 2 with ha₁
  set a₂ : ℝ := c₂ * (1 / 6) ^ 2 / A with ha₂
  set a₃ : ℝ := c₃ * (1 / 6) ^ 2 / 2 with ha₃
  refine ⟨min a₁ (min a₂ a₃), (D * C₁ + d * Real.log 2) + ((D * C₂ + (d * Real.log 2 + C₂)) + (C₃ + 0)), by positivity, by positivity, fun {Ω _ P} S k u hu => ?_⟩
  have hu6 : 0 ≤ 1 / 6 * u := by positivity
  set j : ℕ := k - L k with hj
  have hjk : j ≤ k := Nat.sub_le _ _
  set m : ℕ := k - j with hm
  have hmk : j + m = k := by omega
  have hmL : m ≤ L k := by omega
  have hr : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let z : (Fin d → ℤ) → Space d := fun n => latPt ((2 : ℝ)⁻¹ ^ j) n
  let E₁ : (Fin d → ℤ) → Set Ω := fun n => {ω | ∃ w ∈ cbox (0 : Space d) N', 1 / 6 * u < |(zoom S (z n) hr).g ω w|}
  let E₂ : (Fin d → ℤ) → Set Ω := fun n => {ω | ∃ w ∈ cbox (0 : Space d) N', 1 / 6 * u < |(zoom S (z n) hr).H 0 m w ω|}
  let E₃ : Set Ω := {ω | ∃ x ∈ cbox (0 : Space d) (N + M' : ℕ), 1 / 6 * u < |S.g ω x|}
  have hcard : ((bigBox d N j).card : ℝ) ≤ D * Real.exp (d * Real.log 2 * k) := (card_bigBox d N j).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hjk) hdl)) hD0.le)
  have hl := log_ge k
  -- the three bounds
  have hun : ∀ (E : (Fin d → ℤ) → Set Ω) (b : ℝ), 0 ≤ b → (∀ n, P (E n) ≤ ENNReal.ofReal b) → P (⋃ n ∈ bigBox d N j, E n) ≤ ENNReal.ofReal (D * Real.exp (d * Real.log 2 * k) * b) := fun E b hb hE => by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n _ => hE n).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hb)
  have p₁ : P (⋃ n ∈ bigBox d N j, E₁ n) ≤ ENNReal.ofReal (oscB a₁ (D * C₁ + d * Real.log 2) k u) :=
    (hun E₁ _ (by positivity) fun n => h₁ (zoom S (z n) hr) _ hu6).trans (ENNReal.ofReal_le_ofReal (by
      refine le_trans (le_of_eq ?_) (le_oscB (c := c₁ * (1 / 6) ^ 2) (by positivity) (by positivity : 0 ≤ D * C₁) hdl k u)
      rw [show -c₁ * (1 / 6 * u) ^ 2 = -(c₁ * (1 / 6) ^ 2) * u ^ 2 by ring]; ring))
  have p₂ : P (⋃ n ∈ bigBox d N j, E₂ n) ≤ ENNReal.ofReal (oscB a₂ (D * C₂ + (d * Real.log 2 + C₂)) k u) :=
    (hun E₂ _ (mul_nonneg hC₂.le (Real.exp_pos _).le) fun n => h₂ (zoom S (z n) hr) m _ hu6).trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have q1 : C₂ * m ≤ C₂ * k := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) hC₂.le
      have q2 : (m : ℝ) + 1 ≤ A * Real.log (k + 2) := le_trans (by have : (m : ℝ) ≤ L k := Nat.cast_le.2 hmL; linarith) (hL k)
      have q3 : a₂ * u ^ 2 / Real.log (k + 2) ≤ c₂ * (1 / 6 * u) ^ 2 / (m + 1) := by
        have e : a₂ * u ^ 2 / Real.log (k + 2) = c₂ * (1 / 6 * u) ^ 2 / (A * Real.log (k + 2)) := by
          have : Real.log ((k : ℝ) + 2) ≠ 0 := by positivity
          rw [ha₂]; field_simp
        rw [e]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) q2
      have q4 : 0 ≤ D * C₂ * k := by positivity
      linarith))
  have p₃ : P E₃ ≤ ENNReal.ofReal (oscB a₃ (C₃ + 0) k u) := (h₃ S _ hu6).trans (ENNReal.ofReal_le_ofReal (by
      refine le_trans (le_of_eq ?_) (le_oscB (c := c₃ * (1 / 6) ^ 2) (by positivity) hC₃.le le_rfl k u)
      rw [show -c₃ * (1 / 6 * u) ^ 2 = -(c₃ * (1 / 6) ^ 2) * u ^ 2 by ring]; simp))
  refine oscB_union (by positivity) (by positivity) k u (p₁ := P (⋃ n ∈ bigBox d N j, E₁ n)) (p₂ := P ((⋃ n ∈ bigBox d N j, E₂ n) ∪ E₃)) (le_trans (measure_mono_ae ?_) (measure_union_le _ _)) p₁
    (oscB_union (by positivity) (by positivity) k u (measure_union_le _ _) p₂ p₃)
  -- the deterministic part
  have hadd := ae_band_add S (r := 0) (s := j) (t := k) j.cast_nonneg (Nat.cast_le.2 hjk)
  filter_upwards [hadd] with ω hω
  rintro ⟨x, hx, y, hxy, hlt⟩
  by_contra hn
  have hn' : ω ∉ (⋃ n ∈ bigBox d N j, E₁ n) ∪ ((⋃ n ∈ bigBox d N j, E₂ n) ∪ E₃) := hn
  simp only [E₁, E₂, E₃, mem_union, mem_iUnion₂, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn'
  obtain ⟨b1, b2, b3⟩ := hn'
  have hxN := hN hx
  obtain ⟨n, hnb, w, hw, hxw⟩ := exists_cell N j hxN
  have hd1 : ‖x - y‖ ≤ M * 2⁻¹ ^ j := hxy.trans (hLQ k)
  set w' : Space d := w + ((2 : ℝ)⁻¹ ^ j)⁻¹ • (y - x) with hw'
  have hyw : y = z n + (2 : ℝ)⁻¹ ^ j • w' := by
    rw [hw', smul_add, smul_inv_smul₀ hr.ne', ← add_assoc, ← hxw]; abel
  have hM'0 : (0 : ℝ) ≤ M' := M'.cast_nonneg
  have mw : w ∈ cbox (0 : Space d) N' := mem_cbox_zero.2 fun i => (mem_cbox_zero.1 hw i).trans (by rw [hN']; push_cast; linarith)
  have mw' : w' ∈ cbox (0 : Space d) N' := mem_cbox_zero.2 fun i => by
    have a1 : ‖((2 : ℝ)⁻¹ ^ j)⁻¹ • (y - x)‖ ≤ M := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_le_iff₀ hr, norm_sub_rev]; exact hd1
    have a2 := (HigherDimLFPP.DGZ.abs_apply_le_norm (((2 : ℝ)⁻¹ ^ j)⁻¹ • (y - x)) i).trans a1
    have a3 := abs_add_le (w i) ((((2 : ℝ)⁻¹ ^ j)⁻¹ • (y - x)) i)
    have a4 := mem_cbox_zero.1 hw i
    rw [hw', hN', PiLp.add_apply]; push_cast; linarith
  have mx : x ∈ cbox (0 : Space d) (N + M' : ℕ) := mem_cbox_zero.2 fun i => (mem_cbox_zero.1 hxN i).trans (by push_cast; linarith)
  have my : y ∈ cbox (0 : Space d) (N + M' : ℕ) := mem_cbox_zero.2 fun i => by
    have a1 := (HigherDimLFPP.DGZ.abs_apply_le_norm (x - y) i).trans hd1
    have a2 : M * (2 : ℝ)⁻¹ ^ j ≤ M' := (mul_le_of_le_one_right hM hr1).trans hM'
    have a3 := mem_cbox_zero.1 hxN i
    have a4 := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [abs_sub_comm] at a4
    rw [PiLp.sub_apply] at a1
    push_cast; linarith
  have g1 : ∀ v : Space d, (zoom S (z n) hr).g ω v = S.g ω (z n + (2 : ℝ)⁻¹ ^ j • v) + S.H 0 j (z n + (2 : ℝ)⁻¹ ^ j • v) ω - Noi.H S (2⁻¹ ^ j) ω (z n) := fun v => by
    change Noi.H S (2⁻¹ ^ j) ω ((2 : ℝ)⁻¹ ^ j • v + z n) - Noi.H S (2⁻¹ ^ j) ω (z n) = _
    rw [add_comm, Noi.H_dyadic]
  have g2 : ∀ v : Space d, (zoom S (z n) hr).H 0 m v ω = S.H j k (z n + (2 : ℝ)⁻¹ ^ j • v) ω := fun v => by
    change S.H (0 + Noi.lev (2⁻¹ ^ j)) (m + Noi.lev (2⁻¹ ^ j)) (z n + (2 : ℝ)⁻¹ ^ j • v) ω = _
    rw [lev_half_pow, zero_add, ← hmk]; push_cast; rw [add_comm (m : ℝ)]
  have x1 := b1 n hnb w mw; have y1 := b1 n hnb w' mw'; have x2 := b2 n hnb w mw; have y2 := b2 n hnb w' mw'
  have x3 := b3 x mx; have y3 := b3 y my
  rw [g1, ← hxw] at x1; rw [g1, ← hyw] at y1; rw [g2, ← hxw] at x2; rw [g2, ← hyw] at y2
  rw [hω x, hω y] at hlt
  rw [abs_le] at x1 y1 x2 y2 x3 y3
  exact hlt.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **(c), second half.** -/
theorem H_osc_tail (hd : 2 ≤ d) (φ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) (Q : Polynomial ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ F, ∃ y : Space d, ‖x - y‖ ≤ Q.eval (k : ℝ) * 2⁻¹ ^ k ∧ u < |S.H 0 k x ω - S.H 0 k y ω| + |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|} ≤
        ENNReal.ofReal (C * Real.exp (C * k - c * u ^ 2 / Real.log (k + 2))) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := osc_only K hF Q
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := avg_sub_tail K hd φ hF
  refine ⟨min (c₁ / 4) (c₂ / 4 / 2), C₁ + (C₂ + C₂), by positivity, by positivity, fun {Ω _ P} S k u hu => ?_⟩
  have hu2 : 0 ≤ u / 2 := by positivity
  have k1 : _ ≤ ENNReal.ofReal (oscB (c₁ / 4) C₁ k u) := (h₁ S k _ hu2).trans (le_of_eq (by rw [oscB, oscB]; congr 4; ring))
  have k2 : _ ≤ ENNReal.ofReal (oscB (c₂ / 4 / 2) (C₂ + C₂) k u) := (h₂ S k _ hu2).trans (ENNReal.ofReal_le_ofReal (by
    refine le_trans (le_of_eq ?_) (le_oscB (c := c₂ / 4) (by positivity) hC₂.le hC₂.le k u)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring))
  refine oscB_union hC₁ (by positivity) k u ((measure_mono ?_).trans (measure_union_le _ _)) k1 k2
  rintro ω ⟨x, hx, y, hxy, hlt⟩
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn
  linarith [hn.1 x hx y hxy, hn.2 x hx]

end ChargeContinuity.A2
