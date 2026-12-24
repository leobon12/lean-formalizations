import SubcriticalLimit.MxMain

/-!
# The oscillation against the height, on the mesh

Almost surely, for all large `n` and all `z ∈ κ e^{-n} ℤ^d ∩ J`: `sup_{k ≤ n} sup_{|w - z| ≤ R e^{-n}} |H_k(w) - H_k(z)| ≤ V_n(z) ^ p`, for every `p > 1/2`.

The heights `v ≤ V_n(z) < v + 1` are treated one by one, `v ∈ ℕ`: `P[H_n(z) ∈ bin] ≤ e^{-dn + q(v+1)}` and, given this, the oscillation exceeds `v^p` with
probability at most `C e^{-c v^{2p}}`. There are `O(e^{dn})` points; heights below `a₀ log n` do not occur, and `Σ_{v ≥ a₀ log n} e^{qv - c v^{2p}} = O(n^{-2})`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Mx
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal

namespace SubcriticalLimit.A11

universe u

/-- the integer times `0, 1, …, n` -/
def times (n : ℕ) : Set ℝ := (fun k : ℕ => (k : ℝ)) '' Iic n

theorem times_countable (n : ℕ) : (times n).Countable := (to_countable _).image _

theorem times_subset (n : ℕ) : times n ⊆ Icc (0 : ℝ) n := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k.cast_nonneg, Nat.cast_le.2 hk⟩

/-- `q v - c v^{2p} ≤ -(l + 1) v` for large `v` -/
theorem eventually_bin {p c : ℝ} (hp : 1 / 2 < p) (hc : 0 < c) (q l C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C ≤ (j : ℝ) ^ p ∧ -c * ((j : ℝ) ^ p) ^ 2 + q * j ≤ -(l * j) - j := by
  have h1 := ((tendsto_rpow_atTop (by linarith : 0 < p)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  have h2 := ((tendsto_rpow_atTop (by linarith : 0 < 2 * p - 1)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((q + l + 1) / c)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with j h1 h2 hj
  refine ⟨h1, ?_⟩
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have h3 : (q + l + 1) ≤ (j : ℝ) ^ (2 * p - 1) * c := (div_le_iff₀ hc).1 h2
  have h4 : ((j : ℝ) ^ p) ^ 2 = (j : ℝ) ^ (2 * p - 1) * j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le, ← Real.rpow_add_one hj0.ne']
    congr 1; push_cast; ring
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_right h3 hj0.le]

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- One bin of heights at one point. -/
theorem bin_bound (S : Setup K P) {p κ' C c M R : ℝ} {n : ℕ} (hn : 1 ≤ n) (z : Space d) (j : ℕ) (hC : 0 < C)
    (h : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Icc (-(M * n)) (M * n) →
      P {ω | ENNReal.ofReal ((j : ℝ) ^ p) < osc S (times n) (R * Real.exp (-n)) z ω ∧ Ht S n z ω ∈ B} ≤
        ENNReal.ofReal (C * Real.exp (-c * ((j : ℝ) ^ p) ^ 2)) * P {ω | Ht S n z ω ∈ B})
    (hj : -c * ((j : ℝ) ^ p) ^ 2 + qd d * j ≤ -(κ' * j) - j) :
    P {ω | ENNReal.ofReal ((j : ℝ) ^ p) < osc S (times n) (R * Real.exp (-n)) z ω ∧
        Ht S n z ω ∈ Icc (-(M * n)) (M * n) ∩ Icc (qd d * n - j - 1) (qd d * n - j)} ≤
      ENNReal.ofReal (C * Real.exp (qd d) * Real.exp (-d * n) * Real.exp (-(κ' * j)) * Real.exp (-(j : ℝ))) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  refine (h _ (measurableSet_Icc.inter measurableSet_Icc) inter_subset_left).trans ?_
  have h1 : P {ω | Ht S n z ω ∈ Icc (-(M * n)) (M * n) ∩ Icc (qd d * n - j - 1) (qd d * n - j)} ≤ ENNReal.ofReal (Real.exp (-d * n + qd d * (j + 1))) := by
    refine (measure_mono fun ω hω => hω.2).trans ((height_bin S (one_pos.trans_le hn1) z j zero_le_one).trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.2 hn1
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, mul_assoc C, mul_assoc C, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **Oscillation against the height, on the mesh**, for every exponent `p > 1/2`; `sup` over the integer times `k ≤ n` and the box of radius `R e^{-n}`. -/
theorem osc_mesh (S : Setup K P) {p κ R : ℝ} (hp : 1 / 2 < p) (hκ : 0 < κ) (hR : 0 < R) {J : Set (Space d)} (hJ : Bornology.IsBounded J) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh κ n J, osc S (times n) (R * Real.exp (-n)) z ω ≤ ENNReal.ofReal (V S n z ω ^ p) := by
  have hq := qd_pos d
  have hp0 : 0 < p := by linarith
  obtain ⟨ρ, hρ, hJρ⟩ := exists_radius hJ
  set M : ℝ := qd d + 1 with hM
  obtain ⟨c, C, hc, hC, h⟩ := osc_statement.{u} d K R M hR (by positivity)
  set a₀ : ℝ := 1 / (4 * qd d) with ha₀
  have ha0 : 0 < a₀ := by positivity
  have ha1 : a₀ < 1 / (2 * qd d) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  set l : ℝ := 2 / a₀ with hl
  have hl0 : 0 < l := by positivity
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (eventually_bin hp hc (qd d) l C)
  set C₂ : ℝ := (2 * (ρ / κ) + 3) ^ d with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  have hsj : Summable fun j : ℕ => Real.exp (-(j : ℝ)) := Real.summable_exp_neg_nat
  -- the bad event of one point
  let F : ℕ → Space d → ℕ → Set Ω := fun n z j => {ω | a₀ * Real.log n - 1 ≤ j ∧ ENNReal.ofReal ((j : ℝ) ^ p) < osc S (times n) (R * Real.exp (-n)) z ω ∧
        Ht S n z ω ∈ Icc (-(M * n)) (M * n) ∩ Icc (qd d * n - j - 1) (qd d * n - j)}
  let E : ℕ → Set Ω := fun n => ⋃ z ∈ gridF d κ ρ n, ⋃ j, F n z j
  let D : ℝ := C₂ * (C * Real.exp (qd d) * Real.exp l * ∑' j : ℕ, Real.exp (-(j : ℝ)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((j₀ + 1) / a₀)).and (eventually_ge_atTop 1))
  have hE : ∀ n, n₀ ≤ n → P (E n) ≤ ENNReal.ofReal (D * (n : ℝ) ^ (-2 : ℝ)) := fun n hn => by
    obtain ⟨hlog, hn1⟩ := hn₀ n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hlog' : (j₀ : ℝ) + 1 ≤ a₀ * Real.log n := by
      have := (div_le_iff₀ ha0).1 hlog
      simpa [mul_comm] using this
    set A : ℝ := C * Real.exp (qd d) * Real.exp (-d * n) * (Real.exp l * (n : ℝ) ^ (-2 : ℝ)) with hA
    have hA0 : 0 ≤ A := by positivity
    have hF : ∀ z j, P (F n z j) ≤ ENNReal.ofReal (A * Real.exp (-(j : ℝ))) := fun z j => by
      by_cases hj : a₀ * Real.log n - 1 ≤ j
      · have hjj : j₀ ≤ j := by exact_mod_cast (by linarith : (j₀ : ℝ) ≤ j)
        obtain ⟨h1, h2⟩ := hj₀ j hjj
        refine (measure_mono fun ω hω => hω.2).trans ((bin_bound S (p := p) (κ' := l) hn1 z j hC
          (h S n (Nat.one_le_cast.2 hn1) z (times n) (times_countable n) (times_subset n) _ h1) h2).trans (ENNReal.ofReal_le_ofReal ?_))
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_pos _).le
        rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 : l * (a₀ * Real.log n - 1) ≤ l * j := mul_le_mul_of_nonneg_left hj hl0.le
        have h4 : l * a₀ = 2 := by rw [hl]; field_simp
        have h5 : l * (a₀ * Real.log n - 1) = 2 * Real.log n - l := by rw [mul_sub, ← mul_assoc, h4, mul_one]
        linarith
      · have : F n z j = ∅ := by ext ω; simp only [F, mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h => hj h.1
        rw [this, measure_empty]; exact zero_le
    have hz : ∀ z, P (⋃ j, F n z j) ≤ ENNReal.ofReal (A * ∑' j : ℕ, Real.exp (-(j : ℝ))) := fun z => by
      refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hF z)).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsj.mul_left A), tsum_mul_left]
    calc P (E n) ≤ ∑ z ∈ gridF d κ ρ n, ENNReal.ofReal (A * ∑' j : ℕ, Real.exp (-(j : ℝ))) :=
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ => hz z)
      _ = ENNReal.ofReal ((gridF d κ ρ n).card * (A * ∑' j : ℕ, Real.exp (-(j : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          have hsum0 : 0 ≤ ∑' j : ℕ, Real.exp (-(j : ℝ)) := tsum_nonneg fun _ => (Real.exp_pos _).le
          refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_gridF hκ hρ n) (by positivity)).trans (le_of_eq ?_))
          have e : Real.exp (d * n) * Real.exp (-d * n) = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
          simp only [hA, D]
          linear_combination (C₂ * C * Real.exp (qd d) * Real.exp l * (n : ℝ) ^ (-2 : ℝ) * ∑' j : ℕ, Real.exp (-(j : ℝ))) * e
  have hs : Summable fun n : ℕ => D * (n : ℝ) ^ (-2 : ℝ) := (Real.summable_nat_rpow.2 (by norm_num)).mul_left _
  filter_upwards [ae_eventually_not hs n₀ hE, height d K S κ hκ J hJ a₀ ha1, height_abs d K S κ hκ J hJ M (by rw [hM]; linarith)] with ω h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with n h1 h2 h3 hn1 z hz
  by_contra hlt
  rw [not_le] at hlt
  have hv := h2 z hz
  have hv0 : 0 ≤ V S n z ω := (mul_nonneg ha0.le (Real.log_natCast_nonneg n)).trans hv
  have hf1 := Nat.floor_le hv0
  have hf2 := Nat.lt_floor_add_one (V S n z ω)
  refine h1 (mem_iUnion₂.2 ⟨z, mesh_subset hκ hJρ n hz, mem_iUnion.2 ⟨⌊V S n z ω⌋₊, by linarith, ?_, abs_le.1 (h3 z hz), ?_, ?_⟩⟩)
  · exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Nat.cast_nonneg _) hf1 hp0.le)).trans_lt hlt
  · unfold V at hf2 ⊢; linarith
  · unfold V at hf1 ⊢; linarith

end SubcriticalLimit.A11
