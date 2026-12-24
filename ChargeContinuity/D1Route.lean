import ChargeContinuity.D1Loc

/-!
# `StD1`, part 4: routes, one realization (deterministic)

`route`: two regular points at the ends of a route `σ` of speed `≤ L` in the region are joined in the closed tube of width `w₀`. One level `j` is used, with `rd Λ' j ≤ w₀`; the cost of a link at any point of the region is at most exponential in `j`, since `|h_j| ≤ Ca j`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.D1

variable {d : ℕ}
variable {E : ExtMetric (Space d)} {Rep : ℕ → Set (Space d)} {h : ℕ → Space d → ℝ} {A Λ Λ' R θ χ t Ca N ρ a b κ δ H k₀ L w₀ : ℝ} {Ψ : ℝ → ℝ} {m : ℕ}

/-- the cost of a link at any point of the region -/
theorem cost_any (hR : 0 ≤ R) (ht : 0 ≤ t) (htb : t ≤ b) (hχ : |χ| ≤ Λ) (hm : 1 ≤ m) {j : ℕ} {z : Space d} (hz : |h j z| ≤ Ca * j) :
    R * Real.exp (1 / (m : ℝ) * j) * (msh j ^ χ * Real.exp (t * h j z)) ≤ R * Real.exp ((1 + Λ + b * Ca) * j) := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have h1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hm
  have hl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [msh_rpow, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hR
  have h2 : 1 / (m : ℝ) * j ≤ 1 * j := by gcongr
  have h3 : -(j * Real.log 2 * χ) ≤ j * 1 * Λ := by
    calc -(j * Real.log 2 * χ) = j * Real.log 2 * -χ := by ring
      _ ≤ j * Real.log 2 * |χ| := by gcongr; exact neg_le_abs χ
      _ ≤ _ := by gcongr
  have h4 : t * h j z ≤ b * (Ca * j) := by
    calc t * h j z ≤ t * |h j z| := by gcongr; exact le_abs_self _
      _ ≤ _ := mul_le_mul htb hz (abs_nonneg _) (ht.trans htb)
  linarith

/-- **(b), last sentence**, with the level `j` -/
theorem route (hE : Tkt.Reg E) (D : Det E Rep h A Λ' R θ χ t Ca N ρ Ψ) (q : Acc a b t κ δ m) (hR : 0 ≤ R) (hA : 1 ≤ A) (hΛ : 0 ≤ Λ') (hχ : |χ| ≤ Λ) (hCa : 0 ≤ Ca) (hL : 0 ≤ L)
    {σ : ℝ → Space d} (hσ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ L * |s - s'|) (hσρ : MapsTo σ (Icc 0 1) (Metric.closedBall 0 ρ))
    (hr0 : ∀ j : ℕ, k₀ ≤ j → h j (σ 0) ≤ (χ / t - δ) * (j * Real.log 2) + H) (hr1 : ∀ j : ℕ, k₀ ≤ j → h j (σ 1) ≤ (χ / t - δ) * (j * Real.log 2) + H)
    {j : ℕ} (hj : N + Ψ m ≤ j) (hjN : N ≤ j) (hj0 : k₀ ≤ j) (hj2 : 2 ≤ j) (hw₀ : rd Λ' j ≤ w₀) :
    intDist E (Metric.cthickening w₀ (σ '' Icc 0 1)) (σ 0) (σ 1) ≤ ENNReal.ofReal (Real.exp (b * |H| + (2 + Λ + b * Ca) * j + R * (2 * (1 + 1 / (3 * κ * δ)) + (L + 3)))) := by
  have hκ := q.κ_pos
  have hδ := q.hδ
  have hb : 0 ≤ b := q.t_pos.le.trans q.htb
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hχ
  have hjr : (0 : ℝ) ≤ j := j.cast_nonneg
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, j ≤ i → nr Λ' i (σ s) ⊆ Metric.cthickening w₀ (σ '' Icc 0 1) := fun s hs i hi =>
    (Metric.closedBall_subset_closedBall ((rd_anti hΛ hj2 hi).trans hw₀)).trans (Metric.closedBall_subset_cthickening (mem_image_of_mem σ hs) w₀)
  have hself : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Metric.cthickening w₀ (σ '' Icc 0 1) := fun s hs => Metric.self_subset_cthickening _ (mem_image_of_mem σ hs)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Metric.closedBall (0 : Space d) (ρ + 2) := fun s hs => Metric.closedBall_subset_closedBall (by linarith) (hσρ hs)
  obtain ⟨v, hv, hv'⟩ := (D.lk m j q.hm hj (σ 0) (hs 0 h01)).rep
  obtain ⟨w, hw, hw'⟩ := (D.lk m j q.hm hj (σ 1) (hs 1 h11)).rep
  have h1 := reg_tail hE D q hR (hσρ h01) hr0 hj hj0 (hU 0 h01) (hself 0 h01) hv hv'
  have h2 := reg_tail hE D q hR (hσρ h11) hr1 hj hj0 (hU 1 h11) (hself 1 h11) hw hw'
  set n : ℕ := ⌈L⌉₊ * 2 ^ j + 1 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (n : ℝ) = ⌈L⌉₊ * 2 ^ j + 1 := by rw [hn]; push_cast; ring
  have hpm : ∀ i ≤ n, (i : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast hi⟩
  set c : ℝ := R * Real.exp ((1 + Λ + b * Ca) * j) with hc
  have h3 := chain_le (E := E) (Rep := Rep) (A := A) (Λ := Λ') (U := Metric.cthickening w₀ (σ '' Icc 0 1)) (z := fun i => σ ((i : ℝ) / n)) (n := n) (k := j) (c := c) (by linarith) (by positivity)
    (fun i hi => ?_) (fun i hi => hU _ (hpm i hi) j le_rfl) (fun i hi => ?_) hv (by simpa using hv') hw (by simpa [div_self hn0.ne'] using hw')
  · rw [Tkt.intDist_comm] at h1
    refine ((Tkt.intDist_triangle (σ 0) v (σ 1)).trans (add_le_add h1 ((Tkt.intDist_triangle v w (σ 1)).trans (add_le_add h3 h2)))).trans ?_
    have hn2 : (n : ℝ) + 1 ≤ (L + 3) * Real.exp j := by
      have e1 : (2 : ℝ) ^ j ≤ Real.exp j := by
        rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) j
      have e2 : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL).le
      have e3 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      calc (n : ℝ) + 1 = ⌈L⌉₊ * 2 ^ j + 2 := by rw [hn1]; ring
        _ ≤ (L + 1) * 2 ^ j + 2 * 2 ^ j := by gcongr; linarith
        _ = (L + 3) * 2 ^ j := by ring
        _ ≤ _ := by gcongr
    have hH : Real.exp (t * H) ≤ Real.exp (b * |H|) := Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (le_abs_self H) q.t_pos.le).trans (mul_le_mul_of_nonneg_right q.htb (abs_nonneg H)))
    have hG : 0 ≤ (2 + Λ + b * Ca) * j := by positivity
    have hη : 0 ≤ 1 / (3 * κ * δ) := by positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f1 : R * Real.exp (t * H) * (1 + 1 / (3 * κ * δ)) * Real.exp (-(3 * κ * δ * j)) ≤ R * (1 + 1 / (3 * κ * δ)) * (Real.exp (b * |H|) * Real.exp ((2 + Λ + b * Ca) * j)) := by
      have e1 : Real.exp (-(3 * κ * δ * j)) ≤ Real.exp ((2 + Λ + b * Ca) * j) := Real.exp_le_exp.2 (le_trans (by have : 0 ≤ 3 * κ * δ * j := by positivity
                                                                                                                 linarith) hG)
      calc _ ≤ R * Real.exp (b * |H|) * (1 + 1 / (3 * κ * δ)) * Real.exp ((2 + Λ + b * Ca) * j) := by gcongr
        _ = _ := by ring
    have f2 : ((n : ℝ) + 1) * c ≤ R * (L + 3) * (Real.exp (b * |H|) * Real.exp ((2 + Λ + b * Ca) * j)) := by
      have e1 : (1 : ℝ) ≤ Real.exp (b * |H|) := Real.one_le_exp (by positivity)
      calc _ ≤ (L + 3) * Real.exp j * c := by gcongr
        _ = R * (L + 3) * (1 * Real.exp ((2 + Λ + b * Ca) * j)) := by
          rw [hc, show (2 + Λ + b * Ca) * (j : ℝ) = j + (1 + Λ + b * Ca) * j by ring, Real.exp_add]; ring
        _ ≤ _ := by gcongr
    have f3 := (le_add_of_nonneg_right (zero_le_one' ℝ)).trans (Real.add_one_le_exp (R * (2 * (1 + 1 / (3 * κ * δ)) + (L + 3))))
    calc _ ≤ R * (2 * (1 + 1 / (3 * κ * δ)) + (L + 3)) * (Real.exp (b * |H|) * Real.exp ((2 + Λ + b * Ca) * j)) := by linarith
      _ ≤ Real.exp (R * (2 * (1 + 1 / (3 * κ * δ)) + (L + 3))) * (Real.exp (b * |H|) * Real.exp ((2 + Λ + b * Ca) * j)) := by gcongr
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  · have e1 := D.lk m j q.hm hj _ (hs _ (hpm i hi))
    have e2 := cost_any (h := h) hR q.t_pos.le q.htb hχ q.hm (D.av j hjN _ (hs _ (hpm i hi)))
    exact ⟨e1.rep, fun y hy v hv w hw g1 g2 => (e1.join y hy v hv w hw g1 g2).trans (ENNReal.ofReal_le_ofReal e2), fun v hv w hw g1 g2 => (e1.link v hv w hw g1 g2).trans (ENNReal.ofReal_le_ofReal e2)⟩
  · refine (hσ _ (hpm (i + 1) hi) _ (hpm i hi.le)).trans ?_
    have e1 : ((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n = 1 / n := by push_cast; ring
    rw [e1, abs_of_pos (by positivity)]
    have e2 := msh_mul_pow j
    have e3 := msh_pos j
    calc L * (1 / (n : ℝ)) ≤ msh j := by
          rw [mul_one_div, div_le_iff₀ hn0, hn1]
          have e4 : msh j * (⌈L⌉₊ * 2 ^ j + 1) = ⌈L⌉₊ * (msh j * 2 ^ j) + msh j := by ring
          rw [e4, e2, mul_one]; linarith [Nat.le_ceil L]
      _ ≤ rd A j := le_mul_of_one_le_left e3.le (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith)))

end ChargeContinuity.D1
