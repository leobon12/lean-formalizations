import ThickPoints.OhMain
import ThickPoints.OgMain
import ThickPoints.OfUniv
import ThickPoints.OfCore
import ThickPoints.NcFinal

/-!
# Theorem 10.1 for every admissible kernel, in terms of a number `q` with `IsCharge d ξ q`

* `ae_small_kernel`: `sup_{‖z - x‖ ≤ r_n} |H_n(z)| = o(n)` for the bands of every kernel, from Lemma 2.1 (`Nc.main_F8as`) and the Gaussian tail at `x`.
* `sets_limit_kernel`, `points_limit_kernel`: the almost sure exponents, from L8a (`RT6.StL8a`) and L6 (`RT6.StL6`, through `Og.upper_kernel`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist)
open scoped unitInterval ENNReal

namespace ThickPoints.Oh

universe u

variable {d : ℕ} {K : Space d → ℝ}

/-- The potentials are bounded away from the two poles. -/
theorem pot_le (hK : IsBandKernel K) {ρ : ℝ} (hρ : 0 < ρ) (x y : Space d) : ∃ M : ℝ, ∀ (n : ℕ) (z : Space d), ρ ≤ ‖z - x‖ → ρ ≤ ‖z - y‖ → Og.pot K n x y z ≤ M := by
  have h : ∀ (n : ℕ) (p z : Space d), ρ ≤ ‖z - p‖ → bandCov K 0 n z p ≤ max 0 (Real.log (1 / ρ)) + Real.log 2 := fun n p z hz => by
    have hpos := hρ.trans_le hz
    have h1 := Lh.bandCov_le_log hK n (sub_ne_zero.1 (norm_pos_iff.1 hpos))
    have h2 : Real.log (1 / ‖z - p‖) ≤ Real.log (1 / ρ) := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hρ hz)
    linarith [max_le_max_left 0 h2]
  exact ⟨_, fun n z h1 h2 => add_le_add (h n x z h1) (h n y z h2)⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}

/-- The values at a fixed point are `o(n)`. -/
theorem ae_point_kernel (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) (x : Space d) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, |H n x ω| ≤ δ * n := by
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |H n x ω| ≤ 1 / ((m : ℝ) + 1) * n := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hs : Summable fun n : ℕ => 2 * Real.exp (n * -(δ ^ 2 / 4)) :=
      (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (by positivity))).mul_left 2
    have hle : ∀ n : ℕ, P {ω | δ * n < |H n x ω|} ≤ ENNReal.ofReal (2 * Real.exp (n * -(δ ^ 2 / 4))) := fun n => by
      refine (Nc.point_tail hK hW n.cast_nonneg (hH n) x (v := n + 1) (by positivity) (by linarith) (by positivity)).trans ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 h
        rw [div_le_iff₀ (by positivity)]
        have h1 : 0 ≤ δ ^ 2 * n * (n - 1) := by
          have := sub_nonneg.2 hn
          positivity
        nlinarith
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hle))] with ω hω
    filter_upwards [hω] with n hn
    exact not_lt.1 hn
  filter_upwards [ae_all_iff.2 key] with ω h δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [h m] with n h1
  exact h1.trans (mul_le_mul_of_nonneg_right hm.le n.cast_nonneg)

/-- **The bands of every kernel near a fixed point**: `sup_{‖z - x‖ ≤ r_n} |H_n(z)| = o(n)` almost surely. -/
theorem ae_small_kernel (hK : IsBandKernel K) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) (x : Space d) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n → |H n z ω| ≤ δ * n := by
  have hosc := Of.ae_every_universe (K := K) (Φ := fun f => ∃ C : ℝ, ∀ (n : ℕ) (y : Space d), ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n → |f n x - f n y| ≤ C * √((n + 1) * Real.log (n + 2)))
    (fun P W H hW hH => by
      obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
      filter_upwards [Nc.main_F8as K hK P W H ⟨hW, hH⟩] with ω h
      obtain ⟨C, hC⟩ := h R 0
      exact ⟨C, fun n y hy => (hC n x hR).2 y (by simpa using hy)⟩) P W H hW hH
  filter_upwards [ae_point_kernel hK hW hH x, hosc] with ω h1 h2 δ hδ
  obtain ⟨C, hC⟩ := h2
  filter_upwards [h1 (δ / 2) (half_pos hδ), Of.eventually_sqrt_le C (half_pos hδ)] with n h3 h4 z hz
  have h5 := (hC n z (by rwa [norm_sub_rev])).trans h4
  rw [abs_le] at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- The shell exponents as lower orders. -/
theorem shell_atLeast_kernel (h8a : RT6.StL8a.{u}) (hd : 3 ≤ d) (hK : IsBandKernel K) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) (z : Space d)
    {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, RT6.AtLeast (fun n => ENNReal.ofReal (acrossDist ξ (fun x => -H n x ω) z (2 * r) r)) (-1 + ξ * q) := by
  filter_upwards [(h8a (by omega) hξ hq K hK P W H hW hH).1 z r hr] with ω h
  refine atLeast_of_tendsto (fun n => HigherDimLQGMetric.DGZ.acrossDist_pos (by omega) ((hH n).continuous ω).neg hr.le (by linarith)) ?_
  rwa [show -1 + ξ * q = ξ * q - 1 by ring]

/-- **The almost sure exponent of the distance of two sets**, for every kernel. -/
theorem sets_limit_kernel (h8a : RT6.StL8a.{u}) (h6 : RT6.StL6.{u}) (hd : 3 ≤ d) (hK : IsBandKernel K) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H)
    {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal / bandTime n) atTop (𝓝 (-1 + ξ * q)) := by
  have hAn : A.Nonempty := hAi.mono interior_subset
  have hBn : B.Nonempty := hBi.mono interior_subset
  obtain ⟨s, hs, t, ht, hcov, hfar⟩ := La.exists_shell_cover hA hB hAB hAn
  obtain ⟨x, hx⟩ := hAi
  obtain ⟨y, hy⟩ := hBi
  obtain ⟨ρ₁, hρ₁, h₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨ρ₂, hρ₂, h₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hρ := lt_min hρ₁ hρ₂
  obtain ⟨M, hM⟩ := pot_le hK hρ x y
  have hxy : x ≠ y := fun h => Set.disjoint_left.1 hAB (interior_subset hx) (h ▸ interior_subset hy)
  obtain ⟨V, -, -, -, hV⟩ := Og.upper_kernel h6 hd hK hξ hq isOpen_univ isConnected_univ (mem_univ x) (mem_univ y) hxy
  filter_upwards [(ae_ball_iff t.countable_toSet).2 fun w _ => shell_atLeast_kernel h8a hd hK hξ hq hW hH w hs, hV P W H hW hH] with ω hlow hup
  refine tendsto_of_orders ?_ ?_
  · have h := hup (max 0 (-q))
    rw [min_eq_left (le_max_right _ _), show -1 - ξ * -q = -1 + ξ * q by ring] at h
    exact atMost_of_factor h fun n => middle_part hξ (le_max_left 0 (-q)) hρ V ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans h₁)
      ((Metric.closedBall_subset_closedBall (min_le_right _ _)).trans h₂) hAB (hM n)
  · intro ε hε
    filter_upwards [(Filter.eventually_all_finset t).2 fun w hw => hlow w hw ε hε] with n hn
    have hc := (hH n).continuous ω
    rw [Li.passageDist_sets_univ hc ξ hAn hBn]
    refine ENNReal.ofReal_le_ofReal (le_trans ((Finset.le_inf'_iff ht _).2 fun w hw => ?_) (setDist_lower_cover (by omega) hc.neg hAn hBn hs t ht hcov hfar))
    have h1 := hn w hw
    rw [ENNReal.ofReal_le_ofReal_iff'] at h1
    exact h1.resolve_right (not_le.2 (Real.exp_pos _))

theorem sets_pos_kernel (hH : IsBandSequence P W K H) (ξ : ℝ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hAn : A.Nonempty) (hBn : B.Nonempty) (n : ℕ) (ω : Ω) :
    0 < (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal := by
  have h := ST2.passageDist_sets_pos_lt_top ((hH n).continuous ω) ξ hA hB hAB hAn hBn
  exact ENNReal.toReal_pos h.1.ne' h.2.ne

/-- **The almost sure exponent of the inserted distances of two points**, for every kernel and its own potentials, all real `β` at once. -/
theorem points_limit_kernel (h8a : RT6.StL8a.{u}) (h6 : RT6.StL6.{u}) (hd : 3 ≤ d) (hK : IsBandKernel K) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * (bandCov K 0 n z x + bandCov K 0 n z y)) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop (𝓝 (-1 - ξ * min (-q) β)) := by
  obtain ⟨V, hVU, -, -, hV⟩ := Og.upper_kernel h6 hd hK hξ hq hU hUc hx hy hxy
  have hs0 : 0 < Lh.supDist x y := norm_pos_iff.2 fun h => hxy (WithLp.ofLp_injective 2 (sub_eq_zero.1 h)).symm
  have hy' : y ∉ HigherDimLFPP.DGZ.cbox x (2 * (Lh.supDist x y / 4)) := fun h => by
    have := (Lh.supDist_le_iff (by linarith)).2 h
    linarith
  filter_upwards [shell_atLeast_kernel h8a hd hK hξ hq hW hH x (r := Lh.supDist x y / 4) (by linarith), ae_small_kernel hK hW hH x, hV P W H hW hH] with ω hlow hsmall hup β
  refine tendsto_of_orders (atMost_of_le (hup β) fun n => iInf_le_iInf_of_subset fun Q hQ => ⟨hQ.1, hQ.2.1, fun t => hVU (hQ.2.2 t)⟩) ?_
  refine Lh.lower_bound_kernel hK (fun n z => H n z ω) hξ (by linarith) hy' (fun n => (hH n).continuous ω) hsmall ?_ β U
  rwa [show -1 - ξ * -q = -1 + ξ * q by ring]

end ThickPoints.Oh
