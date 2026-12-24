import ThickPoints.OhOrder
import ThickPoints.OhField
import ThickPoints.LaLow
import AlmostSureLFPP.Proofs
import AlmostSureLFPP.StatementCheckField

/-!
# Steps L8d, L8e (Theorem 10.1), from L8a and L8c

* `sets_limit`: the almost sure exponent of the distance of two sets, from shells (lower bound) and the middle part of an almost shortest path between two interior points (upper bound).
* `main_L8d`, `main_L8e`: the steps. The hypotheses `StL8a`, `StL8c` are proved in `OfMain.lean`, `OgFinal.lean`.
* `lfppExponent_spec`, `distance_exponents`, `point_to_point`, `point_to_point_exponent`, `lfppExponent_eq_setCharge`: the theorems of the same names in `Proofs.lean`, from the same two steps.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLQGMetric.DGZ (acrossDist lfppSetDist)
open scoped unitInterval ENNReal

namespace ThickPoints.Oh

universe u

variable {d : ℕ}

/-- The number `q` exists: mollifiers exist. -/
theorem exists_isCharge (hd : 1 ≤ d) (ξ : ℝ) : ∃ q, RT6.IsCharge d ξ q := by
  obtain ⟨ϱ⟩ := AlmostSureLFPP.ST.nonempty_mollifier hd
  have h : 0 < 1 / (100 * √(d : ℝ)) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  exact ⟨_, ϱ, _, half_pos h, half_lt_self h, rfl⟩

/-- The potentials are bounded away from the two poles. -/
theorem insertion_le {ρ : ℝ} (hρ : 0 < ρ) (x y : Space d) : ∃ M : ℝ, ∀ (n : ℕ) (z : Space d), ρ ≤ ‖z - x‖ → ρ ≤ ‖z - y‖ → insertion n x y z ≤ M := by
  have h : ∀ (n : ℕ) (p z : Space d), ρ ≤ ‖z - p‖ → bandCov (ballKernel d) 0 n z p ≤ max 0 (Real.log (1 / ρ)) + Real.log 2 := fun n p z hz => by
    have hpos := hρ.trans_le hz
    have h1 := Lh.bandCov_le_log ST.isBandKernel_ballKernel n (sub_ne_zero.1 (norm_pos_iff.1 hpos))
    have h2 : Real.log (1 / ‖z - p‖) ≤ Real.log (1 / ρ) := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hρ hz)
    linarith [max_le_max_left 0 h2]
  exact ⟨_, fun n z h1 h2 => add_le_add (h n x z h1) (h n y z h2)⟩

section
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}

/-- The shell exponents as lower orders. -/
theorem shell_atLeast (h8a : RT6.StL8a.{u}) (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W (ballKernel d) H) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, RT6.AtLeast (fun n => ENNReal.ofReal (acrossDist ξ (fun x => -H n x ω) z (2 * r) r)) (-1 + ξ * q) := by
  filter_upwards [(h8a (by omega) hξ hq _ ST.isBandKernel_ballKernel P W H hW hH).1 z r hr] with ω h
  refine atLeast_of_tendsto (fun n => HigherDimLQGMetric.DGZ.acrossDist_pos (by omega) ((hH n).continuous ω).neg hr.le (by linarith)) ?_
  rwa [show -1 + ξ * q = ξ * q - 1 by ring]

/-- **The almost sure exponent of the distance of two sets.** -/
theorem sets_limit (h8a : RT6.StL8a.{u}) (h8c : RT6.StL8c.{u}) (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W (ballKernel d) H)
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
  obtain ⟨M, hM⟩ := insertion_le hρ x y
  have hxy : x ≠ y := fun h => Set.disjoint_left.1 hAB (interior_subset hx) (h ▸ interior_subset hy)
  obtain ⟨V, -, -, -, hV⟩ := h8c hd hξ hq univ isOpen_univ isConnected_univ x (mem_univ x) y (mem_univ y) hxy
  filter_upwards [(ae_ball_iff t.countable_toSet).2 fun w _ => shell_atLeast h8a hd hξ hq hW hH w hs, hV P W H hW hH] with ω hlow hup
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

theorem sets_pos (hH : IsBandSequence P W (ballKernel d) H) (ξ : ℝ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hAn : A.Nonempty) (hBn : B.Nonempty) (n : ℕ) (ω : Ω) :
    0 < (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal := by
  have h := ST2.passageDist_sets_pos_lt_top ((hH n).continuous ω) ξ hA hB hAB hAn hBn
  exact ENNReal.toReal_pos h.1.ne' h.2.ne

/-- The exponent of the medians. -/
theorem sets_median (h8a : RT6.StL8a.{u}) (h8c : RT6.StL8c.{u}) (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W (ballKernel d) H)
    {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) (hAi : (interior A).Nonempty) (hBi : (interior B).Nonempty)
    {m : ℕ → ℝ} (hm : ∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween A B univ)).toReal) (m n)) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * q)) := by
  have hprob := hW.isProbabilityMeasure
  exact median_exponent (fun n => (ST2.measurable_passageDist (hH n).continuous (hH n).measurable ξ A B).ennreal_toReal)
    (sets_pos hH ξ hA hB hAB (hAi.mono interior_subset) (hBi.mono interior_subset)) (sets_limit h8a h8c hd hξ hq hW hH hA hB hAB hAi hBi) hm

/-- **The almost sure exponent of the inserted distances of two points**, all real `β` at once, in terms of `q`. -/
theorem points_limit (h8a : RT6.StL8a.{u}) (h8c : RT6.StL8c.{u}) (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) (hW : IsWhiteNoise P W) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop (𝓝 (-1 - ξ * min (-q) β)) := by
  obtain ⟨V, hVU, -, -, hV⟩ := h8c hd hξ hq U hU hUc x hx y hy hxy
  have hs0 : 0 < Lh.supDist x y := norm_pos_iff.2 fun h => hxy (WithLp.ofLp_injective 2 (sub_eq_zero.1 h)).symm
  have hy' : y ∉ HigherDimLFPP.DGZ.cbox x (2 * (Lh.supDist x y / 4)) := fun h => by
    have := (Lh.supDist_le_iff (by linarith)).2 h
    linarith
  filter_upwards [shell_atLeast h8a hd hξ hq hW hH x (r := Lh.supDist x y / 4) (by linarith), ae_ball_small hW hH x, hV P W H hW hH] with ω hlow hsmall hup β
  refine tendsto_of_orders (atMost_of_le (hup β) fun n => iInf_le_iInf_of_subset fun Q hQ => ⟨hQ.1, hQ.2.1, fun t => hVU (hQ.2.2 t)⟩) ?_
  refine Lh.main_L5b (by omega) (fun n z => H n z ω) hξ (by linarith) hy' (fun n => (hH n).continuous ω) hsmall ?_ β U
  rwa [show -1 - ξ * -q = -1 + ξ * q by ring]

end

/-! ### The two steps -/

theorem isLFPPExponent_of_isCharge (h8a : RT6.StL8a.{0}) (h8c : RT6.StL8c.{0}) (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) (hq : RT6.IsCharge d ξ q) : IsLFPPExponent d ξ q := by
  unfold IsLFPPExponent
  intro Ω _ P W hW H hH A B hA hB hAB hAi hBi m hm
  exact sets_median h8a h8c hd hξ hq hW hH hA hB hAB hAi hBi hm

/-- **L8d.** -/
theorem main_L8d (h8a : RT6.StL8a.{0}) (h8c : RT6.StL8c.{0}) : RT6.StL8d := by
  intro d hd ξ q hξ hq
  have h : IsLFPPExponent d ξ q := isLFPPExponent_of_isCharge h8a h8c hd hξ hq
  refine ⟨isLFPPExponent_of_isCharge h8a h8c hd hξ hq, fun Q hQ => hQ.unique (by omega) hξ.ne' h, ST2.lfppExponent_eq (by omega) hξ.ne' h, fun K => ?_⟩
  obtain ⟨ϱ, a, ha, ha', rfl⟩ := hq
  exact (AlmostSureLFPP.Proofs.lfppCharge_eq_setCharge hd hξ ϱ ha ha' K).symm

/-- **L8e.** `L8a`, `L8c` are used in the universe of `Ω`, and in the lowest one for the value of `lfppExponent`. -/
theorem main_L8e (h8a₀ : RT6.StL8a.{0}) (h8c₀ : RT6.StL8c.{0}) (h8a : RT6.StL8a.{u}) (h8c : RT6.StL8c.{u}) : RT6.StL8e.{u} := by
  intro d hd ξ hξ Ω _ P W H hW hH U hU hUc x hx y hy hxy
  obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
  rw [(main_L8d h8a₀ h8c₀ hd hξ hq).2.2.1]
  exact points_limit h8a h8c hd hξ hq hW hH hU hUc hx hy hxy

/-! ### The theorems of `Proofs.lean` -/

theorem lfppExponent_spec (h8a : RT6.StL8a.{0}) (h8c : RT6.StL8c.{0}) (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    IsLFPPExponent d ξ (lfppExponent d ξ) ∧ ∀ Q, IsLFPPExponent d ξ Q → Q = lfppExponent d ξ := by
  obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
  obtain ⟨h1, h2, h3, -⟩ := main_L8d h8a h8c hd hξ hq
  rw [h3]
  exact ⟨h1, h2⟩

theorem lfppExponent_eq_setCharge (h8a : RT6.StL8a.{0}) (h8c : RT6.StL8c.{0}) (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (K : NoiseKernel d) : lfppExponent d ξ = AllChargeCovariance.setCharge K ξ := by
  obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
  obtain ⟨-, -, h3, h4⟩ := main_L8d h8a h8c hd hξ hq
  exact h3.trans (h4 K).symm

section
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

theorem distance_exponents (h8a₀ : RT6.StL8a.{0}) (h8c₀ : RT6.StL8c.{0}) (h8a : RT6.StL8a.{u}) (h8c : RT6.StL8c.{u})
    (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (crossings d) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    (∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (crossings d)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
    ∀ A B : Set (Space d), IsCompact A → IsCompact B → Disjoint A B → (interior A).Nonempty → (interior B).Nonempty →
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-lfppExponent d ξ))) ∧
      ∀ a : ℕ → ℝ, (∀ n, IsMedian P (fun ω => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ)) (a n)) → Tendsto (fun n : ℕ => a n / bandTime n) atTop (𝓝 (-lfppExponent d ξ)) := by
  have hprob := hW.isProbabilityMeasure
  obtain ⟨q, hq⟩ := exists_isCharge (d := d) (by omega) ξ
  rw [(main_L8d h8a₀ h8c₀ hd hξ hq).2.2.1]
  have hcross := (h8a (by omega) hξ hq _ ST.isBandKernel_ballKernel P W H hW hH).2
  have hmeas : ∀ {Γ : Set (Curve d)} (n : ℕ), (Measurable fun ω => passageDist ξ (fun z => H n z ω) Γ) → Measurable fun ω => passageHeight ξ n (fun z => H n z ω) Γ := fun n h =>
    (Real.measurable_log.comp (h.ennreal_toReal.const_mul _)).const_mul _
  refine ⟨hcross, fun a ha => median_div (fun n => hmeas n ?_) hcross ha, fun A B hA hB hAB hAi hBi => ?_⟩
  · have h : ∀ ω, passageDist ξ (fun z => H n z ω) (crossings d) = ENNReal.ofReal (acrossDist ξ (fun z => -H n z ω) 0 2 1) := fun ω => Li.passageDist_crossings (by omega) ((hH n).continuous ω) ξ
    simp only [h]
    exact (HigherDimLQGMetric.DGZ.measurable_acrossDist (fun ω => ((hH n).continuous ω).neg) (fun z => ((hH n).measurable z).neg) ξ 0 2 1).ennreal_ofReal
  · have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => passageHeight ξ n (fun z => H n z ω) (pathsBetween A B univ) / bandTime n) atTop (𝓝 (-q)) := by
      filter_upwards [sets_limit h8a h8c hd hξ hq hW hH hA hB hAB hAi hBi] with ω h
      exact (tendsto_height hξ fun n => sets_pos hH ξ hA hB hAB (hAi.mono interior_subset) (hBi.mono interior_subset) n ω).2 h
    exact ⟨hlim, fun a ha => median_div (fun n => hmeas n (ST2.measurable_passageDist (hH n).continuous (hH n).measurable ξ A B)) hlim ha⟩

theorem point_to_point (h8a₀ : RT6.StL8a.{0}) (h8c₀ : RT6.StL8c.{0}) (h8a : RT6.StL8a.{u}) (h8c : RT6.StL8c.{u})
    (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : ∀ᵐ ω ∂P,
    ∀ β : ℝ, Tendsto (fun n : ℕ => Real.log (passageDist ξ (fun z => H n z ω + β * insertion n x y z) (pathsBetween {x} {y} U)).toReal / bandTime n) atTop
      (𝓝 (-1 - ξ * min (-lfppExponent d ξ) β)) :=
  main_L8e h8a₀ h8c₀ h8a h8c hd hξ P W H hW hH U hU hUc x hx y hy hxy

theorem point_to_point_exponent (h8a₀ : RT6.StL8a.{0}) (h8c₀ : RT6.StL8c.{0}) (h8a : RT6.StL8a.{u}) (h8c : RT6.StL8c.{u})
    (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (W : WhiteNoiseIndex d → Ω → ℝ) (hW : IsWhiteNoise P W) (H : ℕ → Space d → Ω → ℝ) (hH : IsBandSequence P W (ballKernel d) H)
    {U : Set (Space d)} (hU : IsOpen U) (hUc : IsConnected U) {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (m : ℕ → ℝ) (hm : ∀ n, IsMedian P (fun ω => (passageDist ξ (fun z => H n z ω) (pathsBetween {x} {y} U)).toReal) (m n)) :
    Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 (-1 + ξ * max (lfppExponent d ξ) 0)) := by
  have hprob := hW.isProbabilityMeasure
  refine median_exponent (fun n => (measurable_points (hH n).continuous (hH n).measurable ξ hU hUc hx hy).ennreal_toReal) (fun n ω => ?_) ?_ hm
  · have h := ST2.passageDist_pos_lt_top ((hH n).continuous ω) ξ hU hUc hx hy hxy
    exact ENNReal.toReal_pos h.1.ne' h.2.ne
  · filter_upwards [point_to_point h8a₀ h8c₀ h8a h8c hd hξ W hW H hH hU hUc hx hy hxy] with ω h
    have h0 := h 0
    rw [ST2.zero_charge] at h0
    simpa only [zero_mul, add_zero] using h0

end

end ThickPoints.Oh
