import ChargeContinuity.B6Chain

/-!
# `StB6`, part 2: clause (a), two thin points have finite distance

`links`: by `StB5` and Borel–Cantelli, almost surely for every `ε = 1/(m+1)` all points of a ball have links at all large levels. `main_a` puts the deterministic part (`B6Chain`) on this event.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B6

theorem summable_fail {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) : Summable fun k : ℕ => C * Real.exp (C * k - c * ε ^ 2 * k ^ 2 / Real.log (k + 2)) := by
  have ha : 0 < c * ε ^ 2 / (C + 1) := by positivity
  have hs : Summable fun k : ℕ => C * Real.exp (-1) ^ k := (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))).mul_left C
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := hlim.eventually ((Real.isLittleO_log_id_atTop.def (half_pos ha)))
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [h, eventually_ge_atTop 2] with k hk hk2
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hl : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  rw [id, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by linarith)] at hk
  have h1 : Real.log ((k : ℝ) + 2) ≤ c * ε ^ 2 / (C + 1) * k := hk.trans (by nlinarith)
  have h2 : (C + 1) * k ≤ c * ε ^ 2 * k ^ 2 / Real.log (k + 2) := by
    rw [le_div_iff₀ hl]
    calc (C + 1) * k * Real.log (k + 2) ≤ (C + 1) * k * (c * ε ^ 2 / (C + 1) * k) := by gcongr
      _ = c * ε ^ 2 * k ^ 2 := by field_simp
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_nat_mul]
  gcongr; linarith

/-- Borel–Cantelli for "off probability `p k`" -/
theorem ae_eventually_of_off {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Ω → Prop} {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : Summable p) {k₀ : ℕ} (h : ∀ k, k₀ ≤ k → Off P (p k) (A k)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, A k ω := by
  have h1 : ∑' k, P {ω | k₀ ≤ k ∧ ¬ A k ω} ≠ ∞ := by
    refine ((ENNReal.tsum_le_tsum fun k => ?_).trans_lt (ENNReal.ofReal_tsum_of_nonneg hp hs ▸ ENNReal.ofReal_lt_top)).ne
    by_cases hk : k₀ ≤ k
    · exact (measure_mono fun ω hω => hω.2).trans (h k hk)
    · simp [hk]
  have h2 : ∀ᵐ ω ∂P, ¬ ∃ᶠ k in atTop, k₀ ≤ k ∧ ¬ A k ω := by
    rw [ae_iff]; simpa only [not_not] using measure_setOfPred_frequently_eq_zero h1
  filter_upwards [h2] with ω hω
  filter_upwards [not_frequently.1 hω, eventually_ge_atTop k₀] with k h3 h4
  exact by_contra fun h5 => h3 ⟨h4, h5⟩

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- **Clause (a) from `StB5`.** -/
theorem main_a (hB5 : Skel.StB5 d K) (hd : 2 ≤ d) : ∃ pm : ℝ, 0 < pm ∧ ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (t β' : ℝ), IsFam K χ D → 0 < t → 0 ≤ β' → β' < √(2 * d) → Rq K χ D β' pm t < ∞ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
      IsThin (fun k => S.H 0 k x ω) (chg χ t) → IsThin (fun k => S.H 0 k y ω) (chg χ t) → intDist (D t (S.Hfine ω)).toExtMetric U x y < ∞ := by
  obtain ⟨pm, hpm, h5⟩ := hB5 hd
  refine ⟨pm, hpm, fun χ D t β' hF ht hβ hβ' hRq Ω _ P S => ?_⟩
  obtain ⟨R, hR, hup⟩ := Rq_lt_top_iff.1 hRq
  have := S.isProbabilityMeasure
  have hpar : IsPar K χ D t |χ t| {t} := ⟨hF, countable_singleton t, by rintro _ rfl; exact ht, by rintro _ rfl; exact le_rfl, by rintro _ rfl; exact le_rfl⟩
  have hA : (0 : ℝ) < 8 * (d + 1) := by positivity
  have links : ∀ n : ℕ, ∃ (Λ : ℝ) (Rep : Ω → ℕ → Set (Space d)), ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, ∀ x ∈ Metric.closedBall (0 : Space d) n,
      Linked (fun t => (D t (S.Hfine ω)).toExtMetric) {t} (Rep ω) (8 * (d + 1)) Λ (fun t => R * Real.exp (1 / ((m : ℝ) + 1) * k) * uk S χ k t x ω) k x := fun n => by
    obtain ⟨Λ, c, C, Φ, -, hc, hC, -, h⟩ := h5 t |χ t| n (8 * (d + 1)) n.cast_nonneg le_rfl
    obtain ⟨Rep, -, h⟩ := h χ D β' {t} R hpar hβ hβ' hR hup S
    refine ⟨Λ, Rep, ae_all_iff.2 fun m => ?_⟩
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact ae_eventually_of_off (fun k => by positivity) (summable_fail hc hC hε) (k₀ := ⌈Φ (1 / (1 / ((m : ℝ) + 1)))⌉₊) fun k hk =>
      h S.Hfine (Or.inl rfl) _ k hε ((div_le_one (by positivity)).2 (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)) (Nat.ceil_le.1 hk)
  choose Λ Rep links using links
  filter_upwards [ae_all_iff.2 links, A7.ae_reg (hF t ht) P S.Hfine (ST.isAdmissible_X S)] with ω hl hreg U hUo hUc x hx y hy hxt hyt
  have hj : JoinedIn U x y := (hUo.isConnected_iff_isPathConnected.1 hUc).joinedIn x hx y hy
  let γ : ℝ → Space d := hj.somePath.extend
  have hγ : Continuous γ := hj.somePath.continuous_extend
  have hγ0 : γ 0 = x := hj.somePath.extend_zero
  have hγ1 : γ 1 = y := hj.somePath.extend_one
  have hγU : γ '' Icc 0 1 ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    have : γ s = hj.somePath ⟨s, hs⟩ := hj.somePath.extend_apply hs
    rw [this]; exact hj.somePath_mem _
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image hγ
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hUo hγU
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge M
  have hKn : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall (0 : Space d) n := fun s hs => Metric.closedBall_subset_closedBall hn (hM ⟨s, hs, rfl⟩)
  have hnr : ∀ᶠ k : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) 1, nr (Λ n) k (γ s) ⊆ U := by
    filter_upwards [eventually_nr (d := d) (Λ := Λ n) hδ] with k hk s hs
    exact (hk _).trans ((Metric.ball_subset_thickening (mem_image_of_mem γ hs) δ).trans hδU)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- a thin point of the path is joined to every near representative of a deep level
  have thin : ∀ s ∈ Icc (0 : ℝ) 1, IsThin (fun k => S.H 0 k (γ s) ω) (chg χ t) → ∀ᶠ k : ℕ in atTop, ∀ v ∈ Rep n ω k, v ∈ nr (8 * (d + 1)) k (γ s) → intDist (D t (S.Hfine ω)).toExtMetric U v (γ s) < ∞ := by
    intro s hs hthin
    obtain ⟨m, hm⟩ := summable_cost ht (zero_le_one.trans hR) hthin
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((hl n m).and hnr)
    filter_upwards [eventually_ge_atTop k₁] with k hk v hv hv'
    refine fin_to_point (E := fun t => (D t (S.Hfine ω)).toExtMetric) hreg (fun j hj => (hk₁ j (hk.trans hj)).1 _ (hKn s hs)) (fun j hj => (hk₁ j (hk.trans hj)).2 s hs) (hγU ⟨s, hs, rfl⟩) ?_ hv hv'
    have h2 : Summable fun j : ℕ => R * Real.exp (1 / ((m : ℝ) + 1) * ((k + j : ℕ) : ℝ)) * uk S χ (k + j) t (γ s) ω := by
      refine ((summable_nat_add_iff k).2 hm).congr fun j => ?_
      rw [add_comm k j]; rfl
    exact h2.tsum_ofReal_ne_top
  obtain ⟨k, ⟨hk1, hk2⟩, hk3, hk4⟩ := (((hl n 0).and hnr).and ((thin 0 h0 (by rwa [hγ0])).and (thin 1 h1 (by rwa [hγ1])))).exists
  obtain ⟨v, hv, hv'⟩ := (hk1 _ (hKn 0 h0)).rep
  obtain ⟨w, hw, hw'⟩ := (hk1 _ (hKn 1 h1)).rep
  have a1 := hk3 v hv hv'
  have a2 := hk4 w hw hw'
  have a3 : intDist (D t (S.Hfine ω)).toExtMetric U v w < ∞ := by
    exact fin_along_path (E := fun t => (D t (S.Hfine ω)).toExtMetric) hA hγ.continuousOn (fun s hs => ⟨_, hk1 _ (hKn s hs)⟩) hk2 hv hv' hw hw'
  rw [hγ0] at a1; rw [hγ1] at a2
  rw [Tkt.intDist_comm] at a1
  exact (Tkt.intDist_triangle x v y).trans_lt (ENNReal.add_lt_top.2 ⟨a1, (Tkt.intDist_triangle v w y).trans_lt (ENNReal.add_lt_top.2 ⟨a3, a2⟩)⟩)

end ChargeContinuity.B6
