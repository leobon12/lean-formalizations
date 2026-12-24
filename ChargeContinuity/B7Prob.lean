import ChargeContinuity.B7Det
import ChargeContinuity.A7Skel

/-!
# `StB7`, the two probabilistic steps at one parameter

* `disc`: discrete crossings at one parameter `t` (from `StA4u`, `StB2`(b), `StB5`, `StB6`): off probability `p'`, every chain with steps `≤ C₀2^{-m}` and `|z_0 - z_N| ≥ σ` has `Σ_{i<N} u_m(t,z_i) ≥ e^{-ζm}`.
* `exits`: with positive probability, also on every event of probability near `1`, there is a chain with `Σ_{i<N} u_k(t,z_i) ≤ 2e^{εk}` (from `StA4u`, `StB2`(a), `StA2`(d)): the stops of a cheap crossing of the shell of `T_X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open ChargeContinuity.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B7

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- discrete crossings at the parameter `t` and the level `m`, for one `ω` -/
def Chn {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (χ : ℝ → ℝ) (R₀ C₀ σ ζ : ℝ) (m : ℕ) (t : ℝ) (ω : Ω) : Prop :=
  ∀ (N : ℕ) (z : ℕ → Space d), (∀ i ≤ N, ‖z i‖ ≤ R₀) → (∀ i < N, ‖z (i + 1) - z i‖ ≤ C₀ * msh m) → σ ≤ ‖z 0 - z N‖ → Real.exp (-ζ * m) ≤ ∑ i ∈ Finset.range N, uk S χ m t (z i) ω

theorem isPar_single {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) : IsPar K χ D t |χ t| {t} :=
  ⟨hD, countable_singleton t, fun _ h => by rw [mem_singleton_iff.1 h]; exact ht, fun _ h => (mem_singleton_iff.1 h).le, fun _ h => by rw [mem_singleton_iff.1 h]⟩

/-- **Discrete crossings at one parameter.** -/
theorem disc (hA4u : StA4u d K) (hB2 : StB2 d K) (hB5 : StB5 d K) (hB6 : StB6 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t)
    (R₀ C₀ : ℝ) {σ ζ p' : ℝ} (hσ : 0 < σ) (hζ : 0 < ζ) (hp' : 0 < p') :
    ∃ m₀ : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m : ℕ), m₀ ≤ m → Off P p' (Chn S χ R₀ C₀ σ ζ m t) := by
  obtain ⟨pm₂, hpm₂, h2⟩ := hB2 hd
  obtain ⟨pm₅, hpm₅, h5⟩ := hB5 hd
  obtain ⟨κ, hκ, hD', hU⟩ := (hA4u hd).2 χ D hD (min pm₂ (1 / 2)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
  set D' : ℝ → Distr d → LSCMetric (Space d) := fun t g => ST.smul (κ t) (hκ t) (D t g)
  have hlow : Low K D' {t} 1 pm₂ := Low.mono (hU.low t ht) Subset.rfl le_rfl (min_le_left _ _)
  obtain ⟨β, hβ0, hβ1, hβ⟩ := ((hB6 hd).2 χ D' t hD' ht).1
  obtain ⟨R, hR1, hup⟩ := Rq_lt_top_iff.1 (hβ pm₅ hpm₅)
  have hpar := isPar_single hD' ht
  obtain ⟨Λ', c₅, C₅, Φ, -, hc₅, hC₅, -, h5⟩ := h5 t |χ t| (max R₀ 0) (max (8 * (d + 1)) C₀) (le_max_right _ _) (le_max_left _ _)
  obtain ⟨b₁, hb₁, h2⟩ := (h2 t |χ t|).2
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := h2 (Metric.closedBall 0 (max R₀ 0 + 1)) Metric.isBounded_closedBall
  have hR0 : 0 < R := by linarith
  -- the depth of `StB2`(b)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, C₂ * Real.exp (-c₂ * n) ≤ p' / 2 := by
    have h1 : Tendsto (fun n : ℕ => C₂ * Real.exp (-(c₂ * n))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₂)).const_mul C₂
    obtain ⟨n, hn⟩ := (h1.eventually_lt_const (half_pos hp')).exists
    exact ⟨n, by rw [neg_mul]; exact hn.le⟩
  set L : ℝ := Real.exp (-C₂ * n) * min (σ / 2) 1 ^ b₁ with hL
  have hL0 : 0 < L := by positivity
  set ε : ℝ := min (ζ / 2) 1
  have hε : 0 < ε := by positivity
  set A : ℝ := max (8 * (d + 1)) C₀
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have e1 : ∀ᶠ m : ℕ in atTop, Φ (1 / ε) ≤ m := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e2 := (exp_quad_tendsto hc₅ hC₅ hε).eventually_le_const (half_pos hp')
  have e3 := (sq_msh_tendsto A).eventually_le_const (show 0 < min 1 (σ / 4) by positivity)
  have e4 : ∀ᶠ m : ℕ in atTop, R * Real.exp (-(ζ / 2 * m)) < L := by
    have h1 : Tendsto (fun m : ℕ => R * Real.exp (-(ζ / 2 * m))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hζ))).const_mul R
    exact h1.eventually_lt_const hL0
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨m₀, fun {Ω _ P} S m hm => ?_⟩
  obtain ⟨h1, h1', h3, h4⟩ := hm₀ m hm
  obtain ⟨Rep, -, h5⟩ := h5 χ D' β {t} R hpar hβ0 hβ1 hR1 hup S
  have h6 := h5 S.Hfine (Or.inl rfl) ε m hε (min_le_right _ _) h1
  have h7 := h2 χ D' {t} 1 hpar one_pos le_rfl hlow S S.Hfine (Or.inl rfl) n
  refine ((h6.and h7 (by positivity) (by positivity)).le (by linarith)).mono fun ω hω N z hz hs hσz => ?_
  obtain ⟨hlink, hhol⟩ := hω
  have hball : ∀ i ≤ N, z i ∈ Metric.closedBall (0 : Space d) (max R₀ 0) := fun i hi => by
    rw [mem_closedBall_zero_iff]; exact (hz i hi).trans (le_max_left _ _)
  have hstep : ∀ i < N, z (i + 1) ∈ nr A m (z i) := fun i hi => by
    rw [nr, Metric.mem_closedBall, dist_eq_norm]
    refine (hs i hi).trans (mul_le_mul_of_nonneg_right ?_ (msh_pos m).le)
    have h8 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [m.cast_nonneg (α := ℝ)])
    exact (le_max_right _ _).trans (le_mul_of_one_le_right hA.le h8)
  obtain ⟨v, hv, w, hw, -, hvw⟩ := chain_le (c := fun x t => R * Real.exp (ε * m) * uk S χ m t x ω) (mem_singleton t) (fun i hi => hlink (z i) (hball i hi)) hstep
  rw [nr, Metric.mem_closedBall, dist_eq_norm] at hv hw
  have h9 := h3.trans (min_le_left _ _)
  have h10 := h3.trans (min_le_right _ _)
  have hF : ∀ x y : Space d, ‖x - y‖ ≤ A * ((m : ℝ) + 1) ^ 2 * msh m → y ∈ Metric.closedBall (0 : Space d) (max R₀ 0) → x ∈ Metric.closedBall (0 : Space d) (max R₀ 0 + 1) := fun x y h h' => by
    rw [mem_closedBall_zero_iff] at h' ⊢
    have : x = (x - y) + y := by abel
    rw [this]; linarith [norm_add_le (x - y) y]
  have hfar : σ / 2 ≤ ‖v - w‖ := by
    have : z 0 - z N = -(v - z 0) + (v - w) + (w - z N) := by abel
    rw [this] at hσz
    linarith [norm_add_le (-(v - z 0) + (v - w)) (w - z N), norm_add_le (-(v - z 0)) (v - w), norm_neg (v - z 0)]
  have h11 := hhol t (mem_singleton t) v (hF v _ hv (hball 0 (Nat.zero_le _))) w (hF w _ hw (hball N le_rfl))
  have h12 : ENNReal.ofReal L ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, R * Real.exp (ε * m) * uk S χ m t (z i) ω) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by have := uk_pos S χ m t (z i) ω; positivity]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (h11.trans hvw)
    rw [hL, one_mul]
    gcongr
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, uk S χ m t (z i) ω := Finset.sum_nonneg fun i _ => (uk_pos S χ m t (z i) ω).le
  rw [← Finset.mul_sum, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h12
  by_contra hlt
  have h13 : R * Real.exp (ε * m) * ∑ i ∈ Finset.range N, uk S χ m t (z i) ω ≤ R * Real.exp (ζ / 2 * m) * Real.exp (-ζ * m) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) m.cast_nonneg)) hR0.le) (not_le.1 hlt).le hsum (by positivity)
  have h14 : R * Real.exp (ζ / 2 * m) * Real.exp (-ζ * m) = R * Real.exp (-(ζ / 2 * m)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  linarith

omit [NeZero d] in
/-- a crossing of the shell of `T_X` moves by at least `1` -/
theorem one_le_dist {x y : Space d} (hx : x ∈ cbox (0 : Space d) (1 * 1)) (hy : y ∉ obox (0 : Space d) (1 * 2)) : 1 ≤ ‖x - y‖ := by
  obtain ⟨i, hi⟩ := not_forall.1 hy
  have h1 := hx i
  have h2 := PiLp.norm_apply_le (x - y) i
  rw [Real.norm_eq_abs] at h2
  simp only [PiLp.zero_apply, sub_zero, not_lt, PiLp.sub_apply] at hi h1 h2
  have h3 := abs_sub_abs_le_abs_sub (y i) (x i)
  rw [abs_sub_comm] at h3
  linarith

/-- two events meet if the probability of the first is larger than the failure probability of the second -/
theorem exists_of_off {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Ω → Prop} {p q : ℝ} (hA : ENNReal.ofReal q ≤ P {ω | A ω}) (hB : Off P p B) (hq : 0 < q) (hpq : p < q) : ∃ ω, A ω ∧ B ω := by
  by_contra hno
  have h1 : ENNReal.ofReal q ≤ ENNReal.ofReal p := hA.trans ((measure_mono fun ω hω h => hno ⟨ω, hω, h⟩).trans hB)
  exact absurd h1 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hq).2 hpq))

/-- **Exits at one parameter.** -/
theorem exits (hA4u : StA4u d K) (hB2 : StB2 d K) (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) :
    ∃ p₀ R₀ : ℝ, 0 < p₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (G : Ω → Prop), Off P (p₀ / 4) G →
      ∃ ω, G ω ∧ ∃ (N : ℕ) (z : ℕ → Space d), (∀ i, ‖z i‖ ≤ R₀) ∧ (∀ i < N, ‖z (i + 1) - z i‖ ≤ 1 * msh k) ∧ 1 / 2 ≤ ‖z 0 - z N‖ ∧
        ∑ i ∈ Finset.range N, uk S χ k t (z i) ω ≤ 2 * Real.exp (ε * k) ∧ ∀ i, |S.H 0 k (z i) ω| ≤ (√(2 * d) + ε) * (k * Real.log 2) := by
  obtain ⟨pm₂, hpm₂, h2⟩ := hB2 hd
  set p₀ : ℝ := min pm₂ (1 / 2)
  have hp₀ : 0 < p₀ := by positivity
  obtain ⟨κ, hκ, hD', hU⟩ := (hA4u hd).2 χ D hD p₀ hp₀ ((min_le_right _ _).trans_lt (by norm_num))
  set D' : ℝ → Distr d → LSCMetric (Space d) := fun t g => ST.smul (κ t) (hκ t) (D t g)
  have hlow : Low K D' {t} 1 pm₂ := Low.mono (hU.low t ht) Subset.rfl le_rfl (min_le_left _ _)
  have hpar := isPar_single hD' ht
  have hFb : Bornology.IsBounded (cbox (0 : Space d) (1 * 2)) := (Nrm.isCompact_cbox _ _).isBounded
  obtain ⟨R₀, hR₀⟩ := hFb.exists_norm_le
  obtain ⟨c, C, Φ, hc, hC, -, h2⟩ := (h2 t |χ t|).1 _ hFb
  refine ⟨p₀, R₀, hp₀, fun ε hε hε1 => ?_⟩
  obtain ⟨c', C', hc', hC', hsl⟩ := (nA2 K hd).2.2 _ hFb ε hε
  have e1 : ∀ᶠ k : ℕ in atTop, Φ (1 / ε) ≤ k := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e2 := (exp_quad_tendsto hc hC hε).eventually_le_const (show 0 < p₀ / 4 by positivity)
  have e3 : ∀ᶠ k : ℕ in atTop, C' * Real.exp (-(c' * k)) ≤ p₀ / 4 := by
    have h1 : Tendsto (fun n : ℕ => C' * Real.exp (-(c' * n))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc')).const_mul C'
    exact h1.eventually_le_const (by positivity)
  have e4 := msh_tendsto.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and e4)))
  refine ⟨k₀, fun k hk {Ω _ P} S G hG => ?_⟩
  obtain ⟨h1, h3, h4, hmsh⟩ := hk₀ k hk
  have := S.isProbabilityMeasure
  have h5 := (h2 χ D' {t} 1 hpar one_pos le_rfl hlow S S.Hfine (Or.inl rfl) ε k hε hε1 h1).le h3
  have h6 : Off P (p₀ / 4) fun ω => ∀ x ∈ cbox (0 : Space d) (1 * 2), |S.H 0 k x ω| ≤ (√(2 * d) + ε) * (k * Real.log 2) := by
    refine le_trans (measure_mono fun ω hω => ?_) ((hsl S k).trans (ENNReal.ofReal_le_ofReal (by rw [neg_mul]; exact h4)))
    by_contra h7
    exact hω fun x hx => not_lt.1 fun h8 => h7 ⟨x, hx, h8⟩
  have h7 : Off P 0 fun ω => Tkt.Reg (D' t (S.Hfine ω)).toExtMetric := off_zero.2 (A7.ae_reg (hD' t ht) P S.Hfine (ST.isAdmissible_X S))
  have h8 := (hG.and (h5.and (h6.and h7 (by positivity) le_rfl) (by positivity) (by positivity)) (by positivity) (by positivity))
  obtain ⟨ω, hTX, hω⟩ := exists_of_off (hU.upp t ht S) h8 hp₀ (by linarith)
  obtain ⟨hGω, hex, hH, hreg⟩ := hω
  refine ⟨ω, hGω, ?_⟩
  -- a cheap crossing of the shell
  have h9 : TX (D' t (S.Hfine ω)).toExtMetric < ENNReal.ofReal 2 := hTX.trans_lt (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff] <;> norm_num)
  unfold TX Tkt.shCross Tkt.cross intSetDist at h9
  simp only [iInf_lt_iff] at h9
  obtain ⟨x, hx, y, hy, h9⟩ := h9
  obtain ⟨Q, L, hQ, hQ0, hQL, hlt⟩ := Tkt.exists_arc_lt h9
  have hpath := A7.isPath_of_arc hQ
  have hQF : ∀ s ∈ Icc 0 L, Q s ∈ cbox (0 : Space d) (1 * 2) := fun s hs => (hQ.mapsTo hs).1
  obtain ⟨N, z, hz0, hz, hst, hzN, hsum⟩ := exists_stops (D' t (S.Hfine ω)).toExtMetric Q (fun x => ENNReal.ofReal (1 * Real.exp (-ε * k) * uk S χ k t x ω)) (msh_pos k) hQ.nonneg (hQ.continuousOn hreg)
    fun s hs s' hs' h => hex t (mem_singleton t) _ (hQF s hs) Q s s' (A7.isPath_sub hpath hs.1 hs'.1 hs'.2) rfl h
  have hzF : ∀ i, z i ∈ cbox (0 : Space d) (1 * 2) := fun i => by obtain ⟨s, hs, h⟩ := hz i; rw [← h]; exact hQF s hs
  refine ⟨N, z, fun i => hR₀ _ (hzF i), fun i hi => by rw [one_mul]; exact (hst i hi).le, ?_, ?_, fun i => hH _ (hzF i)⟩
  · have h10 := one_le_dist hx.1 hy.2
    rw [← hQ0, ← hz0, ← hQL] at h10
    have h11 : z 0 - Q L = (z 0 - z N) - (Q L - z N) := by abel
    rw [h11] at h10
    linarith [norm_sub_le (z 0 - z N) (Q L - z N)]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := uk_pos S χ k t (z i) ω; positivity, ← Finset.mul_sum, one_mul, hQ.len] at hsum
    have h12 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 (hsum.trans_lt hlt)
    have h13 : Real.exp (ε * k) * Real.exp (-ε * k) = 1 := by rw [← Real.exp_add]; simp
    calc _ = Real.exp (ε * k) * (Real.exp (-ε * k) * ∑ i ∈ Finset.range N, uk S χ k t (z i) ω) := by rw [← mul_assoc, h13, one_mul]
      _ ≤ Real.exp (ε * k) * 2 := mul_le_mul_of_nonneg_left h12.le (Real.exp_pos _).le
      _ = _ := mul_comm _ _

end ChargeContinuity.B7
