import LBMHigherDim.Coupling.StrongFeller

/-!
# Theorem L2.16(c): weak continuity of `x ↦ Law_{P_x}(X)` (LBM-TC's named input `LBMStartContinuityInput`)

Route (by the mirror coupling instead of the stability theorem L2.10(e)): under `P_{x₀}` let `B̄ = mirrorPath m B` (law `P_y`),
`τ` the coupling time. On `Λ*` for both paths, the clocks have equal increments after `τ` (additivity), so the time-changed paths
satisfy `X̄_u = X_{u'}` with `|u' − u| ≤ a := max(F_τ, F'_τ)` when `u ≥ F'_τ`, and `X̄_u = B̄_t` with `t < τ` otherwise
(`timeChange_coupled`). The mirror path moves no more than `B` plus `|x − y|` (`dist_mirrorPath_le`). As `y → x₀`, `a → 0` in
`P_{x₀}`-probability (Lemma 5.13 and Lemma L2.15), so along a subsequence `X̄ → X` locally uniformly a.s., and bounded
convergence gives `E_y F(X) → E_{x₀} F(X)` for bounded continuous `F`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-! ### Two full clocks with equal increments after `τ` -/

/-- **Deterministic coupling of time changes.** Let `F, F'` be full clocks with `F'_t − F'_τ = F_t − F_τ` for `t ≥ τ`, and paths
`b' = b` from `τ` on. Then for every `u`, either `b'(F'⁻¹ u) = b(F⁻¹ u')` with `|u' − u| ≤ max(F_τ, F'_τ)`, or `u ≤ F'_τ` and
`F'⁻¹ u < τ`. -/
theorem timeChange_coupled {E : Type*} {F F' : ℝ≥0 → ℝ≥0} (hF : IsFullClock F) (hF' : IsFullClock F') {τ : ℝ≥0}
    (hadd : ∀ t, τ ≤ t → (F' t : ℝ) - F' τ = F t - F τ) {b b' : ℝ≥0 → E} (hb : ∀ t, τ ≤ t → b' t = b t)
    (u : ℝ≥0) :
    (∃ u' : ℝ≥0, |(u' : ℝ) - u| ≤ max (F τ : ℝ) (F' τ) ∧ b' (hF'.inv.symm u) = b (hF.inv.symm u')) ∨
      (u ≤ F' τ ∧ hF'.inv.symm u < τ) := by
  rcases lt_or_ge u (F' τ) with hu | hu
  · refine Or.inr ⟨hu.le, ?_⟩
    have h := hF'.apply_symm u
    rw [← h] at hu
    exact hF'.strict.lt_iff_lt.mp hu
  · refine Or.inl ⟨u - F' τ + F τ, ?_, ?_⟩
    · rw [NNReal.coe_add, NNReal.coe_sub hu]
      have h1 : (0 : ℝ) ≤ F τ := (F τ).2
      have h2 : (0 : ℝ) ≤ F' τ := (F' τ).2
      rw [abs_le]; constructor <;> [skip; skip] <;>
        linarith [le_max_left (F τ : ℝ) (F' τ), le_max_right (F τ : ℝ) (F' τ)]
    · set v : ℝ≥0 := u - F' τ + F τ with hv
      set g := hF.inv.symm v with hg
      have hFg : F g = v := hF.apply_symm v
      have hτg : τ ≤ g := by
        have : F τ ≤ F g := by rw [hFg, hv]; exact le_add_self
        exact hF.strict.le_iff_le.mp this
      have hF'g : F' g = u := by
        have h := hadd g hτg
        rw [hFg, hv, NNReal.coe_add, NNReal.coe_sub hu] at h
        exact NNReal.coe_injective (by linarith)
      rw [← hF'g, hF'.symm_apply, hb g hτg]

/-- **The mirror path moves no more than the path** (coordinatewise reflection): `|B̄_t − (2m − x)| ≤ |B_t − x| + |x − (2m − x)|`,
for every path. -/
theorem dist_mirrorPath_le (m x : Euc d) (ω : BrownianPath d) (t : ℝ≥0) :
    dist (mirrorPath m ω t) ((2 : ℝ) • m - x) ≤ dist (ω t) x + dist x ((2 : ℝ) • m - x) := by
  set y : Euc d := (2 : ℝ) • m - x with hy
  have hcoord : ∀ k, |mirrorPath m ω t k - y k| ≤ |ω t k - x k| + |x k - y k| := by
    intro k
    have hyk : y k = 2 * m k - x k := by simp [hy]
    rw [mirrorPath_apply]
    split_ifs
    · calc |ω t k - y k| = |(ω t k - x k) + (x k - y k)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    · rw [hyk, show 2 * m k - ω t k - (2 * m k - x k) = -(ω t k - x k) by ring, abs_neg]
      exact le_add_of_nonneg_right (abs_nonneg _)
  set v : Euc d := WithLp.toLp 2 fun k => |ω t k - x k| + |x k - y k| with hvdef
  set w₁ : Euc d := WithLp.toLp 2 fun k => |ω t k - x k| with hw₁
  set w₂ : Euc d := WithLp.toLp 2 fun k => |x k - y k| with hw₂
  have hvw : v = w₁ + w₂ := by ext k; simp [hvdef, hw₁, hw₂]
  have hn₁ : ‖w₁‖ = dist (ω t) x := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq]; simp [hw₁, sq_abs, Real.dist_eq]
  have hn₂ : ‖w₂‖ = dist x y := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq]; simp [hw₂, sq_abs, Real.dist_eq]
  have hle : dist (mirrorPath m ω t) y ≤ ‖v‖ := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
    simp only [hvdef, Real.norm_eq_abs, Real.dist_eq]
    rw [sq_abs, sq_abs]
    exact sq_le_sq' (by linarith [abs_le.mp (hcoord k), abs_nonneg (mirrorPath m ω t k - y k)]) (le_abs_self _ |>.trans (hcoord k))
  rw [← hn₁, ← hn₂]
  exact hle.trans (hvw ▸ norm_add_le _ _)

/-! ### Pathwise convergence of the coupled LBM paths -/

/-- The coupled clocks have equal increments after the coupling time (additivity on `Λ`). -/
theorem clock_mirror_add {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {m : Euc d} {ω : BrownianPath d}
    (hω : ω ∈ tcGoodSet ν) (hM : mirrorPath m ω ∈ tcGoodSet ν) (hτ : couplingTime m ω ≠ ⊤) (t : ℝ≥0)
    (ht : (couplingTime m ω).toNNReal ≤ t) :
    (clock ν (mirrorPath m ω) t : ℝ) - clock ν (mirrorPath m ω) (couplingTime m ω).toNNReal =
      clock ν ω t - clock ν ω (couplingTime m ω).toNNReal := by
  set τ' := (couplingTime m ω).toNNReal with hτ'
  have hsh : shiftPath τ' (mirrorPath m ω) = shiftPath τ' ω := by
    ext s : 1
    change mirrorPath m ω (τ' + s) = ω (τ' + s)
    refine mirrorPath_apply_of_le m ?_
    rw [← ENNReal.coe_toNNReal hτ, ← hτ']
    exact_mod_cast le_self_add
  have e1 := PCAF.ClockExists.pcafClock_add hω.1 τ' (t - τ')
  have e2 := PCAF.ClockExists.pcafClock_add hM.1 τ' (t - τ')
  rw [hsh, add_tsub_cancel_of_le ht] at e2
  rw [add_tsub_cancel_of_le ht] at e1
  rw [← PCAF.coe_clock_eq_pcafClock hω.1, ← PCAF.coe_clock_eq_pcafClock hω.1] at e1
  rw [← PCAF.coe_clock_eq_pcafClock hM.1, ← PCAF.coe_clock_eq_pcafClock hM.1] at e2
  have hfin : pcafClock ν (shiftPath τ' ω) (t - τ') ≠ ⊤ :=
    PCAF.ClockExists.pcafClock_ne_top (shiftPath_mem_tcGoodSet hω τ').1 _
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_add ENNReal.coe_ne_top hfin, ENNReal.coe_toReal, ENNReal.coe_toReal] at r1 r2
  linarith

/-- **Pathwise convergence**: if both paths are in `Λ*` for all `n`, `B_0 = x₀`, the coupling times are finite, `y_n → x₀` and
`a_n = max(F_τ(B), F_τ(B̄_n)) → 0`, then the LBM paths `X(B̄_n)` converge to `X(B)` locally uniformly. -/
theorem tendsto_tcPath_mirror {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {x₀ : Euc d} {y : ℕ → Euc d}
    (hy : Tendsto y atTop (𝓝 x₀)) {ω : BrownianPath d} (hω : ω ∈ tcGoodSet ν) (hω0 : ω 0 = x₀)
    (hM : ∀ n, mirrorPath ((1 / 2 : ℝ) • (x₀ + y n)) ω ∈ tcGoodSet ν)
    (hτ : ∀ n, couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω ≠ ⊤)
    (ha : Tendsto (fun n => max (pcafClock ν ω (couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω).toNNReal).toReal
      (pcafClock ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y n)) ω)
        (couplingTime ((1 / 2 : ℝ) • (x₀ + y n)) ω).toNNReal).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => tcPath ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y n)) ω)) atTop (𝓝 (tcPath ν ω)) := by
  set X := tcPath ν ω with hXdef
  have hF := isFullClock_clock_of_mem hω
  have hXapp : ∀ u, X.path u = ω (hF.inv.symm u) := fun u => by
    rw [hXdef, tcPath_path_apply_of_mem hω, invClock_eq_of_mem hω, ENNReal.toNNReal_coe]
  have hX0 : X.path 0 = x₀ := by
    rw [hXapp, show hF.inv.symm 0 = 0 by
      have := hF.symm_apply 0; rwa [hF.zero] at this, hω0]
  suffices h : Tendsto (fun n => (tcPath ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y n)) ω)).path) atTop (𝓝 X.path) by
    exact (PathSpace.continuous_mk.tendsto X.path).comp h
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K hK => ?_
  obtain ⟨T, hT⟩ := hK.bddAbove
  refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
  obtain ⟨θ, hθ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1)).uniformContinuousOn_of_continuous X.path.continuous.continuousOn)
    (r / 3) (by positivity)
  have hev1 := ha.eventually (gt_mem_nhds (lt_min hθ one_pos))
  have hev2 : ∀ᶠ n in atTop, dist (y n) x₀ < r / 6 := (Metric.tendsto_nhds.mp hy) (r / 6) (by positivity)
  filter_upwards [hev1, hev2] with n han hyn u hu
  set m : Euc d := (1 / 2 : ℝ) • (x₀ + y n) with hm
  set ω' := mirrorPath m ω with hω'
  have hF' := isFullClock_clock_of_mem (hM n)
  have hX'app : (tcPath ν ω').path u = ω' (hF'.inv.symm u) := by
    rw [tcPath_path_apply_of_mem (hM n), invClock_eq_of_mem (hM n), ENNReal.toNNReal_coe]
  set τ' := (couplingTime m ω).toNNReal with hτ'
  have hadd : ∀ t, τ' ≤ t → (clock ν ω' t : ℝ) - clock ν ω' τ' = clock ν ω t - clock ν ω τ' :=
    fun t ht => clock_mirror_add hω (hM n) (hτ n) t ht
  have hb : ∀ t, τ' ≤ t → ω' t = ω t := fun t ht => mirrorPath_apply_of_le m (by
    rw [← ENNReal.coe_toNNReal (hτ n), ← hτ']; exact_mod_cast ht)
  have han' : max (clock ν ω τ' : ℝ) (clock ν ω' τ') < min θ 1 := by
    have e1 : (pcafClock ν ω τ').toReal = clock ν ω τ' := by
      rw [← PCAF.coe_clock_eq_pcafClock hω.1]; rfl
    have e2 : (pcafClock ν ω' τ').toReal = clock ν ω' τ' := by
      rw [← PCAF.coe_clock_eq_pcafClock (hM n).1]; rfl
    rw [← e1, ← e2]; exact han
  have huT : u ≤ T := hT hu
  have hmem : ∀ v : ℝ≥0, (v : ℝ) ≤ T + 1 → v ∈ Icc (0 : ℝ≥0) (T + 1) := fun v hv =>
    ⟨zero_le, by exact_mod_cast hv⟩
  have hdist : ∀ v w : ℝ≥0, (v : ℝ) ≤ T + 1 → (w : ℝ) ≤ T + 1 → |(v : ℝ) - w| < θ →
      dist (X.path v) (X.path w) < r / 3 := fun v w hv hw hvw =>
    hunif v (hmem v hv) w (hmem w hw) (by rw [NNReal.dist_eq]; exact hvw)
  have hθ1 : max (clock ν ω τ' : ℝ) (clock ν ω' τ') < θ := han'.trans_le (min_le_left _ _)
  have hlt1 : max (clock ν ω τ' : ℝ) (clock ν ω' τ') < 1 := han'.trans_le (min_le_right _ _)
  have huT' : (u : ℝ) ≤ T := by exact_mod_cast huT
  rw [hX'app]
  rcases timeChange_coupled hF hF' hadd hb u with ⟨u', hu', heq⟩ | ⟨hu', ht⟩
  · rw [heq, ← hXapp]
    refine (hdist u u' (by linarith) ?_ ?_).trans (by linarith)
    · have := (abs_le.mp hu').2; linarith
    · rw [abs_sub_comm]; exact hu'.trans_lt hθ1
  · set t := hF'.inv.symm u with htdef
    have hy' : (2 : ℝ) • m - x₀ = y n := two_smul_midpoint_sub x₀ (y n)
    have hmir := dist_mirrorPath_le m x₀ ω t
    rw [hy'] at hmir
    have hFt : (clock ν ω t : ℝ) ≤ max (clock ν ω τ' : ℝ) (clock ν ω' τ') :=
      le_trans (by exact_mod_cast hF.strict.monotone ht.le) (le_max_left _ _)
    have hωt : ω t = X.path (clock ν ω t) := by rw [hXapp, hF.symm_apply]
    have hu0 : (u : ℝ) ≤ max (clock ν ω τ' : ℝ) (clock ν ω' τ') :=
      le_trans (by exact_mod_cast hu') (le_max_right _ _)
    have d1 : dist (X.path u) x₀ < r / 3 := by
      rw [← hX0]
      exact hdist u 0 (by linarith) (by simp; linarith) (by simp; linarith)
    have d2 : dist (ω t) x₀ < r / 3 := by
      rw [hωt, ← hX0]
      exact hdist _ 0 (by linarith) (by simp; linarith)
        (by simp; linarith)
    have hyx : dist x₀ (y n) < r / 6 := by rw [dist_comm]; exact hyn
    calc dist (X.path u) (ω' t) ≤ dist (X.path u) x₀ + dist x₀ (y n) + dist (y n) (ω' t) :=
          dist_triangle4 _ _ _ _
      _ ≤ dist (X.path u) x₀ + dist x₀ (y n) + (dist (ω t) x₀ + dist x₀ (y n)) := by
          rw [dist_comm (y n)]; gcongr
      _ < r := by linarith

/-! ### The clock at the coupling time is small in probability -/

/-- Markov's inequality for the clock, from a bound on `E_z min(F_δ, 1)`. -/
theorem bm_le_pcafClock_toReal {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (z : Euc d) (δ : ℝ≥0) {r : ℝ}
    (hr : 0 < r) {e : ℝ≥0∞}
    (h : ∫⁻ ω, min (pcafClock ν ω δ) 1 ∂(bm z) ≤ e * ENNReal.ofReal (min r 1)) :
    bm z {ω | r ≤ (pcafClock ν ω δ).toReal} ≤ e := by
  have hq : 0 < min r 1 := lt_min hr one_pos
  have hq0 : ENNReal.ofReal (min r 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hsub : {ω | r ≤ (pcafClock ν ω δ).toReal} ⊆ {ω | ENNReal.ofReal (min r 1) ≤ min (pcafClock ν ω δ) 1} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have hne : pcafClock ν ω δ ≠ ⊤ := by
      intro htop; rw [htop, ENNReal.toReal_top] at hω; linarith
    refine le_min ?_ ?_
    · rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans hω)
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    ((PCAF.measurable_pcafClock δ).min measurable_const).aemeasurable hq0 ENNReal.ofReal_ne_top).trans ?_)
  calc (∫⁻ ω, min (pcafClock ν ω δ) 1 ∂(bm z)) / ENNReal.ofReal (min r 1)
      ≤ e * ENNReal.ofReal (min r 1) / ENNReal.ofReal (min r 1) := by gcongr
    _ = e := ENNReal.mul_div_cancel_right hq0 ENNReal.ofReal_ne_top

/-- The clock values at the coupling time. -/
noncomputable def coupledClock (ν : Measure (Euc d)) (x₀ y : Euc d) (ω : BrownianPath d) : ℝ :=
  max (pcafClock ν ω (couplingTime ((1 / 2 : ℝ) • (x₀ + y)) ω).toNNReal).toReal
    (pcafClock ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y)) ω) (couplingTime ((1 / 2 : ℝ) • (x₀ + y)) ω).toNNReal).toReal

/-- **`a_n = max(F_τ(B), F_τ(B̄_n)) → 0` in `P_{x₀}`-probability** as `y_n → x₀` (Lemmas 5.13 and L2.15). -/
theorem tendstoInMeasure_coupledClock (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) {x₀ : Euc d}
    {y : ℕ → Euc d} (hy : Tendsto y atTop (𝓝 x₀)) :
    TendstoInMeasure (bm x₀) (fun n => coupledClock ν x₀ (y n)) atTop (fun _ => 0) := by
  have := hν.1.1
  rw [tendstoInMeasure_iff_dist]
  intro r hr
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
  rcases eq_or_ne η ⊤ with hηtop | hηtop
  · exact ⟨0, fun n _ => by rw [hηtop]; exact le_top⟩
  set e : ℝ≥0∞ := η / 3 with hedef
  have he : 0 < e := ENNReal.div_pos hη.ne' (by norm_num)
  have heq : 0 < e * ENNReal.ofReal (min r 1) :=
    ENNReal.mul_pos he.ne' (ENNReal.ofReal_pos.mpr (lt_min hr one_pos)).ne'
  set R₀ : ℝ := ‖x₀‖ + 1
  obtain ⟨δ, hδ, hsmall⟩ := exists_lintegral_min_pcafClock_le hd hν.1 (R := R₀) (by positivity) heq
  have hmk : ∀ z ∈ closedBall (0 : Euc d) R₀, bm z {ω | r ≤ (pcafClock ν ω δ).toReal} ≤ e :=
    fun z hz => bm_le_pcafClock_toReal z δ hr (hsmall δ le_rfl z hz)
  obtain ⟨ρ₀, hρ₀, hcoup⟩ := exists_couplingTime_le (d := d) hδ he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hy) (min ρ₀ 1) (lt_min hρ₀ one_pos))
  refine ⟨N, fun n hn => ?_⟩
  set m : Euc d := (1 / 2 : ℝ) • (x₀ + y n) with hm
  obtain ⟨hMm, hlaw, -, -, -⟩ := coupling_mirror x₀ (y n)
  rw [← hm] at hMm hlaw
  have hyn : dist (y n) x₀ < min ρ₀ 1 := hN n hn
  have hx₀K : x₀ ∈ closedBall (0 : Euc d) R₀ := by rw [mem_closedBall, dist_zero_right]; linarith
  have hynK : y n ∈ closedBall (0 : Euc d) R₀ := by
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y n - x₀‖ < 1 := by rw [← dist_eq_norm]; exact hyn.trans_le (min_le_right _ _)
    linarith [norm_le_norm_add_norm_sub' (y n) x₀]
  set A : Set (BrownianPath d) := {ω | r ≤ (pcafClock ν ω δ).toReal} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const (ENNReal.measurable_toReal.comp (PCAF.measurable_pcafClock δ))
  have hpre : bm x₀ (mirrorPath m ⁻¹' A) ≤ e := by
    rw [← Measure.map_apply hMm hAm, hlaw]; exact hmk (y n) hynK
  have hτ : bm x₀ {ω | (δ : ℝ≥0∞) < couplingTime m ω} ≤ e :=
    hcoup x₀ (y n) (by rw [dist_comm]; exact hyn.trans_le (min_le_left _ _))
  have hgood1 := ae_mem_tcGoodSet hd hν.1 hν.2 x₀
  have hgood2 : ∀ᵐ ω ∂(bm x₀), mirrorPath m ω ∈ tcGoodSet ν := by
    have h := ae_mem_tcGoodSet hd hν.1 hν.2 (y n)
    rw [← hlaw] at h
    exact ae_of_ae_map hMm.aemeasurable h
  have hsub : {ω | r ≤ dist (coupledClock ν x₀ (y n) ω) 0} ≤ᵐ[bm x₀]
      (({ω | (δ : ℝ≥0∞) < couplingTime m ω} ∪ A) ∪ mirrorPath m ⁻¹' A : Set (BrownianPath d)) := by
    filter_upwards [hgood1, hgood2] with ω h1 h2 hω
    change r ≤ dist (coupledClock ν x₀ (y n) ω) 0 at hω
    by_cases hτω : (δ : ℝ≥0∞) < couplingTime m ω
    · exact Or.inl (Or.inl hτω)
    · have hle : (couplingTime m ω).toNNReal ≤ δ :=
        (ENNReal.toNNReal_mono ENNReal.coe_ne_top (not_lt.mp hτω)).trans_eq (ENNReal.toNNReal_coe δ)
      have hf1 : pcafClock ν ω δ ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top h1.1 δ
      have hf2 : pcafClock ν (mirrorPath m ω) δ ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top h2.1 δ
      have m1 := ENNReal.toReal_mono hf1 (PCAF.monotone_pcafClock ω hle)
      have m2 := ENNReal.toReal_mono hf2 (PCAF.monotone_pcafClock (mirrorPath m ω) hle)
      unfold coupledClock at hω
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_of_le_left ENNReal.toReal_nonneg)] at hω
      rcases le_max_iff.mp hω with h | h
      · exact Or.inl (Or.inr (h.trans m1))
      · exact Or.inr (h.trans m2)
  calc bm x₀ {ω | r ≤ dist (coupledClock ν x₀ (y n) ω) 0}
      ≤ bm x₀ (({ω | (δ : ℝ≥0∞) < couplingTime m ω} ∪ A) ∪ mirrorPath m ⁻¹' A) := measure_mono_ae hsub
    _ ≤ bm x₀ {ω | (δ : ℝ≥0∞) < couplingTime m ω} + bm x₀ A + bm x₀ (mirrorPath m ⁻¹' A) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ e + e + e := add_le_add (add_le_add hτ (hmk x₀ hx₀K)) hpre
    _ = η := ENNReal.add_thirds η

/-! ### Weak continuity -/

/-- Along a subsequence of any `y_n → x₀`, `E_{y_n} F(X) → E_{x₀} F(X)` for bounded continuous `F`. -/
theorem exists_subseq_tendsto_integral (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν)
    (F : BoundedContinuousFunction (PathSpace d) ℝ) {x₀ : Euc d} {y : ℕ → Euc d} (hy : Tendsto y atTop (𝓝 x₀)) :
    ∃ ms : ℕ → ℕ, Tendsto (fun k => ∫ p, F p ∂(lbmLawFrom ν (y (ms k)))) atTop
      (𝓝 (∫ p, F p ∂(lbmLawFrom ν x₀))) := by
  have := hν.1.1
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_coupledClock hd hν hy).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hFm : Measurable fun p : PathSpace d => F p := F.continuous.measurable
  have hint : ∀ z, ∫ p, F p ∂(lbmLawFrom ν z) = ∫ ω, F (tcPath ν ω) ∂(bm z) := fun z => by
    rw [lbmLawFrom_eq_tcKernel hd hν.1 hν.2 z, tcKernel_apply,
      integral_map measurable_tcPath.aemeasurable hFm.aestronglyMeasurable]
  have hint' : ∀ k, ∫ p, F p ∂(lbmLawFrom ν (y (ms k))) =
      ∫ ω, F (tcPath ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y (ms k))) ω)) ∂(bm x₀) := by
    intro k
    obtain ⟨hMm, hl, -⟩ := coupling_mirror x₀ (y (ms k))
    have hFX : Measurable fun ω : BrownianPath d => F (tcPath ν ω) := hFm.comp measurable_tcPath
    rw [hint, ← hl, integral_map hMm.aemeasurable hFX.aestronglyMeasurable]
  have hfun : (fun k => ∫ p, F p ∂(lbmLawFrom ν (y (ms k)))) =
      fun k => ∫ ω, F (tcPath ν (mirrorPath ((1 / 2 : ℝ) • (x₀ + y (ms k))) ω)) ∂(bm x₀) := funext hint'
  rw [hfun, hint]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun k => (hFm.comp (measurable_tcPath.comp (measurable_mirrorPath _))).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun ω => F.norm_coe_le_norm _) ?_
  have hM : ∀ᵐ ω ∂(bm x₀), ∀ k, mirrorPath ((1 / 2 : ℝ) • (x₀ + y (ms k))) ω ∈ tcGoodSet ν := by
    refine ae_all_iff.mpr fun k => ?_
    obtain ⟨hMm, hl, -⟩ := coupling_mirror x₀ (y (ms k))
    have h := ae_mem_tcGoodSet hd hν.1 hν.2 (y (ms k))
    rw [← hl] at h
    exact ae_of_ae_map hMm.aemeasurable h
  have hτ : ∀ᵐ ω ∂(bm x₀), ∀ k, couplingTime ((1 / 2 : ℝ) • (x₀ + y (ms k))) ω ≠ ⊤ := by
    refine ae_all_iff.mpr fun k => ae_iff.mpr ?_
    simpa using (coupling_mirror x₀ (y (ms k))).2.2.2.2
  filter_upwards [hae, ae_mem_tcGoodSet hd hν.1 hν.2 x₀, ae_bm_eval_zero x₀, hM, hτ] with ω ha hω hω0 hMω hτω
  have hconv := tendsto_tcPath_mirror (y := fun k => y (ms k)) (hy.comp hms.tendsto_atTop) hω hω0 hMω hτω ha
  exact (F.continuous.tendsto _).comp hconv

/-- **Theorem L2.16(c)** (blueprint L2; LBM-TC's named input): for every `ν` with Hypothesis L2A.1 and `d ≥ 2`,
`x ↦ Law_{P_x}(X)` is weakly continuous on the path space (local-uniform topology). -/
theorem lbmStartContinuityInput (hd : 2 ≤ d) : LBMStartContinuityInput d := by
  intro ν hν F
  refine continuous_iff_seqContinuous.mpr fun {y} {x₀} hy => ?_
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, h⟩ := exists_subseq_tendsto_integral hd hν F (hy.comp hns)
  exact ⟨ms, h⟩

/-- **Theorem L2.16(c)**, the Feller family (LBM-TC's `isFellerFamily_lbmLawFrom` with its input discharged). -/
theorem isFellerFamily_lbmLawFrom' (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) :
    IsFellerFamily (lbmLawFrom ν) :=
  isFellerFamily_lbmLawFrom hd (lbmStartContinuityInput hd) hν

end LBMHigherDim
