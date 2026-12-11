import GMCTilings.Skorokhod.Discretize

/-!
# The metric induces the local `J1` topology

T1's Definition of the `J1` topology (Billingsley, *Convergence of Probability Measures*, 2nd ed., Theorem 16.1): `x_n → x` if and only if there are increasing homeomorphisms `λ_n` of
`[0,∞)` with `sup_t |λ_n t - t| → 0` and `sup_{t ≤ T} |x_n(λ_n t) - x(t)| → 0` for every `T`.

* `tendsto_iff_forall_timeChange`: the form with `ε` and `T`, for any filter;
* `tendsto_atTop_iff_exists_timeChange`: the sequence form, T1's literal statement;
* `tendsto_toCadlag_iff_luDist`, `tendsto_toCadlag_iff`: to a continuous limit, `J1` convergence is local uniform convergence.

This compiles ARCHITECTURE Details D5, and T1's statement that the `J1` topology restricts to the local uniform topology on continuous paths.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- The displacement bound `|λ t - t| ≤ (e^η - 1) t`. -/
lemma abs_apply_sub_le {l : ℝ≥0 ≃o ℝ≥0} {η : ℝ} (hl : timeDistortion l ≤ ENNReal.ofReal η) (hη : 0 ≤ η) (t : ℝ≥0) :
    |(l t : ℝ) - t| ≤ (Real.exp η - 1) * t := by
  obtain ⟨h1, h2⟩ := apply_bounds hl hη t
  have ht0 := NNReal.coe_nonneg t
  have h4 : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
    linarith [Real.add_one_le_exp η, Real.add_one_le_exp (-η)]
  have h7 := mul_le_mul_of_nonneg_right h4 ht0
  rw [abs_le]
  constructor <;> linarith

/-! ### Truncated time changes -/

/-- `λ` on `[0,T]`, then slope `1`. -/
noncomputable def truncFun (l : ℝ≥0 ≃o ℝ≥0) (T t : ℝ≥0) : ℝ≥0 := l (min t T) + (t - min t T)

lemma truncFun_of_le (l : ℝ≥0 ≃o ℝ≥0) {T t : ℝ≥0} (ht : t ≤ T) : truncFun l T t = l t := by
  simp [truncFun, min_eq_left ht]

lemma truncFun_of_ge (l : ℝ≥0 ≃o ℝ≥0) {T t : ℝ≥0} (ht : T ≤ t) : truncFun l T t = l T + (t - T) := by
  simp [truncFun, min_eq_right ht]

lemma strictMono_truncFun (l : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) : StrictMono (truncFun l T) := by
  intro t s hts
  rcases le_total s T with hs | hs
  · rw [truncFun_of_le l hs, truncFun_of_le l (hts.le.trans hs)]
    exact l.strictMono hts
  · rw [truncFun_of_ge l hs]
    rcases le_total t T with ht | ht
    · rw [truncFun_of_le l ht]
      rcases ht.eq_or_lt with rfl | hlt
      · exact lt_add_of_pos_right _ (tsub_pos_of_lt hts)
      · exact (l.strictMono hlt).trans_le le_self_add
    · rw [truncFun_of_ge l ht]
      exact add_lt_add_right (tsub_lt_tsub_right_of_le ht hts) _

lemma continuous_truncFun (l : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) : Continuous (truncFun l T) := by
  unfold truncFun
  have := l.continuous
  fun_prop

/-- The truncated time change, as an order isomorphism. -/
noncomputable def truncIso (l : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  (strictMono_truncFun l T).orderIsoOfSurjective _ fun y => by
    have h0 : truncFun l T 0 = 0 := by
      rw [truncFun_of_le l zero_le]
      simpa using l.map_bot
    refine mem_range_of_exists_le_of_exists_ge (continuous_truncFun l T) ⟨0, by simp [h0]⟩ ⟨T + y, ?_⟩
    rw [truncFun_of_ge l le_self_add, add_tsub_cancel_left]
    exact le_add_self

@[simp] lemma truncIso_apply (l : ℝ≥0 ≃o ℝ≥0) (T t : ℝ≥0) : truncIso l T t = truncFun l T t := rfl

/-- The displacement of the truncation is bounded by that of `λ` on `[0,T]`. -/
lemma abs_truncIso_sub_le {l : ℝ≥0 ≃o ℝ≥0} {T : ℝ≥0} {c : ℝ} (h : ∀ t ≤ T, |(l t : ℝ) - t| ≤ c) (t : ℝ≥0) :
    |(truncIso l T t : ℝ) - t| ≤ c := by
  rw [truncIso_apply]
  rcases le_total t T with ht | ht
  · rw [truncFun_of_le l ht]
    exact h t ht
  · rw [truncFun_of_ge l ht, NNReal.coe_add, NNReal.coe_sub ht]
    have := h T le_rfl
    rwa [show (l T : ℝ) + ((t : ℝ) - T) - t = (l T : ℝ) - T by ring]

namespace CadlagPath

/-- The choice of the parameter in the forward direction. -/
private lemma exists_delta (T ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧ Real.exp δ * T ≤ T + 1 ∧ (Real.exp δ - 1) * T ≤ ε := by
  have h1 : Tendsto (fun δ : ℝ => Real.exp δ * T) (𝓝 0) (𝓝 T) := by
    have : Continuous fun δ : ℝ => Real.exp δ * T := by fun_prop
    simpa using this.tendsto 0
  have h2 : Tendsto (fun δ : ℝ => (Real.exp δ - 1) * T) (𝓝 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => (Real.exp δ - 1) * T := by fun_prop
    simpa using this.tendsto 0
  have hev := ((h1.eventually (gt_mem_nhds (by linarith : T < T + 1))).and
    ((h2.eventually (gt_mem_nhds hε)).and ((gt_mem_nhds hε).and (gt_mem_nhds one_pos)))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨δ, ⟨h3, h4, h5, h6⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, (show δ < ε from h5).le, (show δ < 1 from h6).le, le_of_lt h3, le_of_lt h4⟩

/-- The forward direction: metric convergence gives time changes. -/
private lemma forall_timeChange_of_tendsto {ι : Type*} {F : Filter ι} {z : ι → CadlagPath d} {x : CadlagPath d}
    (h : Tendsto z F (𝓝 x)) {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᶠ i in F, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ ε) ∧ ∀ t ≤ T, dist (z i (l t)) (x t) ≤ ε := by
  obtain ⟨δ, hδ, hδε, hδ1, hδ2, hδ3⟩ := exists_delta T ε hε
  set k := ⌈(T : ℝ)⌉₊ + 1 with hk
  have hTk : (T : ℝ) + 1 ≤ k := by
    rw [hk]
    push_cast
    linarith [Nat.le_ceil (T : ℝ)]
  have hlev := (tendsto_order.1 (tendsto_iff_levelDist.1 h k)).2 _ (ENNReal.ofReal_pos.2 hδ)
  filter_upwards [hlev] with i hi
  rw [levelDist_comm] at hi
  obtain ⟨l, hl, hclose⟩ := exists_close_of_levelDist_lt hδ1 hi
  have hdisp : ∀ t ≤ T, |(l t : ℝ) - t| ≤ ε := by
    intro t ht
    have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
    refine (abs_apply_sub_le hl hδ.le t).trans (le_trans ?_ hδ3)
    exact mul_le_mul_of_nonneg_left ht' (by linarith [Real.one_le_exp hδ.le])
  refine ⟨truncIso l T, abs_truncIso_sub_le hdisp, fun t ht => ?_⟩
  rw [truncIso_apply, truncFun_of_le l ht, dist_comm]
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
  have hlt : (l t : ℝ) ≤ k := by
    have h1 := (apply_bounds hl hδ.le t).2
    have h2 : Real.exp δ * (t : ℝ) ≤ Real.exp δ * T := mul_le_mul_of_nonneg_left ht' (Real.exp_pos _).le
    linarith
  exact (hclose t (by linarith) hlt).le.trans hδε

/-- The backward direction: time changes give convergence at level `k`, by replacing them with time changes of small log-slope norm. -/
private lemma tendsto_levelDist_of_forall_timeChange {ι : Type*} {F : Filter ι} {z : ι → CadlagPath d} {x : CadlagPath d}
    (h : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ᶠ i in F, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ ε) ∧
      ∀ t ≤ T, dist (z i (l t)) (x t) ≤ ε) (k : ℕ) :
    Tendsto (fun i => levelDist k (z i) x) F (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ξ₀ hξ₀
  obtain ⟨ξ, hξ, hξξ₀⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ENNReal.ofReal (ξ + ξ) ≤ ξ₀ := by
    rcases eq_or_ne ξ₀ ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ξ₀.toReal / 2, half_pos (ENNReal.toReal_pos hξ₀.ne' htop), ?_⟩
      rw [add_halves, ENNReal.ofReal_toReal htop]
  obtain ⟨B, hB0, hB⟩ := exists_bound x ((k : ℝ≥0) + 4)
  set ε := min (ξ / 4) 1 with hεdef
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ ξ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 := min_le_right _ _
  obtain ⟨η, hη, hηξ, hη1, hη2, hη3⟩ := exists_eta k (B + 1) ξ hξ
  obtain ⟨P, hP⟩ := exists_partition x ((k : ℝ≥0) + 4) hε
  classical
  obtain ⟨δ, hδ, hmove⟩ := exists_timeChange (P.filter (0 < ·)) (fun f hf => (Finset.mem_filter.1 hf).2) hη
  have hε' : 0 < min ε (δ / 2) := lt_min hε (half_pos hδ)
  filter_upwards [h _ hε' ((k : ℝ≥0) + 4)] with i hi
  obtain ⟨l₀, hl₀, hl₀z⟩ := hi
  obtain ⟨l, hl, hlP⟩ := hmove l₀ fun f _ =>
    ((hl₀ f).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hclose : ∀ t : ℝ≥0, (t : ℝ) ≤ (k : ℝ) + 2 → ∃ u : ℝ≥0, ‖x u‖ ≤ B ∧ dist (x t) (x u) ≤ ε ∧
      dist (x u) (z i (l t)) ≤ ε := by
    intro t ht
    set u := l₀.symm (l t) with hu
    have hl₀u : l₀ u = l t := by simp [hu]
    have hltK : (l t : ℝ) ≤ (k : ℝ) + 3 := by
      have h1 := (apply_bounds hl hη.le t).2
      have h2 : Real.exp η * (t : ℝ) ≤ Real.exp η * ((k : ℝ) + 2) := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      linarith
    have huK : u ≤ (k : ℝ≥0) + 4 := by
      have h1 := abs_le.1 (hl₀ u)
      have h2 : min ε (δ / 2) ≤ 1 := (min_le_left _ _).trans hε2
      rw [hl₀u] at h1
      have h3 : (u : ℝ) ≤ (k : ℝ) + 4 := by linarith [h1.1]
      exact_mod_cast h3
    have htK : t ≤ (k : ℝ≥0) + 4 := by
      have : (t : ℝ) ≤ (k : ℝ) + 4 := by linarith
      exact_mod_cast this
    refine ⟨u, hB u huK, (hP t u htK huK ?_).le, ?_⟩
    · intro f hf
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · have hfpos : 0 < f := pos_iff_ne_zero.2 hf0
        have hfl := hlP f (Finset.mem_filter.2 ⟨hf, hfpos⟩)
        rw [← l.le_iff_le, hfl, ← hl₀u, l₀.le_iff_le]
    · rw [dist_comm, ← hl₀u]
      exact (hl₀z u huK).trans (min_le_left _ _)
  rw [levelDist_comm]
  refine (levelDist_le_of_close hη.le hε.le hl hη1 hclose).trans (le_trans ?_ hξξ₀)
  refine max_le (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ (Real.exp η - 1) * ((k : ℝ) + 2) :=
    mul_nonneg (by linarith [Real.one_le_exp hη.le]) (by positivity)
  have h2 : (Real.exp η - 1) * ((k : ℝ) + 2) * (B + ε) ≤ (Real.exp η - 1) * ((k : ℝ) + 2) * (B + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  linarith

/-- **The metric induces the local `J1` topology**, in `ε`-`T` form, for any filter. -/
theorem tendsto_iff_forall_timeChange {ι : Type*} {F : Filter ι} {z : ι → CadlagPath d} {x : CadlagPath d} :
    Tendsto z F (𝓝 x) ↔ ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ᶠ i in F, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ ε) ∧
      ∀ t ≤ T, dist (z i (l t)) (x t) ≤ ε :=
  ⟨fun h _ hε T => forall_timeChange_of_tendsto h hε T,
    fun h => tendsto_iff_levelDist.2 (tendsto_levelDist_of_forall_timeChange h)⟩

/-- **The metric induces the local `J1` topology**, T1's literal form for sequences: `x_n → x` if and only if there are increasing homeomorphisms `λ_n` of `[0,∞)` with
`sup_t |λ_n t - t| → 0` and `sup_{t ≤ T} |x_n(λ_n t) - x(t)| → 0` for every `T`. -/
theorem tendsto_atTop_iff_exists_timeChange {z : ℕ → CadlagPath d} {x : CadlagPath d} :
    Tendsto z atTop (𝓝 x) ↔ ∃ l : ℕ → (ℝ≥0 ≃o ℝ≥0),
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |(l n t : ℝ) - t| ≤ ε) ∧
      ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ T, dist (z n (l n t)) (x t) ≤ ε := by
  classical
  constructor
  · intro h
    -- the property at stage `j`, at index `n`
    let G : ℕ → ℕ → (ℝ≥0 ≃o ℝ≥0) → Prop := fun j n l =>
      (∀ t, |(l t : ℝ) - t| ≤ 1 / ((j : ℝ) + 1)) ∧ ∀ t ≤ (j : ℝ≥0), dist (z n (l t)) (x t) ≤ 1 / ((j : ℝ) + 1)
    have hG : ∀ j, ∀ᶠ n in atTop, ∃ l, G j n l := fun j =>
      forall_timeChange_of_tendsto h (by positivity) (j : ℝ≥0)
    -- the largest stage reached at `n`
    let A : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).filter fun j => ∃ l, G j n l
    let l : ℕ → (ℝ≥0 ≃o ℝ≥0) := fun n =>
      if hne : (A n).Nonempty then (Finset.mem_filter.1 (Finset.max'_mem (A n) hne)).2.choose else OrderIso.refl _
    have hstage : ∀ j, ∀ᶠ n in atTop, ∃ J, j ≤ J ∧ G J n (l n) := by
      intro j
      filter_upwards [hG j, eventually_ge_atTop j] with n hn hjn
      have hmem : j ∈ A n := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hjn), hn⟩
      have hne : (A n).Nonempty := ⟨j, hmem⟩
      refine ⟨(A n).max' hne, Finset.le_max' _ _ hmem, ?_⟩
      have hl : l n = (Finset.mem_filter.1 (Finset.max'_mem (A n) hne)).2.choose := by
        simp only [l, hne, ↓reduceDIte]
      rw [hl]
      exact (Finset.mem_filter.1 (Finset.max'_mem (A n) hne)).2.choose_spec
    have hmono : ∀ {j J : ℕ}, j ≤ J → 1 / ((J : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      intro j J hjJ
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
      linarith
    refine ⟨l, fun ε hε => ?_, fun T ε hε => ?_⟩
    · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      filter_upwards [hstage j] with n ⟨J, hjJ, hJ, _⟩ t
      exact (hJ t).trans ((hmono hjJ).trans hj.le)
    · obtain ⟨j₁, hj₁⟩ := exists_nat_one_div_lt hε
      obtain ⟨j₂, hj₂⟩ := exists_nat_ge (T : ℝ)
      filter_upwards [hstage (max j₁ j₂)] with n ⟨J, hjJ, _, hJ⟩ t ht
      have ht' : t ≤ (J : ℝ≥0) := by
        have h1 : (j₂ : ℝ) ≤ J := by exact_mod_cast (le_max_right j₁ j₂).trans hjJ
        have h2 : (T : ℝ) ≤ J := hj₂.trans h1
        exact ht.trans (by exact_mod_cast h2)
      exact (hJ t ht').trans ((hmono ((le_max_left j₁ j₂).trans hjJ)).trans hj₁.le)
  · rintro ⟨l, h1, h2⟩
    refine tendsto_iff_forall_timeChange.2 fun ε hε T => ?_
    filter_upwards [h1 ε hε, h2 T ε hε] with n hn1 hn2
    exact ⟨l n, hn1, hn2⟩

/-! ### Continuous limits -/

/-- **To a continuous limit, `J1` convergence is local uniform convergence.** Together with `tendsto_of_tendsto_luDist` this is an equivalence, `tendsto_toCadlag_iff_luDist`. -/
theorem tendsto_luDist_of_tendsto_toCadlag {ι : Type*} {F : Filter ι} {z : ι → CadlagPath d} {g : PathSpace d}
    (h : Tendsto z F (𝓝 (toCadlag g))) : Tendsto (fun i => luDist (z i) (toCadlag g)) F (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε₀ hε₀
  obtain ⟨ξ, hξ, hξε₀⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ENNReal.ofReal (ξ + ξ) ≤ ε₀ := by
    rcases eq_or_ne ε₀ ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ε₀.toReal / 2, half_pos (ENNReal.toReal_pos hε₀.ne' htop), ?_⟩
      rw [add_halves, ENNReal.ofReal_toReal htop]
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.ofReal_pos.2 hξ).ne'
  -- uniform continuity of `g` on `[0, N+1]`
  have huc : UniformContinuousOn g.path (Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.path.continuous.continuousOn
  obtain ⟨r, hr, hg⟩ := Metric.uniformContinuousOn_iff.1 huc (ξ / 2) (half_pos hξ)
  have hpos : 0 < min (ξ / 2) (min (r / 2) 1) := lt_min (half_pos hξ) (lt_min (half_pos hr) one_pos)
  filter_upwards [tendsto_iff_forall_timeChange.1 h _ hpos ((N : ℝ≥0) + 1)] with i ⟨l, hl1, hl2⟩
  refine (luDist_le_of_forall_le (N := N) (δ := ENNReal.ofReal ξ) fun t ht => ?_).trans ?_
  · set t' := l.symm t with ht'
    have hlt' : l t' = t := by simp [ht']
    have hd := abs_le.1 (hl1 t')
    rw [hlt'] at hd
    have hm1 : min (ξ / 2) (min (r / 2) 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hm2 : min (ξ / 2) (min (r / 2) 1) ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have htN : (t : ℝ) ≤ N := by exact_mod_cast ht
    have ht'N : t' ≤ (N : ℝ≥0) + 1 := by
      have : (t' : ℝ) ≤ (N : ℝ) + 1 := by linarith [hd.1]
      exact_mod_cast this
    have htN' : t ≤ (N : ℝ≥0) + 1 := ht.trans le_self_add
    have hdist : dist t' t < r := by
      rw [NNReal.dist_eq, abs_lt]
      constructor <;> linarith [hd.1, hd.2]
    have h3 := hg t' ⟨zero_le, ht'N⟩ t ⟨zero_le, htN'⟩ hdist
    have h4 := hl2 t' ht'N
    rw [hlt'] at h4
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : dist (toCadlag g t') (toCadlag g t) < ξ / 2 := h3
    have h6 := dist_triangle (z i t) (toCadlag g t') (toCadlag g t)
    linarith [(min_le_left _ _ : min (ξ / 2) (min (r / 2) 1) ≤ ξ / 2)]
  · rw [ENNReal.ofReal_add hξ.le hξ.le] at hξε₀
    exact (add_le_add le_rfl hN.le).trans hξε₀

/-- `J1` convergence to a continuous limit is equivalent to `d_lu → 0`. -/
theorem tendsto_toCadlag_iff_luDist {ι : Type*} {F : Filter ι} {z : ι → CadlagPath d} {g : PathSpace d} :
    Tendsto z F (𝓝 (toCadlag g)) ↔ Tendsto (fun i => luDist (z i) (toCadlag g)) F (𝓝 0) :=
  ⟨tendsto_luDist_of_tendsto_toCadlag, tendsto_of_tendsto_luDist⟩

/-- **On continuous paths the `J1` topology is the local uniform topology** (T1's Definition). -/
theorem tendsto_toCadlag_iff {ι : Type*} {F : Filter ι} {f : ι → PathSpace d} {g : PathSpace d} :
    Tendsto (fun i => toCadlag (f i)) F (𝓝 (toCadlag g)) ↔ Tendsto f F (𝓝 g) := by
  rw [tendsto_toCadlag_iff_luDist, tendsto_iff_edist_tendsto_0]
  simp only [luDist_toCadlag]

end CadlagPath

end GMCTilings
