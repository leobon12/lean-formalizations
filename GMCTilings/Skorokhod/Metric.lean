import GMCTilings.Skorokhod.Partition
import ParameterizedWalk.Path.PathSpaceTopology

/-!
# The local `J1` metric: basic facts

For the cut-off pseudo-metric of `Prototype/Skorokhod.lean`:

* level bounds and the convergence criterion `tendsto_iff_levelDist`;
* `isClosed_forall_Ioo`: the paths staying in a closed set on an open time interval form a closed set;
* `eq_of_edist_eq_zero`: it is a metric;
* the local uniform distance `luDist` and the comparison `edist_le_luDist` (for all càdlàg `x`, `y`, in particular for continuous `y`);
* `levelDist_le_of_close`: the estimate that turns a time change and closeness of the uncut paths into a bound at level `k`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Cut-offs -/

lemma cutoff_eq_one {k : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ k) : cutoff k t = 1 := by
  have h : min 1 ((k : ℝ) + 1 - t) = 1 := min_eq_left (by linarith)
  simp [cutoff, h]

lemma abs_cutoff_sub_le (k : ℕ) (s t : ℝ≥0) : |cutoff k s - cutoff k t| ≤ |(s : ℝ) - t| := by
  simp only [cutoff, max_def, min_def]
  have hs := NNReal.coe_nonneg s
  have ht := NNReal.coe_nonneg t
  split_ifs <;> simp only [abs_le, sub_zero, zero_sub, sub_self, abs_zero, abs_nonneg] <;>
    first
      | exact abs_nonneg _
      | (constructor <;> (cases abs_cases ((s : ℝ) - t) <;> linarith))

namespace CadlagPath

/-! ### Levels -/

lemma edist_eq_tsum (x y : CadlagPath d) : edist x y = ∑' k : ℕ, 2⁻¹ ^ (k + 1) * levelDist k x y := rfl

lemma levelDist_le_one (k : ℕ) (x y : CadlagPath d) : levelDist k x y ≤ 1 := by
  refine (iInf_le _ (OrderIso.refl ℝ≥0)).trans (max_le ?_ (iSup_le fun t => min_le_left _ _))
  rw [timeDistortion_refl]
  exact zero_le

lemma levelDist_comm (k : ℕ) (x y : CadlagPath d) : levelDist k x y = levelDist k y x :=
  le_antisymm (levelDist_le_symm k x y) (levelDist_le_symm k y x)

lemma mul_levelDist_le_edist (k : ℕ) (x y : CadlagPath d) : 2⁻¹ ^ (k + 1) * levelDist k x y ≤ edist x y := by
  rw [edist_eq_tsum]
  exact ENNReal.le_tsum (f := fun k => 2⁻¹ ^ (k + 1) * levelDist k x y) k

lemma levelDist_lt_of_edist_lt {k : ℕ} {x y : CadlagPath d} {δ : ℝ≥0∞} (h : edist x y < 2⁻¹ ^ (k + 1) * δ) :
    levelDist k x y < δ := by
  by_contra hcon
  rw [not_lt] at hcon
  exact absurd (lt_of_le_of_lt (mul_le_mul_right hcon _) (lt_of_le_of_lt (mul_levelDist_le_edist k x y) h)) (lt_irrefl _)

lemma levelDist_eq_zero_of_edist_eq_zero {k : ℕ} {x y : CadlagPath d} (h : edist x y = 0) : levelDist k x y = 0 := by
  have := mul_levelDist_le_edist k x y
  rw [h, nonpos_iff_eq_zero, mul_eq_zero] at this
  rcases this with h0 | h0
  · simp at h0
  · exact h0

/-- If all the levels below `N` are at most `δ`, then the distance is at most `δ + 2^{-N}`. -/
lemma edist_le_of_levelDist_le {x y : CadlagPath d} {N : ℕ} {δ : ℝ≥0∞} (h : ∀ k < N, levelDist k x y ≤ δ) :
    edist x y ≤ δ + 2⁻¹ ^ N := by
  set a : ℕ → ℝ≥0∞ := fun k => 2⁻¹ ^ (k + 1) * levelDist k x y with ha
  have hsplit := (ENNReal.summable (f := fun n => a (n + N))).sum_add_tsum_nat_add' (f := a)
  rw [edist_eq_tsum, ← ha, ← hsplit]
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ Finset.range N, a i ≤ ∑ i ∈ Finset.range N, 2⁻¹ ^ (i + 1) * δ :=
          Finset.sum_le_sum fun i hi => mul_le_mul_right (h i (Finset.mem_range.1 hi)) _
      _ ≤ ∑' i : ℕ, 2⁻¹ ^ (i + 1) * δ := ENNReal.sum_le_tsum _
      _ = δ := by rw [ENNReal.tsum_mul_right, PathSpace.tsum_inv_two_pow_succ, one_mul]
  · calc ∑' i : ℕ, a (i + N) ≤ ∑' i : ℕ, 2⁻¹ ^ N * 2⁻¹ ^ (i + 1) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          calc a (i + N) ≤ 2⁻¹ ^ (i + N + 1) * 1 := mul_le_mul_right (levelDist_le_one _ _ _) _
            _ = 2⁻¹ ^ N * 2⁻¹ ^ (i + 1) := by rw [mul_one, ← pow_add]; ring_nf
      _ = 2⁻¹ ^ N := by rw [ENNReal.tsum_mul_left, PathSpace.tsum_inv_two_pow_succ, mul_one]

lemma edist_le_one (x y : CadlagPath d) : edist x y ≤ 1 := by
  rw [edist_eq_tsum]
  calc ∑' k : ℕ, 2⁻¹ ^ (k + 1) * levelDist k x y ≤ ∑' k : ℕ, 2⁻¹ ^ (k + 1) * 1 :=
        ENNReal.tsum_le_tsum fun k => mul_le_mul_right (levelDist_le_one _ _ _) _
    _ = 1 := by rw [ENNReal.tsum_mul_right, PathSpace.tsum_inv_two_pow_succ, one_mul]

/-- **Convergence in the metric is convergence at every level.** -/
theorem tendsto_iff_levelDist {ι : Type*} {F : Filter ι} {z : ι → CadlagPath d} {x : CadlagPath d} :
    Tendsto z F (𝓝 x) ↔ ∀ k, Tendsto (fun i => levelDist k (z i) x) F (𝓝 0) := by
  constructor
  · intro h k
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hpos : 0 < 2⁻¹ ^ (k + 1) * ε :=
      ENNReal.mul_pos (pow_ne_zero _ (by simp)) hε.ne'
    filter_upwards [EMetric.tendsto_nhds.1 h _ hpos] with i hi
    exact (levelDist_lt_of_edist_lt hi).le
  · intro h
    rw [EMetric.tendsto_nhds]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact Eventually.of_forall fun i => (edist_le_one _ _).trans_lt ENNReal.one_lt_top
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.half_pos hε.ne').ne'
    have hev : ∀ᶠ i in F, ∀ k ∈ Finset.range N, levelDist k (z i) x ≤ ε / 2 :=
      (Finset.range N).eventually_all.2 fun k _ => (ENNReal.tendsto_nhds_zero.1 (h k)) _ (ENNReal.half_pos hε.ne')
    filter_upwards [hev] with i hi
    calc edist (z i) x ≤ ε / 2 + 2⁻¹ ^ N := edist_le_of_levelDist_le fun k hk => hi k (Finset.mem_range.2 hk)
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_left (ENNReal.div_ne_top htop two_ne_zero) hN
      _ = ε := ENNReal.add_halves ε

/-- A bound at level `k` gives a time change along which the uncut paths are close on `[0,k]`. -/
lemma exists_close_of_levelDist_lt {k : ℕ} {x y : CadlagPath d} {δ : ℝ} (hδ : δ ≤ 1)
    (h : levelDist k x y < ENNReal.ofReal δ) :
    ∃ l : ℝ≥0 ≃o ℝ≥0, timeDistortion l ≤ ENNReal.ofReal δ ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ k → (l t : ℝ) ≤ k → dist (x t) (y (l t)) < δ := by
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hl
  refine ⟨l, h1.le, fun t ht hlt => ?_⟩
  have h3 : min 1 (edist (cutoff k t • x t) (cutoff k (l t) • y (l t))) < ENNReal.ofReal δ :=
    lt_of_le_of_lt (le_iSup (fun t => min 1 (edist (cutoff k t • x t) (cutoff k (l t) • y (l t)))) t) h2
  rw [cutoff_eq_one ht, cutoff_eq_one hlt, one_smul, one_smul] at h3
  rcases min_lt_iff.1 h3 with h4 | h4
  · exact absurd (h4.trans_le (ENNReal.ofReal_le_of_le_toReal (by simpa using hδ))) (lt_irrefl _)
  · have hδpos : 0 < δ := by
      by_contra hcon
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hcon)] at h4
      exact absurd h4 (not_lt.2 zero_le)
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδpos] at h4

/-! ### Closed sets -/

/-- A time change with small log-slope norm keeps `s` in an open interval around it. -/
lemma exists_forall_apply_mem {a b s : ℝ≥0} (ha : a < s) (hb : s < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ≥0 ≃o ℝ≥0, timeDistortion l ≤ ENNReal.ofReal δ → a < l s ∧ l s < b := by
  have ha' : (a : ℝ) < s := by exact_mod_cast ha
  have hb' : (s : ℝ) < b := by exact_mod_cast hb
  have h1 : Tendsto (fun δ : ℝ => Real.exp (-δ) * (s : ℝ)) (𝓝 0) (𝓝 s) := by
    have : Continuous fun δ : ℝ => Real.exp (-δ) * (s : ℝ) := by fun_prop
    simpa using this.tendsto 0
  have h2 : Tendsto (fun δ : ℝ => Real.exp δ * (s : ℝ)) (𝓝 0) (𝓝 s) := by
    have : Continuous fun δ : ℝ => Real.exp δ * (s : ℝ) := by fun_prop
    simpa using this.tendsto 0
  have hev := ((h1.eventually (lt_mem_nhds ha')).and (h2.eventually (gt_mem_nhds hb'))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨δ, ⟨h3, h4⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ' : (0 : ℝ) < δ := hδ
  refine ⟨δ, hδ', fun l hl => ?_⟩
  obtain ⟨h5, h6⟩ := apply_bounds hl hδ'.le s
  constructor
  · have : (a : ℝ) < l s := h3.trans_le h5
    exact_mod_cast this
  · have : (l s : ℝ) < b := h6.trans_lt h4
    exact_mod_cast this

/-- **Paths staying in a closed set on an open time interval form a closed set of the `J1` topology.** -/
theorem isClosed_forall_Ioo (a b : ℝ≥0) {C : Set (Euc d)} (hC : IsClosed C) :
    IsClosed {z : CadlagPath d | ∀ s, a < s → s < b → z s ∈ C} := by
  refine isClosed_of_closure_subset fun x hx s has hsb => ?_
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ξ hξ
  obtain ⟨δ₀, hδ₀, hmem⟩ := exists_forall_apply_mem has hsb
  set δ := min (min δ₀ ξ) 1 with hδdef
  have hδpos : 0 < δ := lt_min (lt_min hδ₀ hξ) one_pos
  have hδ1 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ξ := (min_le_left _ _).trans (min_le_right _ _)
  set k := ⌈(b : ℝ)⌉₊ with hk
  have hbk : (b : ℝ) ≤ k := Nat.le_ceil _
  have hpos : 0 < 2⁻¹ ^ (k + 1) * ENNReal.ofReal δ :=
    ENNReal.mul_pos (pow_ne_zero _ (by simp)) (ENNReal.ofReal_pos.2 hδpos).ne'
  obtain ⟨z, hz, hxz⟩ := EMetric.mem_closure_iff.1 hx _ hpos
  obtain ⟨l, hl, hclose⟩ := exists_close_of_levelDist_lt (min_le_right _ _) (levelDist_lt_of_edist_lt hxz)
  obtain ⟨h1, h2⟩ := hmem l (hl.trans (ENNReal.ofReal_le_ofReal hδ1))
  have hsb' : (s : ℝ) < b := by exact_mod_cast hsb
  have h2' : (l s : ℝ) < b := by exact_mod_cast h2
  exact ⟨z (l s), hz _ h1 h2, (hclose s (hsb'.le.trans hbk) (h2'.le.trans hbk)).trans_le hδ2⟩

/-- **The local `J1` pseudo-metric is a metric.** -/
theorem eq_of_edist_eq_zero {x y : CadlagPath d} (h : edist x y = 0) : x = y := by
  refine CadlagPath.ext (funext fun t => eq_of_forall_dist_le fun r hr => ?_)
  have hR : ∀ᶠ s in 𝓝[>] t, dist (y s) (y t) < r :=
    (y.cadlag.isRightContinuous t).tendsto.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨hi, hhi, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hR
  have hA : IsClosed {z : CadlagPath d | ∀ s, t < s → s < hi → z s ∈ Metric.closedBall (y t) r} :=
    isClosed_forall_Ioo t hi Metric.isClosed_closedBall
  have hy : y ∈ {z : CadlagPath d | ∀ s, t < s → s < hi → z s ∈ Metric.closedBall (y t) r} :=
    fun s h1 h2 => Metric.mem_closedBall.2 (hsub ⟨h1, h2⟩ : dist (y s) (y t) < r).le
  have hx : x ∈ closure {z : CadlagPath d | ∀ s, t < s → s < hi → z s ∈ Metric.closedBall (y t) r} :=
    EMetric.mem_closure_iff.2 fun ε hε => ⟨y, hy, by rwa [h]⟩
  rw [hA.closure_eq] at hx
  have hev : ∀ᶠ s in 𝓝[>] t, x s ∈ Metric.closedBall (y t) r := by
    filter_upwards [Ioo_mem_nhdsGT hhi] with s hs
    exact hx s hs.1 hs.2
  exact Metric.isClosed_closedBall.mem_of_tendsto (x.cadlag.isRightContinuous t).tendsto hev

instance : T0Space (CadlagPath d) :=
  ⟨fun _ _ h => eq_of_edist_eq_zero (EMetric.inseparable_iff.1 h)⟩

/-! ### The local uniform distance and the comparison lemma -/

/-- The local uniform distance `d_lu(x, y) = ∑_k 2^{-(k+1)} (1 ∧ sup_{t ≤ k+1} |x(t) - y(t)|)` on `D([0,∞), ℝ^d)`: the formula of the local uniform
metric of `PathSpace`, read on càdlàg paths. It is not a metric for the `J1` topology. -/
noncomputable def luDist (x y : CadlagPath d) : ℝ≥0∞ :=
  ∑' k : ℕ, 2⁻¹ ^ (k + 1) * min 1 (⨆ (t : ℝ≥0) (_ : t ≤ ((k + 1 : ℕ) : ℝ≥0)), edist (x t) (y t))

/-- On continuous paths, `luDist` is the metric of `PathSpace`. -/
@[simp] lemma luDist_toCadlag (f g : PathSpace d) : luDist (toCadlag f) (toCadlag g) = edist f g := rfl

lemma luDist_comm (x y : CadlagPath d) : luDist x y = luDist y x := by
  simp only [luDist, edist_comm]

lemma luDist_triangle (x y z : CadlagPath d) : luDist x z ≤ luDist x y + luDist y z := by
  simp only [luDist]
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have hmin : ∀ a b : ℝ≥0∞, min 1 (a + b) ≤ min 1 a + min 1 b := by
    intro a b
    rcases le_total 1 a with ha | ha
    · exact (min_le_left _ _).trans ((min_eq_left ha).symm ▸ le_self_add)
    rcases le_total 1 b with hb | hb
    · exact (min_le_left _ _).trans ((min_eq_left hb).symm ▸ le_add_self)
    · rw [min_eq_right ha, min_eq_right hb]
      exact min_le_right _ _
  refine le_trans (min_le_min le_rfl ?_) (hmin _ _)
  refine iSup₂_le fun t ht => (edist_triangle (x t) (y t) (z t)).trans (add_le_add ?_ ?_)
  · exact le_iSup₂_of_le t ht le_rfl
  · exact le_iSup₂_of_le t ht le_rfl

/-- If `x`, `y` are `δ`-close on `[0,N]`, then `d_lu(x, y) ≤ δ + 2^{-N}` (the blueprint's (7.8.a)). -/
lemma luDist_le_of_forall_le {x y : CadlagPath d} {N : ℕ} {δ : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) → edist (x t) (y t) ≤ δ) : luDist x y ≤ δ + 2⁻¹ ^ N := by
  set a : ℕ → ℝ≥0∞ := fun k =>
    2⁻¹ ^ (k + 1) * min 1 (⨆ (t : ℝ≥0) (_ : t ≤ ((k + 1 : ℕ) : ℝ≥0)), edist (x t) (y t)) with ha
  have hsplit := (ENNReal.summable (f := fun n => a (n + N))).sum_add_tsum_nat_add' (f := a)
  rw [luDist, ← hsplit]
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ Finset.range N, a i ≤ ∑ i ∈ Finset.range N, 2⁻¹ ^ (i + 1) * δ := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_right ?_ _
          refine (min_le_right _ _).trans (iSup₂_le fun t ht => h t (ht.trans ?_))
          exact_mod_cast Finset.mem_range.1 hi
      _ ≤ ∑' i : ℕ, 2⁻¹ ^ (i + 1) * δ := ENNReal.sum_le_tsum _
      _ = δ := by rw [ENNReal.tsum_mul_right, PathSpace.tsum_inv_two_pow_succ, one_mul]
  · calc ∑' i : ℕ, a (i + N) ≤ ∑' i : ℕ, 2⁻¹ ^ N * 2⁻¹ ^ (i + 1) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          calc a (i + N) ≤ 2⁻¹ ^ (i + N + 1) * 1 := mul_le_mul_right (min_le_left _ _) _
            _ = 2⁻¹ ^ N * 2⁻¹ ^ (i + 1) := by rw [mul_one, ← pow_add]; ring_nf
      _ = 2⁻¹ ^ N := by rw [ENNReal.tsum_mul_left, PathSpace.tsum_inv_two_pow_succ, mul_one]

/-- The level bound by the local uniform distance on `[0, k+1]`, with the identity time change. -/
lemma levelDist_le_window (k : ℕ) (x y : CadlagPath d) :
    levelDist k x y ≤ min 1 (⨆ (t : ℝ≥0) (_ : t ≤ ((k + 1 : ℕ) : ℝ≥0)), edist (x t) (y t)) := by
  refine (iInf_le _ (OrderIso.refl ℝ≥0)).trans (max_le (by simp [timeDistortion_refl]) ?_)
  refine iSup_le fun t => ?_
  simp only [OrderIso.refl_apply]
  refine min_le_min le_rfl ?_
  by_cases ht : (t : ℝ) ≤ (k : ℝ) + 1
  · have htk : t ≤ ((k + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact ht
    refine le_trans ?_ (le_iSup₂_of_le t htk le_rfl)
    rw [edist_smul₀ (cutoff k t)]
    have h1 : ‖cutoff k t‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (cutoff_nonneg k t)]
      exact_mod_cast cutoff_le_one k t
    calc (‖cutoff k t‖₊ : ℝ≥0∞) * edist (x t) (y t) ≤ 1 * edist (x t) (y t) := by
          gcongr
          exact_mod_cast h1
      _ = edist (x t) (y t) := one_mul _
  · rw [not_le] at ht
    have h0 : cutoff k t = 0 := cutoff_eq_zero ht.le
    simp [h0]

/-- **The comparison lemma.** `d_{J1,loc}(x, y) ≤ d_lu(x, y)`, for all càdlàg `x`, `y`; in particular for continuous `y`. -/
theorem edist_le_luDist (x y : CadlagPath d) : edist x y ≤ luDist x y :=
  ENNReal.tsum_le_tsum fun k => mul_le_mul_right (levelDist_le_window k x y) _

/-- **Local uniform convergence implies `J1` convergence**, to any càdlàg limit, in particular to a continuous one. -/
theorem tendsto_of_tendsto_luDist {ι : Type*} {F : Filter ι} {z : ι → CadlagPath d} {x : CadlagPath d}
    (h : Tendsto (fun i => luDist (z i) x) F (𝓝 0)) : Tendsto z F (𝓝 x) :=
  tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun _ => edist_le_luDist _ _)

/-- The inclusion of `C([0,∞), ℝ^d)` is continuous. -/
lemma continuous_toCadlag : Continuous (toCadlag : PathSpace d → CadlagPath d) :=
  LipschitzWith.continuous (K := 1) fun f g => by simpa using edist_toCadlag_le f g

/-! ### The estimate at one level -/

/-- **The estimate at level `k`.** Let `l` be a time change with log-slope norm at most `η`. If for every `t ≤ k+2` the value `y (l t)` is within `2ε` of
`x t`, through a point `x u` with `‖x u‖ ≤ B`, then `sup_t 1 ∧ |g_k(t) x(t) - g_k(l t) y(l t)|` is at most `2ε + (e^η - 1)(k+2)(B + ε)`. -/
lemma cutDist_le_of_close {k : ℕ} {x y : CadlagPath d} {l : ℝ≥0 ≃o ℝ≥0} {η ε B : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hl : timeDistortion l ≤ ENNReal.ofReal η) (hηk : Real.exp η * ((k : ℝ) + 1) ≤ (k : ℝ) + 2)
    (hclose : ∀ t : ℝ≥0, (t : ℝ) ≤ (k : ℝ) + 2 → ∃ u : ℝ≥0, ‖x u‖ ≤ B ∧ dist (x t) (x u) ≤ ε ∧ dist (x u) (y (l t)) ≤ ε) :
    cutDist k x y l ≤ ENNReal.ofReal (2 * ε + (Real.exp η - 1) * ((k : ℝ) + 2) * (B + ε)) := by
  have hexp : 0 ≤ Real.exp η - 1 := by linarith [Real.one_le_exp hη]
  refine iSup_le fun t => (min_le_right _ _).trans ?_
  obtain ⟨h1, h2⟩ := apply_bounds hl hη t
  by_cases ht : (t : ℝ) ≤ (k : ℝ) + 2
  · obtain ⟨u, hu, hd1, hd2⟩ := hclose t ht
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hyB : ‖y (l t)‖ ≤ B + ε := by
      have h3 : ‖y (l t)‖ ≤ ‖x u‖ + dist (x u) (y (l t)) := by
        rw [dist_eq_norm, norm_sub_rev]
        linarith [norm_le_norm_sub_add (y (l t)) (x u)]
      linarith
    have hshift : |(t : ℝ) - l t| ≤ (Real.exp η - 1) * ((k : ℝ) + 2) := by
      have ht0 := NNReal.coe_nonneg t
      have h4 : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
        have h5 := Real.add_one_le_exp η
        have h6 := Real.add_one_le_exp (-η)
        linarith
      have h7 := mul_le_mul_of_nonneg_right h4 ht0
      have h8 := mul_le_mul_of_nonneg_left ht hexp
      rw [abs_le]
      constructor <;> linarith
    have hcut : |cutoff k t - cutoff k (l t)| ≤ (Real.exp η - 1) * ((k : ℝ) + 2) :=
      (abs_cutoff_sub_le k t (l t)).trans hshift
    have hsplit : cutoff k t • x t - cutoff k (l t) • y (l t) =
        cutoff k t • (x t - y (l t)) + (cutoff k t - cutoff k (l t)) • y (l t) := by
      rw [smul_sub, sub_smul]
      abel
    have hd3 : ‖x t - y (l t)‖ ≤ 2 * ε := by
      rw [← dist_eq_norm]
      linarith [dist_triangle (x t) (x u) (y (l t))]
    have hg0 := cutoff_nonneg k t
    have hg1 := cutoff_le_one k t
    rw [dist_eq_norm, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hg0]
      nlinarith [norm_nonneg (x t - y (l t))]
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hcut hyB (norm_nonneg _) (mul_nonneg hexp (by positivity))
  · rw [not_le] at ht
    have h3 : cutoff k t = 0 := cutoff_eq_zero (by linarith)
    have h4 : (k : ℝ) + 1 ≤ l t := by
      have h5 : Real.exp (-η) * ((k : ℝ) + 2) ≤ Real.exp (-η) * (t : ℝ) :=
        mul_le_mul_of_nonneg_left ht.le (Real.exp_pos _).le
      have h6 : (k : ℝ) + 1 ≤ Real.exp (-η) * ((k : ℝ) + 2) := by
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hηk
      linarith
    rw [h3, cutoff_eq_zero h4]
    simp

/-- The level bound from `cutDist_le_of_close`. -/
lemma levelDist_le_of_close {k : ℕ} {x y : CadlagPath d} {l : ℝ≥0 ≃o ℝ≥0} {η ε B : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hl : timeDistortion l ≤ ENNReal.ofReal η) (hηk : Real.exp η * ((k : ℝ) + 1) ≤ (k : ℝ) + 2)
    (hclose : ∀ t : ℝ≥0, (t : ℝ) ≤ (k : ℝ) + 2 → ∃ u : ℝ≥0, ‖x u‖ ≤ B ∧ dist (x t) (x u) ≤ ε ∧ dist (x u) (y (l t)) ≤ ε) :
    levelDist k x y ≤ max (ENNReal.ofReal η) (ENNReal.ofReal (2 * ε + (Real.exp η - 1) * ((k : ℝ) + 2) * (B + ε))) :=
  (iInf_le _ l).trans (max_le_max hl (cutDist_le_of_close hη hε hl hηk hclose))

end CadlagPath

end GMCTilings
