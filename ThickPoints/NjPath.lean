import ThickPoints.StatementCheckHeight
import ThickPoints.DcFinal

/-!
# S5 (Corollary 3.3), the part without probability

`H n : ℝ^d → ℝ` continuous functions. If the heights of the annuli `q + 2^{-m} (Q_2 ∖ Q_1)`, `q` rational, have the slope `a`, then for `b > a` the set of the points with
`H n x ≥ b n log 2` for all large `n` has covering dimension at most `0`, and so has each of its subsets.

* `exists_crossing`: a path which starts in `Q_1` and ends outside `Q_2` contains a crossing.
* `le_annularHeight_of_path`: the height of a path from the small cube to the outside of the large one is at most the height of the annulus.
* `coveringDim_le_zero_of_slopes`: the result.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval

namespace ThickPoints.Nj

variable {d : ℕ}

/-- The first exit from `Q_2`: a path from `Q_1` to the outside of `Q_2` runs through a crossing. -/
theorem exists_crossing (g : Curve d) (h0 : g 0 ∈ cube 1) (h1 : ∃ i, 2 ≤ |g 1 i|) : ∃ Q ∈ crossings d, ∀ t, ∃ s, Q t = g s := by
  let S : Set I := {t | ∃ i, 2 ≤ |g t i|}
  have hc : ∀ i, Continuous fun t => |g t i| := fun i => ((PiLp.continuous_apply 2 _ i).comp g.continuous).abs
  have hS : IsClosed S := by
    have : S = ⋃ i, {t | 2 ≤ |g t i|} := by ext t; simp [S]
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hc i)
  obtain ⟨t₀, ht₀, hmin⟩ := hS.isCompact.exists_isLeast ⟨1, h1⟩
  have hlt : ∀ t < t₀, ∀ i, |g t i| < 2 := fun t ht i => by
    by_contra h
    exact absurd (hmin (show t ∈ S from ⟨i, not_lt.1 h⟩)) (not_le.2 ht)
  have hpos : 0 < t₀ := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t₀)) with h | h
    · obtain ⟨i, hi⟩ := ht₀
      rw [← h] at hi
      have := h0 i
      linarith
    · exact h
  have hle : ∀ t ≤ t₀, ∀ i, |g t i| ≤ 2 := by
    intro t ht i
    rcases lt_or_eq_of_le ht with h | rfl
    · exact (hlt t h i).le
    · have hcl : t ∈ closure (Iio t) := by
        rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, hpos⟩)]; exact self_mem_Iic
      exact closure_minimal (fun s hs => (hlt s hs i).le) (isClosed_le (hc i) continuous_const) hcl
  refine ⟨⟨fun t => g (t₀ * t), g.continuous.comp (continuous_const.mul continuous_id)⟩, ⟨fun t => ?_, ?_, ?_⟩, fun t => ⟨t₀ * t, rfl⟩⟩
  · exact fun i => hle _ unitInterval.mul_le_left i
  · change g (t₀ * 0) ∈ _
    rwa [mul_zero]
  · change g (t₀ * 1) ∈ _
    rw [mul_one]
    obtain ⟨i, hi⟩ := ht₀
    exact (ST.mem_frontier_cube two_pos).2 ⟨hle t₀ le_rfl, i, le_antisymm (hle t₀ le_rfl i) hi⟩

/-- If `f ≥ c` on a path from `q + r Q_1` to the outside of `q + r Q_2`, then `c` is at most the height of the annulus. -/
theorem le_annularHeight_of_path {f : Space d → ℝ} (hf : Continuous f) {c r : ℝ} (hr : 0 < r) (q : Space d) (γ : Curve d) (hγ : ∀ t, c ≤ f (γ t))
    (h0 : ∀ i, |γ 0 i - q i| ≤ r) (h1 : ∃ i, 2 * r ≤ |γ 1 i - q i|) : c ≤ annularHeight fun x => f (q + r • x) := by
  let g : Curve d := ⟨fun t => r⁻¹ • (γ t - q), (γ.continuous.sub (continuous_const (y := q))).const_smul r⁻¹⟩
  have hg : ∀ t i, |g t i| = r⁻¹ * |γ t i - q i| := fun t i => by
    change |r⁻¹ * (γ t i - q i)| = _
    rw [abs_mul, abs_of_pos (inv_pos.2 hr)]
  have hcont : Continuous fun x => f (q + r • x) := hf.comp (continuous_const.add (continuous_id.const_smul r))
  obtain ⟨Q, hQ, hs⟩ := exists_crossing g (fun i => by
      rw [hg, inv_mul_le_iff₀ hr, mul_one]; exact h0 i) (by
      obtain ⟨i, hi⟩ := h1
      exact ⟨i, by rw [hg, le_inv_mul_iff₀ hr, mul_comm]; exact hi⟩)
  refine le_trans ((ST.le_height_iff hcont Q).2 fun t => ?_) (ST.le_annularHeight hcont hQ)
  obtain ⟨s, hs⟩ := hs t
  have : q + r • Q t = γ s := by
    rw [hs]
    change q + r • r⁻¹ • (γ s - q) = _
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  rw [this]; exact hγ s

/-- The points with `H n x ≥ b t_n` for all `n ≥ M`, in a closed ball. -/
def level (H : ℕ → Space d → ℝ) (b : ℝ) (p : ℕ × ℕ) : Set (Space d) := Metric.closedBall 0 p.2 ∩ ⋂ n ≥ p.1, {x | b * (n * Real.log 2) ≤ H n x}

theorem isCompact_level {H : ℕ → Space d → ℝ} (hH : ∀ n, Continuous (H n)) (b : ℝ) (p : ℕ × ℕ) : IsCompact (level H b p) :=
  (isCompact_closedBall _ _).inter_right (isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le continuous_const (hH n))

/-- Two points of a connected set on which `H n ≥ b t_n` for all large `n` force the slope of a small annulus to be at least `b`. -/
theorem isTotallyDisconnected_level {H : ℕ → Space d → ℝ} (hH : ∀ n, Continuous (H n)) {b : ℝ}
    (hs : ∀ (m : ℕ) (q : Space d), (∀ i, ∃ c : ℚ, q i = c) → ∃ᶠ n : ℕ in atTop, (annularHeight fun x => H n (q + (2 : ℝ)⁻¹ ^ m • x)) < b * (n * Real.log 2) - 1) (p : ℕ × ℕ) : IsTotallyDisconnected (level H b p) := by
  intro C hC hpre x hx y hy
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hne (PiLp.ext h)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < |x i - y i| / 4 by have := abs_pos.2 (sub_ne_zero.2 hi); positivity) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hr : (0 : ℝ) < 2⁻¹ ^ m := by positivity
  have hq : ∀ j, ∃ c : ℚ, |x j - c| < (2 : ℝ)⁻¹ ^ m := fun j => exists_rat_near (x j) hr
  choose c hc using hq
  let q : Space d := WithLp.toLp 2 fun j => (c j : ℝ)
  obtain ⟨n, hn, hnM⟩ := ((hs m q fun j => ⟨c j, rfl⟩).and_eventually (eventually_ge_atTop p.1)).exists
  have hlow : ∀ z ∈ C, b * (n * Real.log 2) ≤ H n z := fun z hz => by
    have := (hC hz).2
    simp only [mem_iInter] at this
    exact this n hnM
  let O : Set (Space d) := {z | b * (n * Real.log 2) - 1 < H n z}
  have hO : IsOpen O := isOpen_lt continuous_const (hH n)
  have hCO : C ⊆ O := fun z hz => by
    have := hlow z hz
    change b * (n * Real.log 2) - 1 < H n z
    linarith
  have hcomp : IsPathConnected (connectedComponentIn O x) :=
    (hO.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 (hCO hx))
  obtain ⟨γ, hγ⟩ := hcomp.joinedIn x (mem_connectedComponentIn (hCO hx)) y (hpre.subset_connectedComponentIn hx hCO hy)
  have := le_annularHeight_of_path (hH n) (c := b * (n * Real.log 2) - 1) hr q γ.toContinuousMap
    (fun t => (show b * (n * Real.log 2) - 1 < H n (γ t) from connectedComponentIn_subset O x (hγ t)).le) (fun j => by
      change |γ 0 j - (c j : ℝ)| ≤ _
      rw [γ.source]; exact (hc j).le) ⟨i, by
      change _ ≤ |γ 1 i - (c i : ℝ)|
      rw [γ.target]
      have h1 := abs_sub_le (x i) (c i) (y i)
      have h2 := hc i
      rw [abs_sub_comm (c i : ℝ) (y i)] at h1
      linarith⟩
  exact absurd hn (not_lt.2 this)

/-- A limit of `A_n / t_n` gives the hypothesis of `isTotallyDisconnected_level`. -/
theorem eventually_lt_of_tendsto {A : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun n : ℕ => A n / (n * Real.log 2)) atTop (𝓝 a)) {b : ℝ} (hb : a < b) :
    ∀ᶠ n : ℕ in atTop, A n < b * (n * Real.log 2) - 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨c, hac, hcb⟩ := exists_between hb
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hlog
  filter_upwards [h.eventually_lt_const hac, ht.eventually_gt_atTop (1 / (b - c)), ht.eventually_gt_atTop 0] with n h1 h2 h3
  rw [div_lt_iff₀ h3] at h1
  rw [div_lt_iff₀ (sub_pos.2 hcb)] at h2
  linarith

/-- **Corollary 3.3, deterministic, weak hypothesis**: at the level `b` every small annulus with rational centre has height below `b t_n - 1` for infinitely many `n`. -/
theorem coveringDim_le_zero_of_frequently {H : ℕ → Space d → ℝ} (hH : ∀ n, Continuous (H n)) {b : ℝ}
    (hs : ∀ (m : ℕ) (q : Space d), (∀ i, ∃ c : ℚ, q i = c) → ∃ᶠ n : ℕ in atTop, (annularHeight fun x => H n (q + (2 : ℝ)⁻¹ ^ m • x)) < b * (n * Real.log 2) - 1)
    {T : Set (Space d)} (hT : ∀ x ∈ T, ∃ M : ℕ, ∀ n ≥ M, b * (n * Real.log 2) ≤ H n x) : coveringDim T ≤ 0 := by
  refine Dc.coveringDim_le_zero_of_subset_iUnion (K := level H b) (fun p => ⟨isCompact_level hH b p, isTotallyDisconnected_level hH hs p⟩) fun x hx => ?_
  obtain ⟨M, hM⟩ := hT x hx
  obtain ⟨L, hL⟩ := exists_nat_ge ‖x‖
  refine mem_iUnion.2 ⟨(M, L), mem_closedBall_zero_iff.2 hL, ?_⟩
  simp only [mem_iInter]
  exact hM

/-- **Corollary 3.3 for one outcome**: if all small annuli with rational centre have the slope `a`, then for `b > a` every set of points with `H n x ≥ b t_n` for large `n` has covering dimension at most `0`. -/
theorem coveringDim_le_zero_of_slopes {H : ℕ → Space d → ℝ} (hH : ∀ n, Continuous (H n)) {a : ℝ}
    (hs : ∀ (m : ℕ) (q : Space d), (∀ i, ∃ c : ℚ, q i = c) →
      Tendsto (fun n : ℕ => (annularHeight fun x => H n (q + (2 : ℝ)⁻¹ ^ m • x)) / (n * Real.log 2)) atTop (𝓝 a))
    {b : ℝ} (hb : a < b) {T : Set (Space d)} (hT : ∀ x ∈ T, ∃ M : ℕ, ∀ n ≥ M, b * (n * Real.log 2) ≤ H n x) : coveringDim T ≤ 0 :=
  coveringDim_le_zero_of_frequently hH (fun m q hq => (eventually_lt_of_tendsto (hs m q hq) hb).frequently) hT

end ThickPoints.Nj
