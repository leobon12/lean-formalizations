import ParameterizedWalk.Walk.NoSkip
import ParameterizedWalk.Walk.TimeSum

/-!
# The hitting time `T` and the sampling time `S = δ⌈T/δ⌉` (Paper Lemmas 6.B and 6.D)

For a reflected walk `𝓧` on a countable conductance graph, a set `A'` of vertices and a mesh `δ > 0`:

* `hitT_le_of_mem`, `exists_lt_of_hitT_lt`, `hitT_lt_coe_iff_of_rightRegular`: the hitting time of `A'`;
* `gridCeil`, `samplingTime`: `S = δ⌈T/δ⌉`, with `sub_lt_of_pos`, `lt_gridCeil`;
* Lemma 6.B(a): `ae_hitT_pos`, `ae_hitT_ne_grid`, `ae_sampling_bounds`;
* Lemma 6.B(b): `ae_grid_vertex`, `ae_grid_mem_of_lt_hitT`;
* Lemma 6.B(c): `exists_pastSigma_hitT_lt`, `exists_pastSigma_samplingTime_le`, `exists_pastSigma_samplingTime_eq`;
* Lemma 6.B(d): `ae_samplingTime_vertex`, `samplingTime_strongMarkov`;
* `WindowExceeds` (the event `{Win > r}`), `StepExceeds` (the event `A_{k,δ}` for threshold `r`), and Lemma 6.D:
  `exists_stepExceeds_of_windowExceeds`, `ae_exists_stepExceeds_of_windowExceeds`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open Classical

set_option linter.unusedSectionVars false

namespace ParameterizedWalk

open ReflectedWalk ReflectedWalk.Theorem16

universe u

variable {V : Type u}

/-! ### Pathwise facts on the hitting time -/

section Pathwise

variable {A : Set V} {γ : Trajectory V} {t : ℝ≥0}

lemma hitT_le_of_mem {y : V} (hy : y ∈ A) (h : γ t = some y) : hitT A γ ≤ t :=
  hittingAfter_le_of_mem (u := fun t (γ : Trajectory V) => γ t) zero_le ⟨y, hy, h.symm⟩

lemma exists_lt_of_hitT_lt (h : hitT A γ < t) : ∃ s < t, ∃ y ∈ A, γ s = some y := by
  rw [hitT, hittingAfter] at h
  by_cases hex : ∃ j, (0 : ℝ≥0) ≤ j ∧ γ j ∈ some '' A
  · rw [ite_eq_left hex] at h
    have hlt : sInf {i : ℝ≥0 | 0 ≤ i ∧ γ i ∈ some '' A} < t := WithTop.coe_lt_coe.1 h
    obtain ⟨s, ⟨-, y, hy, hs⟩, hst⟩ := exists_lt_of_csInf_lt hex hlt
    exact ⟨s, hst, y, hy, hs.symm⟩
  · rw [ite_eq_right hex] at h
    exact absurd h not_top_lt

lemma lt_hitT_of_forall (ht : ∀ s ≤ t, ∀ y ∈ A, γ s ≠ some y)
    (hrc : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Ico t (t + ε), ∀ y ∈ A, γ s ≠ some y) : (t : WithTop ℝ≥0) < hitT A γ := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨ε, hε, hconst⟩ := hrc
  have hlt : hitT A γ < ((t + ε : ℝ≥0) : WithTop ℝ≥0) :=
    hcon.trans_lt (WithTop.coe_lt_coe.2 (lt_add_of_pos_right _ hε))
  obtain ⟨s, hs, y, hy, hsy⟩ := exists_lt_of_hitT_lt hlt
  rcases le_or_gt s t with hle | hgt
  · exact ht s hle y hy hsy
  · exact hconst s ⟨hgt.le, hs⟩ y hy hsy

/-- For a right regular path, `T < t` is witnessed at a dyadic time before `t`. -/
lemma hitT_lt_coe_iff_of_rightRegular
    (hrc : ∀ t : ℝ≥0, (∃ x : V, γ t = some x) → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s ∈ Set.Ico t (t + ε), γ s = γ t) :
    hitT A γ < t ↔ ∃ k j, dyadicTime k j < t ∧ ∃ y ∈ A, γ (dyadicTime k j) = some y := by
  constructor
  · intro h
    obtain ⟨s, hst, y, hy, hsy⟩ := exists_lt_of_hitT_lt h
    obtain ⟨ε, hε, hconst⟩ := hrc s ⟨y, hsy⟩
    obtain ⟨k, j, h₁, h₂⟩ := exists_dyadicTime_mem_Ioo (lt_min hst (lt_add_of_pos_right s hε))
    refine ⟨k, j, h₂.trans_le (min_le_left _ _), y, hy, ?_⟩
    rw [hconst _ ⟨h₁.le, h₂.trans_le (min_le_right _ _)⟩, hsy]
  · rintro ⟨k, j, hlt, y, hy, hsy⟩
    exact (hitT_le_of_mem hy hsy).trans_lt (WithTop.coe_lt_coe.2 hlt)

end Pathwise

/-! ### The grid -/

section Grid

/-- `δ⌈t/δ⌉`. -/
noncomputable def gridCeil (δ t : ℝ≥0) : ℝ≥0 := (⌈t / δ⌉₊ : ℝ≥0) * δ

/-- The sampling time `S = δ⌈T/δ⌉` of a trajectory, `T` the hitting time of `A` (`S = ∞` if `T = ∞`). -/
noncomputable def samplingTime (A : Set V) (δ : ℝ≥0) (γ : Trajectory V) : WithTop ℝ≥0 :=
  (hitT A γ).map (gridCeil δ)

variable {δ t : ℝ≥0}

lemma le_gridCeil (hδ : 0 < δ) (t : ℝ≥0) : t ≤ gridCeil δ t := by
  rw [gridCeil, ← div_le_iff₀ hδ]
  exact Nat.le_ceil _

lemma gridCeil_nat_mul (hδ : 0 < δ) (k : ℕ) : gridCeil δ ((k : ℝ≥0) * δ) = (k : ℝ≥0) * δ := by
  rw [gridCeil, mul_div_assoc, div_self hδ.ne', mul_one, Nat.ceil_natCast]

/-- `gridCeil δ t` is a positive multiple `(k + 1) δ` with `k δ < t ≤ (k + 1) δ`, for `t > 0`. -/
lemma exists_gridCeil_eq (hδ : 0 < δ) (ht : 0 < t) :
    ∃ k : ℕ, gridCeil δ t = ((k + 1 : ℕ) : ℝ≥0) * δ ∧ (k : ℝ≥0) * δ < t := by
  have hc : 0 < ⌈t / δ⌉₊ := Nat.ceil_pos.2 (div_pos ht hδ)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  refine ⟨k, by rw [gridCeil, hk], ?_⟩
  have h : (k : ℝ≥0) < t / δ := by
    have := Nat.lt_ceil.1 (by rw [hk]; exact Nat.lt_succ_self k : k < ⌈t / δ⌉₊)
    exact this
  rwa [lt_div_iff₀ hδ] at h

lemma gridCeil_le_nat_mul_iff (hδ : 0 < δ) (k : ℕ) : gridCeil δ t ≤ (k : ℝ≥0) * δ ↔ t ≤ (k : ℝ≥0) * δ := by
  rw [gridCeil, mul_le_mul_iff_left₀ hδ, Nat.cast_le, Nat.ceil_le, div_le_iff₀ hδ]

/-- `S - δ < T < S`, `δ ≤ S`, if `T > 0` is not on the grid. -/
lemma gridCeil_bounds (hδ : 0 < δ) (ht : 0 < t) (hgrid : ∀ k : ℕ, t ≠ (k : ℝ≥0) * δ) :
    gridCeil δ t - δ < t ∧ t < gridCeil δ t ∧ δ ≤ gridCeil δ t := by
  obtain ⟨k, hk, hkt⟩ := exists_gridCeil_eq hδ ht
  have hsub : gridCeil δ t - δ = (k : ℝ≥0) * δ := by
    rw [hk]
    push_cast
    rw [add_mul, one_mul, add_tsub_cancel_right]
  refine ⟨by rwa [hsub], lt_of_le_of_ne (le_gridCeil hδ t) fun h => hgrid (k + 1) ?_, ?_⟩
  · rw [h, hk]
  · rw [hk]
    push_cast
    rw [add_mul, one_mul]
    exact le_add_self

end Grid

/-! ### The window oscillation -/

section Window

variable {E : Type*} [PseudoMetricSpace E]

/-- The event `{Win > r}` of Paper §6: for the sampling time `S` of `A` with mesh `δ`, some vertex visited on the window
`[S - δ, S]` lies at distance `> r` from `X_{S-δ}`. -/
def WindowExceeds (pos : V → E) (A : Set V) (δ : ℝ≥0) (r : ℝ) (γ : Trajectory V) : Prop :=
  ∃ S : ℝ≥0, samplingTime A δ γ = S ∧ ∃ t ∈ Icc (S - δ) S, ∃ y y₀, γ t = some y ∧ γ (S - δ) = some y₀ ∧
    r < dist (pos y) (pos y₀)

/-- The event `A_{k,δ}` of Paper (6.20) with threshold `r`: on `{T > kδ}`, some vertex visited on `[kδ, (k+1)δ]` lies at
distance `> r` from `X_{kδ}`. -/
def StepExceeds (pos : V → E) (A : Set V) (δ : ℝ≥0) (r : ℝ) (k : ℕ) (γ : Trajectory V) : Prop :=
  (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) < hitT A γ ∧ ∃ t ∈ Icc ((k : ℝ≥0) * δ) (((k + 1 : ℕ) : ℝ≥0) * δ), ∃ y y₀,
    γ t = some y ∧ γ ((k : ℝ≥0) * δ) = some y₀ ∧ r < dist (pos y) (pos y₀)

/-- **Paper Lemma 6.D, pathwise**: on `{T > 0}`, `{Win > r} ⊆ ⋃_k A_{k,δ}`. (With `k = S/δ - 1`.) -/
theorem exists_stepExceeds_of_windowExceeds {pos : V → E} {A : Set V} {δ : ℝ≥0} {r : ℝ} {γ : Trajectory V}
    (hδ : 0 < δ) (hT : 0 < hitT A γ) (h : WindowExceeds pos A δ r γ) : ∃ k, StepExceeds pos A δ r k γ := by
  obtain ⟨S, hS, t, ht, y, y₀, hty, hy₀, hr⟩ := h
  rw [samplingTime] at hS
  induction hTc : hitT A γ using WithTop.recTopCoe with
  | top =>
    rw [hTc, WithTop.map_top] at hS
    exact absurd hS WithTop.top_ne_coe
  | coe T =>
    rw [hTc] at hS hT
    have hSe : gridCeil δ T = S := WithTop.coe_injective ((WithTop.map_coe (gridCeil δ) T).symm.trans hS)
    have hT0 : 0 < T := by exact_mod_cast hT
    obtain ⟨k, hk, hkT⟩ := exists_gridCeil_eq hδ hT0
    have hSk : S = ((k + 1 : ℕ) : ℝ≥0) * δ := hSe.symm.trans hk
    have hsub : S - δ = (k : ℝ≥0) * δ := by
      rw [hSk]
      push_cast
      rw [add_mul, one_mul, add_tsub_cancel_right]
    rw [hsub] at ht hy₀
    refine ⟨k, ?_, t, ⟨ht.1, ?_⟩, y, y₀, hty, hy₀, hr⟩
    · rw [hTc]
      exact WithTop.coe_lt_coe.2 hkT
    · rw [← hSk]
      exact ht.2

/-- For `T = 0` the window is the single time `0`: only `r < 0` could be exceeded. -/
lemma not_windowExceeds_of_hitT_eq_zero {pos : V → E} {A : Set V} {δ : ℝ≥0} {r : ℝ} {γ : Trajectory V} (hr : 0 ≤ r)
    (hT : hitT A γ = 0) : ¬ WindowExceeds pos A δ r γ := by
  rintro ⟨S, hS, t, ht, y, y₀, hty, hy₀, hlt⟩
  rw [samplingTime, hT] at hS
  have hS0 : S = 0 := by
    have : gridCeil δ 0 = S := WithTop.coe_injective ((WithTop.map_coe (gridCeil δ) 0).symm.trans hS)
    rw [← this, gridCeil]
    simp
  subst hS0
  rw [zero_tsub] at hy₀ ht
  simp only [Icc_self, mem_singleton_iff] at ht
  subst ht
  rw [hty] at hy₀
  rw [Option.some.inj hy₀, dist_self] at hlt
  exact absurd hlt (not_lt.2 hr)

end Window

/-! ### The walk -/

section Walk

variable [Countable V] {G : ConductanceGraph V} {w : V → ℝ} {hmin : G.EnergyMinimizer} {𝓧 : ProcessFamily V}
  (h : IsReflectedWalk G w hmin 𝓧)

include h

/-- **Paper Lemma 6.B(a), first part**: `T > 0` a.s., for a start `v ∉ A`. -/
theorem ae_hitT_pos {A : Set V} {v : V} (hv : v ∉ A) : ∀ᵐ ω ∂𝓧.P v, 0 < hitT A (𝓧.trajectory ω) := by
  obtain ⟨h0, -, hrc, -⟩ := h v
  filter_upwards [h0, hrc] with ω hω₀ hω
  obtain ⟨ε, hε, hconst⟩ := hω 0 ⟨v, hω₀⟩
  have : ((0 : ℝ≥0) : WithTop ℝ≥0) < hitT A (𝓧.trajectory ω) := by
    refine lt_hitT_of_forall (fun s hs y hy hsy => ?_) ⟨ε, hε, fun s hs y hy hsy => ?_⟩
    · have hs0 : s = 0 := le_antisymm hs zero_le
      subst hs0
      have : 𝓧.X 0 ω = some y := hsy
      rw [hω₀] at this
      exact hv (Option.some.inj this ▸ hy)
    · have : 𝓧.X s ω = some y := hsy
      rw [hconst s hs, hω₀] at this
      exact hv (Option.some.inj this ▸ hy)
  simpa using this

/-- **Paper Lemma 6.D**: for a start `v ∉ A`, a.s. `{Win > r} ⊆ ⋃_k A_{k,δ}`. -/
theorem ae_exists_stepExceeds_of_windowExceeds {E : Type*} [PseudoMetricSpace E] (pos : V → E) {A : Set V} {v : V}
    (hv : v ∉ A) {δ : ℝ≥0} (hδ : 0 < δ) (r : ℝ) :
    ∀ᵐ ω ∂𝓧.P v, WindowExceeds pos A δ r (𝓧.trajectory ω) → ∃ k, StepExceeds pos A δ r k (𝓧.trajectory ω) := by
  filter_upwards [ae_hitT_pos h hv] with ω hω hex
  exact exists_stepExceeds_of_windowExceeds hδ hω hex

/-- **Paper Lemma 6.B(a), second part**: `T ≠ t` a.s. for a fixed `t` (for a start `v ∉ A`). -/
theorem ae_hitT_ne_coe {A : Set V} {v : V} (hv : v ∉ A) (t : ℝ≥0) :
    ∀ᵐ ω ∂𝓧.P v, hitT A (𝓧.trajectory ω) ≠ t := by
  obtain ⟨-, hae, -⟩ := h v
  filter_upwards [hae t, ae_hitT_pos h hv] with ω hω hpos heq
  obtain ⟨⟨y, hy⟩, ε, hε, hconst⟩ := hω
  have hconst' : ∀ s : ℝ≥0, dist s t < ε → 𝓧.trajectory ω s = some y := fun s hs => (hconst s hs).trans hy
  have ht0 : 0 < t := by
    rw [heq] at hpos
    exact_mod_cast hpos
  by_cases hyA : y ∈ A
  · -- the hitting time is strictly before `t`
    obtain ⟨s, hs₀, hst⟩ : ∃ s : ℝ≥0, dist s t < ε ∧ s < t := by
      refine ⟨t - min (ε.toNNReal / 2) t, ?_, tsub_lt_self ht0 (lt_min (by positivity) ht0)⟩
      have hle : min (ε.toNNReal / 2) t ≤ t := min_le_right _ _
      rw [NNReal.dist_eq, NNReal.coe_sub hle]
      have hmin : ((min (ε.toNNReal / 2) t : ℝ≥0) : ℝ) ≤ ε / 2 := by
        refine (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ?_
        rw [NNReal.coe_div, Real.coe_toNNReal _ hε.le]
        simp
      have hnn : (0 : ℝ) ≤ ((min (ε.toNNReal / 2) t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      rw [abs_of_nonpos (by linarith)]
      linarith
    have := hitT_le_of_mem hyA (hconst' s hs₀)
    rw [heq] at this
    exact absurd (WithTop.coe_le_coe.1 this) (not_le.2 hst)
  · -- the hitting time is strictly after `t`
    have hlt : ((t + ε.toNNReal : ℝ≥0) : WithTop ℝ≥0) > hitT A (𝓧.trajectory ω) := by
      rw [heq]
      exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right _ (by positivity))
    obtain ⟨s, hs, z, hz, hsz⟩ := exists_lt_of_hitT_lt hlt
    have hts : t ≤ s := WithTop.coe_le_coe.1 (by rw [← heq]; exact hitT_le_of_mem hz hsz)
    have hd : dist s t < ε := by
      rw [NNReal.dist_eq, abs_of_nonneg (by exact_mod_cast sub_nonneg.2 (NNReal.coe_le_coe.2 hts))]
      have := NNReal.coe_lt_coe.2 hs
      rw [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at this
      linarith
    rw [hconst' s hd] at hsz
    exact hyA (Option.some.inj hsz ▸ hz)

/-- **Paper Lemma 6.B(a)**: a.s. `T > 0` and `T ∉ δℕ`. -/
theorem ae_hitT_ne_grid {A : Set V} {v : V} (hv : v ∉ A) (δ : ℝ≥0) :
    ∀ᵐ ω ∂𝓧.P v, ∀ k : ℕ, hitT A (𝓧.trajectory ω) ≠ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) :=
  ae_all_iff.2 fun _ => ae_hitT_ne_coe h hv _

/-- **Paper Lemma 6.B(a)**: `S - δ < T < S` and `S ≥ δ`, a.s. on `{T < ∞}`. -/
theorem ae_sampling_bounds {A : Set V} {v : V} (hv : v ∉ A) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᵐ ω ∂𝓧.P v, ∀ t : ℝ≥0, hitT A (𝓧.trajectory ω) = t →
      gridCeil δ t - δ < t ∧ t < gridCeil δ t ∧ δ ≤ gridCeil δ t := by
  filter_upwards [ae_hitT_pos h hv, ae_hitT_ne_grid h hv δ] with ω hpos hgrid t ht
  rw [ht] at hpos hgrid
  exact gridCeil_bounds hδ (by exact_mod_cast hpos) fun k hk => hgrid k (by rw [hk])

/-- **Paper Lemma 6.B(b), first part**: `X_{kδ} ∈ V` for all `k`, a.s. -/
theorem ae_grid_vertex (v : V) (δ : ℝ≥0) :
    ∀ᵐ ω ∂𝓧.P v, ∀ k : ℕ, ∃ y, 𝓧.trajectory ω ((k : ℝ≥0) * δ) = some y := by
  obtain ⟨-, hae, -⟩ := h v
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [hae ((k : ℝ≥0) * δ)] with ω hω using hω.1

/-- **Paper Lemma 6.B(b), second part**: `X_{kδ} ∈ A` on `{T > kδ}`, a.s., `T` the hitting time of `∂A`. -/
theorem ae_grid_mem_of_lt_hitT [Nontrivial V] (hG : G.toSimpleGraph.Connected) (hw : ∀ x, 0 < w x)
    (hsum : Summable fun x => G.pi x / w x) {A : Set V} {v : V} (hv : v ∈ A) (δ : ℝ≥0) :
    ∀ᵐ ω ∂𝓧.P v, ∀ k : ℕ, (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) < hitT (outerBoundary G A) (𝓧.trajectory ω) →
      ∃ y ∈ A, 𝓧.trajectory ω ((k : ℝ≥0) * δ) = some y := by
  filter_upwards [ae_grid_vertex h v δ, ae_mem_of_lt_hitT_outerBoundary hG hw hsum h hv] with ω hgrid hmem k hk
  obtain ⟨y, hy⟩ := hgrid k
  rcases hmem _ hk with hnone | hyA
  · rw [hnone] at hy
    exact absurd hy (by simp)
  · exact hyA

omit [Countable V] in
/-- A coordinate of the path before time `t` is measurable for the past up to `t`. -/
lemma measurableSet_pastSigma_eval {t q : ℝ≥0} (hq : q ≤ t) (S : Set V) :
    MeasurableSet[pastSigma 𝓧.X t] {ω | 𝓧.X q ω ∈ some '' S} := by
  rw [measurableSet_pastSigma_iff]
  exact ⟨{f | f ⟨q, hq⟩ ∈ some '' S}, measurable_pi_apply (⟨q, hq⟩ : Iic t) MeasurableSpace.measurableSet_top, rfl⟩

/-- **Paper Lemma 6.B(c)**: `{T < t}` agrees a.s. with an event of `σ(X_s : s ≤ t)`. -/
theorem exists_pastSigma_hitT_lt (A : Set V) (v : V) (t : ℝ≥0) :
    ∃ E, MeasurableSet[pastSigma 𝓧.X t] E ∧ {ω | hitT A (𝓧.trajectory ω) < t} =ᵐ[𝓧.P v] E := by
  obtain ⟨-, -, hrc, -⟩ := h v
  refine ⟨⋃ k, ⋃ j, ⋃ (_ : dyadicTime k j < t), {ω | 𝓧.X (dyadicTime k j) ω ∈ some '' A},
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hlt =>
      measurableSet_pastSigma_eval h hlt.le A, ?_⟩
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hrc] with ω hω
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [hitT_lt_coe_iff_of_rightRegular (A := A) (γ := 𝓧.trajectory ω) hω]
  constructor
  · rintro ⟨k, j, hlt, y, hy, hyv⟩
    exact ⟨k, j, hlt, y, hy, hyv.symm⟩
  · rintro ⟨k, j, hlt, y, hy, hyv⟩
    exact ⟨k, j, hlt, y, hy, hyv.symm⟩

omit h [Countable V] in
/-- `S ≤ kδ` iff `T ≤ kδ`. -/
lemma samplingTime_le_iff {A : Set V} {δ : ℝ≥0} (hδ : 0 < δ) (k : ℕ) (γ : Trajectory V) :
    samplingTime A δ γ ≤ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) ↔
      hitT A γ ≤ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) := by
  rw [samplingTime]
  induction hitT A γ using WithTop.recTopCoe with
  | top => simp
  | coe T =>
    rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact gridCeil_le_nat_mul_iff hδ k

/-- **Paper Lemma 6.B(c)**: `{S ≤ kδ}` agrees a.s. with an event of `σ(X_s : s ≤ kδ)`. -/
theorem exists_pastSigma_samplingTime_le {A : Set V} {v : V} (hv : v ∉ A) {δ : ℝ≥0} (hδ : 0 < δ) (k : ℕ) :
    ∃ E, MeasurableSet[pastSigma 𝓧.X ((k : ℝ≥0) * δ)] E ∧
      {ω | samplingTime A δ (𝓧.trajectory ω) ≤ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0)} =ᵐ[𝓧.P v] E := by
  obtain ⟨E, hE, hae⟩ := exists_pastSigma_hitT_lt h A v ((k : ℝ≥0) * δ)
  refine ⟨E, hE, EventuallyEq.trans ?_ hae⟩
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [ae_hitT_ne_grid h hv δ] with ω hω
  rw [samplingTime_le_iff hδ]
  exact ⟨fun hle => lt_of_le_of_ne hle (hω k), le_of_lt⟩

omit h [Countable V] in
/-- The sampling time lies on the grid. -/
lemma samplingTime_eq_grid {A : Set V} {δ : ℝ≥0} {γ : Trajectory V} {s : ℝ≥0} (hs : samplingTime A δ γ = s) :
    ∃ k : ℕ, s = (k : ℝ≥0) * δ := by
  rw [samplingTime] at hs
  induction hT : hitT A γ using WithTop.recTopCoe with
  | top =>
    rw [hT, WithTop.map_top] at hs
    exact absurd hs WithTop.top_ne_coe
  | coe T =>
    rw [hT] at hs
    exact ⟨⌈T / δ⌉₊, (WithTop.coe_injective ((WithTop.map_coe (gridCeil δ) T).symm.trans hs)).symm⟩

/-- **Paper Lemma 6.B(c)**: `{S = (k+1)δ}` agrees a.s. with an event of `σ(X_s : s ≤ (k+1)δ)`. -/
theorem exists_pastSigma_samplingTime_eq {A : Set V} {v : V} (hv : v ∉ A) {δ : ℝ≥0} (hδ : 0 < δ) (k : ℕ) :
    ∃ E, MeasurableSet[pastSigma 𝓧.X (((k + 1 : ℕ) : ℝ≥0) * δ)] E ∧
      {ω | samplingTime A δ (𝓧.trajectory ω) = (((((k + 1 : ℕ) : ℝ≥0) * δ : ℝ≥0)) : WithTop ℝ≥0)} =ᵐ[𝓧.P v] E := by
  obtain ⟨E₁, hE₁, hae₁⟩ := exists_pastSigma_samplingTime_le h hv hδ (k + 1)
  obtain ⟨E₂, hE₂, hae₂⟩ := exists_pastSigma_samplingTime_le h hv hδ k
  have hmono : ((k : ℝ≥0) * δ) ≤ ((k + 1 : ℕ) : ℝ≥0) * δ := by
    gcongr
    exact Nat.le_succ k
  refine ⟨E₁ \ E₂, hE₁.diff (pastSigma_mono 𝓧.X hmono _ hE₂), EventuallyEq.trans ?_ (hae₁.diff hae₂)⟩
  refine Filter.eventuallyEq_of_mem (Filter.univ_mem) ?_
  intro ω _
  apply propext
  change samplingTime A δ (𝓧.trajectory ω) = _ ↔ (samplingTime A δ (𝓧.trajectory ω) ≤ _ ∧ ¬ samplingTime A δ (𝓧.trajectory ω) ≤ _)
  constructor
  · intro heq
    rw [heq]
    refine ⟨le_rfl, fun hle => ?_⟩
    have hle' := WithTop.coe_le_coe.1 hle
    have := (mul_le_mul_iff_left₀ hδ).1 hle'
    have h2 : k + 1 ≤ k := by exact_mod_cast this
    omega
  · rintro ⟨h₁, h₂⟩
    induction hS : samplingTime A δ (𝓧.trajectory ω) using WithTop.recTopCoe with
    | top =>
      rw [hS] at h₁
      exact absurd (top_le_iff.1 h₁) WithTop.coe_ne_top
    | coe s =>
      obtain ⟨m, hm⟩ := samplingTime_eq_grid hS
      subst hm
      rw [hS] at h₁ h₂
      have h₁' := (mul_le_mul_iff_left₀ hδ).1 (WithTop.coe_le_coe.1 h₁)
      have h₁'' : m ≤ k + 1 := by exact_mod_cast h₁'
      have h₂' : ¬ m ≤ k := fun hmk => h₂ (WithTop.coe_le_coe.2 (by gcongr))
      have : m = k + 1 := by omega
      rw [this]

/-- **Paper Lemma 6.B(d), first part**: a.s., `X_S` is a vertex if `S < ∞`. -/
theorem ae_samplingTime_vertex (A : Set V) (v : V) (δ : ℝ≥0) :
    ∀ᵐ ω ∂𝓧.P v, ∀ s : ℝ≥0, samplingTime A δ (𝓧.trajectory ω) = s → ∃ y, 𝓧.trajectory ω s = some y := by
  filter_upwards [ae_grid_vertex h v δ] with ω hω s hs
  obtain ⟨k, rfl⟩ := samplingTime_eq_grid hs
  exact hω k

/-- `T < ∞` a.s. for a nonempty `A` (property (W5) of blueprint §6). -/
theorem ae_hitT_ne_top {A : Set V} (hA : A.Nonempty) (v : V) : ∀ᵐ ω ∂𝓧.P v, hitT A (𝓧.trajectory ω) ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hA
  filter_upwards [ae_hitT_attained h v (F := {y}) (Finset.singleton_nonempty y)] with ω hω htop
  obtain ⟨t, -, z, hz, hzt⟩ := hω
  have hzy : z = y := Finset.mem_singleton.1 hz
  have := hitT_le_of_mem hy (hzy ▸ hzt)
  rw [htop] at this
  exact absurd (top_le_iff.1 this) WithTop.coe_ne_top

/-- **Paper Lemma 6.B(d)** (the strong Markov property at `S`): for an event `F` of the stopped σ-field `ℱ_S`
(`F ∩ {S ≤ kδ}` agrees a.s. with an event of `σ(X_s : s ≤ kδ)` for all `k`), a vertex `x` and a cylinder event `B`,
`P_v(F, S < ∞, X_S = x, X_{S+·} ∈ B) = P_v(F, S < ∞, X_S = x) P_x(B)`. -/
theorem samplingTime_strongMarkov {A : Set V} {v : V} (hv : v ∉ A) {δ : ℝ≥0} (hδ : 0 < δ) {F : Set 𝓧.Ω}
    (hF : ∀ k : ℕ, ∃ E, MeasurableSet[pastSigma 𝓧.X ((k : ℝ≥0) * δ)] E ∧
      F ∩ {ω | samplingTime A δ (𝓧.trajectory ω) ≤ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0)} =ᵐ[𝓧.P v] E)
    (x : V) {B : Set (Trajectory V)} (hB : MeasurableSet B) :
    𝓧.P v (F ∩ stopEvent 𝓧.X (fun ω => samplingTime A δ (𝓧.trajectory ω)) x ∩
        futureAt 𝓧.X (fun ω => samplingTime A δ (𝓧.trajectory ω)) ⁻¹' B) =
      𝓧.P v (F ∩ stopEvent 𝓧.X (fun ω => samplingTime A δ (𝓧.trajectory ω)) x) * 𝓧.law x B := by
  have hfin : ∀ y, IsFiniteMeasure (𝓧.law y) := fun y => by
    rw [ProcessFamily.law]
    infer_instance
  refine strongMarkov_of_countable_range 𝓧.measurable_X (h v).2.2.2.2.2.1 (D := range fun k : ℕ => (k : ℝ≥0) * δ)
    (countable_range _) (fun ω hω => ?_) ?_ ?_ x hB
  · induction hS : samplingTime A δ (𝓧.trajectory ω) using WithTop.recTopCoe with
    | top => exact absurd hS hω
    | coe s =>
      obtain ⟨k, hk⟩ := samplingTime_eq_grid hS
      exact ⟨s, ⟨k, hk.symm⟩, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact exists_pastSigma_samplingTime_le h hv hδ k
  · rintro _ ⟨k, rfl⟩
    exact hF k

end Walk

end ParameterizedWalk
