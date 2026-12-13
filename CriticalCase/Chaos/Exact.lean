import CriticalCase.Chaos.LimitPlug
import CriticalCase.Chaos.GridPlug
import CriticalCase.MK.Crit.Good

/-!
# CH-EXACT: (10.5) as measures, for every compact set at once (packet P-CD-ROOT; CHAOS §4.9)

Source: MK l. 1434–1437, 1478–1484; CD l. 1202–1206 ("for a sufficiently large integer `L` the barrier is never hit on
`K`. On that event `Z^L = µ_X` there"). Blueprint `blueprint/CHAOS.md` §4.9.

* `measurableSet_barrier`: the barrier event `E_a(K)` (`MinkowskiContent.Chaos.barrier`) is measurable for compact `K`
  (the band field is jointly continuous; positivity over the compact boxes `[0, n] × K` is a countable condition,
  `CriticalCase.MK.Crit.measurableSet_forall_pos_of_isCompact`).
* `coverSet`, `isCompact_coverSet`, `exists_coverSet`: a countable family of compact sets (finite unions of closed balls
  around points of `denseSeq`) such that between every compact `K` and every closed thickening of `K` lies a member.
* **`ae_forall_restrict_eq_of_mem_barrier`** (the CH-EXACT statement of `planning/drafts/PLAN-CD/ProbeC.lean`, under a new
  name because CH-EX already delivered `ae_restrict_eq_of_mem_barrier` for one fixed compact set): almost surely, for
  EVERY compact `K` with `ω ∈ E_a(K)`, `M|_K = ν^a|_K`. Route: CH-GRID's barrier openness `ae_barrier_open` gives
  `ω ∈ E_a(cthickening ε K)`; a member `K'` of the countable family with `K ⊆ K' ⊆ cthickening ε K` carries CH-EX's
  fixed-set identity (countably many null sets); restrict from `K'` to `K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.Chaos

variable {d : ℕ}

/-! ### Measurability of the barrier event -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The barrier event is measurable** for compact `K`: `E_a(K) = ⋂ₙ {height > 0 on [0, n] × K}`, and positivity of
the jointly continuous height over a compact box is a countable condition. -/
theorem measurableSet_barrier (γ a : ℝ) {K : Set (Rd d)} (hK : IsCompact K) :
    MeasurableSet (MinkowskiContent.Chaos.barrier P W γ a K) := by
  have e : MinkowskiContent.Chaos.barrier P W γ a K =
      ⋂ n : ℕ, {ω | ∀ p ∈ Icc (0 : ℝ) n ×ˢ K,
        0 < MinkowskiContent.Filtration.height P W γ a p.1 p.2 ω} := by
    ext ω
    simp only [MinkowskiContent.Chaos.barrier, mem_ofPred_eq, mem_iInter, mem_prod, mem_Icc]
    constructor
    · rintro h n p ⟨⟨hp0, -⟩, hpK⟩
      exact h p.2 hpK p.1 hp0
    · intro h x hx t ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact h n (t, x) ⟨⟨ht, hn⟩, hx⟩
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  refine CriticalCase.MK.Crit.measurableSet_forall_pos_of_isCompact
    (g := fun p : ℝ × Rd d => MinkowskiContent.Filtration.height P W γ a p.1 p.2) (isCompact_Icc.prod hK)
    (fun p _ => MinkowskiContent.Filtration.measurable_height γ a p.1 p.2) (fun ω => ?_)
  exact (continuous_const.add (continuous_const.mul continuous_fst)).sub
    (MinkowskiContent.Field.continuous_bandField ω)

end Meas

/-! ### A countable cofinal family of compact sets -/

/-- `⋃_{i ∈ F} B̄(sᵢ, 1/(n+1))`, with `(sᵢ)` the dense sequence of `ℝ^d`. -/
def coverSet (d : ℕ) (F : Finset ℕ) (n : ℕ) : Set (Rd d) :=
  ⋃ i ∈ F, closedBall (TopologicalSpace.denseSeq (Rd d) i) (1 / ((n : ℝ) + 1))

theorem isCompact_coverSet (F : Finset ℕ) (n : ℕ) : IsCompact (coverSet d F n) :=
  F.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

/-- Between a compact `K` and its closed `ε`-thickening lies a member of the countable family `coverSet`. -/
theorem exists_coverSet {K : Set (Rd d)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, ∃ n : ℕ, K ⊆ coverSet d F n ∧ coverSet d F n ⊆ cthickening ε K := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
  set r : ℝ := 1 / ((n : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  have he : 0 < r / 2 := by positivity
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK he
  have hi : ∀ x : Rd d, ∃ i : ℕ, dist x (TopologicalSpace.denseSeq (Rd d) i) < r / 2 := fun x =>
    (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt x he
  choose i hi using hi
  refine ⟨htf.toFinset.image i, n, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    refine mem_iUnion₂.2 ⟨i x, Finset.mem_image.2 ⟨x, htf.mem_toFinset.2 hxt, rfl⟩, ?_⟩
    rw [mem_closedBall]
    have h1 : dist y x < r / 2 := mem_ball.1 hyx
    have h2 := hi x
    calc dist y (TopologicalSpace.denseSeq (Rd d) (i x))
        ≤ dist y x + dist x (TopologicalSpace.denseSeq (Rd d) (i x)) := dist_triangle _ _ _
      _ ≤ r := by linarith
  · intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
    obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.1 hj
    have hxK : x ∈ K := htK (htf.mem_toFinset.1 hxt)
    refine mem_cthickening_of_dist_le z x ε K hxK ?_
    have h1 : dist z (TopologicalSpace.denseSeq (Rd d) (i x)) ≤ r := mem_closedBall.1 hzj
    have h2 := hi x
    rw [dist_comm] at h2
    calc dist z x ≤ dist z (TopologicalSpace.denseSeq (Rd d) (i x)) +
          dist (TopologicalSpace.denseSeq (Rd d) (i x)) x := dist_triangle _ _ _
      _ ≤ ε := by linarith

/-! ### (10.5) as measures, for all compact sets at once -/

/-- **CH-EXACT** (CHAOS §4.9; MK l. 1434–1437, 1478–1484; CD l. 1202–1206): for a fixed level `a > 0`, every family `M`
of critical limits and every almost-sure barrier limit `ν` at level `a`, almost surely, simultaneously for every compact
`K` with `ω ∈ E_a(K)`, `M|_K = ν^a|_K`. (The ProbeC statement `ae_restrict_eq_of_mem_barrier`, delivered at `Ω : Type`
and `2 ≤ d` (ruling CR17) under a new name: CH-EX's `ae_restrict_eq_of_mem_barrier` is the fixed-`K` form.) -/
theorem ae_forall_restrict_eq_of_mem_barrier [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {M : Ω → Measure (Rd d)}
    (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω)) {a : ℝ} (ha : 0 < a) {ν : Ω → Measure (Rd d)}
    (hν : ∀ᵐ ω ∂P, IsBarrierLimit d γ a (bandPathFun P W ω) (ν ω)) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ω ∈ MinkowskiContent.Chaos.barrier P W γ a K →
      (M ω).restrict K = (ν ω).restrict K := by
  have hall : ∀ᵐ ω ∂P, ∀ p : Finset ℕ × ℕ,
      ω ∈ MinkowskiContent.Chaos.barrier P W γ a (coverSet d p.1 p.2) →
        (M ω).restrict (coverSet d p.1 p.2) = (ν ω).restrict (coverSet d p.1 p.2) :=
    ae_all_iff.2 fun p => ae_restrict_eq_of_mem_barrier hd hγ hγd hW hM ha hν (isCompact_coverSet p.1 p.2)
  filter_upwards [hall, ae_barrier_open hW hγ hγd] with ω hω hopen K hK hKb
  obtain ⟨ε, hε, hεb⟩ := hopen K hK a hKb
  obtain ⟨F, n, hKF, hFε⟩ := exists_coverSet hK hε
  have hb : ω ∈ MinkowskiContent.Chaos.barrier P W γ a (coverSet d F n) :=
    MinkowskiContent.Chaos.barrier_mono le_rfl hFε hεb
  rw [← Measure.restrict_restrict_of_subset hKF, hω (F, n) hb, Measure.restrict_restrict_of_subset hKF]

end CriticalCase.Chaos
