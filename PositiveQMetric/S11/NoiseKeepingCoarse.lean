import PositiveQMetric.S11.NoiseKeepingWN

/-!
# Encoding a continuous coarse field by countably many real coordinates

The coupling of `NoiseKeeping.lean` retains real noise coordinates only. SV-12.13's weighted
reconstruction needs the coarse fields of the coupled copies to converge **locally uniformly**.
We encode `G ∈ C(ℝ^d, ℝ)` by its rational sup-distances to a countable dense family
`coarseDense d` (dense in the compact-open topology):
`coarseDist G g N = sup_{q ∈ ℚ^d, |q| < N} |G q − g q|`, `coarseEnc G n = coarseDist G (𝒢_j) N`
with `n = ⟨j, N⟩`.

* `coarseEnc` is measurable and injective, hence a measurable embedding with a measurable left
  inverse `coarseDec` (`coarseDec_enc`).
* `tendstoUniformlyOn_of_coarseEnc`: convergence of the encodings implies uniform convergence on
  every compact set.
* `coarseIdx G N m`: a measurable choice of an index `j` with `|G − 𝒢_j| < 1/(m+1)` on the ball of
  radius `N`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

variable {d : ℕ}

/-- A countable dense family of continuous functions (compact-open topology). -/
def coarseDense (d : ℕ) : ℕ → C(Space d, ℝ) := TopologicalSpace.denseSeq C(Space d, ℝ)

theorem denseRange_coarseDense (d : ℕ) : DenseRange (coarseDense d) :=
  TopologicalSpace.denseRange_denseSeq _

/-- Rational points of the open ball of radius `N`. -/
abbrev RatBall (d : ℕ) (N : ℕ) := {x : Fin d → ℚ // ‖HigherDimLFPP.ratPt x‖ < N}

/-- The rational sup-distance of `G` and `g` on the open ball of radius `N`. -/
def coarseDist (G g : C(Space d, ℝ)) (N : ℕ) : ℝ :=
  ⨆ x : RatBall d N, |G (HigherDimLFPP.ratPt x.1) - g (HigherDimLFPP.ratPt x.1)|

theorem bddAbove_coarseDist (G g : C(Space d, ℝ)) (N : ℕ) :
    BddAbove (range fun x : RatBall d N =>
      |G (HigherDimLFPP.ratPt x.1) - g (HigherDimLFPP.ratPt x.1)|) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space d) N).exists_bound_of_continuousOn
    (f := fun z => G z - g z) (G.continuous.sub g.continuous).continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : HigherDimLFPP.ratPt x.1 ∈ closedBall (0 : Space d) N := by
    rw [mem_closedBall, dist_zero_right]; exact x.2.le
  have := hM _ hx
  rwa [Real.norm_eq_abs] at this

theorem coarseDist_nonneg (G g : C(Space d, ℝ)) (N : ℕ) : 0 ≤ coarseDist G g N :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- Every point of the open ball is controlled by the rational sup-distance. -/
theorem abs_sub_le_coarseDist (G g : C(Space d, ℝ)) {N : ℕ} {x : Space d} (hx : ‖x‖ < N) :
    |G x - g x| ≤ coarseDist G g N := by
  have hdense := HigherDimLFPP.denseRange_ratPt (d := d)
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp (hdense x)
  choose q hq using hu
  have hqt : Tendsto (fun n => HigherDimLFPP.ratPt (q n)) atTop (𝓝 x) := by
    simpa only [hq] using hut
  have hball : ∀ᶠ n in atTop, ‖HigherDimLFPP.ratPt (q n)‖ < N :=
    hqt.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
  have hlim : Tendsto (fun n => |G (HigherDimLFPP.ratPt (q n)) - g (HigherDimLFPP.ratPt (q n))|)
      atTop (𝓝 |G x - g x|) :=
    ((G.continuous.sub g.continuous).abs.tendsto x).comp hqt
  refine le_of_tendsto hlim ?_
  filter_upwards [hball] with n hn
  exact le_ciSup (bddAbove_coarseDist G g N) (⟨q n, hn⟩ : RatBall d N)

theorem coarseDist_le_of_closedBall (G g : C(Space d, ℝ)) (N : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ x ∈ closedBall (0 : Space d) N, |G x - g x| ≤ η) : coarseDist G g N ≤ η := by
  refine Real.iSup_le (fun x => h _ ?_) hη
  rw [mem_closedBall, dist_zero_right]; exact x.2.le

theorem measurable_coarseDist (g : C(Space d, ℝ)) (N : ℕ) :
    Measurable fun G : C(Space d, ℝ) => coarseDist G g N := by
  refine Measurable.iSup fun x => ?_
  exact ((continuous_eval_const (HigherDimLFPP.ratPt x.1)).sub continuous_const).abs.measurable

/-- Every continuous function is approximated on every closed ball by the dense family. -/
theorem exists_coarseDense_close (G : C(Space d, ℝ)) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ j, ∀ x ∈ closedBall (0 : Space d) N, |G x - coarseDense d j x| ≤ η := by
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp (denseRange_coarseDense d G)
  choose j hj using hu
  have hjt : Tendsto (fun n => coarseDense d (j n)) atTop (𝓝 G) := by simpa only [hj] using hut
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hjt) _
    (isCompact_closedBall (0 : Space d) N)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif η hη).exists
  refine ⟨j n, fun x hx => ?_⟩
  have := hn x hx
  rw [Real.dist_eq] at this
  exact this.le

/-- The encoding of a continuous function. -/
def coarseEnc (G : C(Space d, ℝ)) : ℕ → ℝ := fun n =>
  coarseDist G (coarseDense d (Nat.unpair n).1) (Nat.unpair n).2

theorem coarseEnc_pair (G : C(Space d, ℝ)) (j N : ℕ) :
    coarseEnc G (Nat.pair j N) = coarseDist G (coarseDense d j) N := by
  simp only [coarseEnc, Nat.unpair_pair]

theorem measurable_coarseEnc : Measurable (coarseEnc : C(Space d, ℝ) → ℕ → ℝ) :=
  measurable_pi_iff.mpr fun _ => measurable_coarseDist _ _

theorem coarseEnc_injective : Function.Injective (coarseEnc : C(Space d, ℝ) → ℕ → ℝ) := by
  intro G G' h
  ext x
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  -- approximate `G` on the ball; the same index approximates `G'`
  refine le_antisymm ?_ ?_ <;>
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨j, hj⟩ := exists_coarseDense_close G N (half_pos hη)
    have h1 : coarseDist G (coarseDense d j) N ≤ η / 2 :=
      coarseDist_le_of_closedBall G _ N (half_pos hη).le fun z hz => hj z hz
    have h2 : coarseDist G' (coarseDense d j) N ≤ η / 2 := by
      rw [← coarseEnc_pair, ← h, coarseEnc_pair]; exact h1
    have e1 := abs_sub_le_coarseDist G (coarseDense d j) hN
    have e2 := abs_sub_le_coarseDist G' (coarseDense d j) hN
    rw [abs_le] at e1 e2
    linarith [e1.1, e1.2, e2.1, e2.2]

theorem measurableEmbedding_coarseEnc :
    MeasurableEmbedding (coarseEnc : C(Space d, ℝ) → ℕ → ℝ) :=
  measurable_coarseEnc.measurableEmbedding coarseEnc_injective

/-- A measurable left inverse of the encoding. -/
def coarseDec (d : ℕ) : (ℕ → ℝ) → C(Space d, ℝ) :=
  (measurableEmbedding_coarseEnc.exists_measurable_extend
    (g := (id : C(Space d, ℝ) → C(Space d, ℝ))) measurable_id fun _ => ⟨0⟩).choose

theorem measurable_coarseDec : Measurable (coarseDec d) :=
  (measurableEmbedding_coarseEnc.exists_measurable_extend
    (g := (id : C(Space d, ℝ) → C(Space d, ℝ))) measurable_id fun _ => ⟨0⟩).choose_spec.1

@[simp] theorem coarseDec_enc (G : C(Space d, ℝ)) : coarseDec d (coarseEnc G) = G :=
  congrFun (measurableEmbedding_coarseEnc.exists_measurable_extend
    (g := (id : C(Space d, ℝ) → C(Space d, ℝ))) measurable_id fun _ => ⟨0⟩).choose_spec.2 G

/-- **Convergence of encodings gives uniform convergence on compacts.** -/
theorem tendstoUniformlyOn_of_coarseEnc {G : ℕ → C(Space d, ℝ)} {G' : C(Space d, ℝ)}
    (h : Tendsto (fun k => coarseEnc (G k)) atTop (𝓝 (coarseEnc G')))
    {K : Set (Space d)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k => (G k : Space d → ℝ)) G' atTop K := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ K, ‖x‖ < N := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_gt R
    exact ⟨N, fun x hx => (hR x hx).trans_lt hN⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨j, hj⟩ := exists_coarseDense_close G' N (by positivity : (0 : ℝ) < η / 3)
  have h1 : coarseDist G' (coarseDense d j) N ≤ η / 3 :=
    coarseDist_le_of_closedBall G' _ N (by positivity) fun z hz => hj z hz
  have hcoord : Tendsto (fun k => coarseDist (G k) (coarseDense d j) N) atTop
      (𝓝 (coarseDist G' (coarseDense d j) N)) := by
    have := (continuous_apply (Nat.pair j N)).tendsto _ |>.comp h
    simpa only [Function.comp_def, coarseEnc_pair] using this
  have hev : ∀ᶠ k in atTop, coarseDist (G k) (coarseDense d j) N < η / 2 :=
    hcoord.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with k hk x hx
  have e1 := abs_sub_le_coarseDist (G k) (coarseDense d j) (hN x hx)
  have e2 := abs_sub_le_coarseDist G' (coarseDense d j) (hN x hx)
  rw [Real.dist_eq]
  rw [abs_le] at e1 e2
  rw [abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem exists_coarseIdx (G : C(Space d, ℝ)) (N m : ℕ) :
    ∃ j, coarseDist G (coarseDense d j) N < 1 / ((m : ℝ) + 1) := by
  obtain ⟨j, hj⟩ := exists_coarseDense_close G N (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 2))
  refine ⟨j, (coarseDist_le_of_closedBall G _ N (by positivity) hj).trans_lt ?_⟩
  apply one_div_lt_one_div_of_lt (by positivity); linarith

open Classical in
/-- A measurable choice of an approximating index on the ball of radius `N`. -/
def coarseIdx (G : C(Space d, ℝ)) (N m : ℕ) : ℕ := Nat.find (exists_coarseIdx G N m)

open Classical in
theorem coarseIdx_spec (G : C(Space d, ℝ)) (N m : ℕ) :
    coarseDist G (coarseDense d (coarseIdx G N m)) N < 1 / ((m : ℝ) + 1) :=
  Nat.find_spec (exists_coarseIdx G N m)

open Classical in
theorem measurable_coarseIdx (N m : ℕ) :
    Measurable fun G : C(Space d, ℝ) => coarseIdx G N m :=
  measurable_find (fun G => exists_coarseIdx G N m) fun _ =>
    measurableSet_lt (measurable_coarseDist _ _) measurable_const

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.coarseEnc_injective
#print axioms PositiveQMetric.S11.coarseDec_enc
#print axioms PositiveQMetric.S11.tendstoUniformlyOn_of_coarseEnc
#print axioms PositiveQMetric.S11.measurable_coarseIdx
