import ChargeContinuity.B6Point
import ChargeContinuity.B6Law

/-!
# Chains to thick points, `R_t(β) < ∞` for one parameter `t`

`main : Skel.StB5 d K → Skel.StB6 d K`. `StB5` (links) is used in clause (a) (`main_a`).
* `Rq_lt_top_of_ae`: if the costs of the edges from the site `0` are finite for almost all pairs of samples, `R_t(β) < ∞` for every allowance (`exists_quantile` for each of the finitely many edges).
* `main_b`: clause (b) from clause (iii) of Definition 1.1; the child edge by the change of the depth of the chaos (`StCH`).
* `main`: clause (c) from (a), (b) and the thickness `-β` of the chaos.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open HigherDimLFPP.Perc (Zd LAdj)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B6

variable {d : ℕ} [NeZero d]

/-! ### The edges from the site `0` -/

/-- the other end of an edge from `(0,0)` is a unit vector of the lattice, on the level `0` or `1` -/
theorem edge_unit {k : ℕ} {i : Zd d} (h : IsEdge 0 0 k i) : k ≤ 1 ∧ ∑ j, |i j| = 1 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · exact ⟨zero_le_one, by simpa [LAdj] using h⟩
  · refine ⟨le_rfl, ?_⟩
    simp only [child, smul_zero, zero_add, e1]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]; simp

theorem finite_edges : {e : ℕ × Zd d | IsEdge 0 0 e.1 e.2}.Finite := by
  refine ((finite_Iic 1).prod (finite_Icc (-1 : Zd d) 1)).subset fun e he => ?_
  obtain ⟨h1, h2⟩ := edge_unit he
  have h3 : ∀ j, |e.2 j| ≤ 1 := fun j => h2 ▸ Finset.single_le_sum (f := fun j => |e.2 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact ⟨h1, fun j => (abs_le.1 (h3 j)).1, fun j => (abs_le.1 (h3 j)).2⟩

omit [NeZero d] in
theorem sctr_zero (k : ℕ) : sctr k (0 : Zd d) = 0 := HigherDimLFPP.DGZ.latPt_zero _

/-- the geometry of an edge: the two balls are disjoint and in `B(0,L₀)` -/
theorem edge_balls {k : ℕ} {i : Zd d} (h : IsEdge 0 0 k i) : BallPair ⟨Metric.ball (0 : Space d) (L0 d), Metric.isOpen_ball⟩ (sctr 0 0) (sctr k i) (msh 0 / 32) (msh k / 32) := by
  obtain ⟨h1, h2⟩ := edge_unit h
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hL : L0 d = 1000 * (d + 1) := rfl
  have hk : 1 / 2 ≤ msh k ∧ msh k ≤ 1 := ⟨by interval_cases k <;> norm_num [msh], msh_le_one k⟩
  have hc : ∀ j, ‖sctr k i j‖ = 8 * msh k * |(i j : ℝ)| := fun j => by
    rw [sctr, HigherDimLFPP.DGZ.latPt_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
  have h3 : ∀ j, |(i j : ℝ)| ≤ 1 := fun j => by
    exact_mod_cast h2 ▸ Finset.single_le_sum (f := fun j => |i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨j, hj⟩ : ∃ j, i j ≠ 0 := by
    by_contra hn; push Not at hn; simp [hn] at h2
  have hlow : 4 ≤ ‖sctr k i‖ := by
    have h4 : (1 : ℝ) ≤ |(i j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    refine le_trans ?_ (PiLp.norm_apply_le (sctr k i) j)
    rw [hc]; nlinarith [hk.1]
  have hup : ‖sctr k i‖ ≤ 8 * (d + 1) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖sctr k i j‖ ^ 2 ≤ ∑ _j : Fin d, (64 : ℝ) := Finset.sum_le_sum fun j _ => by
          have h5 : ‖sctr k i j‖ ≤ 8 := by rw [hc]; nlinarith [hk.1, hk.2, h3 j, abs_nonneg (i j : ℝ)]
          nlinarith [norm_nonneg (sctr k i j)]
      _ ≤ (8 * ((d : ℝ) + 1)) ^ 2 := by simp; nlinarith
  refine ⟨(convex_ball _ _).isConnected (Metric.nonempty_ball.2 (by rw [hL]; positivity)), by simp, by linarith [hk.1], ?_, ?_, ?_⟩
  · rw [sctr_zero, msh_zero]; exact Metric.closedBall_subset_ball (by rw [hL]; linarith)
  · refine Metric.closedBall_subset_ball' ?_
    rw [dist_zero_right, hL]; linarith [hk.2]
  · refine Metric.closedBall_disjoint_closedBall ?_
    rw [sctr_zero, msh_zero, dist_zero_left]; linarith [hk.2]

variable {K : NoiseKernel d}

instance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (β : ℝ) (k : ℕ) (i : Zd d) (ω : Ω) : IsZeroOrProbabilityMeasure (smeas S β k i ω) :=
  inferInstanceAs (IsZeroOrProbabilityMeasure ((chaosK S β k ω)[|sball k i]))

/-- **Finite costs have quantiles.** -/
theorem Rq_lt_top_of_ae {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {t β : ℝ} (hF : IsFam K χ D) (ht : 0 < t)
    (h : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (i : Zd d), IsEdge 0 0 k i →
      ∀ᵐ ω ∂P, ∀ᵐ p ∂(smeas S β 0 0 ω).prod (smeas S β k i ω), intDist (D t (S.Hfine ω)).toExtMetric (Metric.ball 0 (L0 d)) p.1 p.2 < ∞) {p₁ : ℝ} (hp : 0 < p₁) : Rq K χ D β p₁ t < ∞ := by
  have hF0 : IsCompact (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) := isCompact_closedBall _ _
  have hsub : ∀ {k : ℕ} {i : Zd d}, IsEdge 0 0 k i → sball 0 (0 : Zd d) ⊆ Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d) ∧ sball k i ⊆ Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d) := fun he => by
    rw [show Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d) = Metric.closedBall 0 (L0 d) by rw [sctr_zero]]
    exact ⟨(edge_balls he).subset₁.trans Metric.ball_subset_closedBall, (edge_balls he).subset₂.trans Metric.ball_subset_closedBall⟩
  have q : ∀ e : ℕ × Zd d, ∃ n₀ : ℕ, IsEdge 0 0 e.1 e.2 → ∀ n : ℕ, n₀ ≤ n → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
      ∫⁻ ω, ((smeas S β 0 0 ω).prod (smeas S β e.1 e.2 ω)) {p | ENNReal.ofReal n < intDist (D t (S.Hfine ω)).toExtMetric (Metric.closedBall (sctr 0 (0 : Zd d)) (L0 d)) p.1 p.2} ∂P ≤ ENNReal.ofReal p₁ := fun e => by
    by_cases he : IsEdge 0 0 e.1 e.2
    · obtain ⟨n₀, hn₀⟩ := exists_quantile (NeZero.one_le) (hF t ht) hF0 (A := sball 0 (0 : Zd d)) (B := sball e.1 e.2) Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet
        (hsub he).1 (hsub he).2 β e.1 (fun S => by
          filter_upwards [h S e.1 e.2 he] with ω h1
          filter_upwards [h1] with p h2
          refine (Tkt.intDist_anti ?_ _ _).trans_lt h2
          rw [sctr_zero]; exact Metric.ball_subset_closedBall) hp
      exact ⟨n₀, fun _ => hn₀⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose N hN using q
  obtain ⟨M, hM⟩ := (finite_edges (d := d).image N).bddAbove
  refine Rq_lt_top_iff.2 ⟨(max 1 M : ℕ), by exact_mod_cast le_max_left 1 M, fun S k i he => ?_⟩
  refine le_trans (lintegral_mono fun ω => measure_mono fun p hp => ?_) (hN (k, i) he (max 1 M) ((hM ⟨(k, i), he, rfl⟩).trans (le_max_right _ _)) S)
  obtain ⟨_, rfl, h1⟩ := hp
  rwa [ecost_zero] at h1

/-! ### Clause (b) -/

/-- the normalized chaos of depth `k` has the null sets of the one of depth `0` -/
theorem ae_smeas_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < √(2 * d)) (k : ℕ) (i : Zd d) :
    ∀ᵐ ω ∂P, smeas S β k i ω ≪ (chaos S β ω)[|sball k i] := by
  filter_upwards [CanHi.ae_null_iff S β 0 k, (nCH K β h0 h1 S 0).1] with ω h2 h3
  have h4 : chaosK S β k ω ≪ chaosK S β 0 ω := fun A hA => by
    have h5 := (h2 A).1 (by simpa only [chaosK, Nat.cast_zero] using hA)
    simpa only [chaosK, zero_add] using h5
  have hfin : chaosK S β 0 ω (sball k i) ≠ ∞ := (h3.2.1 (sctr k i) (msh k / 32) (by have := msh_pos k; positivity)).2.ne
  rw [← chaosK_zero]
  refine (Measure.smul_absolutelyContinuous.trans (h4.restrict _)).trans ?_
  exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hfin)

/-- **Clause (b).** -/
theorem main_b {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} {t : ℝ} (hF : IsFam K χ D) (ht : 0 < t) : ∃ β : ℝ, 0 ≤ β ∧ β < √(2 * d) ∧ ∀ p₁ : ℝ, 0 < p₁ → Rq K χ D β p₁ t < ∞ := by
  obtain ⟨β, h0, h1, h⟩ := (hF t ht).sampled
  refine ⟨β, h0, h1, fun p₁ hp => Rq_lt_top_of_ae hF ht (fun {Ω _ P} S k i he => ?_) hp⟩
  filter_upwards [h P S _ _ _ _ _ (edge_balls he), ae_smeas_ac S h0 h1 0 0, ae_smeas_ac S h0 h1 k i] with ω h2 h3 h4
  exact (h3.prod h4).ae_le h2

/-! ### Clause (c) -/

/-- **`StB6`** from `StB5` -/
theorem main (hB5 : Skel.StB5 d K) : Skel.StB6 d K := fun hd => by
  obtain ⟨pm, hpm, ha⟩ := main_a hB5 hd
  refine ⟨⟨pm, hpm, ha⟩, fun χ D t hF ht => ⟨main_b hF ht, fun β h0 h1 hq p₁ hp => ?_⟩⟩
  obtain ⟨β', h0', h1', hR⟩ := main_b hF ht
  refine Rq_lt_top_of_ae hF ht (fun {Ω _ P} S k i he => ?_) hp
  have thin : ∀ ω x, Tendsto (fun j : ℕ => S.H 0 j x ω / (j * Real.log 2)) atTop (𝓝 (-β)) → IsThin (fun j => S.H 0 j x ω) (chg χ t) := fun ω x hx => by
    have h2 := ((continuous_coe_real_ereal.tendsto _).comp hx).limsup_eq
    rw [IsThin]; refine lt_of_eq_of_lt h2 (EReal.coe_lt_coe_iff.2 (by linarith))
  filter_upwards [ha χ D t β' hF ht h0' h1' (hR pm hpm) S, (nCH K β h0 h1 S 0).1, (nCH K β h0 h1 S k).1] with ω h2 h3 h4
  have hB := edge_balls he
  filter_upwards [ae_mem_prod (μ := chaosK S β 0 ω) (ν := chaosK S β k ω) (A := sball 0 (0 : Zd d)) (B := sball k i) Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet,
    Measure.quasiMeasurePreserving_fst.ae (cond_absolutelyContinuous.ae_le h3.2.2), Measure.quasiMeasurePreserving_snd.ae (cond_absolutelyContinuous.ae_le h4.2.2)] with p h5 h6 h7
  exact h2 _ Metric.isOpen_ball hB.connected _ (hB.subset₁ h5.1) _ (hB.subset₂ h5.2) (thin ω _ h6) (thin ω _ h7)

end ChargeContinuity.B6
