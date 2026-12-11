import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Tiling.DecayMeasure
import ParameterizedWalk.Walk.ReferenceGraph

/-!
# The killing function `b_n(v) = μ(P_v)` (Paper Lemma 6.A)

* `measure_ball_pos`: a measure with a strict PCAF of full support charges every ball inside `D`;
* `cellMass_pos`: `0 < μ(P_v)` for a cell inside `D`;
* `cell_subset_cthickening_of_mem_closedCellsMeeting`: the cells of `\overline{V[U]}` lie within twice the mesh of `U`;
* `tsum_measure_cell_closedCells_le`, `summable_cellMass_closedCells`: `∑_v μ(P_v) ≤ μ(K) < ∞` for `K ⊇` the cells;
* `exists_isParamWalk_of_admissible`: the walk of blueprint §6 exists.
-/

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-- A path started in the open set `W` stays in `W` for a positive time. -/
lemma pathExitTime_pos_of_mem {W : Set (Euc d)} (hW : IsOpen W) {f : BrownianPath d} (h0 : f 0 ∈ W) :
    0 < pathExitTime W f := by
  have hopen : f ⁻¹' W ∈ 𝓝 (0 : ℝ≥0) := f.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hopen
  have hle : ((ε.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ pathExitTime W f := by
    refine le_iInf fun t => ?_
    refine ENNReal.coe_le_coe.2 ?_
    by_contra hlt
    rw [not_le] at hlt
    apply t.2
    rw [zero_add]
    refine hball ?_
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.1.coe_nonneg]
    have := NNReal.coe_lt_coe.2 hlt
    rwa [Real.coe_toNNReal _ hε.le] at this
  exact lt_of_lt_of_le (by simpa using hε) hle

/-- **The first statement of Paper Lemma 6.A.** A measure with a strict PCAF of full support charges every ball inside
`D`: if `μ(O) = 0`, then the Revuz identity gives `E_z[A_{T_O}] = 0`, against the full support of `A`. -/
theorem measure_ball_pos (hd : 2 ≤ d) {D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) {z : Euc d} {r : ℝ} (hr : 0 < r) (hsub : ball z r ⊆ D) :
    0 < μ (ball z r) := by
  by_contra h0
  have hzero : μ (ball z r) = 0 := by simpa using h0
  have hz : z ∈ ball z r := mem_ball_self hr
  have hrevuz := hA.revuz (ball z r) isOpen_ball hsub _ (isGreenFunction_ball hd hr) z hz
  rw [setLIntegral_measure_zero _ _ hzero] at hrevuz
  -- the values `A_q` at the times `q = 1/(n+1)`
  have hzeroAt : ∀ n : ℕ, ∀ᵐ ω ∂euclideanWienerLaw d,
      (((1 / (n + 1 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) ≤ pathExitTime (ball z r) (startAt z ω) →
        A (startAt z ω) (1 / (n + 1 : ℝ≥0)) = 0 := by
    intro n
    set q : ℝ≥0 := 1 / (n + 1 : ℝ≥0) with hq
    have hτm : Measurable fun ω => pathExitTime (ball z r) (startAt z ω) :=
      (isStoppingTime_pathExitTime isOpen_ball z).measurable'
    have hAm : Measurable fun ω => (A (startAt z ω) q : ℝ≥0∞) :=
      ((hA.measurable q).comp (measurable_startAt z)).coe_nnreal_ennreal
    have hset : MeasurableSet {ω | (q : ℝ≥0∞) ≤ pathExitTime (ball z r) (startAt z ω)} :=
      measurableSet_le measurable_const hτm
    let F : BrownianPath d → ℝ≥0∞ := fun ω =>
      if (q : ℝ≥0∞) ≤ pathExitTime (ball z r) (startAt z ω) then (A (startAt z ω) q : ℝ≥0∞) else 0
    have hFm : Measurable F := Measurable.ite hset hAm measurable_const
    have hle : ∫⁻ ω, F ω ∂euclideanWienerLaw d = 0 := by
      refine le_antisymm (le_trans (lintegral_mono fun ω => ?_) hrevuz.le) zero_le
      exact le_iSup (fun t : ℝ≥0 => if (t : ℝ≥0∞) ≤ pathExitTime (ball z r) (startAt z ω)
        then (A (startAt z ω) t : ℝ≥0∞) else 0) q
    filter_upwards [(lintegral_eq_zero_iff hFm).1 hle] with ω hω hτ
    have hω' : F ω = 0 := hω
    simp only [F, ite_eq_left hτ] at hω'
    simpa using hω'
  obtain ⟨ω, hω₁, hω₂, hω₃⟩ := ((ae_all_iff.2 hzeroAt).and ((hF z (hsub hz)).and (ae_startAt_zero z))).exists
  have hτpos : 0 < pathExitTime (ball z r) (startAt z ω) :=
    pathExitTime_pos_of_mem isOpen_ball (by rw [hω₃]; exact hz)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (((1 / (n + 1 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) ≤ pathExitTime (ball z r) (startAt z ω) := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hlim : Tendsto (fun n : ℕ => (((1 / (n + 1 : ℝ≥0)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa using ENNReal.tendsto_coe.2 this
    exact absurd (ge_of_tendsto' hlim fun n => (hcon n).le) (not_le.2 hτpos)
  have hp : 0 < A (startAt z ω) (1 / (n + 1 : ℝ≥0)) := hω₂ _ (by positivity)
  rw [hω₁ n hn] at hp
  exact lt_irrefl _ hp

/-- **Paper Lemma 6.A, positivity and finiteness**: `0 < μ(P_v) < ∞` for a cell inside `D`. -/
theorem cellMass_pos (hd : 2 ≤ d) (T : OrthogonalTiling d) {D : Set (Euc d)} {μ : Measure (Euc d)}
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} {δ C : ℝ} (hdec : DecayCondition D μ δ C) (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) {v : T.V} (hv : (T.cell v).carrier ⊆ D) : 0 < cellMass T μ v := by
  obtain ⟨z, hz⟩ := (T.cell v).interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hpos : 0 < μ (ball z r) :=
    measure_ball_pos hd hA hF hr ((hball.trans interior_subset).trans hv)
  have hle : μ (ball z r) ≤ μ (T.cell v).carrier := measure_mono (hball.trans interior_subset)
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos hle).ne' (measure_cell_lt_top T hdec hv).ne

/-- Two adjacent cells meet. -/
lemma cells_meet_of_adj (T : OrthogonalTiling d) {v w : T.V} (h : T.adj v w) :
    ((T.cell v).carrier ∩ (T.cell w).carrier).Nonempty := h.2.1

/-- The cells of `\overline{V[U]}` lie within `2ε` of `U`, `ε` a bound of the diameters of the cells. -/
theorem cell_subset_cthickening_of_mem_closedCellsMeeting (T : OrthogonalTiling d) {U : Set (Euc d)} {ε : ℝ}
    (hε : ∀ v, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε) {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) : (T.cell v).carrier ⊆ cthickening (2 * ε) U := by
  intro x hx
  rcases hv with hv | ⟨-, w, hw, hadj⟩
  · obtain ⟨u, hu, huU⟩ := hv
    have hε0 : 0 ≤ ε := dist_nonneg.trans (hε v x hx x hx)
    refine (cthickening_mono (by linarith : ε ≤ 2 * ε) U) (mem_cthickening_of_dist_le x u ε U huU (hε v x hx u hu))
  · obtain ⟨u, hu, huU⟩ := hw
    obtain ⟨y, hyw, hyv⟩ := (cells_meet_of_adj T hadj)
    refine mem_cthickening_of_dist_le x u (2 * ε) U huU ?_
    calc dist x u ≤ dist x y + dist y u := dist_triangle _ _ _
      _ ≤ ε + ε := add_le_add (hε v x hx y hyv) (hε w y hyw u hu)
      _ = 2 * ε := by ring

/-- **Paper Lemma 6.A, the sum**: `∑_{v ∈ \overline{V[U]}} μ(P_v) ≤ μ(K)` if `K ⊆ D` is measurable and contains these
cells. -/
theorem tsum_measure_cell_closedCells_le (hd : 1 ≤ d) (T : OrthogonalTiling d) {D K U : Set (Euc d)}
    {μ : Measure (Euc d)} {δ C : ℝ} (hdec : DecayCondition D μ δ C) (hμD : μ Dᶜ = 0) (hDm : MeasurableSet D)
    (hK : ∀ v ∈ closedCellsMeeting T U, (T.cell v).carrier ⊆ K) :
    ∑' v : closedCellsMeeting T U, μ (T.cell v).carrier ≤ μ K := by
  have hdec' : DecayCondition D (μ.restrict K) δ C :=
    ⟨hdec.1, hdec.2.1, hdec.2.2.1, fun z hz r h0 h1 =>
      (Measure.restrict_apply_le _ _).trans (hdec.2.2.2 z hz r h0 h1)⟩
  have hμ' : (μ.restrict K) Dᶜ = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans hμD.le) zero_le
  have h := tsum_subtype_measure_cell_le T hμ' hdec' hd hDm (closedCellsMeeting T U)
  have hrw : ∀ v : closedCellsMeeting T U, (μ.restrict K) (T.cell v).carrier = μ (T.cell v).carrier := fun v => by
    rw [Measure.restrict_apply (T.cell v).compact.measurableSet, inter_eq_left.2 (hK v v.2)]
  simp_rw [hrw] at h
  exact h.trans ((measure_mono (subset_univ _)).trans (by simp))

/-- **Paper Lemma 6.A, summability**: `∑_v μ(P_v) < ∞`, as summability of the cell masses. Consequently the rate
`m = π/μ(P_v)` satisfies `∑ π/m < ∞` (`summable_pi_div_refRate`). -/
theorem summable_cellMass_closedCells (hd : 1 ≤ d) (T : OrthogonalTiling d) {D K U : Set (Euc d)}
    {μ : Measure (Euc d)} {δ C : ℝ} (hdec : DecayCondition D μ δ C) (hμD : μ Dᶜ = 0) (hDm : MeasurableSet D)
    (hK : ∀ v ∈ closedCellsMeeting T U, (T.cell v).carrier ⊆ K) (hKfin : μ K ≠ ⊤) :
    Summable fun v : closedCellsMeeting T U => cellMass T μ v :=
  ENNReal.summable_toReal (ne_top_of_le_ne_top hKfin (tsum_measure_cell_closedCells_le hd T hdec hμD hDm hK))

/-- The walk of Paper §6 exists on the outer graph: Lemma 6.A provides the hypotheses of `exists_isParamWalk`. -/
theorem exists_isParamWalk_of_admissible (hd : 2 ≤ d) (T : OrthogonalTiling d) (hfin : GraphLocallyFinite T)
    {D K U : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} {δ C : ℝ}
    [Nontrivial (closedCellsMeeting T U)] (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hdec : DecayCondition D μ δ C) (hμD : μ Dᶜ = 0) (hDm : MeasurableSet D) (hA : IsRevuzPCAF D μ A)
    (hF : HasFullSupport D A) (hKD : K ⊆ D)
    (hK : ∀ v ∈ closedCellsMeeting T U, (T.cell v).carrier ⊆ K) (hKfin : μ K ≠ ⊤) :
    ∃ 𝓧 : ProcessFamily (closedCellsMeeting T U), IsParamWalk T hfin U μ 𝓧 :=
  exists_isParamWalk hconn (fun v => cellMass_pos hd T hdec hA hF ((hK v v.2).trans hKD))
    (summable_cellMass_closedCells (by omega) T hdec hμD hDm hK hKfin)

end ParameterizedWalk
