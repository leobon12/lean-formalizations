import ParameterizedWalk.Joint.FiniteWindow
import ParameterizedWalk.Walk.ReferenceGraph

/-!
# The balls in the reference graph, and the sequences `δ_n`, `w_n` (Paper Cor 6.11)

For a set `B ⊆ U` of `ℝ^d`, the sets `V[B]`, `∂V[B]` as subsets of the vertices of the reference graph `\overline{V[U]}`:

* `ballCells`, `ballBoundary`, `outerBoundary_refGraph_ballCells` (blueprint §6: `T^n_B` is the hitting time of `∂V_n[B]`,
  ruling W12, and `∂` agrees for the reference graph and the tiling);
* `dist_pos_le_of_adj_refGraph`: adjacent vertices lie at distance `≤ 2ε`;
* `exists_tendsto_atTop_eventually`: the diagonal argument;
* `exists_windowSequence_of_steps`: Paper Cor 6.11 under (A), from Paper (6.21), with `w_n = δ_n^{1/4}`;
* `exists_windowSequence_finite`: Paper Cor 6.11 under (B) (ruling W11, finite tilings), with `w_n = 2ε_n`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk ReflectedWalk.Theorem16

variable {d : ℕ}

section Geometry

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U B : Set (Euc d)}

/-- `V[B]` as a set of vertices of the reference graph on `\overline{V[U]}`. -/
def ballCells (T : OrthogonalTiling d) (U B : Set (Euc d)) : Set (closedCellsMeeting T U) :=
  Subtype.val ⁻¹' cellsMeeting T B

/-- `∂V[B]` as a set of vertices of the reference graph on `\overline{V[U]}`. -/
def ballBoundary (T : OrthogonalTiling d) (U B : Set (Euc d)) : Set (closedCellsMeeting T U) :=
  Subtype.val ⁻¹' boundaryCellsMeeting T B

lemma cellsMeeting_mono (T : OrthogonalTiling d) {B U : Set (Euc d)} (hBU : B ⊆ U) :
    cellsMeeting T B ⊆ cellsMeeting T U := fun _ hv => hv.mono (inter_subset_inter_right _ hBU)

/-- For `B ⊆ U`, the outer boundary of `V[B]` in the reference graph is `∂V[B]`, so that the time `T^n_B` of blueprint §6
is the hitting time of `outerBoundary (refGraph T hfin U) (ballCells T U B)`. -/
theorem outerBoundary_refGraph_ballCells (hBU : B ⊆ U) :
    outerBoundary (refGraph T hfin U) (ballCells T U B) = ballBoundary T U B := by
  ext y
  constructor
  · rintro ⟨hy, x, hx, hadj⟩
    exact ⟨hy, x, hx, ((refGraph_adj_iff T hfin U x y).1 hadj).2⟩
  · rintro ⟨hy, x, hx, hadj⟩
    have hxU : x ∈ cellsMeeting T U := cellsMeeting_mono T hBU hx
    refine ⟨hy, ⟨x, Or.inl hxU⟩, hx, ?_⟩
    exact (refGraph_adj_iff T hfin U _ y).2 ⟨Or.inl hxU, hadj⟩

/-- A vertex of `V[B]` is not in `∂V[B]`. -/
lemma notMem_ballBoundary_of_mem {v : closedCellsMeeting T U} (hv : v ∈ ballCells T U B) : v ∉ ballBoundary T U B :=
  fun h => h.1 hv

/-- Adjacent vertices of the reference graph lie at distance `≤ 2ε`, `ε` a bound of the diameters of the cells. -/
lemma dist_pos_le_of_adj_refGraph {ε : ℝ}
    (hε : ∀ v, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε)
    {x y : closedCellsMeeting T U} (hadj : (refGraph T hfin U).toSimpleGraph.Adj x y) :
    dist (T.pos y) (T.pos x) ≤ 2 * ε := by
  have hT : T.adj x y := ((refGraph_adj_iff T hfin U x y).1 hadj).2
  obtain ⟨z, hzx, hzy⟩ := hT.2.1
  have hx : T.pos x ∈ (T.cell x).carrier := interior_subset (T.pos_mem_interior x)
  have hy : T.pos y ∈ (T.cell y).carrier := interior_subset (T.pos_mem_interior y)
  calc dist (T.pos y) (T.pos x) ≤ dist (T.pos y) z + dist z (T.pos x) := dist_triangle _ _ _
    _ ≤ ε + ε := add_le_add (hε y _ hy z hzy) (hε x z hzx _ hx)
    _ = 2 * ε := by ring

/-- `∂V[B]` is non-empty in the reference graph as soon as it is non-empty in the tiling, for `B ⊆ U`. -/
lemma ballBoundary_nonempty (hBU : B ⊆ U) (h : (boundaryCellsMeeting T B).Nonempty) :
    (ballBoundary T U B).Nonempty := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨hyB, x, hx, hadj⟩ := hy
  refine ⟨⟨y, mem_closedCellsMeeting_of_adj T (cellsMeeting_mono T hBU hx) hadj⟩, ?_⟩
  exact ⟨hyB, x, hx, hadj⟩

end Geometry

section Walk

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U B : Set (Euc d)} {μ : Measure (Euc d)}
  {𝓧 : ProcessFamily (closedCellsMeeting T U)}

/-- **Property (W4) of blueprint §6, on the reference graph**: the walk from `v ∈ V[B]`, `B ⊆ U`, stays in `V[B] ∪ {∞}` before
the hitting time `T^n_B` of `∂V[B]`. -/
theorem IsParamWalk.ae_mem_ballCells_of_lt_hitT [Nontrivial (closedCellsMeeting T U)] (h : IsParamWalk T hfin U μ 𝓧)
    (hconn : (refGraph T hfin U).toSimpleGraph.Connected) (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) (hBU : B ⊆ U) {v : closedCellsMeeting T U}
    (hv : v ∈ ballCells T U B) :
    ∀ᵐ ω ∂𝓧.P v, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < hitT (ballBoundary T U B) (𝓧.trajectory ω) →
      𝓧.trajectory ω t = none ∨ ∃ y ∈ ballCells T U B, 𝓧.trajectory ω t = some y := by
  obtain ⟨hmin, hW⟩ := h
  have := ae_mem_of_lt_hitT_outerBoundary hconn (refRate_pos hconn hmass) (summable_pi_div_refRate hconn hs) hW hv
  rwa [outerBoundary_refGraph_ballCells hBU] at this

/-- **Paper Lemma 6.B(b), on the reference graph**: `X_{kδ} ∈ V[B]` on `{T^n_B > kδ}`, a.s., for a start in `V[B]`, `B ⊆ U`. -/
theorem IsParamWalk.ae_grid_mem_ballCells_of_lt_hitT [Nontrivial (closedCellsMeeting T U)]
    (h : IsParamWalk T hfin U μ 𝓧) (hconn : (refGraph T hfin U).toSimpleGraph.Connected)
    (hmass : ∀ v : closedCellsMeeting T U, 0 < cellMass T μ v)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) (hBU : B ⊆ U) {v : closedCellsMeeting T U}
    (hv : v ∈ ballCells T U B) (δ : ℝ≥0) :
    ∀ᵐ ω ∂𝓧.P v, ∀ k : ℕ, (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0) < hitT (ballBoundary T U B) (𝓧.trajectory ω) →
      ∃ y ∈ ballCells T U B, 𝓧.trajectory ω ((k : ℝ≥0) * δ) = some y := by
  obtain ⟨hmin, hW⟩ := h
  have := ae_grid_mem_of_lt_hitT hW hconn (refRate_pos hconn hmass) (summable_pi_div_refRate hconn hs) hv δ
  rwa [outerBoundary_refGraph_ballCells hBU] at this

end Walk

/-! ### The diagonal argument -/

/-- If `P j n` holds for all large `n`, for each `j`, there is `J n → ∞` with `P (J n) n` for all large `n`. -/
theorem exists_tendsto_atTop_eventually {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ᶠ n in atTop, P (J n) n := by
  classical
  choose N hN using fun j => eventually_atTop.1 (h j)
  refine ⟨fun n => Nat.findGreatest (fun j => N j ≤ n) n, tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max j (N j))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN _ _ (Nat.findGreatest_spec (P := fun j => N j ≤ n) (m := 0) (Nat.zero_le n) hn)

/-! ### Cor 6.11 -/

section Sequences

universe u

/-- **Paper Cor 6.11, case (A)**, from Paper (6.21) (taken as the hypothesis `hstep`) by Paper Lemma 6.D and the diagonal
argument: there is `δ_n → 0`, `δ_n > 0`, such that for each `i` of a finite family of balls,
`sup_{v ∈ Z n i} P_v[Win^n > δ_n^{1/4}] → 0`. -/
theorem exists_windowSequence_of_steps {ι : Type*} [Finite ι] {E : Type*} [PseudoMetricSpace E] {V : ℕ → Type u}
    (𝓧 : ∀ n, ProcessFamily (V n)) (pos : ∀ n, V n → E) (A : ∀ n, ι → Set (V n)) (Z : ∀ n, ι → Set (V n))
    (hT : ∀ n i, ∀ v ∈ Z n i, ∀ᵐ ω ∂(𝓧 n).P v, 0 < hitT (A n i) ((𝓧 n).trajectory ω))
    (hstep : ∀ i, ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ → ∀ᶠ n in atTop, ∀ v ∈ Z n i,
      (𝓧 n).P v {ω | ∃ k, StepExceeds (pos n) (A n i) δ ((δ : ℝ) ^ (1 / 4 : ℝ)) k ((𝓧 n).trajectory ω)} ≤ η) :
    ∃ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ i, ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ n in atTop, ∀ v ∈ Z n i,
      (𝓧 n).P v {ω | WindowExceeds (pos n) (A n i) (δ n) (((δ n : ℝ≥0) : ℝ) ^ (1 / 4 : ℝ)) ((𝓧 n).trajectory ω)} ≤ η := by
  -- a mesh `δ̃_j ≤ 1/(j+1)` for the precision `1/(j+1)`, for all balls
  have hchoice : ∀ j : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 / (j + 1 : ℝ≥0) ∧ ∀ᶠ n in atTop, ∀ i, ∀ v ∈ Z n i,
      (𝓧 n).P v {ω | ∃ k, StepExceeds (pos n) (A n i) δ ((δ : ℝ) ^ (1 / 4 : ℝ)) k ((𝓧 n).trajectory ω)} ≤
        ENNReal.ofReal (1 / (j + 1)) := by
    intro j
    have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (j + 1)) := ENNReal.ofReal_pos.2 (by positivity)
    have hfam : ∀ i, ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ v ∈ Z n i,
        (𝓧 n).P v {ω | ∃ k, StepExceeds (pos n) (A n i) δ ((δ : ℝ) ^ (1 / 4 : ℝ)) k ((𝓧 n).trajectory ω)} ≤
          ENNReal.ofReal (1 / (j + 1)) := by
      intro i
      obtain ⟨δ₀, hδ₀, hδ⟩ := hstep i _ hη
      filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδm using hδ δ hδm.1 hδm.2
    have hall := eventually_all.2 hfam
    have hsmall : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, δ ∈ Ioc 0 (1 / (j + 1 : ℝ≥0)) :=
      Ioc_mem_nhdsGT (by positivity)
    obtain ⟨δ, hδ₁, hδ₂⟩ := (hall.and hsmall).exists
    exact ⟨δ, hδ₂.1, hδ₂.2, eventually_all.2 hδ₁⟩
  choose δt hδpos hδle hδev using hchoice
  obtain ⟨J, hJ, hJev⟩ := exists_tendsto_atTop_eventually hδev
  have hδtlim : Tendsto δt atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)) (fun _ => zero_le) hδle
  refine ⟨fun n => δt (J n), fun n => hδpos _, hδtlim.comp hJ, fun i η hη => ?_⟩
  -- the precision at `n`
  have hprec : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / (j + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hsm := (hprec.comp hJ).eventually_le_const hη
  filter_upwards [hJev, hsm] with n hn hn' v hv
  refine le_trans (measure_mono_ae ?_) ((hn i v hv).trans hn')
  have hA : ∀ᵐ ω ∂(𝓧 n).P v, 0 < hitT (A n i) ((𝓧 n).trajectory ω) := hT n i v hv
  filter_upwards [hA] with ω hω hex
  exact exists_stepExceeds_of_windowExceeds (hδpos _) hω hex

/-- **Paper Cor 6.11, case (B)** (ruling W11): on finite tilings, there is `δ_n → 0`, `δ_n > 0`, such that for each `i` of
a finite family of sets `B i ⊆ U`, `sup_v P_v[Win^n_{B i} > 2ε_n] ≤ 1/(n+1)` for the walk on the reference graph (for each
`n` satisfying the hypotheses, so that a statement for large `n` follows). -/
theorem exists_windowSequence_finite {ι : Type*} [Finite ι] (G : ℕ → OrthogonalTiling d)
    (hfin : ∀ n, GraphLocallyFinite (G n)) (U : Set (Euc d)) (μ : Measure (Euc d)) (B : ι → Set (Euc d)) (ε : ℕ → ℝ)
    (𝓧 : ∀ n, ProcessFamily (closedCellsMeeting (G n) U)) :
    ∃ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ n, Finite (closedCellsMeeting (G n) U) →
      Nontrivial (closedCellsMeeting (G n) U) → IsParamWalk (G n) (hfin n) U μ (𝓧 n) →
      (refGraph (G n) (hfin n) U).toSimpleGraph.Connected →
      (∀ v, ∀ x ∈ ((G n).cell v).carrier, ∀ y ∈ ((G n).cell v).carrier, dist x y ≤ ε n) →
      (∀ i, B i ⊆ U ∧ (ballBoundary (G n) U (B i)).Nonempty) →
      ∀ i v, (𝓧 n).P v {ω | WindowExceeds (fun v : closedCellsMeeting (G n) U => (G n).pos v) (ballBoundary (G n) U (B i))
        (δ n) (2 * ε n) ((𝓧 n).trajectory ω)} ≤ ENNReal.ofReal (1 / (n + 1)) := by
  classical
  have hchoice : ∀ n : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 / (n + 1 : ℝ≥0) ∧ (Finite (closedCellsMeeting (G n) U) →
      Nontrivial (closedCellsMeeting (G n) U) → IsParamWalk (G n) (hfin n) U μ (𝓧 n) →
      (refGraph (G n) (hfin n) U).toSimpleGraph.Connected →
      (∀ v, ∀ x ∈ ((G n).cell v).carrier, ∀ y ∈ ((G n).cell v).carrier, dist x y ≤ ε n) →
      (∀ i, B i ⊆ U ∧ (ballBoundary (G n) U (B i)).Nonempty) →
      ∀ i v, (𝓧 n).P v {ω | WindowExceeds (fun v : closedCellsMeeting (G n) U => (G n).pos v)
        (ballBoundary (G n) U (B i)) δ (2 * ε n) ((𝓧 n).trajectory ω)} ≤ ENNReal.ofReal (1 / (n + 1))) := by
    intro n
    have hsmall : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, δ ∈ Ioc 0 (1 / (n + 1 : ℝ≥0)) := Ioc_mem_nhdsGT (by positivity)
    by_cases hH : Finite (closedCellsMeeting (G n) U) ∧ Nontrivial (closedCellsMeeting (G n) U) ∧
        IsParamWalk (G n) (hfin n) U μ (𝓧 n) ∧ (refGraph (G n) (hfin n) U).toSimpleGraph.Connected ∧
        (∀ v, ∀ x ∈ ((G n).cell v).carrier, ∀ y ∈ ((G n).cell v).carrier, dist x y ≤ ε n) ∧
        (∀ i, B i ⊆ U ∧ (ballBoundary (G n) U (B i)).Nonempty)
    · obtain ⟨hF, hN, ⟨hmin, hW⟩, hconn, hε, hB⟩ := hH
      have hε0 : 0 ≤ ε n := by
        obtain ⟨v⟩ : Nonempty (closedCellsMeeting (G n) U) := inferInstance
        have hx : (G n).pos v ∈ ((G n).cell v).carrier := interior_subset ((G n).pos_mem_interior v)
        exact dist_nonneg.trans (hε v _ hx _ hx)
      have hfam : ∀ i, ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, ∀ v, (𝓧 n).P v {ω | WindowExceeds
          (fun v : closedCellsMeeting (G n) U => (G n).pos v) (ballBoundary (G n) U (B i)) δ (2 * ε n)
            ((𝓧 n).trajectory ω)} ≤ ENNReal.ofReal (1 / (n + 1)) := by
        intro i
        obtain ⟨δ₀, hδ₀, hδ⟩ := forall_exists_measure_windowExceeds_le hW hconn (hB i).2 (ε := 2 * ε n) (by positivity)
          (pos := fun v : closedCellsMeeting (G n) U => (G n).pos v)
          (fun x y hadj => dist_pos_le_of_adj_refGraph hε hadj) (η := 1 / (n + 1)) (by positivity)
        filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδm using hδ δ hδm.1 hδm.2
      obtain ⟨δ, hδ₁, hδ₂⟩ := ((eventually_all.2 hfam).and hsmall).exists
      exact ⟨δ, hδ₂.1, hδ₂.2, fun _ _ _ _ _ _ => hδ₁⟩
    · obtain ⟨δ, hδ⟩ := hsmall.exists
      refine ⟨δ, hδ.1, hδ.2, fun h₁ h₂ h₃ h₄ h₅ h₆ => absurd ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ hH⟩
  choose δ hδpos hδle hδ using hchoice
  refine ⟨δ, hδpos, ?_, hδ⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)) (fun _ => zero_le) hδle

end Sequences

end ParameterizedWalk
