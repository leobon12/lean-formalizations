import ParameterizedWalk.Discrete.Barrier
import ParameterizedWalk.Discrete.RefGraphBridge
import ParameterizedWalk.LInfty.EnergyBridge
import ParameterizedWalk.Tiling.Boundary
import ParameterizedWalk.Tiling.DecayMeasure
import ParameterizedWalk.Tiling.LinearEnergy
import ParameterizedWalk.Walk.ReferenceGraph

/-!
# Glue: the geometric hypotheses of PW-WP2 on the reference graph (PW-GLUE1, request Q57)

PW-WP2 proves discrete potential theory on abstract conductance graphs and takes the geometric inputs as hypotheses;
PW-WP1B proves the facts on the tiling. This file translates them into PW-WP2's `refGraph`/`touchingGraph` form:

* `summable_refGraph_c_mul_norm_sq`: `∑_e a(e)‖e‖² < ∞` on `refGraph` (hypothesis `hgeom` of
  `killedEnergy_lt_top_of_lipschitz`), and the same for `touchingGraph`;
* `measure_cell_ne_top`, `summable_cellMass_refGraph`: `μ(P_v) ≠ ⊤`, `∑_v μ(P_v) < ∞` for a measure with the decay condition;
* `discreteEnergy_lt_top_of_lipschitz`: the hypothesis `hE` of `exists_isDiscreteEnergyMinimizer`;
* `IsTilingSequenceFor.eventually_exists_isDiscreteEnergyMinimizer`: **Lemma 1.5.A** for (1.21) on a tiling sequence;
* `dirichletForm_touchingGraph_normSqBarrier`: **(3.A6)** in the form of `hΘsup` of `one_sub_div_le_barrier`;
* `IsKilledMinimizer.one_sub_div_le_normSqBarrier`: **Lemma 3.H, (3.A4)** on the reference graph.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {U : Set (Euc d)}

/-! ## The sum `∑_e a(e)‖e‖²` -/

lemma refGraph_c_le_conductanceReal (v w : closedCellsMeeting T U) :
    (refGraph T hfin U).c v w ≤ T.conductanceReal v w := by
  by_cases h : (v : T.V) ∈ cellsMeeting T U ∨ (w : T.V) ∈ cellsMeeting T U
  · exact (refGraph_c_eq hfin h).le
  · rw [refGraph_c_eq_zero hfin h]
    exact T.conductanceReal_nonneg _ _

variable (T U) in
/-- The pair map from the reference graph to the tiling graph. -/
def refPair (q : closedCellsMeeting T U × closedCellsMeeting T U) : T.V × T.V := ((q.1 : T.V), (q.2 : T.V))

lemma refPair_injective : Function.Injective (refPair T U) := fun a a' h => by
  simp only [refPair, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- **Request Q57**: `∑_e a(e)‖e‖² < ∞` on the reference graph, in the form of the hypothesis `hgeom` of PW-WP2's
`killedEnergy_lt_top_of_lipschitz` (blueprint (3.A1), PW-WP1B's `summable_conductance_mul_norm_sq`). -/
theorem summable_refGraph_c_mul_norm_sq (hfin : GraphLocallyFinite T) (U : Set (Euc d)) (hd : 1 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) :
    Summable fun p : closedCellsMeeting T U × closedCellsMeeting T U =>
      (refGraph T hfin U).c p.1 p.2 * ‖T.pos p.2 - T.pos p.1‖ ^ 2 := by
  have h := (summable_conductance_mul_norm_sq hd hb).comp_injective (refPair_injective (T := T) (U := U))
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg ((refGraph T hfin U).c_nonneg _ _) (sq_nonneg _))
    (fun p => ?_) h
  exact mul_le_mul_of_nonneg_right (refGraph_c_le_conductanceReal p.1 p.2) (sq_nonneg _)

/-! ## Masses of cells -/

section Mass

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ}

/-- **Request Q57**: `μ(P_v) ≠ ⊤` for every cell, for `μ` with the decay condition living on the bounded set `D`. -/
theorem measure_cell_ne_top (h : DecayCondition D μ δ C) (hμD : μ Dᶜ = 0) (hDb : Bornology.IsBounded D)
    (P : Set (Euc d)) : μ P ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ P)) ?_)
  rw [← measure_inter_conull hμD, univ_inter]
  exact measure_lt_top_of_isBounded h hDb

/-- `∑_v μ(P_v) < ∞` over the reference graph, for `μ` with the decay condition living on the bounded set `D`. -/
theorem summable_cellMass_refGraph (h : DecayCondition D μ δ C) (hμD : μ Dᶜ = 0) (hd : 1 ≤ d)
    (hDb : Bornology.IsBounded D) (T : OrthogonalTiling d) (U : Set (Euc d)) :
    Summable fun v : closedCellsMeeting T U => cellMass T μ v :=
  summable_cellMass T (fun v => measure_frontier_eq_zero hμD h hd (T.cell v)) hμD
    (measure_lt_top_of_isBounded h hDb).ne _

end Mass

/-! ## Finite energy of the data and existence of the minimizer -/

section Energy

variable {μ : Measure (Euc d)}

/-- **Request Q57**: the hypothesis `hE` of `exists_isDiscreteEnergyMinimizer`: data with a Lipschitz bound along the edges of the
reference graph and bounded on `V[U]` have finite energy (blueprint Lemma 1.5.A). -/
theorem discreteEnergy_lt_top_of_lipschitz (hfin : GraphLocallyFinite T) (hd : 1 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (hμ : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤)
    (hs : Summable fun v : closedCellsMeeting T U => cellMass T μ v) {uC : Euc d → ℝ} {M : ℝ}
    (hlip : ∀ v w, v ∈ cellsMeeting T U → T.adj v w → |uC (T.pos w) - uC (T.pos v)| ≤ M * ‖T.pos w - T.pos v‖)
    (hval : ∀ v ∈ cellsMeeting T U, |uC (T.pos v)| ≤ M) :
    discreteEnergy T U μ (fun v => uC (T.pos v)) < ⊤ := by
  rw [discreteEnergy_eq_killedEnergy hfin hμ]
  refine killedEnergy_lt_top_of_lipschitz (fun v : closedCellsMeeting T U => T.pos v) (M := M) (fun x y hxy => ?_)
    (summable_refGraph_c_mul_norm_sq hfin U hd hb) (fun v hv => hval v (mem_refBoundary_compl.1 hv))
    (hs.indicator _)
  obtain ⟨hA, hadj⟩ := (refGraph_adj_iff T hfin U x y).1 hxy
  rcases hA with hx | hy
  · exact hlip x y hx hadj
  · rw [abs_sub_comm, norm_sub_rev]
    exact hlip y x hy (T.adj_symm hadj)

variable {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)}

/-- **Blueprint Lemma 1.5.A for (1.21)** on a tiling sequence: eventually the energy minimizer exists, for data of class `C¹` on
`D` (no solution of the PDE is needed). All the hypotheses of PW-WP2's `exists_isDiscreteEnergyMinimizer` are discharged. -/
theorem IsTilingSequenceFor.eventually_exists_isDiscreteEnergyMinimizer (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hUo : IsOpen U) (hUc : IsConnected U)
    (hUb : Bornology.IsBounded U) (hUD : closure U ⊆ D) {δ C : ℝ} (hμ : DecayCondition D μ δ C) (hμD : μ Dᶜ = 0)
    {uC : Euc d → ℝ} {α : ℝ≥0} (hu : IsC1HolderOn uC D α) :
    ∀ᶠ n in atTop, ∃ u : (G n).V → ℝ, IsDiscreteEnergyMinimizer (G n) U μ uC u := by
  obtain ⟨V, s, hs, -, hVc, hVD, hth⟩ := exists_open_thickening hUb.isCompact_closure hDo hUD
  obtain ⟨Mu, Mg, Md, hMu, -, -, hreg⟩ := hu.exists_regularOn hDo hVc hVD
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (s / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hG.mesh.eventually_lt_const hpos,
    hG.eventually_boundaryCellsMeeting_nonempty hd hDo hUo hUc.nonempty hUb hUD] with n hn hB
  have hmesh : (G n).mesh ≠ ⊤ := (hn.trans ENNReal.ofReal_lt_top).ne
  have hmesh' : (G n).mesh.toReal ≤ s / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) hn.le
  have hM : MeshCondition (G n) U V (s / 4) :=
    ⟨fun v _ x hx y hy => ((G n).toTilingData.dist_le_mesh hx hy hmesh).trans hmesh',
      hth (s / 4) (by linarith)⟩
  have hthick : Metric.cthickening (s / 4 + s / 4) U ⊆ V := by
    have := hth (s / 4) (by linarith)
    rwa [show 2 * (s / 4) = s / 4 + s / 4 by ring] at this
  have hbd := hG.bounded n
  have hμt : ∀ v ∈ cellsMeeting (G n) U, μ ((G n).cell v).carrier ≠ ⊤ :=
    fun v _ => measure_cell_ne_top hμ hμD hDb _
  refine exists_isDiscreteEnergyMinimizer (hG.locallyFinite n) hμt
    (hG.connected_refGraph hd hUo hUc (subset_closure.trans hUD) n) hB
    (discreteEnergy_lt_top_of_lipschitz (hG.locallyFinite n) (by omega) hbd hμt
      (summable_cellMass_refGraph hμ hμD (by omega) hDb (G n) U)
      (M := max (max Mg (2 * Mu / (s / 4))) Mu) (fun v w hv hvw => ?_) fun v hv => ?_)
  · have hw : (G n).pos w ∈ V := hM.pos_mem (mem_closed_of_adj hv hvw)
    exact (hM.abs_sub_le hreg (by positivity : 0 < s / 4) hthick hMu hv hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (hreg.abs_le _ (hM.pos_mem (Or.inl hv))).trans (le_max_right _ _)

end Energy

/-! ## The quadratic barrier: (3.A6) and Lemma 3.H -/

section Barrier

/-- The barrier `Θ(v) = (R² - ‖v - x‖²)/d` of blueprint W2 Lemma 3.H. -/
noncomputable def normSqBarrier (T : OrthogonalTiling d) (R : ℝ) (x : Euc d) (v : T.V) : ℝ :=
  (R ^ 2 - ‖T.pos v - x‖ ^ 2) / d

/-- `Θ` is Lipschitz along pairs of vertices in the ball of radius `R`: `|Θ(a) - Θ(b)| ≤ (2R/d)‖a - b‖`. -/
lemma abs_normSqBarrier_sub_le {R : ℝ} {x : Euc d} {a b : T.V} (ha : ‖T.pos a - x‖ ≤ R) (hb : ‖T.pos b - x‖ ≤ R) :
    |normSqBarrier T R x a - normSqBarrier T R x b| ≤ 2 * R / d * ‖T.pos a - T.pos b‖ := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : |‖T.pos a - x‖ - ‖T.pos b - x‖| ≤ ‖T.pos a - T.pos b‖ := by
    simpa using abs_norm_sub_norm_le (T.pos a - x) (T.pos b - x)
  have hs : |‖T.pos a - x‖ ^ 2 - ‖T.pos b - x‖ ^ 2| ≤ 2 * R * ‖T.pos a - T.pos b‖ := by
    rw [sq_sub_sq, abs_mul]
    have h2 : |‖T.pos a - x‖ + ‖T.pos b - x‖| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    exact mul_le_mul h2 hn (abs_nonneg _) (by linarith [norm_nonneg (T.pos a - x)])
  have heq : normSqBarrier T R x a - normSqBarrier T R x b =
      -(‖T.pos a - x‖ ^ 2 - ‖T.pos b - x‖ ^ 2) / d := by
    rw [normSqBarrier, normSqBarrier]
    ring
  rw [heq, abs_div, abs_neg, abs_of_nonneg hd0, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hs hd0

/-- The extension by zero of a function on the reference graph. -/
noncomputable def refExtend (ψ : closedCellsMeeting T U → ℝ) : T.V → ℝ :=
  Function.extend Subtype.val ψ 0

@[simp] lemma refExtend_coe (ψ : closedCellsMeeting T U → ℝ) (v : closedCellsMeeting T U) :
    refExtend ψ (v : T.V) = ψ v :=
  Subtype.val_injective.extend_apply _ _ _

variable {A : Set T.V}

/-- A touching edge of `A ⊆ V[U]` is a pair of vertices of `\overline{V[U]}`. -/
lemma touchingEdge_mem_range_refPair (hAU : A ⊆ cellsMeeting T U) {p : T.V × T.V}
    (hp : touchingEdge T A p.1 p.2) : p ∈ range (refPair T U) := by
  obtain ⟨hadj, h⟩ := hp
  rcases h with h | h
  · exact ⟨(⟨p.1, Or.inl (hAU h)⟩, ⟨p.2, mem_closed_of_adj (hAU h) hadj⟩), rfl⟩
  · exact ⟨(⟨p.1, mem_closed_of_adj (hAU h) (T.adj_symm hadj)⟩, ⟨p.2, Or.inl (hAU h)⟩), rfl⟩

/-- The Dirichlet term of the graph touching `A` is PW-WP1B's pairing term. -/
lemma gradProd_touchingGraph_eq_pairingTerm (hAU : A ⊆ cellsMeeting T U) (Θ : T.V → ℝ)
    (ψ : closedCellsMeeting T U → ℝ) (q : closedCellsMeeting T U × closedCellsMeeting T U) :
    (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A)).gradProd (fun v => Θ v) ψ q =
      pairingTerm T A (edgeGradient T Θ) (refExtend ψ) (refPair T U q) := by
  simp only [ConductanceGraph.gradProd, pairingTerm, refPair]
  by_cases h : (q.1 : T.V) ∈ A ∨ (q.2 : T.V) ∈ A
  · rw [touchingGraph_c_of_mem (G := refGraph T hfin U) (A := Subtype.val ⁻¹' A) h,
      refGraph_c_eq hfin (h.imp (fun h => hAU h) fun h => hAU h)]
    by_cases hadj : T.adj (q.1 : T.V) q.2
    · rw [indicator_of_mem (show _ ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from ⟨hadj, h⟩)]
      simp only [edgeGradient, refExtend_coe]
      ring
    · rw [indicator_of_notMem (show _ ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from fun hh => hadj hh.1),
        conductanceReal_eq_zero_of_not_adj hadj, zero_mul]
  · rw [touchingGraph_c_of_not_mem (G := refGraph T hfin U) (A := Subtype.val ⁻¹' A) h,
      indicator_of_notMem (show _ ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from fun hh => h hh.2), zero_mul]

/-- Finite energy on the reference graph gives finite `E_A` for the extension by zero. -/
lemma edgeEnergy_refExtend_ne_top (hAU : A ⊆ cellsMeeting T U) {ψ : closedCellsMeeting T U → ℝ}
    (hψE : (refGraph T hfin U).HasFiniteEnergy ψ) : edgeEnergy T A (refExtend ψ) ≠ ⊤ := by
  have h0 : ∀ p, p ∉ range (refPair T U) → energyTerm T A (refExtend ψ) p = 0 := fun p hp =>
    indicator_of_notMem (show p ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from
      fun h => hp (touchingEdge_mem_range_refPair hAU h)) _
  have hs : Summable (energyTerm T A (refExtend ψ)) := by
    refine (refPair_injective.summable_iff h0).1 (Summable.of_nonneg_of_le (fun _ => energyTerm_nonneg _ _ _)
      (fun q => ?_) hψE)
    simp only [Function.comp, energyTerm, refPair, ConductanceGraph.gradSq]
    by_cases h : touchingEdge T A (q.1 : T.V) q.2
    · rw [indicator_of_mem (show _ ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2} from h),
        refGraph_c_eq hfin (h.2.imp (fun h => hAU h) fun h => hAU h), refExtend_coe, refExtend_coe]
    · rw [indicator_of_notMem (show _ ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from h)]
      exact mul_nonneg ((refGraph T hfin U).c_nonneg _ _) (sq_nonneg _)
  rw [edgeEnergy_eq_ofReal hs]
  exact ENNReal.ofReal_ne_top

lemma vertexBoundary_mem_closed (hAU : A ⊆ cellsMeeting T U) {u : T.V} (hu : u ∈ T.vertexBoundary A) :
    u ∈ closedCellsMeeting T U := by
  obtain ⟨-, v, hv, hvu⟩ := hu
  exact mem_closed_of_adj (hAU hv) hvu

variable (hfin) in
/-- **Blueprint W2 (3.A6)** in PW-WP2's form (request Q57): for `A ⊆ V[U]` connected, of essentially covered cells, with
`‖v - x‖ ≤ R` on `B₁A`, and `ψ` bounded on `\overline{V[U]}`, of finite energy, vanishing off `A`,
`𝓓(Θ, ψ) = ∑_{v ∈ A} Vol_d(Q_v) ψ(v)` for the Dirichlet form of `touchingGraph`, `Θ(v) = (R² - ‖v - x‖²)/d`. -/
theorem dirichletForm_touchingGraph_normSqBarrier (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hAU : A ⊆ cellsMeeting T U) (hconn : (inducedGraph T A).Connected) (hA : ∀ v ∈ A, EssentiallyCovered T v)
    {x : Euc d} {R : ℝ} (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R) {ψ : closedCellsMeeting T U → ℝ} {M : ℝ}
    (hM : ∀ v, |ψ v| ≤ M) (hψ0 : EqOn ψ 0 (Subtype.val ⁻¹' A)ᶜ)
    (hψE : (refGraph T hfin U).HasFiniteEnergy ψ) :
    (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A)).dirichletForm
        (fun v => normSqBarrier T R x v) ψ =
      ∑' v : closedCellsMeeting T U, (volume (starCell T v)).toReal * ψ v := by
  have key := tsum_pairing_normSq_eq hd hb hz hconn (fun v _ => hfin v) hA hR (ψ := refExtend ψ) (M := M)
    (fun v hv => by
      have h : refExtend ψ v = ψ ⟨v, Or.inl (hAU hv)⟩ := refExtend_coe ψ ⟨v, Or.inl (hAU hv)⟩
      rw [h]
      exact hM _)
    (fun u hu => by
      have hu' := vertexBoundary_mem_closed hAU hu
      have h : refExtend ψ u = ψ ⟨u, hu'⟩ := refExtend_coe ψ ⟨u, hu'⟩
      rw [h]
      exact hψ0 (show (u : T.V) ∉ A from hu.1))
    (edgeEnergy_refExtend_ne_top (hfin := hfin) hAU hψE)
  have hL : ∑' q, (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A)).gradProd
      (fun v => normSqBarrier T R x v) ψ q =
      ∑' p, pairingTerm T A (edgeGradient T (normSqBarrier T R x)) (refExtend ψ) p := by
    rw [← refPair_injective.tsum_eq (f := pairingTerm T A (edgeGradient T (normSqBarrier T R x)) (refExtend ψ))]
    · exact tsum_congr fun q => gradProd_touchingGraph_eq_pairingTerm hAU _ ψ q
    · intro p hp
      refine touchingEdge_mem_range_refPair hAU ?_
      by_contra h
      exact hp (indicator_of_notMem (show p ∉ {p : T.V × T.V | touchingEdge T A p.1 p.2} from h) _)
  have hR' : ∑' v : A, (volume (starCell T v)).toReal * refExtend ψ v =
      ∑' v : closedCellsMeeting T U, (volume (starCell T v)).toReal * ψ v := by
    rw [tsum_subtype A fun v => (volume (starCell T v)).toReal * refExtend ψ v,
      ← Subtype.val_injective.tsum_eq (f := A.indicator fun v => (volume (starCell T v)).toReal * refExtend ψ v)]
    · refine tsum_congr fun v => ?_
      by_cases hv : (v : T.V) ∈ A
      · rw [indicator_of_mem hv, refExtend_coe]
      · rw [indicator_of_notMem hv, hψ0 (show v ∈ (Subtype.val ⁻¹' A)ᶜ from hv)]
        simp
    · intro v hv
      refine ⟨⟨v, Or.inl (hAU ?_)⟩, rfl⟩
      by_contra h
      exact hv (indicator_of_notMem h _)
  rw [ConductanceGraph.dirichletForm, hL, ← hR']
  exact key

/-- `∑_{v ∈ A} Vol_d(Q_v) < ∞`, on the reference graph (blueprint W2 §3.4). -/
theorem summable_indicator_volume_starCell (hfin : GraphLocallyFinite T) (hd : 1 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hA : ∀ v ∈ A, EssentiallyCovered T v) :
    Summable fun v : closedCellsMeeting T U =>
      (Subtype.val ⁻¹' A).indicator (fun v : closedCellsMeeting T U => (volume (starCell T v)).toReal) v := by
  have htop : ∑' v, A.indicator (fun v => volume (starCell T v)) v ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hb.measure_lt_top.ne)
      (tsum_volume_starCell_le hd hA fun v _ => hfin v)
  refine ((ENNReal.summable_toReal htop).comp_injective Subtype.val_injective).congr fun v => ?_
  by_cases hv : (v : T.V) ∈ A
  · simp [hv]
  · simp [hv]

variable (hfin) in
/-- **Blueprint W2 Lemma 3.H, (3.A4)** on the reference graph (hypotheses of PW-WP2's `one_sub_div_le_barrier` discharged): for
`A ⊆ V[U]` connected, of essentially covered cells, with `‖v - x‖ ≤ R` on `B₁A`, and killing `λκ` with `κ ≤ Vol_d(Q_v)` on `A`, the
minimizer `u` with boundary data `1` off `A` satisfies `(1 - u)/λ ≤ (R² - ‖v - x‖²)/d` on `B₁A`. -/
theorem IsKilledMinimizer.one_sub_div_le_normSqBarrier (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (hz : ZeroPerimeterAtInfinity T)
    (hG : (refGraph T hfin U).toSimpleGraph.Connected) (hAU : A ⊆ cellsMeeting T U)
    (hconn : (inducedGraph T A).Connected) (hA : ∀ v ∈ A, EssentiallyCovered T v)
    (hAc : (Subtype.val ⁻¹' A : Set (closedCellsMeeting T U))ᶜ.Nonempty)
    {x : Euc d} {R : ℝ} (hR : ∀ v ∈ T.closedVertexSet A, ‖T.pos v - x‖ ≤ R) {κ : closedCellsMeeting T U → ℝ≥0}
    (hκ : ∀ v : closedCellsMeeting T U, (v : T.V) ∈ A → (κ v : ℝ) ≤ (volume (starCell T v)).toReal)
    {lam : ℝ≥0} (hlam : 0 < lam) {u : closedCellsMeeting T U → ℝ}
    (hu : IsKilledMinimizer (refGraph T hfin U) (fun v => lam * κ v) (Subtype.val ⁻¹' A)ᶜ 1 u)
    {v : closedCellsMeeting T U} (hv : (v : T.V) ∈ T.closedVertexSet A) :
    (1 - u v) / lam ≤ normSqBarrier T R x v := by
  have hS := summable_indicator_volume_starCell (U := U) hfin (by omega) hb hA
  have hind : ∀ a : closedCellsMeeting T U,
      (Subtype.val ⁻¹' A).indicator (fun a => (κ a : ℝ)) a ≤
        (Subtype.val ⁻¹' A).indicator (fun a : closedCellsMeeting T U => (volume (starCell T a)).toReal) a := by
    intro a
    by_cases ha : (a : T.V) ∈ A
    · rw [indicator_of_mem (show a ∈ Subtype.val ⁻¹' A from ha), indicator_of_mem (show a ∈ Subtype.val ⁻¹' A from ha)]
      exact hκ a ha
    · rw [indicator_of_notMem (show a ∉ Subtype.val ⁻¹' A from ha), indicator_of_notMem (show a ∉ Subtype.val ⁻¹' A from ha)]
  have hκs : Summable ((Subtype.val ⁻¹' A : Set (closedCellsMeeting T U)).indicator fun a => (κ a : ℝ)) :=
    Summable.of_nonneg_of_le (fun a => indicator_nonneg (fun _ _ => NNReal.coe_nonneg _) a) hind hS
  have hclosed : ∀ a : closedCellsMeeting T U,
      (a ∈ (Subtype.val ⁻¹' A : Set (closedCellsMeeting T U)) ∨
        ∃ w ∈ (Subtype.val ⁻¹' A : Set (closedCellsMeeting T U)), (refGraph T hfin U).Adj a w) →
      (a : T.V) ∈ T.closedVertexSet A := by
    rintro a (ha | ⟨w, hw, haw⟩)
    · exact Or.inl ha
    · by_cases ha : (a : T.V) ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨ha, w, hw, T.adj_symm ((refGraph_adj_iff T hfin U a w).1 haw).2⟩
  have hΘ0 : ∀ a : closedCellsMeeting T U,
      (a ∈ (Subtype.val ⁻¹' A : Set (closedCellsMeeting T U)) ∨
        ∃ w ∈ (Subtype.val ⁻¹' A : Set (closedCellsMeeting T U)), (refGraph T hfin U).Adj a w) →
      0 ≤ normSqBarrier T R x a := by
    intro a ha
    have h1 := hR _ (hclosed a ha)
    refine div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h1 2)) (Nat.cast_nonneg d)
  have hΘE : (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A)).HasFiniteEnergy
      (fun a : closedCellsMeeting T U => normSqBarrier T R x a) := by
    refine Summable.of_nonneg_of_le (fun p => ConductanceGraph.gradSq_nonneg _ _ p) (fun p => ?_)
      ((summable_refGraph_c_mul_norm_sq hfin U (by omega) hb).mul_left ((2 * R / d) ^ 2))
    simp only [ConductanceGraph.gradSq]
    by_cases h : (p.1 : T.V) ∈ A ∨ (p.2 : T.V) ∈ A
    · rw [touchingGraph_c_of_mem (G := refGraph T hfin U) (A := Subtype.val ⁻¹' A) h]
      by_cases hadj : (refGraph T hfin U).Adj p.1 p.2
      · have hadj' := ((refGraph_adj_iff T hfin U p.1 p.2).1 hadj).2
        have h1 : ‖T.pos p.1 - x‖ ≤ R := by
          refine hR _ ?_
          rcases h with h | h
          · exact Or.inl h
          · by_cases h' : (p.1 : T.V) ∈ A
            · exact Or.inl h'
            · exact Or.inr ⟨h', _, h, T.adj_symm hadj'⟩
        have h2 : ‖T.pos p.2 - x‖ ≤ R := by
          refine hR _ ?_
          rcases h with h | h
          · by_cases h' : (p.2 : T.V) ∈ A
            · exact Or.inl h'
            · exact Or.inr ⟨h', _, h, hadj'⟩
          · exact Or.inl h
        have hlip := abs_normSqBarrier_sub_le h2 h1
        have hsq : (normSqBarrier T R x p.2 - normSqBarrier T R x p.1) ^ 2 ≤
            (2 * R / d) ^ 2 * ‖T.pos p.2 - T.pos p.1‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        calc (refGraph T hfin U).c p.1 p.2 * (normSqBarrier T R x p.2 - normSqBarrier T R x p.1) ^ 2
            ≤ (refGraph T hfin U).c p.1 p.2 * ((2 * R / d) ^ 2 * ‖T.pos p.2 - T.pos p.1‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq ((refGraph T hfin U).c_nonneg _ _)
          _ = _ := by ring
      · have h0 : (refGraph T hfin U).c p.1 p.2 = 0 :=
          le_antisymm (not_lt.1 hadj) ((refGraph T hfin U).c_nonneg _ _)
        rw [h0, zero_mul, zero_mul, mul_zero]
    · rw [touchingGraph_c_of_not_mem (G := refGraph T hfin U) (A := Subtype.val ⁻¹' A) h, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg ((refGraph T hfin U).c_nonneg _ _) (sq_nonneg _))
  have hsup : ∀ ψ : closedCellsMeeting T U → ℝ, (∀ a, 0 ≤ ψ a) → (∃ C, ∀ a, ψ a ≤ C) →
      EqOn ψ 0 (Subtype.val ⁻¹' A)ᶜ → (refGraph T hfin U).HasFiniteEnergy ψ →
      ∑' a, (κ a : ℝ) * ψ a ≤ (touchingGraph (refGraph T hfin U) (Subtype.val ⁻¹' A)).dirichletForm
        (fun a => normSqBarrier T R x a) ψ := by
    rintro ψ hψ ⟨C, hC⟩ hψ0 hE
    have hM : ∀ a, |ψ a| ≤ C := fun a => by rw [abs_of_nonneg (hψ a)]; exact hC a
    have hC0 : ∀ a, 0 ≤ C := fun a => (hψ a).trans (hC a)
    rw [dirichletForm_touchingGraph_normSqBarrier hfin hd hb hz hAU hconn hA hR hM hψ0 hE]
    have hR2 : ∀ a : closedCellsMeeting T U, (volume (starCell T a)).toReal * ψ a ≤
        C * (Subtype.val ⁻¹' A).indicator
          (fun a : closedCellsMeeting T U => (volume (starCell T a)).toReal) a := by
      intro a
      by_cases ha : (a : T.V) ∈ A
      · rw [indicator_of_mem (show a ∈ Subtype.val ⁻¹' A from ha), mul_comm]
        exact mul_le_mul_of_nonneg_right (hC a) ENNReal.toReal_nonneg
      · rw [indicator_of_notMem (show a ∉ Subtype.val ⁻¹' A from ha), hψ0 (show a ∈ (Subtype.val ⁻¹' A)ᶜ from ha)]
        simp
    have hsr : Summable fun a : closedCellsMeeting T U => (volume (starCell T a)).toReal * ψ a :=
      Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hψ a)) hR2 (hS.mul_left C)
    have hle : ∀ a : closedCellsMeeting T U, (κ a : ℝ) * ψ a ≤ (volume (starCell T a)).toReal * ψ a := by
      intro a
      by_cases ha : (a : T.V) ∈ A
      · exact mul_le_mul_of_nonneg_right (hκ a ha) (hψ a)
      · rw [hψ0 (show a ∈ (Subtype.val ⁻¹' A)ᶜ from ha)]
        simp
    exact Summable.tsum_le_tsum hle
      (Summable.of_nonneg_of_le (fun a => mul_nonneg (NNReal.coe_nonneg _) (hψ a)) hle hsr) hsr
  refine ParameterizedWalk.IsKilledMinimizer.one_sub_div_le_barrier hG hAc ?_ hlam hu hΘ0 hΘE hsup ?_
  · simpa using hκs
  · rcases hv with hv | ⟨hv, w, hw, hwv⟩
    · exact Or.inl hv
    · refine Or.inr ⟨⟨w, Or.inl (hAU hw)⟩, hw, ?_⟩
      exact (refGraph_adj_iff T hfin U _ _).2 ⟨Or.inr (hAU hw), T.adj_symm hwv⟩

/-- The connectedness hypothesis of (3.A6) for `A = V[B]`, `B` open connected (blueprint W2 Prop 3.1). -/
theorem connected_inducedGraph_cellsMeeting (hd : 2 ≤ d) {B : Set (Euc d)} (hZ : CoversWithZeroPerimeter T B)
    (hBo : IsOpen B) (hBc : IsConnected B) : (inducedGraph T (cellsMeeting T B)).Connected := by
  have h := connected_cellsMeetingGraph T hd hZ hBo hBc
  have heq : inducedGraph T (cellsMeeting T B) = cellsMeetingGraph T B := by
    ext a b
    rfl
  rwa [heq]

end Barrier

end ParameterizedWalk
