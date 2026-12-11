import ParameterizedWalk.LInfty.FluxGeometry

/-!
# Convergence of the energy (Paper §4, Props 4.1, 4.2; blueprint W3 Props 4.1, 4.2, Cor 4.G)

`EnergyHypotheses` bundles Setup (S), the mesh assumption (M), the constants (4.4), the weak equation (WS) and the decay of
the measures. Under these hypotheses, for `A ⊆ V[U]` and `e ≥ 𝔢(A)`:

* `EnergyHypotheses.cellEnergy_lt_top`, `.cellEnergy_le`: (4.C1);
* `EnergyHypotheses.cellEnergy_sub_le_of_connected`: the first inequality of (4.9), `A` connected;
* `EnergyHypotheses.cellEnergy_sub_le`: Paper Cor 4.G (4.G1), `A` arbitrary;
* `EnergyHypotheses.cellEnergy_sub_le_of_finite`: Paper Prop 4.2, finite tilings;
* `EnergyHypotheses.cellEnergy_sub_le_of_minimizer`: Paper Prop 4.1, infinite tilings.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ}

/-- Setup (S), mesh (M), constants (4.4), weak equation (WS), decay of `μ, ν₁, ν₂`, of blueprint W3, for one tiling. -/
structure EnergyHypotheses (T : OrthogonalTiling d) (U V D : Set (Euc d)) (ε : ℝ) (uC : Euc d → ℝ)
    (Mu Mg Md α : ℝ) (μ ν₁ ν₂ : Measure (Euc d)) : Prop where
  setup : EnergySetup T D
  mesh : MeshCondition T U V ε
  subset : V ⊆ D
  contDiffOn : ContDiffOn ℝ 1 uC D
  regular : RegularOn uC V Mu Mg Md α
  alpha_nonneg : 0 ≤ α
  Mu_nonneg : 0 ≤ Mu
  Mg_nonneg : 0 ≤ Mg
  Md_nonneg : 0 ≤ Md
  weak : IsWeakSolution D μ ν₁ ν₂ uC
  decay_μ : ∃ δ C, DecayCondition D μ δ C
  decay_ν₁ : ∃ δ C, DecayCondition D ν₁ δ C
  decay_ν₂ : ∃ δ C, DecayCondition D ν₂ δ C

/-- The right side `ν(P_v) = ν₁(P_v) - ν₂(P_v)` of (DS). -/
noncomputable def cellSource (T : OrthogonalTiling d) (ν₁ ν₂ : Measure (Euc d)) (v : T.V) : ℝ :=
  cellMass T ν₁ v - cellMass T ν₂ v

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {ε : ℝ} {uC : Euc d → ℝ} {Mu Mg Md α : ℝ}
  {μ ν₁ ν₂ : Measure (Euc d)} {A : Set T.V} {e : ℝ}

namespace EnergyHypotheses

variable (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂) (hfin : GraphLocallyFinite T)
include H

lemma one_le : 1 ≤ d := by have := H.setup.two_le; omega

omit H in
lemma mem_closed (hA : A ⊆ cellsMeeting T U) {v : T.V} (hv : v ∈ T.closedVertexSet A) :
    v ∈ closedCellsMeeting T U :=
  closedVertexSet_mono hA hv

lemma cell_subset_D (hA : A ⊆ cellsMeeting T U) {v : T.V} (hv : v ∈ A) : (T.cell v).carrier ⊆ D :=
  (H.mesh.cell_subset (Or.inl (hA hv))).trans H.subset

lemma summable_killing (hA : A ⊆ cellsMeeting T U) : Summable fun v : A => (cellKilling T μ v : ℝ) := by
  obtain ⟨δ, C, hμ⟩ := H.decay_μ
  exact summable_cellMass_of_decay hμ H.one_le H.setup.isOpen H.setup.isBounded fun v hv => H.cell_subset_D hA hv

/-- **Lemma 4.A(b)**, edge part: `|u_C(w) - u_C(v)| ≤ M_g ‖v - w‖`. -/
lemma abs_sub_le_of_adj {a b : T.V} (ha : a ∈ cellsMeeting T U) (hab : T.adj a b) :
    |uC (T.pos b) - uC (T.pos a)| ≤ Mg * ‖T.pos b - T.pos a‖ := by
  have hseg := H.mesh.segment_subset ha hab
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := uC) (C := Mg)
    (fun c hc => H.regular.differentiableAt c (hseg hc)) (fun c hc => H.regular.norm_fderiv_le c (hseg hc))
    (convex_segment (T.pos a) (T.pos b)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rwa [Real.norm_eq_abs] at h

lemma abs_sub_le_of_touching (hA : A ⊆ cellsMeeting T U) {x y : T.V} (hp : touchingEdge T A x y) :
    |uC (T.pos y) - uC (T.pos x)| ≤ Mg * ‖T.pos y - T.pos x‖ := by
  rcases hp.2 with h | h
  · exact H.abs_sub_le_of_adj (hA h) hp.1
  · have := H.abs_sub_le_of_adj (hA h) (T.adj_symm hp.1)
    rwa [abs_sub_comm, norm_sub_rev]

lemma energyTerm_le (hA : A ⊆ cellsMeeting T U) (p : T.V × T.V) :
    energyTerm T A (fun v => uC (T.pos v)) p ≤ Mg ^ 2 * volumeTerm T A p := by
  by_cases hp : p ∈ {p : T.V × T.V | touchingEdge T A p.1 p.2}
  · have hadj : T.adj p.1 p.2 := hp.1
    have hne : ‖T.pos p.2 - T.pos p.1‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (T.toTilingData.pos_injective.ne hadj.1.symm))
    have hval : (T.facetVolume p.1 p.2).toReal = T.conductanceReal p.1 p.2 * ‖T.pos p.2 - T.pos p.1‖ := by
      rw [T.conductanceReal_of_adj hadj]
      field_simp
    have ha := T.conductanceReal_nonneg p.1 p.2
    rw [energyTerm, volumeTerm, Set.indicator_of_mem hp, Set.indicator_of_mem hp, hval]
    have h1 := H.abs_sub_le_of_touching hA hp
    have h2 : (uC (T.pos p.2) - uC (T.pos p.1)) ^ 2 ≤ (Mg * ‖T.pos p.2 - T.pos p.1‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc _ ≤ T.conductanceReal p.1 p.2 * (Mg * ‖T.pos p.2 - T.pos p.1‖) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 ha
      _ = _ := by ring
  · simp [energyTerm, volumeTerm, Set.indicator_of_notMem hp]

lemma killing_sq_le (hA : A ⊆ cellsMeeting T U) (v : A) :
    (cellKilling T μ v : ℝ) * uC (T.pos v) ^ 2 ≤ Mu ^ 2 * (cellKilling T μ v : ℝ) := by
  have h := H.regular.abs_le _ (H.mesh.pos_mem (Or.inl (hA v.2)))
  have h2 : uC (T.pos v) ^ 2 ≤ Mu ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (cellKilling T μ v).coe_nonneg

/-- (4.C1): `u_C` has finite energy on `A ⊆ V[U]`. -/
theorem cellEnergy_lt_top (hA : A ⊆ cellsMeeting T U) :
    cellEnergy T hfin (cellKilling T μ) A (fun v => uC (T.pos v)) < ⊤ := by
  refine killedEnergy_lt_top_iff.2 ⟨?_, ?_⟩
  · have hS := (summable_volumeTerm (T := T) (A := A) H.one_le H.setup.bounded).mul_left (Mg ^ 2)
    refine Summable.of_nonneg_of_le (ConductanceGraph.gradSq_nonneg _ _) (fun p => ?_) hS
    rw [gradSq_touchingCellGraph]
    exact H.energyTerm_le hA p
  · rw [compl_compl]
    refine (summable_subtype_iff_indicator (s := A)
      (f := fun v => (cellKilling T μ v : ℝ) * uC (T.pos v) ^ 2)).1 ?_
    refine Summable.of_nonneg_of_le (fun v => mul_nonneg (cellKilling T μ v).coe_nonneg (sq_nonneg _))
      (H.killing_sq_le hA)
      ((H.summable_killing hA).mul_left _)

/-- (4.C1), the bound: `𝓔_A(u_C) ≤ M_g² d Vol_d(Q_A) + M_u² μ(P_A)`. -/
theorem cellEnergy_le (hA : A ⊆ cellsMeeting T U) :
    cellEnergy T hfin (cellKilling T μ) A (fun v => uC (T.pos v)) ≤
      ENNReal.ofReal (Mg ^ 2) * (d * volume (starRegion T A)) +
        ENNReal.ofReal (Mu ^ 2) * μ (⋃ v : A, (T.cell v).carrier) := by
  obtain ⟨δ, C, hμ⟩ := H.decay_μ
  have hE := H.cellEnergy_lt_top hfin hA
  have hvol := summable_volumeTerm (T := T) (A := A) H.one_le H.setup.bounded
  have hen := summable_energyTerm (edgeEnergy_ne_top_of_cellEnergy hE)
  have hk := summable_killing_sq hE
  have hb := H.summable_killing hA
  have h1 : ∑' p, energyTerm T A (fun v => uC (T.pos v)) p ≤ Mg ^ 2 * ∑' p, volumeTerm T A p := by
    rw [← tsum_mul_left]
    exact hen.tsum_le_tsum (H.energyTerm_le hA) (hvol.mul_left _)
  have h2 : ∑' v : A, (cellKilling T μ v : ℝ) * uC (T.pos v) ^ 2 ≤
      Mu ^ 2 * ∑' v : A, (cellKilling T μ v : ℝ) := by
    rw [← tsum_mul_left]
    exact hk.tsum_le_tsum (H.killing_sq_le hA) (hb.mul_left _)
  have hv0 : 0 ≤ (∑' p, volumeTerm T A p) / 2 := by
    have : 0 ≤ ∑' p, volumeTerm T A p := tsum_nonneg volumeTerm_nonneg
    positivity
  have hb0 : 0 ≤ ∑' v : A, (cellKilling T μ v : ℝ) := tsum_nonneg fun v => (cellKilling T μ v).coe_nonneg
  have hmass : ENNReal.ofReal (∑' v : A, (cellKilling T μ v : ℝ)) = μ (⋃ v : A, (T.cell v).carrier) :=
    ofReal_tsum_cellMass hμ H.one_le H.setup.isOpen H.setup.isBounded fun v hv => H.cell_subset_D hA hv
  calc _ = ENNReal.ofReal ((∑' p, energyTerm T A (fun v => uC (T.pos v)) p) / 2 +
        ∑' v : A, (cellKilling T μ v : ℝ) * uC (T.pos v) ^ 2) := cellEnergy_eq_ofReal hE
    _ ≤ ENNReal.ofReal (Mg ^ 2 * ((∑' p, volumeTerm T A p) / 2) +
        Mu ^ 2 * ∑' v : A, (cellKilling T μ v : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (Mg ^ 2) * edgeVolumeSum T A + ENNReal.ofReal (Mu ^ 2) *
        μ (⋃ v : A, (T.cell v).carrier) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), edgeVolumeSum_eq_ofReal H.one_le H.setup.bounded, hmass]
    _ ≤ _ := by
      gcongr
      exact edgeVolumeSum_le H.one_le A

/-- (4.7) for the edges of `Ē[A]`, with `e` an effective mesh bound. -/
lemma abs_fluxField_sub_le_of_mem (hA : A ⊆ cellsMeeting T U) (he : IsEffectiveMeshBound T A e) {a b : T.V}
    (ha : a ∈ A) (hab : T.adj a b) :
    |fluxField T uC b a - gradField T (fun v => uC (T.pos v)) b a| ≤
      Md * e ^ α * (T.facetVolume b a).toReal := by
  have hV : T.facet a b ⊆ V := fun z hz => H.mesh.cell_subset (Or.inl (hA ha)) hz.1
  refine abs_fluxField_sub_gradField_le H.regular H.alpha_nonneg H.Md_nonneg hab hV
    (H.mesh.segment_subset (hA ha) hab) fun z hz c hc => ?_
  have h1 : dist (T.pos a) z ≤ e :=
    he.dist_le a ha _ (MeshCondition.pos_mem_cell T a) z hz.1
  have h2 : dist (T.pos b) z ≤ e := by
    rw [dist_comm]
    exact he.facet_dist_le a ha b hab z hz
  exact (convex_closedBall z e).segment_subset h1 h2 hc

omit H in
lemma gradField_anti (f : T.V → ℝ) (x y : T.V) : gradField T f x y = -gradField T f y x := by
  rw [gradField, gradField, T.conductanceReal_symm]
  ring

/-- **The first inequality of (4.9)**, for `A ⊆ V[U]` with connected induced subgraph, and `u_D` a discrete solution with
`u_D = u_C` on `∂A`. -/
theorem cellEnergy_sub_le_of_connected (hA : A ⊆ cellsMeeting T U) (hconn : (inducedGraph T A).Connected)
    (he : IsEffectiveMeshBound T A e) {uD : T.V → ℝ}
    (hD : IsDiscreteSolution T hfin (cellKilling T μ) A (cellSource T ν₁ ν₂) uD)
    (hbd : ∀ v ∈ T.vertexBoundary A, uD v = uC (T.pos v)) :
    cellEnergy T hfin (cellKilling T μ) A (uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal ((Md * e ^ α) ^ 2) * edgeVolumeSum T A +
        ENNReal.ofReal ((Mg * e) ^ 2) * μ (⋃ v : A, (T.cell v).carrier) := by
  obtain ⟨δ₀, C₀, hμ⟩ := H.decay_μ
  obtain ⟨δ₁, C₁, hν₁⟩ := H.decay_ν₁
  obtain ⟨δ₂, C₂, hν₂⟩ := H.decay_ν₂
  have hcellD : ∀ v ∈ A, (T.cell v).carrier ⊆ D := fun v hv => H.cell_subset_D hA hv
  have hcellV : ∀ v ∈ A, (T.cell v).carrier ⊆ V := fun v hv => H.mesh.cell_subset (Or.inl (hA hv))
  have hK0 : 0 ≤ Md * e ^ α := mul_nonneg H.Md_nonneg (Real.rpow_nonneg he.nonneg _)
  have hsm₀ := summable_cellMass_of_decay hμ H.one_le H.setup.isOpen H.setup.isBounded hcellD
  have hsm₁ := summable_cellMass_of_decay hν₁ H.one_le H.setup.isOpen H.setup.isBounded hcellD
  have hsm₂ := summable_cellMass_of_decay hν₂ H.one_le H.setup.isOpen H.setup.isBounded hcellD
  have hIbound := fun v (hv : v ∈ A) => abs_setIntegral_sub_le H.regular (hcellV v hv)
    (measure_lt_top_of_subset hμ H.setup.isBounded (hcellD v hv)) H.Mg_nonneg
    (e := e) (fun y hy => he.dist_le v hv y hy _ (MeshCondition.pos_mem_cell T v))
  have hmain := ParameterizedWalk.cellEnergy_sub_le_of_connected (hfin := hfin) (b := cellKilling T μ) (A := A)
    H.setup.two_le H.setup.bounded H.setup.covers.2 hconn (u := fun v => uC (T.pos v)) (uD := uD)
    (I := fun v => ∫ x in (T.cell v).carrier, uC x ∂μ) (f := cellSource T ν₁ ν₂) (θ := fluxField T uC)
    (H.cellEnergy_lt_top hfin hA)
    ⟨Mu, fun v hv => H.regular.abs_le _ (H.mesh.pos_mem (Or.inl (hA hv)))⟩
    (fun v w _ => fluxField_anti uC v w) (κ := Mg) (K := Md * e ^ α) (L := Mg * e) H.Mg_nonneg
    (fun v w hvw => by
      refine abs_fluxField_le H.regular (T.adj_symm hvw.1) fun z hz => ?_
      exact H.mesh.cell_subset (mem_closed hA (mem_closedVertexSet_right hvw)) hz.1)
    hK0
    (fun v w hvw => by
      rcases hvw.2 with h | h
      · have h1 := H.abs_fluxField_sub_le_of_mem hA he h hvw.1
        rw [fluxField_anti, gradField_anti, show T.facetVolume v w = T.facetVolume w v from
          T.toTilingData.facetVolume_symm v w, show -fluxField T uC w v -
            -gradField T (fun v => uC (T.pos v)) w v = -(fluxField T uC w v -
            gradField T (fun v => uC (T.pos v)) w v) by ring, abs_neg]
        exact h1
      · exact H.abs_fluxField_sub_le_of_mem hA he h (T.adj_symm hvw.1))
    (fun v hv => edgeDiv_fluxField H.setup hfin H.contDiffOn H.weak hμ hν₁ hν₂ (hcellD v hv))
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => (hIbound v v.2).1) (hsm₀.mul_left Mu))
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => by
      have h1 : 0 ≤ cellMass T ν₁ v := ENNReal.toReal_nonneg
      have h2 : 0 ≤ cellMass T ν₂ v := ENNReal.toReal_nonneg
      rw [cellSource, abs_le]
      constructor <;> linarith) (hsm₁.add hsm₂))
    (H.summable_killing hA) (fun v hv => (hIbound v hv).2) hD hbd
  rwa [show ENNReal.ofReal (∑' v : A, (cellKilling T μ v : ℝ)) = μ (⋃ v : A, (T.cell v).carrier) from
    ofReal_tsum_cellMass hμ H.one_le H.setup.isOpen H.setup.isBounded hcellD] at hmain

end EnergyHypotheses

/-! ### Components (Lemma 4.D(c), last sentence) -/

section Components

variable {W : Set T.V}

lemma mem_componentSet_iff {C : (inducedGraph T W).ConnectedComponent} {v : T.V} :
    v ∈ componentSet C ↔ ∃ h : v ∈ W, (inducedGraph T W).connectedComponentMk ⟨v, h⟩ = C := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨h, hC⟩
    exact ⟨⟨v, h⟩, hC, rfl⟩

lemma componentSet_subset (C : (inducedGraph T W).ConnectedComponent) : componentSet C ⊆ W :=
  fun _ hv => (mem_componentSet_iff.1 hv).1

lemma mem_componentSet_of_adj {C : (inducedGraph T W).ConnectedComponent} {a x : T.V}
    (ha : a ∈ componentSet C) (hx : x ∈ W) (hax : T.adj a x) : x ∈ componentSet C := by
  obtain ⟨haW, hC⟩ := mem_componentSet_iff.1 ha
  refine mem_componentSet_iff.2 ⟨hx, ?_⟩
  rw [← hC]
  exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (T.adj_symm hax))

/-- A component of `W` has connected induced subgraph. -/
theorem connected_componentSet (C : (inducedGraph T W).ConnectedComponent) :
    (inducedGraph T (componentSet C)).Connected := by
  have key : ∀ {a b : W}, (inducedGraph T W).Walk a b → ∀ ha : (a : T.V) ∈ componentSet C,
      ∃ hb : (b : T.V) ∈ componentSet C,
        (inducedGraph T (componentSet C)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b w
    induction w with
    | nil => exact fun ha => ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a c b hadj p ih =>
      intro ha
      have hc : (c : T.V) ∈ componentSet C := mem_componentSet_of_adj ha c.2 hadj
      obtain ⟨hb, hr⟩ := ih hc
      refine ⟨hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr⟩
      exact hadj
  obtain ⟨a₀, ha₀⟩ := C.exists_rep
  have ha₀L : (a₀ : T.V) ∈ componentSet C := ⟨a₀, ha₀, rfl⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun x y => ?_, ⟨⟨a₀, ha₀L⟩⟩⟩
  obtain ⟨hxW, hxC⟩ := mem_componentSet_iff.1 x.2
  obtain ⟨hyW, hyC⟩ := mem_componentSet_iff.1 y.2
  have hxy : (inducedGraph T W).Reachable ⟨x, hxW⟩ ⟨y, hyW⟩ :=
    SimpleGraph.ConnectedComponent.exact (hxC.trans hyC.symm)
  obtain ⟨w⟩ := hxy
  obtain ⟨_, hr⟩ := key w x.2
  exact hr

lemma vertexBoundary_componentSet_subset (C : (inducedGraph T W).ConnectedComponent) :
    T.vertexBoundary (componentSet C) ⊆ T.vertexBoundary W := by
  rintro x ⟨hx, a, ha, hax⟩
  refine ⟨fun hxW => hx (mem_componentSet_of_adj ha hxW hax), a, componentSet_subset C ha, hax⟩

lemma tsum_indicator_componentSet (t : T.V → ℝ≥0∞) (v : T.V) :
    ∑' C : (inducedGraph T W).ConnectedComponent, (componentSet C).indicator t v = W.indicator t v := by
  by_cases hv : v ∈ W
  · rw [indicator_of_mem hv, tsum_eq_single ((inducedGraph T W).connectedComponentMk ⟨v, hv⟩)]
    · exact indicator_of_mem (mem_componentSet_iff.2 ⟨hv, rfl⟩) _
    · intro C hC
      refine indicator_of_notMem (fun h => hC ?_) _
      exact (mem_componentSet_iff.1 h).2.symm
  · rw [indicator_of_notMem hv]
    exact ENNReal.tsum_eq_zero.2 fun C => indicator_of_notMem (fun h => hv (componentSet_subset C h)) _

lemma tsum_indicator_touching_componentSet (t : T.V × T.V → ℝ≥0∞) (p : T.V × T.V) :
    ∑' C : (inducedGraph T W).ConnectedComponent,
      {p : T.V × T.V | touchingEdge T (componentSet C) p.1 p.2}.indicator t p =
    {p : T.V × T.V | touchingEdge T W p.1 p.2}.indicator t p := by
  classical
  by_cases hp : touchingEdge T W p.1 p.2
  · rw [indicator_of_mem (show p ∈ {p : T.V × T.V | touchingEdge T W p.1 p.2} from hp)]
    -- the unique component touching the edge
    obtain ⟨a, b, haW, hab, hcases⟩ : ∃ a b : T.V, a ∈ W ∧ T.adj a b ∧ ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) := by
      rcases hp.2 with h | h
      · exact ⟨p.1, p.2, h, hp.1, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨p.2, p.1, h, T.adj_symm hp.1, Or.inr ⟨rfl, rfl⟩⟩
    have hmem : ∀ C : (inducedGraph T W).ConnectedComponent,
        touchingEdge T (componentSet C) p.1 p.2 ↔ a ∈ componentSet C := by
      intro C
      have hba : T.adj b a := T.adj_symm hab
      constructor
      · intro h
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h.2 with h' | h'
          · exact h'
          · exact mem_componentSet_of_adj h' haW hba
        · rcases h.2 with h' | h'
          · exact mem_componentSet_of_adj h' haW hba
          · exact h'
      · intro h
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hp.1, Or.inl h⟩
        · exact ⟨hp.1, Or.inr h⟩
    rw [tsum_eq_single ((inducedGraph T W).connectedComponentMk ⟨a, haW⟩)]
    · exact indicator_of_mem (show p ∈ {p : T.V × T.V | _} from
        (hmem _).2 (mem_componentSet_iff.2 ⟨haW, rfl⟩)) _
    · intro C hC
      refine indicator_of_notMem (fun h => hC ?_) _
      exact (mem_componentSet_iff.1 ((hmem C).1 h)).2.symm
  · rw [indicator_of_notMem (show p ∉ {p : T.V × T.V | touchingEdge T W p.1 p.2} from hp)]
    refine ENNReal.tsum_eq_zero.2 fun C => indicator_of_notMem (fun h => hp ?_) _
    exact touchingEdge_mono (componentSet_subset C) h

/-- `𝓔_W = ∑_L 𝓔_L`, over the components `L` of `W` (Lemma 4.D(c)). -/
theorem cellEnergy_eq_tsum_components (hfin : GraphLocallyFinite T) (b : T.V → ℝ≥0) (f : T.V → ℝ) :
    cellEnergy T hfin b W f =
      ∑' C : (inducedGraph T W).ConnectedComponent, cellEnergy T hfin b (componentSet C) f := by
  simp only [cellEnergy, killedEnergy, dirichletEnergy_touchingCellGraph, edgeEnergy, killingEnergy, compl_compl]
  rw [ENNReal.tsum_add]
  congr 1
  · simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_comm]
    simp_rw [tsum_indicator_touching_componentSet]
  · rw [ENNReal.tsum_comm]
    simp_rw [tsum_indicator_componentSet]

theorem edgeVolumeSum_eq_tsum_components :
    edgeVolumeSum T W =
      ∑' C : (inducedGraph T W).ConnectedComponent, edgeVolumeSum T (componentSet C) := by
  simp only [edgeVolumeSum, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_comm]
  simp_rw [tsum_indicator_touching_componentSet]

theorem tsum_subtype_eq_tsum_components (t : T.V → ℝ≥0∞) :
    ∑' v : W, t v =
      ∑' C : (inducedGraph T W).ConnectedComponent, ∑' v : componentSet C, t v := by
  simp only [tsum_subtype]
  rw [ENNReal.tsum_comm]
  simp_rw [tsum_indicator_componentSet]

end Components

lemma IsEffectiveMeshBound.mono {A' : Set T.V} (h : IsEffectiveMeshBound T A e) (hA : A' ⊆ A) :
    IsEffectiveMeshBound T A' e :=
  ⟨h.nonneg, fun v hv => h.dist_le v (hA hv), fun v hv => h.facet_dist_le v (hA hv)⟩

namespace EnergyHypotheses

variable (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂) (hfin : GraphLocallyFinite T)
include H

/-- `μ(P_A) = ∑_{v ∈ A} μ(P_v)`, Lemma 4.A(f), in `ℝ≥0∞`. -/
lemma measure_iUnion_eq_tsum (hA : A ⊆ cellsMeeting T U) :
    μ (⋃ v : A, (T.cell v).carrier) = ∑' v : A, μ (T.cell v).carrier := by
  obtain ⟨δ, C, hμ⟩ := H.decay_μ
  have h := measure_iUnion_cell_inter (T := T) hμ H.one_le H.setup.isOpen.measurableSet A
  have hset : ∀ v : A, (T.cell v).carrier ∩ D = (T.cell v).carrier := fun v =>
    inter_eq_left.mpr (H.cell_subset_D hA v.2)
  simpa only [hset] using h

/-- **Paper Cor 4.G; blueprint W3 Cor 4.G, first inequality**: for arbitrary `W ⊆ V[U]` and a discrete solution `u` on `W`
with `u = u_C` on `∂W`,
`𝓔_W(u - u_C) ≤ M_δ² 𝔢^{2α} ∑_{e ∈ Ē[W]} ‖e‖ Vol_{d-1}(H_e) + M_g² 𝔢² μ(P_W)`. -/
theorem cellEnergy_sub_le (hA : A ⊆ cellsMeeting T U) (he : IsEffectiveMeshBound T A e) {uD : T.V → ℝ}
    (hD : IsDiscreteSolution T hfin (cellKilling T μ) A (cellSource T ν₁ ν₂) uD)
    (hbd : ∀ v ∈ T.vertexBoundary A, uD v = uC (T.pos v)) :
    cellEnergy T hfin (cellKilling T μ) A (uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal ((Md * e ^ α) ^ 2) * edgeVolumeSum T A +
        ENNReal.ofReal ((Mg * e) ^ 2) * μ (⋃ v : A, (T.cell v).carrier) := by
  rw [cellEnergy_eq_tsum_components hfin, edgeVolumeSum_eq_tsum_components, H.measure_iUnion_eq_tsum hA,
    tsum_subtype_eq_tsum_components fun v => μ (T.cell v).carrier, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun C => ?_
  have hLA := componentSet_subset C
  have hLU := hLA.trans hA
  have h := H.cellEnergy_sub_le_of_connected hfin hLU (connected_componentSet C) (he.mono hLA) (hD.mono hLA)
    fun v hv => hbd v (vertexBoundary_componentSet_subset C hv)
  rwa [H.measure_iUnion_eq_tsum hLU] at h

/-- The second inequality of (4.9): (4.A1). -/
theorem energyBound_le (A : Set T.V) (K L : ℝ≥0∞) :
    K * edgeVolumeSum T A + L * μ (⋃ v : A, (T.cell v).carrier) ≤
      K * (d * volume (starRegion T A)) + L * μ (⋃ v : A, (T.cell v).carrier) := by
  gcongr
  exact edgeVolumeSum_le H.one_le A

/-- **Paper Prop 4.2; blueprint W3 Prop 4.2, (4.9), the paper's (4.24)** (finite tilings, ruling W6): for finite
`A ⊆ V[U]` and `u_D` solving (4.23), the energy of the error is bounded, with `e ≥ 𝔢(A)`. No connectedness is needed. -/
theorem cellEnergy_sub_le_of_finite (hA : A ⊆ cellsMeeting T U) (hAf : A.Finite)
    (he : IsEffectiveMeshBound T A e) {uD : T.V → ℝ}
    (hsys : ∀ v ∈ A, -discreteLaplacian T uD v + cellMass T μ v * uD v = cellMass T ν₁ v - cellMass T ν₂ v)
    (hbd : ∀ v ∈ T.vertexBoundary A, uD v = uC (T.pos v)) :
    cellEnergy T hfin (cellKilling T μ) A (uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal ((Md * e ^ α) ^ 2) * edgeVolumeSum T A +
        ENNReal.ofReal ((Mg * e) ^ 2) * μ (⋃ v : A, (T.cell v).carrier) :=
  H.cellEnergy_sub_le hfin hA he (isDiscreteSolution_of_finite hAf hsys) hbd

end EnergyHypotheses

namespace EnergyHypotheses

variable (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ 0 0) (hfin : GraphLocallyFinite T)
include H

/-- **Paper Prop 4.1; blueprint W3 Prop 4.1, (4.9)** (infinite tilings, ruling W6): for `ν ≡ 0`, `A ⊆ V[U]` and `u_D`
minimising (4.8) among the functions with `u = u_C` on `∂A`, the energy of the error is bounded, with `e ≥ 𝔢(A)`. No
connectedness is needed. -/
theorem cellEnergy_sub_le_of_minimizer (hA : A ⊆ cellsMeeting T U) (he : IsEffectiveMeshBound T A e)
    {uD : T.V → ℝ}
    (hmin : IsCellMinimizer T hfin (cellKilling T μ) A (fun v => uC (T.pos v)) uD) :
    cellEnergy T hfin (cellKilling T μ) A (uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal ((Md * e ^ α) ^ 2) * edgeVolumeSum T A +
        ENNReal.ofReal ((Mg * e) ^ 2) * μ (⋃ v : A, (T.cell v).carrier) := by
  have hacc := (H.mesh.cellsAccessible H.setup H.subset).mono hA
  have hbdd : ∃ M, ∀ v ∈ T.vertexBoundary A, |uC (T.pos v)| ≤ M := ⟨Mu, fun v hv =>
    H.regular.abs_le _ (H.mesh.pos_mem (closedVertexSet_mono hA (Or.inr hv)))⟩
  have hsol := hmin.isDiscreteSolution hacc hbdd
  have hzero : cellSource T (0 : Measure (Euc d)) 0 = 0 := by
    funext v
    simp [cellSource, cellMass]
  rw [← hzero] at hsol
  exact H.cellEnergy_sub_le hfin hA he hsol hmin.boundary

end EnergyHypotheses

/-- The zero measure satisfies the decay condition. -/
lemma DecayCondition.zero_measure {δ C : ℝ} (h : DecayCondition D μ δ C) : DecayCondition D 0 δ C :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ _ _ _ => by simp⟩

end ParameterizedWalk
