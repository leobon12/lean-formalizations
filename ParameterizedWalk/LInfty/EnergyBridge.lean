import ParameterizedWalk.LInfty.EnergyConvergence
import ParameterizedWalk.Frozen.StandingDomains

/-!
# Paper §4: the remaining forms; bridges to the frozen statements (blueprint W3 (4.1a), (4.A1), Lemmas 4.C, 4.F)

* `isEffectiveMeshBound_iff`, `IsEffectiveMeshBound.of_closed`, `.of_starCell`, `MeshCondition.isEffectiveMeshBound`,
  `IsEffectiveMeshBound.norm_sub_le`: (4.1), (4.1a);
* `le_sum_norm_mul_facetVolume`: (4.A1), second relation;
* `EnergyHypotheses.abs_edgeDiv_fluxField_le`: Lemma 4.C, last bound;
* `EnergyHypotheses.cellForm_sub_tsum_eq`: Lemma 4.F, (4.F1), for `u_C`;
* `exists_energyHypotheses`: all hypotheses of §4, with constants that do not depend on the tiling;
* `discreteEnergy_eq_cellEnergy`, `isDiscreteEnergyMinimizer_iff_isCellMinimizer`,
  `EnergyHypotheses.discreteEnergy_sub_le_of_solvesDiscretePDE`,
  `EnergyHypotheses.discreteEnergy_sub_le_of_isDiscreteEnergyMinimizer`: Props 4.2, 4.1 for the frozen (1.19), (1.21).
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {A : Set T.V} {e : ℝ}

/-! ### The effective mesh -/

/-- `IsEffectiveMeshBound T A e` says exactly that `𝔢(A) ≤ e` (4.1). -/
theorem isEffectiveMeshBound_iff (he : 0 ≤ e) :
    IsEffectiveMeshBound T A e ↔ effectiveMesh T A ≤ ENNReal.ofReal e := by
  have hdist : ∀ x y : Euc d, edist x y ≤ ENNReal.ofReal e ↔ dist x y ≤ e := fun x y => by
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff he]
  simp only [effectiveMesh, iSup_le_iff, max_le_iff, Metric.ediam_le_iff, hdist]
  constructor
  · exact fun h v hv => ⟨h.dist_le v hv, fun w hw y hy => h.facet_dist_le v hv w hw y hy⟩
  · exact fun h => ⟨he, fun v hv => (h v hv).1, fun v hv w hw y hy => (h v hv).2 w hw y hy⟩

/-- (4.1a): `𝔢(A) ≤ sup_{B₁A} diam P_v`. -/
theorem IsEffectiveMeshBound.of_closed (he : 0 ≤ e)
    (h : ∀ v ∈ T.closedVertexSet A, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ e) :
    IsEffectiveMeshBound T A e := by
  refine ⟨he, fun v hv => h v (Or.inl hv), fun v hv w hw y hy => ?_⟩
  exact h w (mem_closedVertexSet_right (⟨hw, Or.inl hv⟩ : touchingEdge T A v w)) y hy.2 _
    (MeshCondition.pos_mem_cell T w)

/-- (4.1a): `𝔢(A) ≤ sup_A diam Q_v`. -/
theorem IsEffectiveMeshBound.of_starCell (he : 0 ≤ e)
    (h : ∀ v ∈ A, ∀ x ∈ starCell T v, ∀ y ∈ starCell T v, dist x y ≤ e) :
    IsEffectiveMeshBound T A e := by
  refine ⟨he, fun v hv x hx y hy => h v hv x (Or.inl hx) y (Or.inl hy), fun v hv w hw y hy => ?_⟩
  have hmem : ∀ z ∈ T.toTilingData.cellPyramid w v, z ∈ starCell T v := fun z hz =>
    Or.inr (mem_biUnion (show w ∈ T.neighbors v from hw) (Or.inr hz))
  have hsub : insert (T.pos w) (T.facet w v) ⊆ T.toTilingData.cellPyramid w v := subset_convexHull ℝ _
  have hy' : y ∈ T.facet w v := (show T.facet v w = T.facet w v from T.toTilingData.facet_symm v w) ▸ hy
  exact h v hv y (hmem y (hsub (Or.inr hy'))) _ (hmem _ (hsub (Or.inl rfl)))

/-- (4.1a): `‖e‖ ≤ 2 𝔢(A)` for `e ∈ Ē[A]`. -/
theorem IsEffectiveMeshBound.norm_sub_le (h : IsEffectiveMeshBound T A e) {x y : T.V}
    (hxy : touchingEdge T A x y) : ‖T.pos y - T.pos x‖ ≤ 2 * e := by
  have hmain : ∀ {a b : T.V}, a ∈ A → T.adj a b → dist (T.pos a) (T.pos b) ≤ 2 * e := by
    intro a b ha hab
    obtain ⟨z, hza, hzb⟩ := hab.2.1
    have h1 := h.dist_le a ha _ (MeshCondition.pos_mem_cell T a) z hza
    have h2 := h.facet_dist_le a ha b hab z ⟨hza, hzb⟩
    linarith [dist_triangle (T.pos a) z (T.pos b)]
  rcases hxy.2 with hx | hy
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact hmain hx hxy.1
  · rw [← dist_eq_norm]
    exact hmain hy (T.adj_symm hxy.1)

/-- Under (M), `ε` bounds the effective mesh of every `A ⊆ V[U]`. -/
theorem MeshCondition.isEffectiveMeshBound {U V : Set (Euc d)} {ε : ℝ} (hM : MeshCondition T U V ε) (hε : 0 ≤ ε)
    (hA : A ⊆ cellsMeeting T U) : IsEffectiveMeshBound T A ε :=
  IsEffectiveMeshBound.of_closed hε fun v hv => hM.dist_le v (closedVertexSet_mono hA hv)

/-! ### (4.A1), second relation -/

/-- (4.A1): `d Vol_d(P_v) ≤ ∑_{w ∼ v} ‖v - w‖ Vol_{d-1}(H_{v,w})`, for `P_v` essentially covered. -/
theorem le_sum_norm_mul_facetVolume (hd : 1 ≤ d) {v : T.V} (hv : EssentiallyCovered T v)
    (hfin : (T.neighbors v).Finite) :
    d * volume (T.cell v).carrier ≤ ∑ w ∈ T.neighborFinset v hfin,
      ENNReal.ofReal ‖T.pos w - T.pos v‖ * T.facetVolume v w := by
  rw [← sum_volume_cellPyramid_eq hd hv hfin, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [ofReal_norm_mul_facetVolume hd ((T.mem_neighborFinset hfin).mp hw),
    T.toTilingData.dualVolume_eq_volume]
  gcongr
  exact subset_union_left

/-! ### Lemma 4.C, last bound, and Lemma 4.F for `u_C` -/

variable {U V D : Set (Euc d)} {ε : ℝ} {uC : Euc d → ℝ} {Mu Mg Md α : ℝ} {μ ν₁ ν₂ : Measure (Euc d)}

namespace EnergyHypotheses

variable (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂) (hfin : GraphLocallyFinite T)
include H

include hfin in
/-- (4.13/4.26): `div θ(v) = ∫_{P_v} u_C dμ - ν(P_v)` and `|div θ(v)| ≤ M_u μ(P_v) + |ν|(P_v)`, for `v ∈ V[U]`; here
`|ν| ≤ ν₁ + ν₂`. -/
theorem abs_edgeDiv_fluxField_le {v : T.V} (hv : v ∈ cellsMeeting T U) :
    edgeDiv T (fluxField T uC) v = ∫ x in (T.cell v).carrier, uC x ∂μ - cellSource T ν₁ ν₂ v ∧
    |edgeDiv T (fluxField T uC) v| ≤ Mu * cellMass T μ v + (cellMass T ν₁ v + cellMass T ν₂ v) := by
  obtain ⟨δ₀, C₀, hμ⟩ := H.decay_μ
  obtain ⟨δ₁, C₁, hν₁⟩ := H.decay_ν₁
  obtain ⟨δ₂, C₂, hν₂⟩ := H.decay_ν₂
  have hcell := H.mesh.cell_subset (Or.inl hv)
  have hdiv := edgeDiv_fluxField H.setup hfin H.contDiffOn H.weak hμ hν₁ hν₂ (hcell.trans H.subset)
  refine ⟨hdiv, ?_⟩
  have hI := (abs_setIntegral_sub_le H.regular hcell
    (measure_lt_top_of_subset hμ H.setup.isBounded (hcell.trans H.subset)) H.Mg_nonneg
    (e := ε) (fun y hy => H.mesh.dist_le v (Or.inl hv) y hy _ (MeshCondition.pos_mem_cell T v))).1
  have h1 : 0 ≤ cellMass T ν₁ v := ENNReal.toReal_nonneg
  have h2 : 0 ≤ cellMass T ν₂ v := ENNReal.toReal_nonneg
  rw [hdiv]
  have h3 := abs_le.1 hI
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2]

/-- **Paper (4.14), (4.27); blueprint W3 Lemma 4.F, (4.F1)**: for `A ⊆ V[U]` connected and `ψ ∈ ℋ₀(A)`,
`𝓔_A(u_C, ψ) - ∑_A ν(P_v) ψ(v) = -∑_e θ̃(e) ∇ψ(e) - ∑_A ψ(v) ∫_{P_v} (u_C(y) - u_C(v)) dμ(y)`. -/
theorem cellForm_sub_tsum_eq (hA : A ⊆ cellsMeeting T U) (hconn : (inducedGraph T A).Connected)
    (he : IsEffectiveMeshBound T A e) {ψ : T.V → ℝ} (hψ : IsCellTest T hfin (cellKilling T μ) A ψ) :
    cellForm T hfin (cellKilling T μ) A (fun v => uC (T.pos v)) ψ - ∑' v : A, cellSource T ν₁ ν₂ v * ψ v =
      -(∑' p, pairingTerm T A (fun x y => fluxField T uC x y - gradField T (fun v => uC (T.pos v)) x y) ψ p) / 2 -
        ∑' v : A, ψ v * ∫ y in (T.cell v).carrier, (uC y - uC (T.pos v)) ∂μ := by
  obtain ⟨δ₀, C₀, hμ⟩ := H.decay_μ
  obtain ⟨δ₁, C₁, hν₁⟩ := H.decay_ν₁
  obtain ⟨δ₂, C₂, hν₂⟩ := H.decay_ν₂
  have hcellD : ∀ v ∈ A, (T.cell v).carrier ⊆ D := fun v hv => H.cell_subset_D hA hv
  have hcellV : ∀ v ∈ A, (T.cell v).carrier ⊆ V := fun v hv => H.mesh.cell_subset (Or.inl (hA hv))
  have hK0 : 0 ≤ Md * e ^ α := mul_nonneg H.Md_nonneg (Real.rpow_nonneg he.nonneg _)
  have hsm₀ := summable_cellMass_of_decay hμ H.one_le H.setup.isOpen H.setup.isBounded hcellD
  have hsm₁ := summable_cellMass_of_decay hν₁ H.one_le H.setup.isOpen H.setup.isBounded hcellD
  have hsm₂ := summable_cellMass_of_decay hν₂ H.one_le H.setup.isOpen H.setup.isBounded hcellD
  have hfinite := fun v (hv : v ∈ A) => measure_lt_top_of_subset hμ H.setup.isBounded (hcellD v hv)
  have hIbound := fun v (hv : v ∈ A) => abs_setIntegral_sub_le H.regular (hcellV v hv) (hfinite v hv) H.Mg_nonneg
    (e := e) (fun y hy => he.dist_le v hv y hy _ (MeshCondition.pos_mem_cell T v))
  have hmain := ParameterizedWalk.cellForm_sub_tsum_eq (hfin := hfin) (b := cellKilling T μ) (A := A)
    H.setup.two_le H.setup.bounded H.setup.covers.2 hconn (u := fun v => uC (T.pos v)) (ψ := ψ)
    (I := fun v => ∫ x in (T.cell v).carrier, uC x ∂μ) (f := cellSource T ν₁ ν₂) (θ := fluxField T uC)
    (H.cellEnergy_lt_top hfin hA) (fun v w _ => fluxField_anti uC v w) (κ := Mg) (K := Md * e ^ α) H.Mg_nonneg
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
    hψ (fun v hv => edgeDiv_fluxField H.setup hfin H.contDiffOn H.weak hμ hν₁ hν₂ (hcellD v hv))
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => (hIbound v v.2).1) (hsm₀.mul_left Mu))
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => by
      have h1 : 0 ≤ cellMass T ν₁ v := ENNReal.toReal_nonneg
      have h2 : 0 ≤ cellMass T ν₂ v := ENNReal.toReal_nonneg
      rw [cellSource, abs_le]
      constructor <;> linarith) (hsm₁.add hsm₂))
  have hlast : ∑' v : A, ψ v * ((∫ x in (T.cell v).carrier, uC x ∂μ) - cellKilling T μ v * uC (T.pos v)) =
      ∑' v : A, ψ v * ∫ y in (T.cell v).carrier, (uC y - uC (T.pos v)) ∂μ := by
    refine tsum_congr fun v => ?_
    have hPm := (T.cell (v : T.V)).compact.measurableSet
    have : IsFiniteMeasure (μ.restrict (T.cell (v : T.V)).carrier) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfinite v v.2⟩
    have hint : Integrable uC (μ.restrict (T.cell (v : T.V)).carrier) :=
      Integrable.of_bound ((H.regular.continuousOn.mono (hcellV v v.2)).aestronglyMeasurable hPm) Mu
        (ae_restrict_of_forall_mem hPm fun x hx => H.regular.abs_le x (hcellV v v.2 hx))
    rw [integral_sub hint (integrable_const _), setIntegral_const, smul_eq_mul]
    rfl
  rw [hmain, hlast]

end EnergyHypotheses

/-! ### Lemma 4.A(a), (b), first parts; the setup from Setup 1.4 -/

/-- **Lemma 4.A(a)**: `Q_v ⊆ V` for `v ∈ V[U]`, hence `Û = Q_{V[U]} ⊆ V`. -/
theorem MeshCondition.starCell_subset (hM : MeshCondition T U V ε) {v : T.V} (hv : v ∈ cellsMeeting T U) :
    starCell T v ⊆ V := by
  refine (ParameterizedWalk.starCell_subset T v).trans (union_subset (hM.cell_subset (Or.inl hv)) ?_)
  exact iUnion₂_subset fun w hw => hM.cell_subset (mem_closed_of_adj hv hw)

theorem MeshCondition.starRegion_subset (hM : MeshCondition T U V ε) : starRegion T (cellsMeeting T U) ⊆ V :=
  iUnion₂_subset fun _ hv => hM.starCell_subset hv

/-- **Lemma 4.A(b)**, first part: `|u(x) - u(v)| ≤ max(M_g, 2 M_u/ρ) ‖x - v‖` for `v ∈ V[U]`, `x ∈ V`, where `ρ > 0` and the
closed `(ε + ρ)`-neighbourhood of `U` lies in `V` (with `ρ = ½ d(∂U, ∂V)` in the blueprint). -/
theorem MeshCondition.abs_sub_le {u : Euc d → ℝ} (hM : MeshCondition T U V ε) (hu : RegularOn u V Mu Mg Md α)
    {ρ : ℝ} (hρ : 0 < ρ) (hρV : Metric.cthickening (ε + ρ) U ⊆ V) (hMu : 0 ≤ Mu) {v : T.V}
    (hv : v ∈ cellsMeeting T U) {x : Euc d} (hx : x ∈ V) :
    |u x - u (T.pos v)| ≤ max Mg (2 * Mu / ρ) * ‖x - T.pos v‖ := by
  have hvV := hM.pos_mem (Or.inl hv)
  by_cases hclose : ‖x - T.pos v‖ ≤ ρ
  · obtain ⟨z, hz, hzU⟩ := hM.exists_mem_dist_le hv (MeshCondition.pos_mem_cell T v)
    have hseg : segment ℝ (T.pos v) x ⊆ V := by
      intro c hc
      have h1 : dist c (T.pos v) ≤ ρ := by
        have hball : segment ℝ (T.pos v) x ⊆ Metric.closedBall (T.pos v) ρ :=
          (convex_closedBall _ ρ).segment_subset (Metric.mem_closedBall_self hρ.le)
            (by rwa [Metric.mem_closedBall, dist_eq_norm])
        exact hball hc
      refine hρV (Metric.mem_cthickening_of_dist_le c z _ U hz ?_)
      linarith [dist_triangle c (T.pos v) z]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (C := Mg)
      (fun c hc => hu.differentiableAt c (hseg hc)) (fun c hc => hu.norm_fderiv_le c (hseg hc))
      (convex_segment (T.pos v) x) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hlt : ρ < ‖x - T.pos v‖ := not_le.mp hclose
    have h1 : |u x - u (T.pos v)| ≤ 2 * Mu := by
      calc |u x - u (T.pos v)| ≤ |u x| + |u (T.pos v)| := abs_sub _ _
        _ ≤ Mu + Mu := add_le_add (hu.abs_le x hx) (hu.abs_le _ hvV)
        _ = 2 * Mu := (two_mul _).symm
    have h2 : 2 * Mu ≤ (2 * Mu / ρ) * ‖x - T.pos v‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- Setup (S) holds for each tiling of a sequence as in Setup 1.4. -/
theorem IsTilingSequenceFor.energySetup {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d)
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (n : ℕ) : EnergySetup (G n) D :=
  ⟨hd, hD, hDb, hG.domain_eq n, hG.covers n, hG.bounded n⟩

/-! ### All hypotheses at once -/

/-- The hypotheses of §4 for every tiling of small mesh, with constants that do not depend on the tiling: the set `V` of
(S), and the constants (4.4). -/
theorem exists_energyHypotheses (hU : Bornology.IsBounded U) (hD : IsOpen D) (hUD : closure U ⊆ D) {α : ℝ≥0} (hu : IsC1HolderOn uC D α)
    (hw : IsWeakSolution D μ ν₁ ν₂ uC) {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ} (hμ : DecayCondition D μ δ₀ C₀)
    (hν₁ : DecayCondition D ν₁ δ₁ C₁) (hν₂ : DecayCondition D ν₂ δ₂ C₂) :
    ∃ (V : Set (Euc d)) (s Mu Mg Md : ℝ), 0 < s ∧ ∀ (T : OrthogonalTiling d) (ε : ℝ), EnergySetup T D →
      (∀ v ∈ closedCellsMeeting T U, ∀ x ∈ (T.cell v).carrier, ∀ y ∈ (T.cell v).carrier, dist x y ≤ ε) →
      2 * ε < s → EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂ := by
  obtain ⟨V, s, hs, -, hVc, hVD, hth⟩ := exists_open_thickening hU.isCompact_closure hD hUD
  obtain ⟨Mu, Mg, Md, hMu, hMg, hMd, hreg⟩ := IsC1HolderOn.exists_regularOn hu hD hVc hVD
  refine ⟨V, s, Mu, Mg, Md, hs, fun T ε hS hdist hε => ?_⟩
  exact { setup := hS
          mesh := ⟨hdist, hth ε hε⟩
          subset := subset_closure.trans hVD
          contDiffOn := hu.1
          regular := hreg
          alpha_nonneg := α.coe_nonneg
          Mu_nonneg := hMu
          Mg_nonneg := hMg
          Md_nonneg := hMd
          weak := hw
          decay_μ := ⟨_, _, hμ⟩
          decay_ν₁ := ⟨_, _, hν₁⟩
          decay_ν₂ := ⟨_, _, hν₂⟩ }

/-! ### The frozen discrete problems -/

/-- The frozen energy (1.21) is `𝓔_{V[U]}`. -/
theorem discreteEnergy_eq_cellEnergy (hfin : GraphLocallyFinite T)
    (hμ : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤) (f : T.V → ℝ) :
    discreteEnergy T U μ f = cellEnergy T hfin (cellKilling T μ) (cellsMeeting T U) f := by
  rw [cellEnergy, killedEnergy, dirichletEnergy_touchingCellGraph, discreteEnergy, killingEnergy, compl_compl]
  congr 1
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ cellsMeeting T U
  · rw [indicator_of_mem hv, indicator_of_mem hv,
      show ((cellKilling T μ v : ℝ≥0) : ℝ) = (μ (T.cell v).carrier).toReal from rfl,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hμ v hv)]
  · rw [indicator_of_notMem hv, indicator_of_notMem hv]

/-- The frozen minimiser (1.21) is the minimiser of `𝓔_{V[U]}` with data `u_C`. -/
theorem isDiscreteEnergyMinimizer_iff_isCellMinimizer (hfin : GraphLocallyFinite T)
    (hμ : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤) {u : T.V → ℝ} :
    IsDiscreteEnergyMinimizer T U μ uC u ↔
      IsCellMinimizer T hfin (cellKilling T μ) (cellsMeeting T U) (fun v => uC (T.pos v)) u := by
  simp only [IsDiscreteEnergyMinimizer, discreteEnergy_eq_cellEnergy hfin hμ]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.boundary, h.lt_top, h.le⟩⟩

namespace EnergyHypotheses

/-- **Prop 4.2 for the frozen (1.19)** with `A = V[U]` finite (Theorem 1.13 uses it): the mesh of (M) serves as `e`. -/
theorem discreteEnergy_sub_le_of_solvesDiscretePDE
    (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂) (hfin : GraphLocallyFinite T) (hε : 0 ≤ ε)
    (hAf : (cellsMeeting T U).Finite) {uD : T.V → ℝ} (hsol : SolvesDiscretePDE T U μ ν₁ ν₂ uC uD) :
    discreteEnergy T U μ (uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal ((Md * ε ^ α) ^ 2) * (d * volume (starRegion T (cellsMeeting T U))) +
        ENNReal.ofReal ((Mg * ε) ^ 2) * μ (⋃ v : cellsMeeting T U, (T.cell v).carrier) := by
  obtain ⟨δ₀, C₀, hμ⟩ := H.decay_μ
  rw [discreteEnergy_eq_cellEnergy hfin fun v hv => (measure_lt_top_of_subset hμ H.setup.isBounded
    (H.cell_subset_D Subset.rfl hv)).ne]
  exact (H.cellEnergy_sub_le_of_finite hfin Subset.rfl hAf (H.mesh.isEffectiveMeshBound hε Subset.rfl)
    hsol.1 hsol.2).trans (H.energyBound_le _ _ _)

/-- **Prop 4.1 for the frozen (1.21)** with `A = V[U]` (Theorem 1.14 uses it): the mesh of (M) serves as `e`. -/
theorem discreteEnergy_sub_le_of_isDiscreteEnergyMinimizer
    (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ 0 0) (hfin : GraphLocallyFinite T) (hε : 0 ≤ ε)
    {uD : T.V → ℝ} (hmin : IsDiscreteEnergyMinimizer T U μ uC uD) :
    discreteEnergy T U μ (uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal ((Md * ε ^ α) ^ 2) * (d * volume (starRegion T (cellsMeeting T U))) +
        ENNReal.ofReal ((Mg * ε) ^ 2) * μ (⋃ v : cellsMeeting T U, (T.cell v).carrier) := by
  obtain ⟨δ₀, C₀, hμ⟩ := H.decay_μ
  have hfinite : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤ := fun v hv =>
    (measure_lt_top_of_subset hμ H.setup.isBounded (H.cell_subset_D Subset.rfl hv)).ne
  rw [discreteEnergy_eq_cellEnergy hfin hfinite]
  exact (H.cellEnergy_sub_le_of_minimizer hfin Subset.rfl (H.mesh.isEffectiveMeshBound hε Subset.rfl)
    ((isDiscreteEnergyMinimizer_iff_isCellMinimizer hfin hfinite).1 hmin)).trans (H.energyBound_le _ _ _)

end EnergyHypotheses

end ParameterizedWalk
