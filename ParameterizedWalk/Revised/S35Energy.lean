import ParameterizedWalk.Revised.S35Geometry
import ParameterizedWalk.Revised.PDEProblems

/-!
# §4 of the revised paper: the constants (4.4), the printed energy (4.8) and the library's `EnergyHypotheses`

Packet PW2-S35. Revised paper (7 Dec 2026), §4 "Convergence of the Energy", PDF pp. 25–30.

* `supAbs u V = sup_{y ∈ V} |u(y)|`, `supNormGrad u V = sup_{y ∈ V} ‖∇u(y)‖`,
  `holderSeminorm u V a = [∇u]_{C^{0,a}(V)} = sup_{x ≠ y ∈ V} ‖∇u(x) - ∇u(y)‖ / |x - y|^a`: the constants (4.4)
  (`∇u = gradient u`); `regularOn_of_isC1HolderOn`: they are finite and satisfy the library's `RegularOn`;
* `printedEnergy T μ A u = ∑_{e ∈ Ē[A]} a(e) |∇u(e)|² + ∑_{v ∈ A} μ(P_v) u(v)²` (4.8), in `ℝ≥0∞`;
  `printedEnergy_eq_cellEnergy`: it is the library's `cellEnergy` with killing `μ(P_·)`;
* `meshClosed T A = sup_{v ∈ B₁A} diam(P_v)` (4.1), `meshStar T A = sup_{v ∈ A} diam(Q_v)` (Remark 4.3);
* `isWeakSolution_mono`: the weak equation restricts to open subsets;
* `Setting4.energyHypotheses`: the library's `EnergyHypotheses` for `withDomain T V _`, with `D := V`, the mesh
  `meshReal T U` and the constants (4.4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## The constants (4.4) -/

section Constants

variable (u : Euc d → ℝ) (V : Set (Euc d))

/-- `M_{u_C} = sup_{y ∈ V} |u_C(y)|` (4.4). -/
noncomputable def supAbs : ℝ := ⨆ y : V, |u y|

/-- `M_{∇u_C} = sup_{y ∈ V} ‖∇u_C(y)‖` (4.4). -/
noncomputable def supNormGrad : ℝ := ⨆ y : V, ‖gradient u y‖

/-- `M_δ̄ = [∇u_C]_{C^{0,a}(V)} = sup_{x, y ∈ V, x ≠ y} ‖∇u_C(x) - ∇u_C(y)‖ / |x - y|^a` (4.4), with `a = 1 - δ̄`. -/
noncomputable def holderSeminorm (a : ℝ) : ℝ :=
  ⨆ p : {p : V × V // (p.1 : Euc d) ≠ p.2}, ‖gradient u p.1.1 - gradient u p.1.2‖ / dist (p.1.1 : Euc d) p.1.2 ^ a

variable {u V}

lemma norm_gradient_eq (x : Euc d) : ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

lemma norm_gradient_sub_eq (x y : Euc d) : ‖gradient u x - gradient u y‖ = ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

lemma supAbs_nonneg (hV : V.Nonempty) : 0 ≤ supAbs u V := by
  obtain ⟨y, hy⟩ := hV
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  exact Real.iSup_nonneg fun _ => abs_nonneg _

lemma supNormGrad_nonneg : 0 ≤ supNormGrad u V := Real.iSup_nonneg fun _ => norm_nonneg _

lemma holderSeminorm_nonneg (a : ℝ) : 0 ≤ holderSeminorm u V a :=
  Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)

/-- **The constants (4.4) are finite and give the library's `RegularOn`**, for `u ∈ C^{1,a}_loc(D)`, `V` with compact
closure in the open set `D`, `0 < a`. -/
theorem regularOn_of_isC1HolderOn {D : Set (Euc d)} {a : ℝ} (ha : 0 < a) (hu : IsC1HolderOn u D a.toNNReal)
    (hD : IsOpen D) (hVc : IsCompact (closure V)) (hVD : closure V ⊆ D) :
    RegularOn u V (supAbs u V) (supNormGrad u V) (holderSeminorm u V a) a := by
  obtain ⟨Mu, Mg, Md, -, -, hMd, hR⟩ := IsC1HolderOn.exists_regularOn hu hD hVc hVD
  have hcoe : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal a ha.le
  rw [hcoe] at hR
  have hb1 : BddAbove (range fun y : V => |u y|) := ⟨Mu, by rintro _ ⟨y, rfl⟩; exact hR.abs_le y y.2⟩
  have hb2 : BddAbove (range fun y : V => ‖gradient u y‖) :=
    ⟨Mg, by rintro _ ⟨y, rfl⟩; show ‖gradient u y‖ ≤ Mg; rw [norm_gradient_eq]; exact hR.norm_fderiv_le y y.2⟩
  have hb3 : BddAbove (range fun p : {p : V × V // (p.1 : Euc d) ≠ p.2} =>
      ‖gradient u p.1.1 - gradient u p.1.2‖ / dist (p.1.1 : Euc d) p.1.2 ^ a) := by
    refine ⟨Md, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hpos : 0 < dist (p.1.1 : Euc d) p.1.2 ^ a := Real.rpow_pos_of_pos (dist_pos.2 p.2) _
    rw [div_le_iff₀ hpos, norm_gradient_sub_eq]
    exact hR.holder _ p.1.1.2 _ p.1.2.2
  refine ⟨hR.differentiableAt, hR.continuousOn, hR.continuousOn_fderiv, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy => ?_⟩
  · exact le_ciSup hb1 (⟨x, hx⟩ : V)
  · rw [← norm_gradient_eq]
    exact le_ciSup hb2 (⟨x, hx⟩ : V)
  · by_cases hxy : x = y
    · subst hxy
      rw [sub_self, norm_zero, dist_self, Real.zero_rpow ha.ne', mul_zero]
    · have hpos : 0 < dist x y ^ a := Real.rpow_pos_of_pos (dist_pos.2 hxy) _
      have := le_ciSup hb3 (⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩ : {p : V × V // (p.1 : Euc d) ≠ p.2})
      rw [div_le_iff₀ hpos, norm_gradient_sub_eq] at this
      exact this

end Constants

/-! ## The printed energy (4.8) and the meshes -/

section Energy

variable (T : OrthogonalTiling d)

/-- **The energy (4.8)** `∑_{e ∈ Ē[A]} a(e) |∇u(e)|² + ∑_{v ∈ A} μ(P_v) u(v)²`, in `ℝ≥0∞`. -/
noncomputable def printedEnergy (μ : Measure (Euc d)) (A : Set T.V) (u : T.V → ℝ) : ℝ≥0∞ :=
  dirichletEnergyOn T u (touchingEdges T A) + ∑' v : A, μ (T.cell v).carrier * ENNReal.ofReal (u v ^ 2)

/-- The mesh (4.1) `ε = sup_{v ∈ B₁A} diam(P_v)` (real; `0` for `A = ∅`). -/
noncomputable def meshClosed (A : Set T.V) : ℝ := ⨆ v : T.closedVertexSet A, Metric.diam (T.cell v).carrier

/-- The mesh of Remark 4.3, `sup_{v ∈ A} diam(Q_v)` (real; `0` for `A = ∅`). -/
noncomputable def meshStar (A : Set T.V) : ℝ := ⨆ v : A, Metric.diam (starCell T v)

variable {T}

/-- The printed energy is the library's `cellEnergy`, when the cells of `A` have finite mass. -/
theorem printedEnergy_eq_cellEnergy (hfin : GraphLocallyFinite T) {μ : Measure (Euc d)} {A : Set T.V}
    (hμ : ∀ v ∈ A, μ (T.cell v).carrier ≠ ⊤) (u : T.V → ℝ) :
    printedEnergy T μ A u = cellEnergy T hfin (cellKilling T μ) A u := by
  rw [printedEnergy, cellEnergy, killedEnergy, dirichletEnergy_touchingCellGraph, killingEnergy, compl_compl,
    dirichletEnergyOn_touchingEdges, ← tsum_subtype A]
  congr 1
  refine tsum_congr fun v => ?_
  rw [show ((cellKilling T μ v : ℝ≥0) : ℝ) = (μ (T.cell v).carrier).toReal from rfl,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hμ v v.2)]

/-- The printed energy only reads the values on `B₁A`. -/
lemma printedEnergy_congr {μ : Measure (Euc d)} {A : Set T.V} {f g : T.V → ℝ} (h : EqOn f g (T.closedVertexSet A)) :
    printedEnergy T μ A f = printedEnergy T μ A g := by
  rw [printedEnergy, printedEnergy, dirichletEnergyOn_touchingEdges_congr h]
  congr 1
  exact tsum_congr fun v => by rw [h (Or.inl v.2)]

lemma meshClosed_nonneg (A : Set T.V) : 0 ≤ meshClosed T A := Real.iSup_nonneg fun _ => Metric.diam_nonneg

lemma meshStar_nonneg (A : Set T.V) : 0 ≤ meshStar T A := Real.iSup_nonneg fun _ => Metric.diam_nonneg

/-- (4.1): `ε = sup_{B₁A} diam(P_v)` bounds the effective mesh of `A` (bounded tiling). -/
lemma isEffectiveMeshBound_meshClosed (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (A : Set T.V) :
    IsEffectiveMeshBound T A (meshClosed T A) := by
  have hbdd : BddAbove (range fun v : T.closedVertexSet A => Metric.diam (T.cell v).carrier) :=
    ⟨Metric.diam (⋃ v, (T.cell v).carrier), by
      rintro _ ⟨v, rfl⟩
      exact Metric.diam_mono (subset_iUnion (fun v => (T.cell v).carrier) v) hb⟩
  refine IsEffectiveMeshBound.of_closed (meshClosed_nonneg A) fun v hv x hx y hy => ?_
  exact (Metric.dist_le_diam_of_mem (T.cell v).compact.isBounded hx hy).trans
    (le_ciSup hbdd (⟨v, hv⟩ : T.closedVertexSet A))

/-- Remark 4.3: `sup_{v ∈ A} diam(Q_v)` bounds the effective mesh of `A` (bounded tiling). -/
lemma isEffectiveMeshBound_meshStar (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier)) (A : Set T.V) :
    IsEffectiveMeshBound T A (meshStar T A) := by
  have hQ : ∀ v, Bornology.IsBounded (starCell T v) := fun v => Revised.isBounded_starCell hb v
  have hbdd : BddAbove (range fun v : A => Metric.diam (starCell T v)) :=
    ⟨Metric.diam (⋃ v, (T.cell v).carrier), by
      rintro _ ⟨v, rfl⟩
      exact Metric.diam_mono (Revised.starCell_subset_iUnion T v) hb⟩
  refine IsEffectiveMeshBound.of_starCell (meshStar_nonneg A) fun v hv x hx y hy => ?_
  exact (Metric.dist_le_diam_of_mem (hQ v) hx hy).trans (le_ciSup hbdd (⟨v, hv⟩ : A))

end Energy

/-- **A minimizer of the printed energy (4.8) is the library's `IsCellMinimizer`**, when the cells of `A` have finite mass and
the boundary datum has finite energy. -/
theorem isCellMinimizer_of_isMinimizerAmong {T : OrthogonalTiling d} (hfin : GraphLocallyFinite T)
    {μ : Measure (Euc d)} {A : Set T.V} (hfinA : ∀ v ∈ A, μ (T.cell v).carrier ≠ ⊤) {φ : T.V → ℝ}
    (hφ : cellEnergy T hfin (cellKilling T μ) A φ < ⊤) {uD : T.closedVertexSet A → ℝ}
    (hmin : IsMinimizerAmong (fun u => printedEnergy T μ A (extendZero _ u)) {v | (v : T.V) ∈ T.vertexBoundary A}
      (fun v => φ v) uD) :
    IsCellMinimizer T hfin (cellKilling T μ) A φ (extendZero _ uD) := by
  have hP : ∀ f : T.V → ℝ, printedEnergy T μ A f = cellEnergy T hfin (cellKilling T μ) A f :=
    fun f => printedEnergy_eq_cellEnergy hfin hfinA f
  have hb : ∀ v ∈ T.vertexBoundary A, extendZero (T.closedVertexSet A) uD v = φ v := fun v hv => by
    rw [extendZero_of_mem _ (Or.inr hv)]
    exact hmin.1 (show (⟨v, Or.inr hv⟩ : T.closedVertexSet A) ∈
      ({v | (v : T.V) ∈ T.vertexBoundary A} : Set (T.closedVertexSet A)) from hv)
  have hcomp : ∀ f : T.V → ℝ, printedEnergy T μ A (extendZero (T.closedVertexSet A) fun v => f v) =
      printedEnergy T μ A f := fun f =>
    printedEnergy_congr (f := extendZero (T.closedVertexSet A) fun v => f v) (g := f)
      fun v hv => by rw [extendZero_of_mem _ hv]
  have hle : ∀ f : T.V → ℝ, (∀ v ∈ T.vertexBoundary A, f v = φ v) →
      printedEnergy T μ A (extendZero (T.closedVertexSet A) uD) ≤ printedEnergy T μ A f := by
    intro f hf
    have h1 : printedEnergy T μ A (extendZero (T.closedVertexSet A) uD) ≤
        printedEnergy T μ A (extendZero (T.closedVertexSet A) fun v => f v) := hmin.2 (fun v => f v) fun v hv => hf v hv
    exact h1.trans_eq (hcomp f)
  refine ⟨hb, ?_, fun f hf => ?_⟩
  · rw [← hP]
    exact (hle φ fun _ _ => rfl).trans_lt (by rw [hP]; exact hφ)
  · rw [← hP, ← hP]
    exact hle f hf

/-! ## The weak equation on open subsets -/

/-- The weak form of `-Δu + uμ = ν₁ - ν₂` on `D` restricts to every measurable `V ⊆ D` (test functions supported in `V` have
gradients vanishing off `V`). -/
lemma isWeakSolution_mono {D V : Set (Euc d)} {μ ν₁ ν₂ : Measure (Euc d)} {u : Euc d → ℝ}
    (h : IsWeakSolution D μ ν₁ ν₂ u) (hVD : V ⊆ D) (hDm : MeasurableSet D) : IsWeakSolution V μ ν₁ ν₂ u := by
  intro φ hφ hφc hφV
  have h₁ := h φ hφ hφc (hφV.trans hVD)
  have hint : ∫ x in D, ⟪gradient u x, gradient φ x⟫ = ∫ x in V, ⟪gradient u x, gradient φ x⟫ := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hDm.nullMeasurableSet hVD
      (Eventually.of_forall fun x hx => ?_)
    have hxφ : x ∉ tsupport φ := fun hxs => hx.2 (hφV hxs)
    have : gradient φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hxφ, map_zero]
    rw [this, inner_zero_right]
  rw [← hint]
  exact h₁

/-- Decay on `D` gives decay on every `V ⊆ D`. -/
lemma decayCondition_mono {D V : Set (Euc d)} {μ : Measure (Euc d)} {δ C : ℝ} (h : DecayCondition D μ δ C)
    (hVD : V ⊆ D) : DecayCondition V μ δ C :=
  ⟨h.1, h.2.1, h.2.2.1, fun z hz => h.2.2.2 z (hVD hz)⟩

/-! ## The library's hypotheses from the setting of §4 -/

namespace Setting4

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ} (S : Setting4 T U V D δ uC)
include S

lemma one_sub_pos : 0 < 1 - δ := by linarith [S.delta_lt_one]

lemma regularOn : RegularOn uC V (supAbs uC V) (supNormGrad uC V) (holderSeminorm uC V (1 - δ)) (1 - δ) :=
  regularOn_of_isC1HolderOn S.one_sub_pos S.regular S.isOpen_D S.isCompact_closure_V S.closure_V_subset

/-- **The library's `EnergyHypotheses`** for the tiling `withDomain T V _`, with `D := V`, the mesh of (3.1) and the
constants (4.4), from the setting of §4, the weak equation on `D` and the decay of `μ, ν₁, ν₂` on `D`. -/
theorem energyHypotheses {μ ν₁ ν₂ : Measure (Euc d)} (hw : IsWeakSolution D μ ν₁ ν₂ uC)
    (hμ : ∃ δ' C, DecayCondition D μ δ' C) (hν₁ : ∃ δ' C, DecayCondition D ν₁ δ' C)
    (hν₂ : ∃ δ' C, DecayCondition D ν₂ δ' C) :
    EnergyHypotheses (withDomain T V (S.covers.mono S.V_subset_D).1) U V V (meshReal T U) uC (supAbs uC V)
      (supNormGrad uC V) (holderSeminorm uC V (1 - δ)) (1 - δ) μ ν₁ ν₂ := by
  obtain ⟨δ₀, C₀, h₀⟩ := hμ
  obtain ⟨δ₁, C₁, h₁⟩ := hν₁
  obtain ⟨δ₂, C₂, h₂⟩ := hν₂
  exact { setup := S.energySetup
          mesh := ⟨S.meshCondition.dist_le, S.meshCondition.cthickening_subset⟩
          subset := subset_rfl
          contDiffOn := S.regular.1.mono S.V_subset_D
          regular := S.regularOn
          alpha_nonneg := S.one_sub_pos.le
          Mu_nonneg := supAbs_nonneg (S.nonempty_U.mono S.U_subset_V)
          Mg_nonneg := supNormGrad_nonneg
          Md_nonneg := holderSeminorm_nonneg _
          weak := isWeakSolution_mono hw S.V_subset_D S.isOpen_D.measurableSet
          decay_μ := ⟨δ₀, C₀, decayCondition_mono h₀ S.V_subset_D⟩
          decay_ν₁ := ⟨δ₁, C₁, decayCondition_mono h₁ S.V_subset_D⟩
          decay_ν₂ := ⟨δ₂, C₂, decayCondition_mono h₂ S.V_subset_D⟩ }

/-- The cells of `V̄[U]` have finite `μ`-mass, for `μ` with the decay condition on `D`. -/
lemma measure_cell_ne_top {μ : Measure (Euc d)} (hμ : ∃ δ' C, DecayCondition D μ δ' C) {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) : μ (T.cell v).carrier ≠ ⊤ := by
  obtain ⟨δ', C, h⟩ := hμ
  exact (measure_lt_top_of_subset (decayCondition_mono h S.V_subset_D) S.isBounded_V (S.cell_subset_V hv)).ne

omit S in
/-- `R(e) = d M_δ̄² e^{2(1-δ̄)} Vol_d(Q_A) + M_∇² e² μ(P_A)`, the right side of (4.9), (4.24). -/
lemma energyBound_eq {μ : Measure (Euc d)} (A : Set T.V) (e : ℝ) (he : 0 ≤ e) :
    ENNReal.ofReal ((holderSeminorm uC V (1 - δ) * e ^ (1 - δ)) ^ 2) * (d * volume (starRegion T A)) +
        ENNReal.ofReal ((supNormGrad uC V * e) ^ 2) * μ (⋃ v : A, (T.cell v).carrier) =
      ENNReal.ofReal (d * holderSeminorm uC V (1 - δ) ^ 2 * e ^ (2 * (1 - δ))) * volume (starRegion T A) +
        ENNReal.ofReal (supNormGrad uC V ^ 2 * e ^ 2) * μ (cellUnion T A) := by
  have h1 : (holderSeminorm uC V (1 - δ) * e ^ (1 - δ)) ^ 2 = holderSeminorm uC V (1 - δ) ^ 2 * e ^ (2 * (1 - δ)) := by
    rw [mul_pow, ← Real.rpow_natCast (e ^ (1 - δ)), ← Real.rpow_mul he]
    norm_num [mul_comm]
  have h2 : cellUnion T A = ⋃ v : A, (T.cell v).carrier := by rw [cellUnion, biUnion_eq_iUnion]
  rw [h1, h2, mul_pow, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_comm
    (holderSeminorm uC V (1 - δ) ^ 2 * e ^ (2 * (1 - δ))) (d : ℝ), ← mul_assoc]

/-- **Proposition 4.1, with any bound `e` of the effective mesh**: for `ν = 0`, `A ⊆ V[U]` and `u_D : B₁A → ℝ` minimizing
(4.8) among the functions with `u = u_C` on `∂A`, the energy of `u_D - u_C` is at most
`d M_δ̄² e^{2(1-δ̄)} Vol_d(Q_A) + M_∇² e² μ(P_A)`. -/
theorem printedEnergy_sub_le_of_minimizer {μ : Measure (Euc d)} (hμ : ∃ δ' C, DecayCondition D μ δ' C)
    (hw : IsWeakSolution D μ 0 0 uC) {A : Set T.V} (hA : A ⊆ cellsMeeting T U) {e : ℝ}
    (he : IsEffectiveMeshBound T A e) {uD : T.closedVertexSet A → ℝ}
    (hmin : IsMinimizerAmong (fun u => printedEnergy T μ A (extendZero _ u)) {v | (v : T.V) ∈ T.vertexBoundary A}
      (fun v => uC (T.pos v)) uD) :
    printedEnergy T μ A (extendZero _ uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal (d * holderSeminorm uC V (1 - δ) ^ 2 * e ^ (2 * (1 - δ))) * volume (starRegion T A) +
        ENNReal.ofReal (supNormGrad uC V ^ 2 * e ^ 2) * μ (cellUnion T A) := by
  obtain ⟨δ₀, C₀, h₀⟩ := hμ
  have H := S.energyHypotheses hw ⟨δ₀, C₀, h₀⟩ ⟨δ₀, C₀, h₀.zero_measure⟩ ⟨δ₀, C₀, h₀.zero_measure⟩
  have hfin : GraphLocallyFinite (withDomain T V (S.covers.mono S.V_subset_D).1) := S.locallyFinite
  have hfinA : ∀ v ∈ A, μ (T.cell v).carrier ≠ ⊤ := fun v hv =>
    S.measure_cell_ne_top ⟨δ₀, C₀, h₀⟩ (subset_closedCellsMeeting T U (hA hv))
  have hP : ∀ f : T.V → ℝ, printedEnergy T μ A f =
      cellEnergy (withDomain T V (S.covers.mono S.V_subset_D).1) hfin (cellKilling T μ) A f :=
    fun f => printedEnergy_eq_cellEnergy (T := withDomain T V (S.covers.mono S.V_subset_D).1) hfin hfinA f
  set φ : T.V → ℝ := fun v => uC (T.pos v) with hφ
  -- the printed minimizer is the library's
  have hb : ∀ v ∈ T.vertexBoundary A, extendZero (T.closedVertexSet A) uD v = φ v := fun v hv => by
    rw [extendZero_of_mem _ (Or.inr hv)]
    exact hmin.1 (show (⟨v, Or.inr hv⟩ : T.closedVertexSet A) ∈
      ({v | (v : T.V) ∈ T.vertexBoundary A} : Set (T.closedVertexSet A)) from hv)
  have hlt : printedEnergy T μ A (extendZero (T.closedVertexSet A) uD) < ⊤ := by
    have h1 : printedEnergy T μ A (extendZero (T.closedVertexSet A) uD) ≤
        printedEnergy T μ A (extendZero (T.closedVertexSet A) fun v => φ v) := hmin.2 (fun v => φ v) fun _ _ => rfl
    refine h1.trans_lt ?_
    rw [printedEnergy_congr (f := extendZero (T.closedVertexSet A) fun v => φ v) (g := φ)
      (fun v hv => by rw [extendZero_of_mem _ hv]), hP]
    exact H.cellEnergy_lt_top hfin hA
  have hle : ∀ f : T.V → ℝ, (∀ v ∈ T.vertexBoundary A, f v = φ v) →
      printedEnergy T μ A (extendZero (T.closedVertexSet A) uD) ≤ printedEnergy T μ A f := by
    intro f hf
    have h1 : printedEnergy T μ A (extendZero (T.closedVertexSet A) uD) ≤
        printedEnergy T μ A (extendZero (T.closedVertexSet A) fun v => f v) := hmin.2 (fun v => f v) fun v hv => hf v hv
    refine h1.trans (le_of_eq ?_)
    exact printedEnergy_congr (f := extendZero (T.closedVertexSet A) fun v => f v) (g := f)
      fun v hv => by rw [extendZero_of_mem _ hv]
  have hmin' : IsCellMinimizer (withDomain T V (S.covers.mono S.V_subset_D).1) hfin (cellKilling T μ) A φ
      (extendZero _ uD) :=
    ⟨hb, (hP _) ▸ hlt, fun f hf => (hP _) ▸ (hP f) ▸ hle f hf⟩
  have h := (H.cellEnergy_sub_le_of_minimizer hfin hA ⟨he.1, he.2, he.3⟩ hmin').trans (H.energyBound_le A _ _)
  rw [hP]
  refine h.trans (le_of_eq ?_)
  exact energyBound_eq (T := T) (V := V) (δ := δ) (uC := uC) (μ := μ) A e he.nonneg

/-- **Proposition 4.2, with any bound `e` of the effective mesh**: for a finite tiling and `u_D : B₁A → ℝ` solving (4.23)
(`ν` a signed measure, `-Δu_C + u_C μ = ν` weakly with `ν = ν⁺ - ν⁻`), the energy of `u_D - u_C` is at most
`d M_δ̄² e^{2(1-δ̄)} Vol_d(Q_A) + M_∇² e² μ(P_A)`. -/
theorem printedEnergy_sub_le_of_finite [Finite T.V] {μ : Measure (Euc d)} {ν : SignedMeasure (Euc d)}
    (hμ : ∃ δ' C, DecayCondition D μ δ' C) (hν : ∃ δ' C, DecayCondition D ν.totalVariation δ' C)
    (hw : IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC)
    {A : Set T.V} (hA : A ⊆ cellsMeeting T U) {e : ℝ} (he : IsEffectiveMeshBound T A e)
    {uD : T.closedVertexSet A → ℝ}
    (hsys : ∀ v (hv : v ∈ A), -discreteLaplacian T (extendZero _ uD) v + (μ (T.cell v).carrier).toReal * uD ⟨v, Or.inl hv⟩ =
      ν (T.cell v).carrier)
    (hbd : ∀ v (hv : v ∈ T.vertexBoundary A), uD ⟨v, Or.inr hv⟩ = uC (T.pos v)) :
    printedEnergy T μ A (extendZero _ uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal (d * holderSeminorm uC V (1 - δ) ^ 2 * e ^ (2 * (1 - δ))) * volume (starRegion T A) +
        ENNReal.ofReal (supNormGrad uC V ^ 2 * e ^ 2) * μ (cellUnion T A) := by
  obtain ⟨δ₀, C₀, h₀⟩ := hμ
  obtain ⟨δ₁, C₁, h₁⟩ := hν
  have H := S.energyHypotheses hw ⟨δ₀, C₀, h₀⟩ ⟨δ₁, C₁, Revised.decayCondition_posPart h₁⟩
    ⟨δ₁, C₁, Revised.decayCondition_negPart h₁⟩
  have hfin : GraphLocallyFinite (withDomain T V (S.covers.mono S.V_subset_D).1) := S.locallyFinite
  have hfinA : ∀ v ∈ A, μ (T.cell v).carrier ≠ ⊤ := fun v hv =>
    S.measure_cell_ne_top ⟨δ₀, C₀, h₀⟩ (subset_closedCellsMeeting T U (hA hv))
  have hP : ∀ f : T.V → ℝ, printedEnergy T μ A f =
      cellEnergy (withDomain T V (S.covers.mono S.V_subset_D).1) hfin (cellKilling T μ) A f :=
    fun f => printedEnergy_eq_cellEnergy (T := withDomain T V (S.covers.mono S.V_subset_D).1) hfin hfinA f
  have hsys' : ∀ v ∈ A, -discreteLaplacian T (extendZero _ uD) v + cellMass T μ v * extendZero _ uD v =
      cellMass T ν.toJordanDecomposition.posPart v - cellMass T ν.toJordanDecomposition.negPart v := by
    intro v hv
    rw [extendZero_of_mem _ (Or.inl hv), ← Revised.signedMeasure_cell_eq]
    exact hsys v hv
  have hbd' : ∀ v ∈ T.vertexBoundary A, extendZero (T.closedVertexSet A) uD v = uC (T.pos v) := fun v hv => by
    rw [extendZero_of_mem _ (Or.inr hv)]
    exact hbd v hv
  have h := (H.cellEnergy_sub_le_of_finite hfin hA (Set.toFinite A) ⟨he.1, he.2, he.3⟩ hsys' hbd').trans (H.energyBound_le A _ _)
  rw [hP]
  refine h.trans (le_of_eq ?_)
  exact energyBound_eq (T := T) (V := V) (δ := δ) (uC := uC) (μ := μ) A e he.nonneg

end Setting4

end ParameterizedWalk.Revised.S35
