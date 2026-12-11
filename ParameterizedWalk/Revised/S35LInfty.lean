import ParameterizedWalk.Revised.S35Density

/-!
# §5 of the revised paper: the discrete problems, the library's hypotheses, and Lemma 5.1

Packet PW2-S35. Revised paper (7 Dec 2026), §5 "`L^∞` Convergence", PDF pp. 30–38.

* `frontierDist U V = d(∂U, ∂V)` (real); `Setting4.frontierDist_pos`, `.two_mul_meshReal_lt`: (5.1);
* `SolvesCellSystem T U b f u_C u_D`: the system (5.4) = (5.13) = (5.53) (`-Δ_a u_D + b^G u_D = f^G` in `V[U]`, `u_D = u_C` on
  `∂V[U]`); `energy55 T U b u`: the energy (5.5) = (5.14) with the vertex sum over `V[U]` (the printed sum is over `V̄[U]`: `Revised/FX3Energy.lean`);
* `Setting4.regularOn_linfty`: the constants (5.3) (`L^∞(V)` norms) and `M_δ̄` (4.4) satisfy the library's `RegularOn`;
* `Setting4.energyHypotheses51`: the library's `EnergyHypotheses` for the data of §5.1 (`D := V`, measures `b dx`, `f^± dx`);
* `Setting4.isDiscreteSolution51`: in both cases of Lemma 5.1 (finite tiling solving (5.4), or infinite tiling minimizing
  (5.5)) `u_D` is a discrete solution on `V[U]`, with a source bounded by `M_f Vol(P_v)`;
* `lemma51Const`, `Setting4.lemma51`: Lemma 5.1 with the explicit constant
  `C = max(M_∇, 4 M_u / d(∂U, ∂V)) + (M_f + M_b M_u) diam(V) / d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## Notation of §5 -/

/-- `d(∂U, ∂V)`, as a real number. -/
noncomputable def frontierDist (U V : Set (Euc d)) : ℝ := (setEDist (frontier U) (frontier V)).toReal

section Problems

variable (T : OrthogonalTiling d) (U : Set (Euc d))

/-- **The system (5.4)** (also (5.13), (5.53)) for `u_D : V̄[U] → ℝ`: `-Δ^G_a u_D(v) + b^G(v) u_D(v) = f^G(v)` for
`v ∈ V[U]` and `u_D = u_C` on `∂V[U]` (`Δ^G_a` the discrete Laplacian (1.14), `b^G, f^G` the cell integrals (5.2)). -/
def SolvesCellSystem (b f uC : Euc d → ℝ) (uD : closedCellsMeeting T U → ℝ) : Prop :=
  (∀ v (hv : v ∈ cellsMeeting T U), -discreteLaplacian T (extendZero _ uD) v +
      cellIntegral T b v * uD ⟨v, subset_closedCellsMeeting T U hv⟩ = cellIntegral T f v) ∧
    ∀ v (hv : v ∈ boundaryCellsMeeting T U), uD ⟨v, Or.inr hv⟩ = uC (T.pos v)

/-- **The energy (5.5)** (also (5.14)), with the vertex sum over `V[U]` instead of the printed `V̄[U]` (same minimisers: `Revised/FX3Energy.lean`) `E(u) = ∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V[U]} b^G(v) u(v)²`, in `ℝ≥0∞`. -/
noncomputable def energy55 (b : Euc d → ℝ) (u : T.V → ℝ) : ℝ≥0∞ :=
  dirichletEnergyOn T u (touchingEdges T (cellsMeeting T U)) +
    ∑' v : cellsMeeting T U, ENNReal.ofReal (cellIntegral T b v * u v ^ 2)

end Problems

/-- The constant of Lemma 5.1: `max(M_∇, 4 M_u / d(∂U, ∂V)) + (M_f + M_b M_u) diam(V) / d`. -/
noncomputable def lemma51Const (Mu Mg Mb Mf : ℝ) (U V : Set (Euc d)) : ℝ :=
  max Mg (4 * Mu / frontierDist U V) + (Mf + Mb * Mu) * Metric.diam V / d

/-! ## Positions in the star regions -/

lemma pos_mem_starRegion' {T : OrthogonalTiling d} {A : Set T.V} {v : T.V} (hv : v ∈ A) :
    T.pos v ∈ starRegion T A :=
  Set.mem_iUnion₂.mpr ⟨v, hv, Or.inl (interior_subset (T.pos_mem_interior v))⟩

lemma pos_mem_starRegion_of_adj' {T : OrthogonalTiling d} {A : Set T.V} {a u : T.V} (ha : a ∈ A)
    (hau : T.adj a u) : T.pos u ∈ starRegion T A :=
  Set.mem_iUnion₂.mpr ⟨a, ha, Or.inr (Set.mem_iUnion₂.mpr ⟨u, hau, Or.inr (T.toTilingData.pos_mem_cellPyramid u a)⟩)⟩

/-! ## Positivity of the cells -/

lemma diam_cell_pos (hd : 1 ≤ d) (T : OrthogonalTiling d) (v : T.V) : 0 < Metric.diam (T.cell v).carrier := by
  have hnt : Nontrivial (Euc d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hcarrier : (T.cell v).carrier.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    have hsub' : (interior (T.cell v).carrier).Subsingleton := hsub.anti interior_subset
    have h0 := hsub'.measure_zero (volume : Measure (Euc d))
    exact (isOpen_interior.measure_pos _ (T.cell v).interior_nonempty).ne' h0
  exact Metric.diam_pos hcarrier (T.cell v).compact.isBounded

lemma volume_cell_pos (T : OrthogonalTiling d) (v : T.V) : 0 < volume (T.cell v).carrier :=
  lt_of_lt_of_le (isOpen_interior.measure_pos _ (T.cell v).interior_nonempty) (measure_mono interior_subset)

namespace Setting3

variable {T : OrthogonalTiling d} {U D : Set (Euc d)} (S : Setting3 T U D)
include S

lemma cellsMeeting_nonempty : (cellsMeeting T U).Nonempty :=
  ParameterizedWalk.cellsMeeting_nonempty T S.two_le S.covers.2 S.isOpen_U S.isConnected_U.nonempty
    (S.covers.mono S.U_subset_D).1

/-- The mesh (5.1) is positive. -/
lemma meshReal_pos : 0 < meshReal T U := by
  obtain ⟨v, hv⟩ := S.cellsMeeting_nonempty
  have h1 : ENNReal.ofReal (Metric.diam (T.cell v).carrier) ≤ meshOn T (closedCellsMeeting T U) := by
    rw [Metric.diam, ENNReal.ofReal_toReal (T.cell v).compact.isBounded.ediam_ne_top]
    exact ediam_le_meshOn T (subset_closedCellsMeeting T U hv)
  have h2 := (ENNReal.ofReal_le_iff_le_toReal S.meshOn_ne_top).1 h1
  exact (diam_cell_pos (by have := S.two_le; omega) T v).trans_le h2

end Setting3

/-- **The hypothesis of Lemma 5.1 on `u_D`**: if `G` is finite, `u_D : V̄[U] → ℝ` solves (5.4); if `G` is infinite,
`u_D` minimizes `E` (5.5) among all functions with `u = u_C` on `∂V[U]`. -/
def Case51 (T : OrthogonalTiling d) (U : Set (Euc d)) (b f uC : Euc d → ℝ) (uD : closedCellsMeeting T U → ℝ) : Prop :=
  (Finite T.V ∧ SolvesCellSystem T U b f uC uD) ∨
    (¬ Finite T.V ∧ IsMinimizerAmong (fun u => energy55 T U b (extendZero _ u))
      {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD)

namespace Setting4

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ} (S : Setting4 T U V D δ uC)
include S

lemma one_le_d : 1 ≤ d := by have := S.two_le; omega

lemma setEDist_UV_ne_top : setEDist (frontier U) (frontier V) ≠ ⊤ :=
  setEDist_ne_top (frontier_nonempty S.one_le_d S.isConnected_U.nonempty S.isBounded_U)
    (frontier_nonempty S.one_le_d (S.nonempty_U.mono S.U_subset_V) S.isBounded_V)

lemma ofReal_frontierDist : ENNReal.ofReal (frontierDist U V) = setEDist (frontier U) (frontier V) :=
  ENNReal.ofReal_toReal S.setEDist_UV_ne_top

/-- (5.1): `2 ε < d(∂U, ∂V)`. -/
lemma two_mul_meshReal_lt : 2 * meshReal T U < frontierDist U V := by
  have h := S.two_mul_lt_V
  rw [← S.ofReal_frontierDist] at h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by have := meshReal_nonneg T U; positivity)).1 h

lemma frontierDist_pos : 0 < frontierDist U V := by
  have := S.two_mul_meshReal_lt
  have := meshReal_nonneg T U
  linarith

/-- The closed `(ε + ½ d(∂U, ∂V))`-neighbourhood of `U` lies in `V`. -/
lemma cthickening_subset : Metric.cthickening (meshReal T U + frontierDist U V / 2) U ⊆ V := by
  refine cthickening_subset_of_lt_iInf_edist S.isOpen_V S.U_subset_V
    (by have := meshReal_nonneg T U; have := S.frontierDist_pos; positivity) ?_
  change ENNReal.ofReal _ < setEDist (frontier U) (frontier V)
  rw [← S.ofReal_frontierDist, ENNReal.ofReal_lt_ofReal_iff S.frontierDist_pos]
  linarith [S.two_mul_meshReal_lt]

/-- The constants (5.3) (`L^∞(V)` norms) and `M_δ̄` (4.4) give the library's `RegularOn`. -/
lemma regularOn_linfty :
    RegularOn uC V (linftyNorm uC V) (linftyNorm (gradient uC) V) (holderSeminorm uC V (1 - δ)) (1 - δ) := by
  have hR := S.regularOn
  have hVm := S.isOpen_V.measurableSet
  have hfin₁ : eLpNorm uC ⊤ (volume.restrict V) ≠ ⊤ := by
    rw [eLpNorm_exponent_top]
    exact (eLpNormEssSup_lt_top_of_ae_bound (C := supAbs uC V)
      ((ae_restrict_iff' hVm).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]; exact hR.abs_le x hx))).ne
  have hgc : ContinuousOn (gradient uC) V := by
    have := (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn hR.continuousOn_fderiv
    exact this
  have hfin₂ : eLpNorm (gradient uC) ⊤ (volume.restrict V) ≠ ⊤ := by
    rw [eLpNorm_exponent_top]
    exact (eLpNormEssSup_lt_top_of_ae_bound (C := supNormGrad uC V)
      ((ae_restrict_iff' hVm).2 (Eventually.of_forall fun x hx => by
        rw [norm_gradient_eq]; exact hR.norm_fderiv_le x hx))).ne
  refine ⟨hR.differentiableAt, hR.continuousOn, hR.continuousOn_fderiv, fun x hx => ?_, fun x hx => ?_, hR.holder⟩
  · have := norm_le_linftyNorm_of_continuousOn S.isOpen_V hR.continuousOn hfin₁ hx
    rwa [Real.norm_eq_abs] at this
  · rw [← norm_gradient_eq]
    exact norm_le_linftyNorm_of_continuousOn S.isOpen_V hgc hfin₂ hx

variable {b f : Euc d → ℝ}

/-- **The library's `EnergyHypotheses` for the data of §5.1**: the tiling `withDomain T V _`, `D := V`, the mesh (5.1), the
constants (5.3), (4.4), and the measures `b dx`, `f⁺ dx`, `f⁻ dx` on `V`. -/
theorem energyHypotheses51 (hb : DensityData D b f) (hw : IsWeakSolutionDensity D b f uC) :
    EnergyHypotheses (withDomain T V (S.covers.mono S.V_subset_D).1) U V V (meshReal T U) uC (linftyNorm uC V)
      (linftyNorm (gradient uC) V) (holderSeminorm uC V (1 - δ)) (1 - δ) (hb.μ V) (hb.ν₁ V) (hb.ν₂ V) := by
  obtain ⟨Mb, hMb0, hMb⟩ := hb.bounded_b'
  obtain ⟨Mf, hMf0, hMf⟩ := hb.bounded_f'
  exact { setup := S.energySetup
          mesh := ⟨S.meshCondition.dist_le, S.meshCondition.cthickening_subset⟩
          subset := subset_rfl
          contDiffOn := S.regular.1.mono S.V_subset_D
          regular := S.regularOn_linfty
          alpha_nonneg := S.one_sub_pos.le
          Mu_nonneg := linftyNorm_nonneg _ _
          Mg_nonneg := linftyNorm_nonneg _ _
          Md_nonneg := holderSeminorm_nonneg _
          weak := hb.isWeakSolution hw S.V_subset_D S.isOpen_D.measurableSet
          decay_μ := ⟨0, _, decayCondition_withDensity S.one_le_d V hMb0 hMb⟩
          decay_ν₁ := ⟨0, _, decayCondition_withDensity S.one_le_d V hMf0 hMf⟩
          decay_ν₂ := ⟨0, _, decayCondition_withDensity S.one_le_d V hMf0 (c := fun x => -hb.f' x)
            fun x => by rw [abs_neg]; exact hMf x⟩ }

lemma cell_subset_V_of_mem {v : T.V} (hv : v ∈ cellsMeeting T U) : (T.cell v).carrier ⊆ V :=
  S.cell_subset_V (subset_closedCellsMeeting T U hv)

/-- `(b dx)(P_v) = b^G(v)` and `|b^G(v)| ≤ M_b Vol(P_v)` on `V̄[U]`. -/
lemma cellKilling_eq (hb : DensityData D b f) {v : T.V} (hv : v ∈ closedCellsMeeting T U) :
    (cellKilling T (hb.μ V) v : ℝ) = cellIntegral T b v :=
  hb.cellMass_μ T S.V_subset_D (S.cell_subset_V hv)

lemma cellKilling_le (hb : DensityData D b f) {v : T.V} (hv : v ∈ closedCellsMeeting T U) :
    (cellKilling T (hb.μ V) v : ℝ) ≤ linftyNorm b V * (volume (T.cell v).carrier).toReal := by
  rw [S.cellKilling_eq hb hv]
  exact (le_abs_self _).trans (abs_cellIntegral_le T hb.memLp_b S.V_subset_D (S.cell_subset_V hv))

lemma abs_cellSource_le (hb : DensityData D b f) {v : T.V} (hv : v ∈ closedCellsMeeting T U) :
    |cellSource T (hb.ν₁ V) (hb.ν₂ V) v| ≤ linftyNorm f V * (volume (T.cell v).carrier).toReal := by
  rw [hb.cellSource_eq T S.V_subset_D (S.cell_subset_V hv)]
  exact abs_cellIntegral_le T hb.memLp_f S.V_subset_D (S.cell_subset_V hv)

lemma measure_cell_ne_top_μ (hb : DensityData D b f) {v : T.V} (hv : v ∈ closedCellsMeeting T U) :
    hb.μ V (T.cell v).carrier ≠ ⊤ := by
  obtain ⟨Mb, hMb0, hMb⟩ := hb.bounded_b'
  exact (measure_lt_top_of_subset (decayCondition_withDensity S.one_le_d V hMb0 hMb) S.isBounded_V
    (S.cell_subset_V hv)).ne

/-- The energy (5.5) (vertex sum over `V[U]`) is the printed energy (4.8) for `A = V[U]` and `µ = b dx`. -/
lemma energy55_eq (hb : DensityData D b f) (u : T.V → ℝ) :
    energy55 T U b u = printedEnergy T (hb.μ V) (cellsMeeting T U) u := by
  rw [energy55, printedEnergy]
  congr 1
  refine tsum_congr fun v => ?_
  have hv := subset_closedCellsMeeting T U v.2
  have h1 : hb.μ V (T.cell v).carrier = ENNReal.ofReal (cellIntegral T b v) := by
    rw [← ENNReal.ofReal_toReal (S.measure_cell_ne_top_μ hb hv)]
    congr 1
    exact hb.cellMass_μ T S.V_subset_D (S.cell_subset_V hv)
  rw [h1, ← ENNReal.ofReal_mul]
  rw [← S.cellKilling_eq hb hv]
  exact NNReal.coe_nonneg _

/-- A solution of (5.4) on a finite tiling is a discrete solution on `V[U]` with source `f^G` (for the library). -/
theorem isDiscreteSolution_of_solves (hb : DensityData D b f) [Finite T.V] {uD : closedCellsMeeting T U → ℝ}
    (hsys : SolvesCellSystem T U b f uC uD) :
    IsDiscreteSolution (withDomain T V (S.covers.mono S.V_subset_D).1) S.locallyFinite (cellKilling T (hb.μ V))
        (cellsMeeting T U) (cellSource T (hb.ν₁ V) (hb.ν₂ V)) (extendZero _ uD) ∧
      ∀ v ∈ boundaryCellsMeeting T U, extendZero _ uD v = uC (T.pos v) := by
  have hAf : (cellsMeeting T U).Finite := Set.toFinite _
  refine ⟨isDiscreteSolution_of_finite (T := withDomain T V (S.covers.mono S.V_subset_D).1) hAf fun v hv => ?_,
    fun v hv => by rw [extendZero_of_mem _ (Or.inr hv)]; exact hsys.2 v hv⟩
  have hvc := subset_closedCellsMeeting T U hv
  change -discreteLaplacian T (extendZero _ uD) v + (cellKilling T (hb.μ V) v : ℝ) * extendZero _ uD v =
    cellSource T (hb.ν₁ V) (hb.ν₂ V) v
  rw [S.cellKilling_eq hb hvc, hb.cellSource_eq T S.V_subset_D (S.cell_subset_V hvc), extendZero_of_mem _ hvc]
  exact hsys.1 v hv

/-- A minimizer of (5.5) is a discrete solution on `V[U]` with source `0` (for the library). -/
theorem isDiscreteSolution_of_minimizer (hb : DensityData D b f) (hw : IsWeakSolutionDensity D b f uC)
    {uD : closedCellsMeeting T U → ℝ}
    (hmin : IsMinimizerAmong (fun u => energy55 T U b (extendZero _ u))
      {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD) :
    IsDiscreteSolution (withDomain T V (S.covers.mono S.V_subset_D).1) S.locallyFinite (cellKilling T (hb.μ V))
        (cellsMeeting T U) 0 (extendZero _ uD) ∧
      ∀ v ∈ boundaryCellsMeeting T U, extendZero _ uD v = uC (T.pos v) := by
  have H := S.energyHypotheses51 hb hw
  have hfin : GraphLocallyFinite (withDomain T V (S.covers.mono S.V_subset_D).1) := S.locallyFinite
  have hfinA : ∀ v ∈ cellsMeeting T U, hb.μ V (T.cell v).carrier ≠ ⊤ := fun v hv =>
    S.measure_cell_ne_top_μ hb (subset_closedCellsMeeting T U hv)
  have hmin' : IsMinimizerAmong (fun u => printedEnergy T (hb.μ V) (cellsMeeting T U) (extendZero _ u))
      {v | (v : T.V) ∈ T.vertexBoundary (cellsMeeting T U)} (fun v => uC (T.pos v)) uD := by
    refine ⟨hmin.1, fun g hg => ?_⟩
    have := hmin.2 g hg
    simp only [S.energy55_eq hb] at this
    exact this
  have hcm := isCellMinimizer_of_isMinimizerAmong (T := withDomain T V (S.covers.mono S.V_subset_D).1) hfin
    hfinA (φ := fun v => uC (T.pos v)) (H.cellEnergy_lt_top hfin subset_rfl) hmin'
  exact ⟨hcm.isDiscreteSolution ((H.mesh.cellsAccessible H.setup H.subset).mono subset_rfl)
    ⟨linftyNorm uC V, fun v hv => H.abs_uC_le (Or.inr hv)⟩, fun v hv => hcm.boundary v hv⟩

/-- **In both cases of Lemma 5.1, `u_D` is a discrete solution on `V[U]`** (for the library), with a source bounded by
`M_f Vol(P_v)` (`f^G` in the finite case, `0` in the infinite one), and `u_D = u_C` on `∂V[U]`. -/
theorem isDiscreteSolution51 (hb : DensityData D b f) (hw : IsWeakSolutionDensity D b f uC)
    {uD : closedCellsMeeting T U → ℝ} (hcase : Case51 T U b f uC uD) :
    ∃ src : T.V → ℝ, (∀ v ∈ cellsMeeting T U, |src v| ≤ linftyNorm f V * (volume (T.cell v).carrier).toReal) ∧
      IsDiscreteSolution (withDomain T V (S.covers.mono S.V_subset_D).1) S.locallyFinite (cellKilling T (hb.μ V))
        (cellsMeeting T U) src (extendZero _ uD) ∧
      ∀ v ∈ boundaryCellsMeeting T U, extendZero _ uD v = uC (T.pos v) := by
  rcases hcase with ⟨hT, hsys⟩ | ⟨-, hmin⟩
  · have : Finite T.V := hT
    exact ⟨_, fun v hv => S.abs_cellSource_le hb (subset_closedCellsMeeting T U hv),
      S.isDiscreteSolution_of_solves hb hsys⟩
  · exact ⟨0, fun v _ => by simp [mul_nonneg (linftyNorm_nonneg f V) ENNReal.toReal_nonneg],
      S.isDiscreteSolution_of_minimizer hb hw hmin⟩

/-- `Q_A ⊆ V` for `A ⊆ V[U]`, hence `diam(Q_A) ≤ diam(V)`. -/
lemma diam_starRegion_le {A : Set T.V} (hA : A ⊆ cellsMeeting T U) :
    Metric.diam (starRegion T A) ≤ Metric.diam V :=
  Metric.diam_mono ((biUnion_subset_biUnion_left hA).trans S.meshCondition.starRegion_subset) S.isBounded_V

lemma lemma51Const_nonneg {Mu Mg Mb Mf : ℝ} (hMu : 0 ≤ Mu) (hMg : 0 ≤ Mg) (hMb : 0 ≤ Mb) (hMf : 0 ≤ Mf) :
    0 ≤ lemma51Const Mu Mg Mb Mf U V := by
  unfold lemma51Const
  have : 0 ≤ Metric.diam V := Metric.diam_nonneg
  have : (0 : ℝ) < d := by exact_mod_cast S.one_le_d
  have h1 : 0 ≤ max Mg (4 * Mu / frontierDist U V) := le_max_of_le_left hMg
  positivity

/-- **Lemma 5.1, (5.6)**, with the explicit constant `lemma51Const` of `(M_{u_C}, M_{∇u_C}, M_b, M_f, U, V)`. -/
theorem lemma51 (hb : DensityData D b f) (hw : IsWeakSolutionDensity D b f uC) {uD : closedCellsMeeting T U → ℝ}
    (hcase : Case51 T U b f uC uD) {A : Set T.V} (hA : A ⊆ cellsMeeting T U) :
    (⨆ v ∈ A, ENNReal.ofReal |extendZero _ uD v - uC (T.pos v)|) ≤
      (⨆ v ∈ T.vertexBoundary A, ENNReal.ofReal |extendZero _ uD v - uC (T.pos v)|) +
        ENNReal.ofReal (lemma51Const (linftyNorm uC V) (linftyNorm (gradient uC) V) (linftyNorm b V)
          (linftyNorm f V) U V * Metric.diam (starRegion T A)) := by
  obtain ⟨src, hsrc, hsol, -⟩ := S.isDiscreteSolution51 hb hw hcase
  have H := S.energyHypotheses51 hb hw
  set u := extendZero (closedCellsMeeting T U) uD with hu
  set Sb := ⨆ v ∈ T.vertexBoundary A, ENNReal.ofReal |u v - uC (T.pos v)| with hSb
  by_cases htop : Sb = ⊤
  · rw [htop, top_add]
    exact le_top
  set M := Sb.toReal with hMdef
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hbdry : ∀ w ∈ T.vertexBoundary A, |u w - uC (T.pos w)| ≤ M := fun w hw => by
    have h1 : ENNReal.ofReal |u w - uC (T.pos w)| ≤ Sb :=
      le_iSup₂ (f := fun w (_ : w ∈ T.vertexBoundary A) => ENNReal.ofReal |u w - uC (T.pos w)|) w hw
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 h1
  set R := Metric.diam (starRegion T A) with hRdef
  have hQb := isBounded_starRegion S.isBounded_cells A
  have hR : ∀ y ∈ A, ∀ w ∈ T.closedVertexSet A, ‖T.pos w - T.pos y‖ ≤ R := by
    intro y hy w hw
    rw [← dist_eq_norm]
    refine Metric.dist_le_diam_of_mem hQb ?_ (pos_mem_starRegion' hy)
    rcases hw with hw | ⟨-, a, ha, haw⟩
    · exact pos_mem_starRegion' hw
    · exact pos_mem_starRegion_of_adj' ha haw
  have hcov : ∀ v ∈ A, CellGeometry.EssentiallyCovered (withDomain T V (S.covers.mono S.V_subset_D).1) v :=
    fun v hv => essentiallyCovered_withDomain S.two_le S.isOpen_V (S.covers.mono S.V_subset_D)
      (S.cell_subset_V_of_mem (hA hv))
  set ρ := frontierDist U V / 2 with hρdef
  have hρ : 0 < ρ := by have := S.frontierDist_pos; positivity
  set Mu := linftyNorm uC V
  set Mg := linftyNorm (gradient uC) V
  set Mb := linftyNorm b V
  set Mf := linftyNorm f V
  have hMu : 0 ≤ Mu := linftyNorm_nonneg _ _
  have hMg : 0 ≤ Mg := linftyNorm_nonneg _ _
  have hMb : 0 ≤ Mb := linftyNorm_nonneg _ _
  have hMf : 0 ≤ Mf := linftyNorm_nonneg _ _
  have key : ∀ v ∈ A, |u v - uC (T.pos v)| ≤ M + max Mg (2 * Mu / ρ) * R + (Mf + Mb * Mu) * (R ^ 2 / d) :=
    fun v hv => (hsol.mono hA).abs_sub_le_of_starRegion (T := withDomain T V (S.covers.mono S.V_subset_D).1)
      (φ := fun v => uC (T.pos v)) S.two_le S.isBounded_cells S.covers.2 hcov hMf hMb hMu (le_max_of_le_left hMg)
      hM0 (fun v hv => hsrc v (hA hv)) (fun v hv => S.cellKilling_le hb (subset_closedCellsMeeting T U (hA hv)))
      (fun v hv => H.abs_uC_le (subset_closedCellsMeeting T U (hA hv)))
      (fun v hv w hw => H.abs_uC_sub_le hρ S.cthickening_subset (hA hv) (closedVertexSet_mono hA (Or.inr hw)))
      hbdry hR hv
  have hR0 : 0 ≤ R := Metric.diam_nonneg
  have hRV : R ≤ Metric.diam V := S.diam_starRegion_le hA
  have hd0 : (0 : ℝ) < d := by exact_mod_cast S.one_le_d
  have hC : max Mg (2 * Mu / ρ) * R + (Mf + Mb * Mu) * (R ^ 2 / d) ≤
      lemma51Const Mu Mg Mb Mf U V * R := by
    have h2 : 2 * Mu / ρ = 4 * Mu / frontierDist U V := by
      rw [hρdef]
      have := S.frontierDist_pos
      field_simp
      ring
    rw [lemma51Const, h2]
    have hκ : 0 ≤ Mf + Mb * Mu := by positivity
    have h3 : (Mf + Mb * Mu) * (R ^ 2 / d) ≤ (Mf + Mb * Mu) * Metric.diam V / d * R := by
      rw [show (Mf + Mb * Mu) * Metric.diam V / d * R = (Mf + Mb * Mu) * (Metric.diam V * R / d) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      refine div_le_div_of_nonneg_right ?_ hd0.le
      rw [sq]
      exact mul_le_mul_of_nonneg_right hRV hR0
    have h4 : (max Mg (4 * Mu / frontierDist U V) + (Mf + Mb * Mu) * Metric.diam V / d) * R =
        max Mg (4 * Mu / frontierDist U V) * R + (Mf + Mb * Mu) * Metric.diam V / d * R := by ring
    rw [h4]
    linarith [h3]
  refine iSup₂_le fun v hv => ?_
  have h1 : |u v - uC (T.pos v)| ≤ M + lemma51Const Mu Mg Mb Mf U V * R := by
    have := key v hv
    linarith
  calc ENNReal.ofReal |u v - uC (T.pos v)| ≤ ENNReal.ofReal (M + lemma51Const Mu Mg Mb Mf U V * R) :=
        ENNReal.ofReal_le_ofReal h1
    _ = Sb + ENNReal.ofReal (lemma51Const Mu Mg Mb Mf U V * R) := by
        rw [ENNReal.ofReal_add hM0 (mul_nonneg (S.lemma51Const_nonneg hMu hMg hMb hMf) hR0), hMdef,
          ENNReal.ofReal_toReal htop]

end Setting4

end ParameterizedWalk.Revised.S35
