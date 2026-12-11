import ParameterizedWalk.Revised.S35LInfty

/-!
# §5 of the revised paper: Proposition 5.2, Theorems 5.4 and 5.6, Remark 5.7 for one tiling

Packet PW2-S35. Revised paper (7 Dec 2026), §§5.2–5.4, PDF pp. 31–38. Each statement is derived from the library's bound
for one tiling (`EnergyHypotheses.abs_sub_le_two_dim`, `.abs_sub_le_of_shape`, `.abs_sub_le_of_power_thin`), applied with
`D := V` (`Setting4.energyHypotheses`, `.energyHypotheses51`), so that the constants depend on `V` (and `µ(V)`) instead of `D`:

* `prop52Const`, `Setting4.prop52`: (5.15);
* `Case54`, `Setting4.thm54`: (5.27) with the constant `shapeConstant (domainDiam V) (d M_δ̄² + M_∇²) J (domainArea V µ) α (1-δ̄)`;
* `thinSet`, `componentDiamSup`, `thm56C1`, `Setting4.thm56`: (5.55), with `R_K` the supremum of `diam(Q_L)` over the
  components `L` of `A_K`;
* `componentDiamSup_eq_zero_of_empty`, `Setting4.exists_thinSet_eq_empty`: Remark 5.7.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## Mass bound -/

/-- `(b dx)(V) ≤ M_b Vol(V)`. -/
lemma DensityData.toReal_μ_le {D V : Set (Euc d)} {b f : Euc d → ℝ} (hb : DensityData D b f) (hVD : V ⊆ D)
    (hVm : MeasurableSet V) (hVf : volume V < ⊤) : (hb.μ V V).toReal ≤ linftyNorm b V * (volume V).toReal := by
  have hval : hb.μ V V = ∫⁻ x in V, ENNReal.ofReal (hb.b' x) := by
    rw [DensityData.μ, withDensity_apply _ hVm, Measure.restrict_restrict hVm, inter_self]
  have hae : ∀ᵐ x ∂(volume.restrict V), ENNReal.ofReal (hb.b' x) ≤ ENNReal.ofReal (linftyNorm b V) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVD hb.ae_b', ae_norm_le_linftyNorm hb.memLp_b hVD]
      with x h1 h2
    rw [h1]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h2)
  have hle : hb.μ V V ≤ ENNReal.ofReal (linftyNorm b V) * volume V := by
    rw [hval]
    exact (lintegral_mono_ae hae).trans (by rw [setLIntegral_const])
  calc (hb.μ V V).toReal ≤ (ENNReal.ofReal (linftyNorm b V) * volume V).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVf.ne) hle
    _ = linftyNorm b V * (volume V).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (linftyNorm_nonneg _ _)]

/-! ## Proposition 5.2 -/

/-- The constant of Proposition 5.2, a function of `(M_f, M_b, M_δ̄, M_{u_C}, M_{∇u_C}, U, V)`. -/
noncomputable def prop52Const (Mf Mb Md Mu Mg : ℝ) (U V : Set (Euc 2)) : ℝ :=
  twoDimConstant (domainDiam V) (gammaConst 2 Mg Md) ((volume V).toReal * (1 + Mb) + 1)
    (max Mg (4 * Mu / frontierDist U V)) (Mf + Mb * Mu)

/-- **The hypothesis of Proposition 5.2 on `u_D`**: if `G` is finite, `u_D` solves (5.13); if `G` is infinite, `f ≡ 0` (as an
element of `L^∞(D)`) and `u_D` minimizes (5.14) among all functions with `u = u_C` on `∂V[U]`. -/
def Case52 {T : OrthogonalTiling d} {U : Set (Euc d)} (D : Set (Euc d)) (b f uC : Euc d → ℝ)
    (uD : closedCellsMeeting T U → ℝ) : Prop :=
  (Finite T.V ∧ SolvesCellSystem T U b f uC uD) ∨
    (¬ Finite T.V ∧ f =ᵐ[volume.restrict D] 0 ∧ IsMinimizerAmong (fun u => energy55 T U b (extendZero _ u))
      {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD)

lemma twoDimConstant_mono {Dh Γ A A' LC κ : ℝ} (hDh : 0 ≤ Dh) (hΓ : 0 ≤ Γ) (hA : A ≤ A') :
    twoDimConstant Dh Γ A LC κ ≤ twoDimConstant Dh Γ A' LC κ := by
  unfold twoDimConstant
  have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA (mul_nonneg hDh hΓ))
  linarith

lemma frontierDist_two_mul (Mu : ℝ) {U V : Set (Euc d)} (h : 0 < frontierDist U V) :
    2 * Mu / (frontierDist U V / 2) = 4 * Mu / frontierDist U V := by
  field_simp
  ring

namespace Setting4

/-- **Proposition 5.2, (5.15)** for one tiling, with the constant `prop52Const`. -/
theorem prop52 {T : OrthogonalTiling 2} {U V D : Set (Euc 2)} {δ : ℝ} {uC : Euc 2 → ℝ}
    (S : Setting4 T U V D δ uC) {b f : Euc 2 → ℝ} (hb : DensityData D b f) (hw : IsWeakSolutionDensity D b f uC)
    {uD : closedCellsMeeting T U → ℝ} (hcase : Case52 D b f uC uD) (v : closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ prop52Const (linftyNorm f V) (linftyNorm b V) (holderSeminorm uC V (1 - δ))
      (linftyNorm uC V) (linftyNorm (gradient uC) V) U V * meshReal T U ^ (2 / 3 * (1 - δ)) := by
  have H := S.energyHypotheses51 hb hw
  have hfin : GraphLocallyFinite (withDomain T V (S.covers.mono S.V_subset_D).1) := S.locallyFinite
  -- the discrete solution with source `f^G`
  have hsol : IsDiscreteSolution (withDomain T V (S.covers.mono S.V_subset_D).1) hfin (cellKilling T (hb.μ V))
        (cellsMeeting T U) (cellSource T (hb.ν₁ V) (hb.ν₂ V)) (extendZero _ uD) ∧
      ∀ v ∈ boundaryCellsMeeting T U, extendZero _ uD v = uC (T.pos v) := by
    rcases hcase with ⟨hT, hsys⟩ | ⟨-, hf0, hmin⟩
    · have : Finite T.V := hT
      exact S.isDiscreteSolution_of_solves hb hsys
    · obtain ⟨h0, hbd⟩ := S.isDiscreteSolution_of_minimizer hb hw hmin
      have hzero : ∀ w ∈ cellsMeeting T U, cellSource T (hb.ν₁ V) (hb.ν₂ V) w = 0 := by
        intro w hw
        have hw' := S.cell_subset_V_of_mem hw
        rw [hb.cellSource_eq T S.V_subset_D hw']
        have : ∫ x in (T.cell w).carrier, f x = ∫ x in (T.cell w).carrier, (0 : ℝ) :=
          setIntegral_congr_ae (T.cell w).compact.isClosed.measurableSet (ae_imp_of_ae_restrict
            (ae_restrict_of_ae_restrict_of_subset (hw'.trans S.V_subset_D) hf0))
        rw [cellIntegral, this, integral_zero]
      refine ⟨⟨h0.bounded, h0.energy_lt_top, fun ψ hψ => ?_⟩, hbd⟩
      rw [h0.weak ψ hψ]
      refine tsum_congr fun w => ?_
      rw [hzero w.1 w.2]
      rfl
  obtain ⟨hsol, hbd⟩ := hsol
  have hMf := linftyNorm_nonneg f V
  have hMb := linftyNorm_nonneg b V
  have hε := S.meshReal_pos
  have hε1 : meshReal T U ≤ 1 := S.meshReal_lt_one.le
  have hρ : 0 < frontierDist U V / 2 := by have := S.frontierDist_pos; positivity
  have h := H.abs_sub_le_two_dim hfin S.one_sub_pos (by linarith [S.delta_pos]) hε hε1 hMf hMb hρ S.cthickening_subset
    (fun w hw => S.abs_cellSource_le hb (subset_closedCellsMeeting T U hw))
    (fun w hw => S.cellKilling_le hb (subset_closedCellsMeeting T U hw)) hsol hbd v.2
  have h' : |extendZero (closedCellsMeeting T U) uD v - uC (T.pos v)| ≤
      twoDimConstant (domainDiam V) (gammaConst 2 (linftyNorm (gradient uC) V) (holderSeminorm uC V (1 - δ)))
        (domainArea V (hb.μ V)) (max (linftyNorm (gradient uC) V) (2 * linftyNorm uC V / (frontierDist U V / 2)))
        (linftyNorm f V + linftyNorm b V * linftyNorm uC V) * meshReal T U ^ (2 * (1 - δ) / 3) := h
  rw [extendZero_coe, frontierDist_two_mul _ S.frontierDist_pos] at h'
  refine h'.trans ?_
  rw [show 2 * (1 - δ) / 3 = 2 / 3 * (1 - δ) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le _)
  refine twoDimConstant_mono ((zero_le_one).trans (one_le_domainDiam V)) (gammaConst_nonneg 2 _ _) ?_
  -- `domainArea V µ ≤ Vol(V)(1 + M_b) + 1`
  have hVf : volume V < ⊤ := S.isBounded_V.measure_lt_top
  have := hb.toReal_μ_le S.V_subset_D S.isOpen_V.measurableSet hVf
  unfold domainArea
  nlinarith

end Setting4

/-! ## Theorem 5.4 -/

/-- **The hypothesis of Theorem 5.4 on `u_D`**: if `G` is finite, `u_D : V̄[U] → ℝ` solves (5.24) (`Revised.SolvesPrintedPDE`,
the system `-Δ^G_a u_D + µ(P_v) u_D = ν(P_v)` in `V[U]`, `u_D = u_C` on `∂V[U]`); if `G` is infinite, `ν ≡ 0` and `u_D`
minimizes (5.25) with the vertex sum over `V[U]` (`printedEnergy` on `A = V[U]`; the printed sum is over `V̄[U]`, `Revised/FX3Energy.lean`) among all functions with `u = u_C` on `∂V[U]`. -/
def Case54 {T : OrthogonalTiling d} {U : Set (Euc d)} (μ : Measure (Euc d)) (ν : SignedMeasure (Euc d))
    (uC : Euc d → ℝ) (uD : closedCellsMeeting T U → ℝ) : Prop :=
  (Finite T.V ∧ Revised.SolvesPrintedPDE μ ν uC uD) ∨
    (¬ Finite T.V ∧ ν = 0 ∧ IsMinimizerAmong (fun u => printedEnergy T μ (cellsMeeting T U) (extendZero _ u))
      {v | (v : T.V) ∈ boundaryCellsMeeting T U} (fun v => uC (T.pos v)) uD)

namespace Setting4

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ} (S : Setting4 T U V D δ uC)
include S

/-- **Theorem 5.4, (5.27)** for one tiling, with the constant
`shapeConstant (domainDiam V) (d M_δ̄² + M_∇²) J (domainArea V µ) α (1 - δ̄)` (a function of `V, d, J, M_δ̄, M_∇, µ, α, δ̄`). -/
theorem thm54 {μ : Measure (Euc d)} {ν : SignedMeasure (Euc d)} (hμ : ∃ δ' C, DecayCondition D μ δ' C)
    (hν : ∃ δ' C, DecayCondition D ν.totalVariation δ' C)
    (hw : IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC)
    {J α : ℝ} (hJ : 0 < J) (hα : 0 < α)
    (hshape : ∀ v ∈ cellsMeeting T U, Metric.diam (starCell T v) ≤ J * (volume (starCell T v)).toReal ^ α)
    {uD : closedCellsMeeting T U → ℝ} (hcase : Case54 μ ν uC uD) (hε3 : meshReal T U < 1 / 3)
    (hsmall : (d * holderSeminorm uC V (1 - δ) ^ 2 + supNormGrad uC V ^ 2) * (3 * meshReal T U) ^ (2 * (1 - δ)) ≤
      d / 4) (v : closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ shapeConstant (domainDiam V) (gammaConst d (supNormGrad uC V)
      (holderSeminorm uC V (1 - δ))) J (domainArea V μ) α (1 - δ) * meshReal T U ^ (1 - δ) *
        Real.log (meshReal T U)⁻¹ := by
  have hfin : GraphLocallyFinite (withDomain T V (S.covers.mono S.V_subset_D).1) := S.locallyFinite
  have hε := S.meshReal_pos
  have hα1 : 1 - δ ≤ 1 := by linarith [S.delta_pos]
  have hshape' : ∀ v ∈ cellsMeeting T U,
      Metric.ediam (starCell T v) ≤ ENNReal.ofReal J * volume (starCell T v) ^ α := fun v hv =>
    (Revised.ediam_le_iff_diam_le (Revised.isBounded_starCell S.isBounded_cells v) hJ hα).2 (hshape v hv)
  obtain ⟨δ₀, C₀, h₀⟩ := hμ
  rcases hcase with ⟨hT, hsolve⟩ | ⟨-, rfl, hmin⟩
  · have : Finite T.V := hT
    have hAf : (cellsMeeting T U).Finite := Set.toFinite _
    obtain ⟨δ₁, C₁, h₁⟩ := hν
    have H := S.energyHypotheses hw ⟨δ₀, C₀, h₀⟩ ⟨δ₁, C₁, Revised.decayCondition_posPart h₁⟩
      ⟨δ₁, C₁, Revised.decayCondition_negPart h₁⟩
    have hsd := Revised.solvesPrintedPDE_iff.1 hsolve
    have hsol := EnergyHypotheses.isDiscreteSolution_of_solves (T := withDomain T V (S.covers.mono S.V_subset_D).1)
      (hfin := hfin) hAf hsd
    have h := H.abs_sub_le_of_shape hfin S.one_sub_pos hα1 hε hε3.le hsmall hJ.le hα hshape'
      (H.solvable_of_finite hfin hAf) hsol hsd.2 v.2
    have h' : |Revised.extendCells T U uD v - uC (T.pos v)| ≤ shapeConstant (domainDiam V)
        (gammaConst d (supNormGrad uC V) (holderSeminorm uC V (1 - δ))) J (domainArea V μ) α (1 - δ) *
          meshReal T U ^ (1 - δ) * Real.log (meshReal T U)⁻¹ := h
    rwa [Revised.extendCells_coe] at h'
  · have hw0 : IsWeakSolution D μ 0 0 uC := by
      simpa [SignedMeasure.toJordanDecomposition_zero] using hw
    have H := S.energyHypotheses hw0 ⟨δ₀, C₀, h₀⟩ ⟨δ₀, C₀, h₀.zero_measure⟩ ⟨δ₀, C₀, h₀.zero_measure⟩
    have hfinA : ∀ v ∈ cellsMeeting T U, μ (T.cell v).carrier ≠ ⊤ := fun v hv =>
      S.measure_cell_ne_top ⟨δ₀, C₀, h₀⟩ (subset_closedCellsMeeting T U hv)
    have hcm := isCellMinimizer_of_isMinimizerAmong (T := withDomain T V (S.covers.mono S.V_subset_D).1) hfin
      hfinA (φ := fun v => uC (T.pos v)) (H.cellEnergy_lt_top hfin subset_rfl) hmin
    have hsol0 := hcm.isDiscreteSolution ((H.mesh.cellsAccessible H.setup H.subset).mono subset_rfl)
      ⟨supAbs uC V, fun v hv => H.abs_uC_le (Or.inr hv)⟩
    have hzero : cellSource T (0 : Measure (Euc d)) 0 = 0 := by
      funext w
      simp [cellSource, cellMass]
    have hsol : IsDiscreteSolution (withDomain T V (S.covers.mono S.V_subset_D).1) hfin (cellKilling T μ)
        (cellsMeeting T U) (cellSource T 0 0) (extendZero _ uD) := by
      rw [hzero]
      exact hsol0
    have h := H.abs_sub_le_of_shape hfin S.one_sub_pos hα1 hε hε3.le hsmall hJ.le hα hshape'
      (EnergyHypotheses.solvable_zero (hfin := hfin) H) hsol hcm.boundary v.2
    have h' : |extendZero _ uD v - uC (T.pos v)| ≤ shapeConstant (domainDiam V)
        (gammaConst d (supNormGrad uC V) (holderSeminorm uC V (1 - δ))) J (domainArea V μ) α (1 - δ) *
          meshReal T U ^ (1 - δ) * Real.log (meshReal T U)⁻¹ := h
    rwa [extendZero_coe] at h'

end Setting4

/-! ## Theorem 5.6 and Remark 5.7 -/

/-- `A_K = {v ∈ V̄[U] : Vol_d(P_v) < ε^K}` (5.54). -/
def thinSet (T : OrthogonalTiling d) (U : Set (Euc d)) (ε K : ℝ) : Set T.V :=
  {v | v ∈ closedCellsMeeting T U ∧ (volume (T.cell v).carrier).toReal < ε ^ K}

/-- `sup{diam(Q_L) : L a connected component of A}` (the components of the subgraph induced by `A`; `sup ∅ = 0`): `R_K` of
(5.54) for `A = A_K`, `D_A` of (3.37). -/
noncomputable def componentDiamSup (T : OrthogonalTiling d) (A : Set T.V) : ℝ :=
  ⨆ C : (CellGeometry.inducedGraph T A).ConnectedComponent, Metric.diam (starRegion T (CellGeometry.componentSet C))

/-- The constant `C_1` of Theorem 5.6, a function of `(M_f, M_b, M_{u_C}, M_{∇u_C}, M_δ̄, U, V, d)`. -/
noncomputable def thm56C1 (_Mf Mb _Mu Mg Md : ℝ) (_U V : Set (Euc d)) : ℝ :=
  (2 * domainDiam V * √(gammaConst d Mg Md) + 1 + 2) * (Real.logb 2 ((volume V).toReal * (1 + Mb) + 1) + 4) /
    Real.log 2

lemma componentDiamSup_nonneg (T : OrthogonalTiling d) (A : Set T.V) : 0 ≤ componentDiamSup T A :=
  Real.iSup_nonneg fun _ => Metric.diam_nonneg

lemma bddAbove_componentDiam {T : OrthogonalTiling d} (hb : Bornology.IsBounded (⋃ v, (T.cell v).carrier))
    (A : Set T.V) : BddAbove (Set.range fun C : (CellGeometry.inducedGraph T A).ConnectedComponent =>
      Metric.diam (starRegion T (CellGeometry.componentSet C))) :=
  ⟨Metric.diam (⋃ v, (T.cell v).carrier), by
    rintro _ ⟨C, rfl⟩
    exact Metric.diam_mono (starRegion_subset_iUnion _) hb⟩

/-- **Remark 5.7**: for `A = ∅` the supremum `R_K` vanishes. -/
lemma componentDiamSup_eq_zero_of_empty {T : OrthogonalTiling d} {A : Set T.V} (hA : A = ∅) :
    componentDiamSup T A = 0 := by
  subst hA
  have : IsEmpty (CellGeometry.inducedGraph T (∅ : Set T.V)).ConnectedComponent :=
    ⟨fun C => by
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h v => exact v.2⟩
  exact Real.iSup_of_isEmpty _

/-- The component of `x` in `A' ⊆ A` lies in the component of `x` in `A`. -/
lemma componentOf_subset_componentSet {T : OrthogonalTiling d} {A' A : Set T.V} (h : A' ⊆ A) (x : A') :
    componentOf T A' x ⊆ CellGeometry.componentSet ((CellGeometry.inducedGraph T A).connectedComponentMk ⟨x, h x.2⟩) := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨⟨a, h a.2⟩, ?_, rfl⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
  let φ : CellGeometry.inducedGraph T A' →g CellGeometry.inducedGraph T A :=
    { toFun := fun y => ⟨y, h y.2⟩
      map_rel' := fun {y z} hyz => hyz }
  exact SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact ha).map φ)

namespace Setting4

variable {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ} (S : Setting4 T U V D δ uC)
include S

/-- **Theorem 5.6, (5.55)** for one finite tiling, with the constants `thm56C1` and `C_2 = lemma51Const`. -/
theorem thm56 {b f : Euc d → ℝ} (hb : DensityData D b f) (hw : IsWeakSolutionDensity D b f uC) [Finite T.V]
    (hε3 : meshReal T U < 1 / 3)
    (hsmall : 4 * (d * holderSeminorm uC V (1 - δ) ^ 2 + linftyNorm (gradient uC) V ^ 2) *
      meshReal T U ^ (2 * (1 - δ)) < d)
    {uD : closedCellsMeeting T U → ℝ} (hsys : SolvesCellSystem T U b f uC uD) {K : ℝ} (hK : 1 ≤ K)
    (v : closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ thm56C1 (linftyNorm f V) (linftyNorm b V) (linftyNorm uC V) (linftyNorm (gradient uC) V)
        (holderSeminorm uC V (1 - δ)) U V * K * meshReal T U ^ (1 - δ) * Real.log (meshReal T U)⁻¹ +
      lemma51Const (linftyNorm uC V) (linftyNorm (gradient uC) V) (linftyNorm b V) (linftyNorm f V) U V *
        componentDiamSup T (thinSet T U (meshReal T U) K) := by
  have H := S.energyHypotheses51 hb hw
  have hfin : GraphLocallyFinite (withDomain T V (S.covers.mono S.V_subset_D).1) := S.locallyFinite
  have hAf : (cellsMeeting T U).Finite := Set.toFinite _
  obtain ⟨hsol, hbd⟩ := S.isDiscreteSolution_of_solves hb hsys
  set ε := meshReal T U with hεdef
  have hε : 0 < ε := S.meshReal_pos
  have hε1 : ε < 1 := by linarith
  have hα1 : 1 - δ ≤ 1 := by linarith [S.delta_pos]
  set Mu := linftyNorm uC V
  set Mg := linftyNorm (gradient uC) V
  set Md := holderSeminorm uC V (1 - δ)
  set Mb := linftyNorm b V
  set Mf := linftyNorm f V
  have hMu : 0 ≤ Mu := linftyNorm_nonneg _ _
  have hMg : 0 ≤ Mg := linftyNorm_nonneg _ _
  have hMb : 0 ≤ Mb := linftyNorm_nonneg _ _
  have hMf : 0 ≤ Mf := linftyNorm_nonneg _ _
  have hsmall' : gammaConst d Mg Md * ε ^ (2 * (1 - δ)) ≤ d / 4 := by
    unfold gammaConst
    linarith
  set RK := componentDiamSup T (thinSet T U ε K) with hRK
  set R := min RK (Metric.diam V) with hRdef
  have hR0 : 0 ≤ R := le_min (componentDiamSup_nonneg _ _) Metric.diam_nonneg
  have hρ : 0 < frontierDist U V / 2 := by have := S.frontierDist_pos; positivity
  -- the components of the library's thin set lie in components of `A_K`
  have hR : ∀ x : {v | v ∈ cellsMeeting T U ∧ volume (T.cell v).carrier < ENNReal.ofReal (ε ^ K)},
      Metric.ediam (starRegion T (componentOf T _ x)) ≤ ENNReal.ofReal R := by
    intro x
    have hsub : {v | v ∈ cellsMeeting T U ∧ volume (T.cell v).carrier < ENNReal.ofReal (ε ^ K)} ⊆
        thinSet T U ε K := fun w hw =>
      ⟨subset_closedCellsMeeting T U hw.1, (ENNReal.lt_ofReal_iff_toReal_lt (T.cell w).compact.measure_lt_top.ne).1
        hw.2⟩
    have hcomp := componentOf_subset_componentSet hsub x
    have hQ1 : starRegion T (componentOf T _ x) ⊆ starRegion T (CellGeometry.componentSet
        ((CellGeometry.inducedGraph T (thinSet T U ε K)).connectedComponentMk ⟨x, hsub x.2⟩)) :=
      biUnion_subset_biUnion_left hcomp
    have hQV : starRegion T (componentOf T _ x) ⊆ V :=
      (biUnion_subset_biUnion_left ((componentOf_subset x).trans fun w hw => hw.1)).trans
        S.meshCondition.starRegion_subset
    rw [← ofReal_diam_starRegion S.isBounded_cells, hRdef, ENNReal.ofReal_min]
    refine le_min (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal (Metric.diam_mono hQV S.isBounded_V))
    exact (Metric.diam_mono hQ1 (isBounded_starRegion S.isBounded_cells _)).trans
      (le_ciSup (bddAbove_componentDiam S.isBounded_cells _) _)
  have h := H.abs_sub_le_of_power_thin hfin S.one_sub_pos hα1 hε (by linarith) hsmall' hK hMf hMb hρ
    S.cthickening_subset (fun w hw => S.abs_cellSource_le hb (subset_closedCellsMeeting T U hw))
    (fun w hw => S.cellKilling_le hb (subset_closedCellsMeeting T U hw)) hR0 hR (H.solvable_of_finite hfin hAf)
    hsol hbd v.2
  have h' : |extendZero _ uD v - uC (T.pos v)| ≤ (2 * domainDiam V * √(gammaConst d Mg Md) + 1 + 2) *
      (|Real.logb 2 (domainArea V (hb.μ V))| + 4) * (K * (ε ^ (1 - δ) * Real.logb 2 ε⁻¹)) +
      max Mg (2 * Mu / (frontierDist U V / 2)) * R + (Mf + Mb * Mu) * (R ^ 2 / d) := h
  rw [extendZero_coe, frontierDist_two_mul _ S.frontierDist_pos] at h'
  -- the first term
  have hA : (2 * domainDiam V * √(gammaConst d Mg Md) + 1 + 2) * (|Real.logb 2 (domainArea V (hb.μ V))| + 4) *
      (K * (ε ^ (1 - δ) * Real.logb 2 ε⁻¹)) ≤
      thm56C1 Mf Mb Mu Mg Md U V * K * ε ^ (1 - δ) * Real.log ε⁻¹ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hA1 : 1 ≤ domainArea V (hb.μ V) := by
      unfold domainArea
      have h1 : 0 ≤ (volume V).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ (hb.μ V V).toReal := ENNReal.toReal_nonneg
      linarith
    have hAle : domainArea V (hb.μ V) ≤ (volume V).toReal * (1 + Mb) + 1 := by
      have := hb.toReal_μ_le S.V_subset_D S.isOpen_V.measurableSet S.isBounded_V.measure_lt_top
      unfold domainArea
      nlinarith
    have hlogA : |Real.logb 2 (domainArea V (hb.μ V))| ≤ Real.logb 2 ((volume V).toReal * (1 + Mb) + 1) := by
      rw [abs_of_nonneg (Real.logb_nonneg (by norm_num) hA1)]
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hAle
    have hpos : 0 ≤ K * (ε ^ (1 - δ) * Real.logb 2 ε⁻¹) := by
      have : 0 ≤ Real.logb 2 ε⁻¹ := Real.logb_nonneg (by norm_num) (one_le_inv_iff₀.2 ⟨hε, hε1.le⟩)
      have : 0 ≤ ε ^ (1 - δ) := Real.rpow_nonneg hε.le _
      have : 0 ≤ K := by linarith
      positivity
    calc (2 * domainDiam V * √(gammaConst d Mg Md) + 1 + 2) * (|Real.logb 2 (domainArea V (hb.μ V))| + 4) *
          (K * (ε ^ (1 - δ) * Real.logb 2 ε⁻¹))
        ≤ (2 * domainDiam V * √(gammaConst d Mg Md) + 1 + 2) *
            (Real.logb 2 ((volume V).toReal * (1 + Mb) + 1) + 4) * (K * (ε ^ (1 - δ) * Real.logb 2 ε⁻¹)) := by
          have hDh : 0 ≤ 2 * domainDiam V * √(gammaConst d Mg Md) + 1 + 2 := by
            have := (zero_le_one).trans (one_le_domainDiam V)
            positivity
          gcongr
      _ = thm56C1 Mf Mb Mu Mg Md U V * K * ε ^ (1 - δ) * Real.log ε⁻¹ := by
          unfold thm56C1
          simp only [Real.logb]
          field_simp
  -- the second term
  have hB : max Mg (4 * Mu / frontierDist U V) * R + (Mf + Mb * Mu) * (R ^ 2 / d) ≤
      lemma51Const Mu Mg Mb Mf U V * RK := by
    have hRK0 : 0 ≤ RK := componentDiamSup_nonneg _ _
    have hRK : R ≤ RK := min_le_left _ _
    have hRV : R ≤ Metric.diam V := min_le_right _ _
    have hd0 : (0 : ℝ) < d := by exact_mod_cast S.one_le_d
    have hκ : 0 ≤ Mf + Mb * Mu := by positivity
    have hLC : 0 ≤ max Mg (4 * Mu / frontierDist U V) := le_max_of_le_left hMg
    have h3 : (Mf + Mb * Mu) * (R ^ 2 / d) ≤ (Mf + Mb * Mu) * Metric.diam V / d * RK := by
      rw [show (Mf + Mb * Mu) * Metric.diam V / d * RK = (Mf + Mb * Mu) * (Metric.diam V * RK / d) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      refine div_le_div_of_nonneg_right ?_ hd0.le
      rw [sq]
      exact mul_le_mul hRV hRK hR0 Metric.diam_nonneg
    have h4 : max Mg (4 * Mu / frontierDist U V) * R ≤ max Mg (4 * Mu / frontierDist U V) * RK :=
      mul_le_mul_of_nonneg_left hRK hLC
    rw [lemma51Const, show (max Mg (4 * Mu / frontierDist U V) + (Mf + Mb * Mu) * Metric.diam V / d) * RK =
      max Mg (4 * Mu / frontierDist U V) * RK + (Mf + Mb * Mu) * Metric.diam V / d * RK by ring]
    linarith
  linarith [h', hA, hB]

/-- **Remark 5.7**, the claim presupposed by "if `K` is chosen large enough so that `A_K` is empty": for a finite tiling
and `0 < ε < 1` there is `K ≥ 1` with `A_K = ∅`. -/
theorem exists_thinSet_eq_empty [Finite T.V] : ∃ K : ℝ, 1 ≤ K ∧ thinSet T U (meshReal T U) K = ∅ := by
  have hε := S.meshReal_pos
  have hε1 : meshReal T U < 1 := S.meshReal_lt_one
  rcases isEmpty_or_nonempty T.V with hV | hV
  · exact ⟨1, le_rfl, Set.eq_empty_of_forall_notMem fun v _ => hV.false v⟩
  · have := Fintype.ofFinite T.V
    obtain ⟨w, -, hw⟩ := Finset.exists_min_image Finset.univ (fun v => (volume (T.cell v).carrier).toReal)
      Finset.univ_nonempty
    have hm : 0 < (volume (T.cell w).carrier).toReal :=
      ENNReal.toReal_pos (volume_cell_pos T w).ne' (T.cell w).compact.measure_lt_top.ne
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hm hε1
    refine ⟨max 1 n, le_max_left _ _, Set.eq_empty_of_forall_notMem fun v hv => ?_⟩
    have h1 : meshReal T U ^ (max 1 (n : ℝ)) ≤ meshReal T U ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1.le (le_max_right _ _)
    rw [Real.rpow_natCast] at h1
    have := hw v (Finset.mem_univ v)
    linarith [hv.2]

end Setting4

/-! ## Lemma 5.3 -/

section Lemma53

variable (T : OrthogonalTiling d)

/-- `‖e‖ = ‖v - w‖` on `e = {v, w}`. -/
noncomputable def edgeLength : Sym2 T.V → ℝ :=
  Sym2.lift ⟨fun v w => ‖T.pos v - T.pos w‖, fun _ _ => norm_sub_rev _ _⟩

/-- `Q_e = Q_{v,w} = Conv(v, P_v ∩ P_w) ∪ Conv(w, P_v ∩ P_w)` (1.1), BRG's `dualPolytope`. -/
def edgeDual : Sym2 T.V → Set (Euc d) :=
  Sym2.lift ⟨fun v w => T.toTilingData.dualPolytope v w, fun v w => T.toTilingData.dualPolytope_symm v w⟩

variable {T}

/-- `|∇f(e)| = |f(w) - f(v)|` on `e = {v, w}`. -/
noncomputable def edgeGradAbs (f : T.V → ℝ) : Sym2 T.V → ℝ :=
  Sym2.lift ⟨fun v w => |f w - f v|, fun _ _ => abs_sub_comm _ _⟩

/-- **Lemma 5.3** (= [BRG25, Lemma 3.5]), with unordered edges: if `‖e‖ ≤ δ` on `Ē[A]` and
`E_δ = {e ∈ Ē[A] : |∇f(e)| > δ}`, then `d ∑_{e ∈ E_δ} Vol_d(Q_e) ≤ D(f, Ē[A])`. -/
theorem dim_mul_tsum_volume_edgeDual_le (hd : 1 ≤ d) (A : Set T.V) (g : T.V → ℝ) (δ : ℝ)
    (hδ : ∀ e ∈ touchingEdges T A, edgeLength T e ≤ δ) :
    (d : ℝ≥0∞) * ∑' e : {e : Sym2 T.V // e ∈ touchingEdges T A ∧ δ < edgeGradAbs g e}, volume (edgeDual T e) ≤
      dirichletEnergyOn T g (touchingEdges T A) := by
  set E := {e : Sym2 T.V // e ∈ touchingEdges T A ∧ δ < edgeGradAbs g e}
  let o : E → T.V × T.V := fun e => Quot.out e.1
  have ho : ∀ e : E, s((o e).1, (o e).2) = e.1 := fun e => Quot.out_eq e.1
  have hinj : Function.Injective o := fun e e' h => Subtype.ext ((ho e).symm.trans (h ▸ ho e'))
  set S : Set (T.V × T.V) := Set.range o
  have hmem : ∀ e : E, touchingEdge T A (o e).1 (o e).2 := fun e => by
    rw [← mk_mem_touchingEdges, ho]
    exact e.2.1
  have hS : CellGeometry.IsOrientedEdgeSet S := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨e, rfl⟩
      exact (hmem e).1
    · rintro _ ⟨e, rfl⟩ ⟨e', he'⟩
      have h1 : e' = e := by
        apply Subtype.ext
        rw [← ho e', ← ho e, he', Prod.fst_swap, Prod.snd_swap]
        exact Sym2.eq_swap
      rw [h1] at he'
      have h2 : (o e).1 = (o e).2 := by
        have := congrArg Prod.fst he'
        simpa using this
      exact T.toTilingData.adj_irrefl _ (h2 ▸ (hmem e).1)
  have hA : ∀ p ∈ S, touchingEdge T A p.1 p.2 := by
    rintro _ ⟨e, rfl⟩
    exact hmem e
  have hnorm : ∀ p ∈ S, ‖T.pos p.2 - T.pos p.1‖ ≤ δ := by
    rintro _ ⟨e, rfl⟩
    have := hδ _ (mk_mem_touchingEdges.2 (hmem e))
    have h' : ‖T.pos (o e).1 - T.pos (o e).2‖ ≤ δ := this
    rwa [norm_sub_rev] at h'
  have hlarge : ∀ p ∈ S, δ < |g p.1 - g p.2| := by
    rintro _ ⟨e, rfl⟩
    have := e.2.2
    rw [← ho e] at this
    have h' : δ < |g (o e).2 - g (o e).1| := this
    rwa [abs_sub_comm] at h'
  have hlib := dim_mul_tsum_dualVolume_le_edgeEnergy hd hS hA hnorm hlarge
  rw [dirichletEnergyOn_touchingEdges]
  refine le_trans (le_of_eq ?_) hlib
  congr 1
  rw [← (Equiv.ofInjective o hinj).tsum_eq]
  refine tsum_congr fun e => ?_
  simp only [Equiv.ofInjective_apply]
  rw [T.toTilingData.dualVolume_eq_volume, ← ho e]
  rfl

end Lemma53

end ParameterizedWalk.Revised.S35
