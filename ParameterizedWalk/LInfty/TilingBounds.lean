import ParameterizedWalk.LInfty.EnergyBridge
import ParameterizedWalk.LInfty.VolumeBound
import ParameterizedWalk.LInfty.TwoDimensional

/-!
# The bounds of §5 for one tiling, under the hypotheses of §4

Under `EnergyHypotheses` (setup (S), mesh (M), constants (4.4), weak equation (WS), decay), with `A = V[U]`,
`b = μ(P_·)`, `f = ν(P_·)`, `φ = u_C ∘ pos`:

* `EnergyHypotheses.cellEnergyBound`: (5.C1) from Cor 4.G, with `Γ = d M_δ² + M_g²`;
* `EnergyHypotheses.solvable_of_finite`, `.solvable_zero`: Lemma 4.D(f) in the form needed by the iteration;
* `EnergyHypotheses.abs_sub_le_of_shape` (Paper Thm 5.4, (5.27));
* `EnergyHypotheses.abs_sub_le_of_volume` (Paper Thm 5.5, (5.65));
* `EnergyHypotheses.abs_sub_le_of_thin` (Paper Thm 5.6, (5.55));
* `EnergyHypotheses.abs_sub_le_two_dim` (Paper Prop 5.2, (5.15)).
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk CellGeometry

variable {d : ℕ} {T : OrthogonalTiling d} {U V D : Set (Euc d)} {ε : ℝ} {uC : Euc d → ℝ} {Mu Mg Md α : ℝ}
  {μ ν₁ ν₂ : Measure (Euc d)}

/-- `D̂ = max(1, diam D)` (blueprint W3, §5.3, with `D` in place of `V`). -/
noncomputable def domainDiam (D : Set (Euc d)) : ℝ := max 1 (Metric.diam D)

/-- `A* = Vol(D) + μ(D) + 1` (blueprint W3, (5.45), with `D` in place of `V`). -/
noncomputable def domainArea (D : Set (Euc d)) (μ : Measure (Euc d)) : ℝ :=
  (volume D).toReal + (μ D).toReal + 1

/-- `Γ = d M_δ² + M_g²` (blueprint W3, §5.3). -/
noncomputable def gammaConst (d : ℕ) (Mg Md : ℝ) : ℝ := d * Md ^ 2 + Mg ^ 2

lemma one_le_domainDiam (D : Set (Euc d)) : 1 ≤ domainDiam D := le_max_left _ _

lemma domainArea_pos (D : Set (Euc d)) (μ : Measure (Euc d)) : 0 < domainArea D μ := by
  unfold domainArea
  positivity

lemma gammaConst_nonneg (d : ℕ) (Mg Md : ℝ) : 0 ≤ gammaConst d Mg Md := by
  unfold gammaConst
  positivity

/-- A discrete solution depends only on the values on `B₁A`. -/
lemma IsDiscreteSolution.congr {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V} {f u u' : T.V → ℝ}
    (hu : IsDiscreteSolution T hfin b A f u) (h : EqOn u u' (T.closedVertexSet A)) :
    IsDiscreteSolution T hfin b A f u' := by
  obtain ⟨M, hM⟩ := hu.bounded
  refine ⟨⟨M, fun v hv => by rw [← h hv]; exact hM v hv⟩, (cellEnergy_congr h).symm.trans_lt hu.energy_lt_top,
    fun ψ hψ => ?_⟩
  rw [← cellForm_congr h (fun _ _ => rfl)]
  exact hu.weak ψ hψ

/-- `u` on `B₁A`, and `φ` elsewhere. -/
noncomputable def closedExtend (T : OrthogonalTiling d) (A : Set T.V) (φ u : T.V → ℝ) (v : T.V) : ℝ := by
  classical exact if v ∈ T.closedVertexSet A then u v else φ v

lemma closedExtend_of_mem {A : Set T.V} {φ u : T.V → ℝ} {v : T.V} (hv : v ∈ T.closedVertexSet A) :
    closedExtend T A φ u v = u v := by
  simp [closedExtend, hv]

lemma closedExtend_of_notMem {A : Set T.V} {φ u : T.V → ℝ} {v : T.V} (hv : v ∉ T.closedVertexSet A) :
    closedExtend T A φ u v = φ v := by
  simp [closedExtend, hv]

/-- The normal form of a discrete solution with boundary values `φ`: it equals `φ` off `A`. -/
lemma IsDiscreteSolution.closedExtend {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}
    {f u φ : T.V → ℝ} (hu : IsDiscreteSolution T hfin b A f u)
    (hbd : ∀ v ∈ T.vertexBoundary A, u v = φ v) :
    IsDiscreteSolution T hfin b A f (ParameterizedWalk.closedExtend T A φ u) ∧
      ∀ v ∉ A, ParameterizedWalk.closedExtend T A φ u v = φ v := by
  refine ⟨hu.congr fun v hv => (closedExtend_of_mem hv).symm, fun v hv => ?_⟩
  by_cases hvc : v ∈ T.closedVertexSet A
  · rw [closedExtend_of_mem hvc]
    exact hbd v (hvc.resolve_left hv)
  · exact closedExtend_of_notMem hvc

namespace EnergyHypotheses

variable (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂) (hfin : GraphLocallyFinite T)
include H

/-- The cells of `V[U]` are essentially covered. -/
lemma essentiallyCovered {v : T.V} (hv : v ∈ cellsMeeting T U) : EssentiallyCovered T v :=
  essentiallyCovered_of_zeroPerimeter H.setup.two_le H.setup.covers.2 H.setup.isOpen H.setup.domain_eq
    (H.cell_subset_D Subset.rfl hv)

/-- `∑_{v ∈ W} μ(P_v) = μ(P_W)`, with the killing as the summand. -/
lemma tsum_killing_eq {W : Set T.V} (hW : W ⊆ cellsMeeting T U) :
    ∑' v, W.indicator (fun v => (cellKilling T μ v : ℝ≥0∞)) v = μ (⋃ v : W, (T.cell v).carrier) := by
  obtain ⟨δ, C, hμ⟩ := H.decay_μ
  rw [H.measure_iUnion_eq_tsum hW, ← tsum_subtype W fun v => (cellKilling T μ v : ℝ≥0∞)]
  refine tsum_congr fun v => ?_
  rw [cellKilling, ENNReal.coe_toNNReal
    (measure_lt_top_of_subset hμ H.setup.isBounded (H.cell_subset_D hW v.2)).ne]

/-- (5.C1) from Cor 4.G (4.G1) and (4.A1), for `e ≤ 1`, `α ≤ 1`. -/
theorem cellEnergyBound (hα : α ≤ 1) :
    CellEnergyBound T hfin (cellKilling T μ) (cellsMeeting T U) (cellSource T ν₁ ν₂) (fun v => uC (T.pos v))
      (gammaConst d Mg Md) α := by
  intro W hW u hu hoff e he he1
  have he0 := he.nonneg
  have h := H.cellEnergy_sub_le hfin hW he hu fun v hv => hoff v hv.1
  refine h.trans ?_
  set 𝒜 := massArea T (cellKilling T μ) W with h𝒜
  have hα0 := H.alpha_nonneg
  have h1 : edgeVolumeSum T W ≤ d * 𝒜 :=
    (edgeVolumeSum_le H.one_le W).trans (by gcongr; exact volume_starRegion_le_massArea W)
  have h2 : μ (⋃ v : W, (T.cell v).carrier) ≤ 𝒜 := by
    rw [← H.tsum_killing_eq hW]
    exact le_max_right _ _
  have hsq : e ^ (2 : ℝ) ≤ e ^ (2 * α) :=
    Real.rpow_le_rpow_of_exponent_ge' he0 he1 (by positivity) (by linarith)
  set a := e ^ (2 * α) with ha
  have ha0 : 0 ≤ a := by positivity
  have h3 : (Md * e ^ α) ^ 2 = Md ^ 2 * a := by
    rw [mul_pow, ha, rpow_two_mul_eq_sq he0]
  have h4 : (Mg * e) ^ 2 ≤ Mg ^ 2 * a := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa using hsq
  calc ENNReal.ofReal ((Md * e ^ α) ^ 2) * edgeVolumeSum T W +
        ENNReal.ofReal ((Mg * e) ^ 2) * μ (⋃ v : W, (T.cell v).carrier)
      ≤ ENNReal.ofReal (Md ^ 2 * a) * (d * 𝒜) + ENNReal.ofReal (Mg ^ 2 * a) * 𝒜 := by
        rw [h3]
        gcongr
    _ = ENNReal.ofReal (gammaConst d Mg Md * a) * 𝒜 := by
        rw [gammaConst, add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul, mul_assoc (d : ℝ),
          ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        ring

/-- `Vol(Q_{V[U]})`, `μ(P_{V[U]})` are at most `A*`. -/
lemma massArea_le : massArea T (cellKilling T μ) (cellsMeeting T U) ≤ ENNReal.ofReal (domainArea D μ) := by
  obtain ⟨δ, C, hμ⟩ := H.decay_μ
  have hvol : volume D ≠ ⊤ := H.setup.isBounded.measure_lt_top.ne
  have hμD : μ D ≠ ⊤ := (measure_lt_top_of_isBounded hμ H.setup.isBounded).ne
  have hsum : ENNReal.ofReal (domainArea D μ) = volume D + μ D + 1 := by
    rw [domainArea, ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvol,
      ENNReal.ofReal_toReal hμD, ENNReal.ofReal_one]
  rw [hsum]
  refine max_le ?_ ?_
  · refine (measure_mono (H.mesh.starRegion_subset.trans H.subset)).trans ?_
    calc volume D ≤ volume D + μ D := le_self_add
      _ ≤ _ := le_self_add
  · rw [H.tsum_killing_eq Subset.rfl]
    refine (measure_mono (iUnion_subset fun v => H.cell_subset_D Subset.rfl v.2)).trans ?_
    calc μ D ≤ volume D + μ D := le_add_self
      _ ≤ _ := le_self_add

/-- `diam(Q_{V[U]}) ≤ D̂`. -/
lemma ediam_starRegion_le : Metric.ediam (starRegion T (cellsMeeting T U)) ≤ ENNReal.ofReal (domainDiam D) := by
  have hD := H.setup.isBounded
  refine (Metric.ediam_mono (H.mesh.starRegion_subset.trans H.subset)).trans ?_
  rw [← ENNReal.ofReal_toReal hD.ediam_ne_top]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- `diam Q_v ≤ 3ε` on `V[U]` (blueprint W3, Thm 5.4, Step 1). -/
lemma ediam_starCell_le (hε : 0 ≤ ε) {v : T.V} (hv : v ∈ cellsMeeting T U) :
    Metric.ediam (starCell T v) ≤ ENNReal.ofReal (3 * ε) := by
  have hnear : ∀ x ∈ starCell T v, ∃ x' ∈ (T.cell v).carrier, dist x x' ≤ ε := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨x, hx, by simpa using hε⟩
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
      rcases T.toTilingData.dualPolytope_subset_cells v w hxw with h | h
      · exact ⟨x, h, by simpa using hε⟩
      · obtain ⟨z, hzv, hzw⟩ := (show T.adj v w from hw).2.1
        exact ⟨z, hzv, H.mesh.dist_le w (mem_closed_of_adj hv hw) x h z hzw⟩
  refine Metric.ediam_le fun x hx y hy => ?_
  obtain ⟨x', hx', hxx⟩ := hnear x hx
  obtain ⟨y', hy', hyy⟩ := hnear y hy
  have hm := H.mesh.dist_le v (Or.inl hv) x' hx' y' hy'
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [dist_triangle4 x x' y' y, dist_comm y' y]

/-- Lemma 4.D(f) for the iteration, finite case. -/
lemma solvable_of_finite (hA : (cellsMeeting T U).Finite) :
    ∀ S ⊆ cellsMeeting T U, ∃ u', IsDiscreteSolution T hfin (cellKilling T μ) S (cellSource T ν₁ ν₂) u' ∧
      ∀ v ∉ S, u' v = uC (T.pos v) := by
  intro S hS
  have hacc := (H.mesh.cellsAccessible H.setup H.subset).mono hS
  obtain ⟨u, hu, hbd⟩ := exists_isDiscreteSolution_of_finite (hfin := hfin) (b := cellKilling T μ) hacc
    (hA.subset hS) (cellSource T ν₁ ν₂) (fun v => uC (T.pos v))
  exact ⟨_, (hu.closedExtend hbd).1, (hu.closedExtend hbd).2⟩

omit H in
/-- A solution of the frozen system (1.19) is a discrete solution, for finite `V[U]`. -/
lemma isDiscreteSolution_of_solves (hA : (cellsMeeting T U).Finite) {u : T.V → ℝ}
    (hu : SolvesDiscretePDE T U μ ν₁ ν₂ uC u) :
    IsDiscreteSolution T hfin (cellKilling T μ) (cellsMeeting T U) (cellSource T ν₁ ν₂) u :=
  isDiscreteSolution_of_finite hA hu.1

/-- `|u_C ∘ pos| ≤ M_u` on `B₁ V[U]`. -/
lemma abs_uC_le {v : T.V} (hv : v ∈ closedCellsMeeting T U) : |uC (T.pos v)| ≤ Mu :=
  H.regular.abs_le _ (H.mesh.pos_mem hv)

omit H in
/-- Lemma 4.D(f) for the iteration, case `ν ≡ 0`. -/
lemma solvable_zero (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ 0 0) :
    ∀ S ⊆ cellsMeeting T U, ∃ u', IsDiscreteSolution T hfin (cellKilling T μ) S (cellSource T 0 0) u' ∧
      ∀ v ∉ S, u' v = uC (T.pos v) := by
  intro S hS
  have hacc := (H.mesh.cellsAccessible H.setup H.subset).mono hS
  have hzero : cellSource T (0 : Measure (Euc d)) 0 = 0 := by
    funext v
    simp [cellSource, cellMass]
  obtain ⟨u, hu, hbd⟩ := exists_isDiscreteSolution_zero (hfin := hfin) (b := cellKilling T μ)
    (φ := fun v => uC (T.pos v)) hacc ⟨_, fun _ _ => rfl, H.cellEnergy_lt_top hfin hS⟩
    ⟨Mu, fun v hv => H.abs_uC_le (closedVertexSet_mono hS (Or.inr hv))⟩
  rw [hzero]
  exact ⟨_, (hu.closedExtend hbd).1, (hu.closedExtend hbd).2⟩

/-- **Paper Thm 5.4, (5.27)** (blueprint W3): under the shape condition (5.23) on `V[U]` and the smallness conditions (5.26),
`sup_{\overline{V[U]}} |u_D - u_C| ≤ C ε^{1-δ̄} log(1/ε)`, with `α = 1 - δ̄` and `C` independent of the tiling. -/
theorem abs_sub_le_of_shape (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hsmall : gammaConst d Mg Md * (3 * ε) ^ (2 * α) ≤ d / 4) {J β : ℝ} (hJ : 0 ≤ J) (hβ : 0 < β)
    (hshape : ∀ v ∈ cellsMeeting T U, Metric.ediam (starCell T v) ≤ ENNReal.ofReal J * volume (starCell T v) ^ β)
    (hsol : ∀ S ⊆ cellsMeeting T U, ∃ u', IsDiscreteSolution T hfin (cellKilling T μ) S (cellSource T ν₁ ν₂) u' ∧
      ∀ v ∉ S, u' v = uC (T.pos v)) {uD : T.V → ℝ}
    (huD : IsDiscreteSolution T hfin (cellKilling T μ) (cellsMeeting T U) (cellSource T ν₁ ν₂) uD)
    (hbd : ∀ v ∈ T.vertexBoundary (cellsMeeting T U), uD v = uC (T.pos v)) {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ shapeConstant (domainDiam D) (gammaConst d Mg Md) J (domainArea D μ) β α * ε ^ α *
      Real.log ε⁻¹ := by
  obtain ⟨h1, h2⟩ := huD.closedExtend hbd
  have := ParameterizedWalk.abs_sub_le_of_shape H.setup.two_le H.setup.bounded H.setup.covers.2
    (fun x hx => H.essentiallyCovered hx) (gammaConst_nonneg d Mg Md) hα0 hα1 (one_le_domainDiam D)
    H.ediam_starRegion_le H.massArea_le (domainArea_pos D μ).le hε hε3
    (fun x hx => H.ediam_starCell_le hε.le hx) hsmall hJ hβ hshape (H.cellEnergyBound hfin hα1) hsol h1 h2 v
  rwa [closedExtend_of_mem hv] at this

/-- **Paper Thm 5.5, (5.65)** (blueprint W3), the bound for one tiling: if `Vol(P_v) ≥ y` on `V[U]`, `y ≤ ½`, then
`sup_{\overline{V[U]}} |u_D - u_C| ≤ C₁ ε^{1-δ̄} log₂(1/y)`. (In Thm 5.5, `y = m_n ε_n`.) -/
theorem abs_sub_le_of_volume (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : gammaConst d Mg Md * ε ^ (2 * α) ≤ d / 4) {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2)
    (hvol : ∀ v ∈ cellsMeeting T U, ENNReal.ofReal y ≤ volume (T.cell v).carrier)
    (hsol : ∀ S ⊆ cellsMeeting T U, ∃ u', IsDiscreteSolution T hfin (cellKilling T μ) S (cellSource T ν₁ ν₂) u' ∧
      ∀ v ∉ S, u' v = uC (T.pos v)) {uD : T.V → ℝ}
    (huD : IsDiscreteSolution T hfin (cellKilling T μ) (cellsMeeting T U) (cellSource T ν₁ ν₂) uD)
    (hbd : ∀ v ∈ T.vertexBoundary (cellsMeeting T U), uD v = uC (T.pos v)) {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ (2 * domainDiam D * √(gammaConst d Mg Md) + 1 + 2) *
      (|Real.logb 2 (domainArea D μ)| + 4) * (ε ^ α * Real.logb 2 y⁻¹) := by
  obtain ⟨h1, h2⟩ := huD.closedExtend hbd
  have := abs_sub_le_of_volume_lower_bound H.setup.two_le H.setup.bounded H.setup.covers.2
    (fun x hx => H.essentiallyCovered hx) (gammaConst_nonneg d Mg Md) hα0 hα1 (one_le_domainDiam D)
    H.ediam_starRegion_le H.massArea_le (domainArea_pos D μ) hε hε1
    (H.mesh.isEffectiveMeshBound hε.le Subset.rfl) hsmall (H.cellEnergyBound hfin hα1) hsol h1 h2 hy hy2 hvol v
  rwa [closedExtend_of_mem hv] at this

/-- Lemma 4.A(b) for the vertex values: `|u_C(w) - u_C(v)| ≤ L_C ‖w - v‖` for `v ∈ V[U]`, `w ∈ \overline{V[U]}`,
`L_C = max(M_g, 2 M_u / ρ)`. -/
lemma abs_uC_sub_le {ρ : ℝ} (hρ : 0 < ρ) (hρV : Metric.cthickening (ε + ρ) U ⊆ V) {v w : T.V}
    (hv : v ∈ cellsMeeting T U) (hw : w ∈ closedCellsMeeting T U) :
    |uC (T.pos w) - uC (T.pos v)| ≤ max Mg (2 * Mu / ρ) * ‖T.pos w - T.pos v‖ :=
  H.mesh.abs_sub_le H.regular hρ hρV H.Mu_nonneg hv (H.mesh.pos_mem hw)

/-- **Paper Thm 5.6, (5.55)** (blueprint W3), with `A_y = {v ∈ V[U] : Vol(P_v) < y}` and `R` a bound of the diameters `diam(Q_L)` of
the components `L` of `A_y`, for bounded densities `|f| ≤ M_f Vol`, `b ≤ M_b Vol`. In the theorem, `y = ε^K`, and
`log₂(1/y) = K log₂(1/ε)`. -/
theorem abs_sub_le_of_thin (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : gammaConst d Mg Md * ε ^ (2 * α) ≤ d / 4) {y Mf Mb R ρ : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2)
    (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hρ : 0 < ρ) (hρV : Metric.cthickening (ε + ρ) U ⊆ V)
    (hf : ∀ v ∈ cellsMeeting T U, |cellSource T ν₁ ν₂ v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ cellsMeeting T U, (cellKilling T μ v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    (hR0 : 0 ≤ R)
    (hR : ∀ x : {v | v ∈ cellsMeeting T U ∧ volume (T.cell v).carrier < ENNReal.ofReal y},
      Metric.ediam (starRegion T (componentOf T _ x)) ≤ ENNReal.ofReal R)
    (hsol : ∀ S ⊆ cellsMeeting T U, ∃ u', IsDiscreteSolution T hfin (cellKilling T μ) S (cellSource T ν₁ ν₂) u' ∧
      ∀ v ∉ S, u' v = uC (T.pos v)) {uD : T.V → ℝ}
    (huD : IsDiscreteSolution T hfin (cellKilling T μ) (cellsMeeting T U) (cellSource T ν₁ ν₂) uD)
    (hbd : ∀ v ∈ T.vertexBoundary (cellsMeeting T U), uD v = uC (T.pos v)) {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ (2 * domainDiam D * √(gammaConst d Mg Md) + 1 + 2) *
      (|Real.logb 2 (domainArea D μ)| + 4) * (ε ^ α * Real.logb 2 y⁻¹) + max Mg (2 * Mu / ρ) * R +
      (Mf + Mb * Mu) * (R ^ 2 / d) := by
  obtain ⟨h1, h2⟩ := huD.closedExtend hbd
  have hLC : 0 ≤ max Mg (2 * Mu / ρ) := H.Mg_nonneg.trans (le_max_left _ _)
  have := abs_sub_le_of_thin_components H.setup.two_le H.setup.bounded H.setup.covers.2
    (fun x hx => H.essentiallyCovered hx) (gammaConst_nonneg d Mg Md) hα0 hα1 (one_le_domainDiam D)
    H.ediam_starRegion_le H.massArea_le (domainArea_pos D μ) hε hε1
    (H.mesh.isEffectiveMeshBound hε.le Subset.rfl) hsmall (H.cellEnergyBound hfin hα1) hsol h1 h2 hy hy2
    hMf hMb H.Mu_nonneg hLC hf hb (fun x hx => H.abs_uC_le (Or.inl hx))
    (fun x hx w hw => H.abs_uC_sub_le hρ hρV hx hw) hR0 hR v
  rwa [closedExtend_of_mem hv] at this

/-- **Paper Thm 5.6, (5.55)** (blueprint W3) as printed: for `K ≥ 1`, `ε < ½`, with `A_K = {v ∈ V[U] : Vol(P_v) < ε^K}` and
`R ≥ R_K = sup_L diam(Q_L)` over the components `L` of `A_K`,
`sup |u_D - u_C| ≤ C₁ K ε^{1-δ̄} log₂(1/ε) + L_C R + (M_f + M_b M_u) R² / d`. -/
theorem abs_sub_le_of_power_thin (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hsmall : gammaConst d Mg Md * ε ^ (2 * α) ≤ d / 4) {K Mf Mb R ρ : ℝ} (hK : 1 ≤ K)
    (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hρ : 0 < ρ) (hρV : Metric.cthickening (ε + ρ) U ⊆ V)
    (hf : ∀ v ∈ cellsMeeting T U, |cellSource T ν₁ ν₂ v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ cellsMeeting T U, (cellKilling T μ v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    (hR0 : 0 ≤ R)
    (hR : ∀ x : {v | v ∈ cellsMeeting T U ∧ volume (T.cell v).carrier < ENNReal.ofReal (ε ^ K)},
      Metric.ediam (starRegion T (componentOf T _ x)) ≤ ENNReal.ofReal R)
    (hsol : ∀ S ⊆ cellsMeeting T U, ∃ u', IsDiscreteSolution T hfin (cellKilling T μ) S (cellSource T ν₁ ν₂) u' ∧
      ∀ v ∉ S, u' v = uC (T.pos v)) {uD : T.V → ℝ}
    (huD : IsDiscreteSolution T hfin (cellKilling T μ) (cellsMeeting T U) (cellSource T ν₁ ν₂) uD)
    (hbd : ∀ v ∈ T.vertexBoundary (cellsMeeting T U), uD v = uC (T.pos v)) {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ (2 * domainDiam D * √(gammaConst d Mg Md) + 1 + 2) *
      (|Real.logb 2 (domainArea D μ)| + 4) * (K * (ε ^ α * Real.logb 2 ε⁻¹)) + max Mg (2 * Mu / ρ) * R +
      (Mf + Mb * Mu) * (R ^ 2 / d) := by
  have hy0 : 0 < ε ^ K := Real.rpow_pos_of_pos hε _
  have hy2 : ε ^ K ≤ 1 / 2 := by
    calc ε ^ K ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε (by linarith) hK
      _ = ε := Real.rpow_one _
      _ ≤ 1 / 2 := hε2.le
  have h := H.abs_sub_le_of_thin hfin hα0 hα1 hε (by linarith) hsmall hy0 hy2 hMf hMb hρ hρV hf hb hR0 hR hsol huD hbd hv
  have hlog : Real.logb 2 (ε ^ K)⁻¹ = K * Real.logb 2 ε⁻¹ := by
    rw [← Real.rpow_neg hε.le, Real.logb_rpow_eq_mul_logb_of_pos hε, Real.logb_inv]
    ring
  rw [hlog] at h
  convert h using 3
  ring

end EnergyHypotheses

/-- The constant `C'` of (5.15). -/
noncomputable def twoDimConstant (Dh Γ Astar LC κ : ℝ) : ℝ :=
  √(Dh * Γ * Astar) + 1 + LC * (4 * √2 + 1) + κ * ((4 * √2 + 1) ^ 2 / 2)

/-- **Paper Prop 5.2, (5.15)** (blueprint W3): for `d = 2` and bounded densities,
`sup_{\overline{V[U]}} |u_D - u_C| ≤ C' ε^{(2/3)(1-δ̄)}`, with `α = 1 - δ̄` and `C'` independent of the tiling. No solvability
hypothesis is needed. -/
theorem EnergyHypotheses.abs_sub_le_two_dim {T : OrthogonalTiling 2} {U V D : Set (Euc 2)} {ε : ℝ}
    {uC : Euc 2 → ℝ} {Mu Mg Md α : ℝ} {μ ν₁ ν₂ : Measure (Euc 2)}
    (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂) (hfin : GraphLocallyFinite T) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) {Mf Mb ρ : ℝ} (hMf : 0 ≤ Mf) (hMb : 0 ≤ Mb) (hρ : 0 < ρ)
    (hρV : Metric.cthickening (ε + ρ) U ⊆ V)
    (hf : ∀ v ∈ cellsMeeting T U, |cellSource T ν₁ ν₂ v| ≤ Mf * (volume (T.cell v).carrier).toReal)
    (hb : ∀ v ∈ cellsMeeting T U, (cellKilling T μ v : ℝ) ≤ Mb * (volume (T.cell v).carrier).toReal)
    {uD : T.V → ℝ}
    (huD : IsDiscreteSolution T hfin (cellKilling T μ) (cellsMeeting T U) (cellSource T ν₁ ν₂) uD)
    (hbd : ∀ v ∈ T.vertexBoundary (cellsMeeting T U), uD v = uC (T.pos v)) {v : T.V}
    (hv : v ∈ closedCellsMeeting T U) :
    |uD v - uC (T.pos v)| ≤ twoDimConstant (domainDiam D) (gammaConst 2 Mg Md) (domainArea D μ)
      (max Mg (2 * Mu / ρ)) (Mf + Mb * Mu) * ε ^ (2 * α / 3) := by
  obtain ⟨h1, h2⟩ := huD.closedExtend hbd
  set φ : T.V → ℝ := fun v => uC (T.pos v) with hφ
  set u' := closedExtend T (cellsMeeting T U) φ uD with hu'
  set Γ := gammaConst 2 Mg Md with hΓ
  have hΓ0 : 0 ≤ Γ := gammaConst_nonneg 2 Mg Md
  set Dh := domainDiam D with hDh
  have hDh0 : 0 ≤ Dh := (zero_le_one).trans (one_le_domainDiam D)
  set Astar := domainArea D μ with hAstar
  have hAstar0 : 0 < Astar := domainArea_pos D μ
  set LC := max Mg (2 * Mu / ρ) with hLC
  have hLC0 : 0 ≤ LC := H.Mg_nonneg.trans (le_max_left _ _)
  set κ := Mf + Mb * Mu with hκ
  have hκ0 : 0 ≤ κ := add_nonneg hMf (mul_nonneg hMb H.Mu_nonneg)
  set P := ε ^ (2 * α / 3) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hε _
  have hP1 : P ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have hεP : ε ≤ P := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ P := Real.rpow_le_rpow_of_exponent_ge' hε.le hε1 (by positivity) (by linarith)
  have hP3 : ε ^ (2 * α) = P ^ 3 := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    push_cast
    ring
  set c := √(Dh * Γ * Astar) + 1 with hc
  have hc0 : 0 < c := by positivity
  have hc2 : Dh * Γ * Astar ≤ c ^ 2 := by
    have h3 := Real.sq_sqrt (by positivity : 0 ≤ Dh * Γ * Astar)
    have h4 := Real.sqrt_nonneg (Dh * Γ * Astar)
    nlinarith
  -- the energy
  have hE : edgeEnergy T (cellsMeeting T U) (u' - φ) ≤ ENNReal.ofReal (Γ * P ^ 3 * Astar) := by
    refine (edgeEnergy_le_cellEnergy (hfin := hfin) (b := cellKilling T μ) _).trans
      (((H.cellEnergyBound hfin hα1) _ Subset.rfl u' h1 h2 ε (H.mesh.isEffectiveMeshBound hε.le Subset.rfl) hε1).trans ?_)
    calc ENNReal.ofReal (Γ * ε ^ (2 * α)) * massArea T (cellKilling T μ) (cellsMeeting T U)
        ≤ ENNReal.ofReal (Γ * P ^ 3) * ENNReal.ofReal Astar := by
          rw [hP3]
          exact mul_le_mul' le_rfl H.massArea_le
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hD : Dh * (Γ * P ^ 3 * Astar) ≤ (c * P) ^ 2 * P := by
    calc Dh * (Γ * P ^ 3 * Astar) = (Dh * Γ * Astar) * P ^ 3 := by ring
      _ ≤ c ^ 2 * P ^ 3 := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = _ := by ring
  -- the bound
  set R := 4 * √2 * P + ε with hR
  have hR1 : R ≤ (4 * √2 + 1) * P := by rw [hR]; nlinarith
  have hR0 : 0 ≤ R := by positivity
  have hR2 : R ^ 2 ≤ (4 * √2 + 1) ^ 2 * P := by
    calc R ^ 2 ≤ ((4 * √2 + 1) * P) ^ 2 := pow_le_pow_left₀ hR0 hR1 2
      _ = (4 * √2 + 1) ^ 2 * P ^ 2 := by ring
      _ ≤ (4 * √2 + 1) ^ 2 * P := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
  have hfinal : c * P + LC * R + κ * (R ^ 2 / (2 : ℕ)) ≤
      twoDimConstant Dh Γ Astar LC κ * P := by
    have h3 : LC * R ≤ LC * ((4 * √2 + 1) * P) := mul_le_mul_of_nonneg_left hR1 hLC0
    have h4 : κ * (R ^ 2 / (2 : ℕ)) ≤ κ * ((4 * √2 + 1) ^ 2 * P / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hκ0
      push_cast
      linarith
    calc c * P + LC * R + κ * (R ^ 2 / (2 : ℕ))
        ≤ c * P + LC * ((4 * √2 + 1) * P) + κ * ((4 * √2 + 1) ^ 2 * P / 2) := by linarith
      _ = _ := by rw [twoDimConstant]; ring
  have h0 : 0 ≤ twoDimConstant Dh Γ Astar LC κ * P := by
    rw [twoDimConstant]
    positivity
  rcases hv with hvA | hvb
  · have h5 := ParameterizedWalk.abs_sub_le_two_dim (f := cellSource T ν₁ ν₂) (u := u') (φ := φ) (b := cellKilling T μ)
      (hfin := hfin) (Bd := c * P) (ℓ := P) (Dh := Dh) (E := Γ * P ^ 3 * Astar) (ε := ε) (Mf := Mf) (Mb := Mb)
      (Mu := Mu) (LC := LC) H.setup.bounded H.setup.covers.2 (fun x hx => H.essentiallyCovered hx) h1
      (fun w hw => h2 w hw.1) (by positivity) hP0 hDh0 hε.le hMf hMb H.Mu_nonneg hLC0 H.ediam_starRegion_le hE hD
      (fun w hw => H.mesh.dist_le w hw) hf hb (fun x hx => H.abs_uC_le (Or.inl hx))
      (fun x hx w hw => H.abs_uC_sub_le hρ hρV hx hw) hvA
    have hu'v : u' v = uD v := closedExtend_of_mem (Or.inl hvA)
    rw [hu'v] at h5
    exact h5.trans hfinal
  · rw [hbd v hvb, sub_self, abs_zero]
    exact h0

end ParameterizedWalk
