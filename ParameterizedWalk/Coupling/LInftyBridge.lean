import ParameterizedWalk.Coupling.CutoffSolution
import ParameterizedWalk.LInfty.Regularity
import ParameterizedWalk.Joint.Prop62
import ParameterizedWalk.Joint.DirichletBall
import ParameterizedWalk.NonVacuity.LipschitzBall

/-!
# Blueprint (L): `LInftyInput`, from Paper §5

`LInftyInput` (`Joint/Prop62.lean`, blueprint W4 (L)) asks for `L^∞` convergence on a ball `B`, for a solution `u` on an open `D' ⊇ \overline B` only, with the minimisers on the reference graph of `U₀`. The results of
PW-WP7B concern a solution on the whole domain `D` of the tilings (`EnergySetup T D`), so they do not apply to `(B, D')` as blueprint W4 suggests. Here they are applied to `(B, D)` and the cut-off `u_C = χu`
(`Coupling/CutoffSolution.lean`), with `χ = 1` near `\overline B`. It solves the equation on `D` with a source `F` vanishing near `\overline B`, so that for small mesh the discrete equation on `V_n[B]` has no source, and the
discrete problem can be solved also for infinite tilings (where PW-WP7B's `solvable_zero` needs `ν = 0`).

* `IsDiscreteSolution.congr_source`, `EnergyHypotheses.solvable_of_source_zero`;
* `linftyConclusion_of_shape_eventually`: Paper Thm 5.4 along the sequence, with solvability for large `n` only;
* `linftyConclusion_of_cases`: the cases (A1), (A2), (A3), (B), with a source vanishing on `V_n[U]` for large `n`;
* `lInftyInput_holds`: **`LInftyInput`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

section Discrete

variable {T : OrthogonalTiling d} {hfin : GraphLocallyFinite T} {b : T.V → ℝ≥0} {A : Set T.V}

/-- A discrete solution only sees the source on `A`. -/
lemma IsDiscreteSolution.congr_source {f f' u : T.V → ℝ} (h : IsDiscreteSolution T hfin b A f u) (hff : ∀ v ∈ A, f v = f' v) :
    IsDiscreteSolution T hfin b A f' u :=
  ⟨h.bounded, h.energy_lt_top, fun ψ hψ => by
    rw [h.weak ψ hψ]
    exact tsum_congr fun v => by rw [hff v v.2]⟩

variable {U V D : Set (Euc d)} {ε Mu Mg Md α : ℝ} {uC : Euc d → ℝ} {μ ν₁ ν₂ : Measure (Euc d)}

/-- Lemma 4.D(f) for the iteration, when the source vanishes on `V[U]`. -/
lemma EnergyHypotheses.solvable_of_source_zero (H : EnergyHypotheses T U V D ε uC Mu Mg Md α μ ν₁ ν₂) (hfin : GraphLocallyFinite T)
    (h0 : ∀ v ∈ cellsMeeting T U, cellSource T ν₁ ν₂ v = 0) :
    ∀ S ⊆ cellsMeeting T U, ∃ u', IsDiscreteSolution T hfin (cellKilling T μ) S (cellSource T ν₁ ν₂) u' ∧
      ∀ v ∉ S, u' v = uC (T.pos v) := by
  intro S hS
  have hacc := (H.mesh.cellsAccessible H.setup H.subset).mono hS
  obtain ⟨u, hu, hbd⟩ := exists_isDiscreteSolution_zero (hfin := hfin) (b := cellKilling T μ)
    (φ := fun v => uC (T.pos v)) hacc ⟨_, fun _ _ => rfl, H.cellEnergy_lt_top hfin hS⟩
    ⟨Mu, fun v hv => H.abs_uC_le (closedVertexSet_mono hS (Or.inr hv))⟩
  exact ⟨_, (hu.closedExtend hbd).1.congr_source fun v hv => (h0 v (hS hv)).symm, (hu.closedExtend hbd).2⟩

end Discrete

section Sequence

variable {U D : Set (Euc d)} {G : ℕ → OrthogonalTiling d} {uC : Euc d → ℝ} {μ ν₁ ν₂ : Measure (Euc d)}

/-- **Paper Thm 5.4 along the sequence**, with the discrete problem solvable for large `n` only. -/
theorem linftyConclusion_of_shape_eventually (hS : StandingDomains d U D) (hG : IsTilingSequenceFor G D) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hu : IsC1HolderOn uC D α) (hw : IsWeakSolution D μ ν₁ ν₂ uC)
    {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ} (hμ : DecayCondition D μ δ₀ C₀) (hν₁ : DecayCondition D ν₁ δ₁ C₁)
    (hν₂ : DecayCondition D ν₂ δ₂ C₂) (hshape : ShapeCondition G)
    (hzero : ∀ᶠ n in atTop, ∀ v ∈ cellsMeeting (G n) U, cellSource (G n) ν₁ ν₂ v = 0) : LInftyConclusion G hG U uC μ ν₁ ν₂ := by
  obtain ⟨V, s, Mu, Mg, Md, hs, hseq⟩ := exists_seqHypotheses hS hG hu hw hμ hν₁ hν₂
  obtain ⟨J, β, hJ, hβ, hsh⟩ := hshape
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  have hd4 : (0 : ℝ) < d / 4 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    positivity
  intro η hη
  obtain ⟨r, hr, hK⟩ := exists_mul_rpow_mul_log_le
    (shapeConstant (domainDiam D) (gammaConst d Mg Md) J (domainArea D μ) β α) hα0 hη
  have hlim := tendsto_mesh_toReal hG
  filter_upwards [hseq, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    hlim.eventually (gt_mem_nhds hr), eventually_gamma_mul_rpow_le hG (gammaConst d Mg Md) 3 hα0 hd4, hzero]
    with n hn h1 h2 h3 h0 u hu' hbd v hv
  obtain ⟨hm, H, -⟩ := hn
  have hε := pos_mesh_toReal hd1 hm v
  exact (H.abs_sub_le_of_shape (hG.locallyFinite n) hα0 hα1 hε h1.le h3.le hJ.le hβ (fun x _ => hsh n x)
    (H.solvable_of_source_zero (hG.locallyFinite n) h0) hu' hbd hv).trans (hK _ hε h2)

/-- **The cases of Paper Thms 5.4, 5.5 and Prop 5.2** used by blueprint W4 (L): (A1) `d = 2`, (A2) finite tilings with the volume condition, (A3) the shape condition, for a bounded density; (B) finite tilings with
the shape condition. The source vanishes on `V_n[U]` for large `n`. -/
theorem linftyConclusion_of_cases (hS : StandingDomains d U D) (hG : IsTilingSequenceFor G D) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hu : IsC1HolderOn uC D α) (hw : IsWeakSolution D μ ν₁ ν₂ uC)
    {δ₀ δ₁ δ₂ C₀ C₁ C₂ : ℝ} (hμ : DecayCondition D μ δ₀ C₀) (hν₁ : DecayCondition D ν₁ δ₁ C₁)
    (hν₂ : DecayCondition D ν₂ δ₂ C₂) (hνd : HasBoundedSignedDensity D ν₁ ν₂)
    (hzero : ∀ᶠ n in atTop, ∀ v ∈ cellsMeeting (G n) U, cellSource (G n) ν₁ ν₂ v = 0)
    (hcase : (HasBoundedDensity D μ ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
      ((∀ n, Finite (G n).V) ∧ ShapeCondition G)) : LInftyConclusion G hG U uC μ ν₁ ν₂ := by
  rcases hcase with ⟨hμd, rfl | ⟨hfinite, hV⟩ | hshape⟩ | ⟨-, hshape⟩
  · exact linftyConclusion_two_dim hS hG hα0 hα1 hu hw hμ hν₁ hν₂ hμd hνd
  · have hfinA : ∀ n, (cellsMeeting (G n) U).Finite := fun n => by
      have := hfinite n
      exact Set.toFinite _
    exact linftyConclusion_of_volume hS hG hV
      (boundedDensityRegularity d D hS.two_le hS.isOpen_D hS.bounded_D μ ν₁ ν₂ uC hμd hνd hu.1 ⟨_, _, hν₁⟩ ⟨_, _, hν₂⟩ hw) hw hμ hν₁ hν₂
      fun n V ε Mu Mg Md a H => H.solvable_of_finite (hG.locallyFinite n) (hfinA n)
  · exact linftyConclusion_of_shape_eventually hS hG hα0 hα1 hu hw hμ hν₁ hν₂ hshape hzero
  · exact linftyConclusion_of_shape_eventually hS hG hα0 hα1 hu hw hμ hν₁ hν₂ hshape hzero

end Sequence

/-! ## The source near the ball -/

section Source

variable {χ u F : Euc d → ℝ} {W D : Set (Euc d)}

open Laplacian in
/-- `F = -2⟨∇χ, ∇u⟩ - uΔχ` vanishes where `χ` is locally `1`. -/
lemma cutoffSource_eq_zero_of_eq_one (hW : IsOpen W) (h1 : ∀ y ∈ W, χ y = 1) {x : Euc d} (hx : x ∈ W) : cutoffSource χ u x = 0 := by
  have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := Filter.eventuallyEq_of_mem (hW.mem_nhds hx) h1
  have hg : gradient χ x = 0 := by
    simp [gradient, hev.fderiv_eq]
  have hl : Δ χ x = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]
    simp
  simp [cutoffSource, hg, hl]

/-- A density vanishing on a measurable set has no mass there. -/
lemma posDensity_eq_zero (hWm : MeasurableSet W) (hz : ∀ x ∈ W, F x = 0) : posDensity D F W = 0 := by
  rw [posDensity, withDensity_apply _ hWm]
  have : ∫⁻ x in W, ENNReal.ofReal (F x) ∂volume.restrict D = ∫⁻ _ in W, 0 ∂volume.restrict D :=
    setLIntegral_congr_fun hWm fun x hx => by simp [hz x hx]
  rw [this]
  simp

end Source

/-- **Blueprint W4 (L), global form** (Paper Thm 5.4 under (A3), (B), Thm 5.5 under (A2), Prop 5.2 under (A1), on balls): `LInftyInput`. -/
theorem lInftyInput_holds : LInftyInput := by
  intro d U₀ D μ G A hJ δd Cd hδd hdec x₀ R D' hR hD'o hBD' hD'U c u hu hw un hun η hη
  have hG := hJ.tilings
  have hd := hJ.two_le
  have hDo := hJ.isOpen_D
  have hδ1 : δd < 1 := hdec.2.1
  have hαc : (((1 - δd).toNNReal : ℝ≥0) : ℝ) = 1 - δd := Real.coe_toNNReal _ (by linarith)
  have hα0 : 0 < (((1 - δd).toNNReal : ℝ≥0) : ℝ) := by rw [hαc]; linarith
  have hα1 : (((1 - δd).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by rw [hαc]; linarith
  have hα1' : (1 - δd).toNNReal ≤ 1 := by exact_mod_cast hα1
  rw [closure_ball x₀ hR.ne'] at hBD'
  have hD'D : D' ⊆ D := (subset_closure.trans hD'U).trans (subset_closure.trans hJ.closure_subset)
  have hBU₀ : ball x₀ R ⊆ U₀ := (ball_subset_closedBall.trans hBD').trans (subset_closure.trans hD'U)
  -- the cut-off
  obtain ⟨ε₀, hε₀, hth⟩ := (isCompact_closedBall x₀ R).exists_cthickening_subset_open hD'o hBD'
  rw [cthickening_closedBall hε₀.le hR.le] at hth
  have hε₀' : 0 < ε₀ := hε₀
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ε₀ / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  let b : ContDiffBump x₀ := ⟨R + ρ, R + 2 * ρ, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ (b : Euc d → ℝ) := b.contDiff
  have hχc : HasCompactSupport (b : Euc d → ℝ) := b.hasCompactSupport
  have hχO : tsupport (b : Euc d → ℝ) ⊆ D' := by
    rw [b.tsupport_eq]
    refine (closedBall_subset_closedBall ?_).trans hth
    change R + 2 * ρ ≤ ε₀ + R
    rw [hρ]
    linarith
  have hχ1 : ∀ y ∈ ball x₀ (R + ρ), (b : Euc d → ℝ) y = 1 := fun y hy => b.one_of_mem_closedBall (ball_subset_closedBall hy)
  -- the cut-off solution on `D`
  obtain ⟨χ, hχdef⟩ : ∃ χ : Euc d → ℝ, χ = b := ⟨_, rfl⟩
  rw [← hχdef] at hχ hχc hχO hχ1
  have hF := continuous_cutoffSource hD'o hu.1 hχ hχO
  obtain ⟨M, hM⟩ := (hasCompactSupport_cutoffSource (u := u) hχc).exists_bound_of_continuous hF
  have hM' : ∀ x, |cutoffSource χ u x| ≤ M := hM
  have hMn : ∀ x, |(-cutoffSource χ u) x| ≤ M := fun x => by simpa using hM' x
  have huC : IsC1HolderOn (fun y => χ y * u y) D (1 - δd).toNNReal := hu.cutoff_mul hDo hD'o hχ hχO hα1'
  have hwC := isWeakSolution_cutoff (D := D) hD'o hu.1 hw hχ hχc hχO
  have hνd := hasBoundedSignedDensity_posDensity (D := D) hF hM'
  obtain ⟨C₁, hν₁⟩ := decayCondition_posDensity D (cutoffSource χ u) hM'
  obtain ⟨C₂, hν₂⟩ := decayCondition_posDensity D (-cutoffSource χ u) hMn
  have hμ' : DecayCondition D ((c : ℝ≥0∞) • μ) δd ((c + 1) * Cd) := by
    obtain ⟨h0, h1, hC, hball⟩ := hdec
    refine ⟨h0, h1, by positivity, fun z hz r hr hr1 => ?_⟩
    have hcr : 0 ≤ Cd * r ^ ((d : ℝ) - δd) := by positivity
    calc ((c : ℝ≥0∞) • μ) (ball z r) = (c : ℝ≥0∞) * μ (ball z r) := by simp
      _ ≤ ENNReal.ofReal (c + 1) * ENNReal.ofReal (Cd * r ^ ((d : ℝ) - δd)) := by
        refine mul_le_mul' ?_ (hball z hz r hr hr1)
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal ((c + 1) * Cd * r ^ ((d : ℝ) - δd)) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hS : StandingDomains d (ball x₀ R) D := ⟨hd, isLipschitzDomain_ball (by omega) x₀ hR, isBounded_ball, hDo, hJ.bounded_D,
    by
      rw [closure_ball x₀ hR.ne']
      exact hBD'.trans hD'D⟩
  -- the mesh
  have hmesh : ∀ᶠ n in atTop, (G n).mesh ≠ ⊤ ∧ 2 * (G n).mesh.toReal < ρ := by
    filter_upwards [eventually_mesh_ne_top hG, (tendsto_mesh_toReal hG).eventually (gt_mem_nhds (show 0 < ρ / 2 by positivity))] with n h1 h2
    exact ⟨h1, by linarith⟩
  -- the positions near the ball
  have hnear : ∀ n, (G n).mesh ≠ ⊤ → 2 * (G n).mesh.toReal < ρ → ∀ w ∈ closedCellsMeeting (G n) (ball x₀ R), ∀ y ∈ ((G n).cell w).carrier, y ∈ ball x₀ (R + ρ) := by
    intro n h1 h2 w hw y hy
    obtain ⟨z, hz, hyz⟩ := exists_dist_le_two_mesh_of_mem_closedCellsMeeting (G n) hw h1 hy
    rw [mem_ball] at hz ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ < R + ρ := by linarith
  -- no source on `V_n[B]`
  have hFball : ∀ x ∈ ball x₀ (R + ρ), cutoffSource χ u x = 0 := fun x hx => cutoffSource_eq_zero_of_eq_one isOpen_ball hχ1 hx
  have hzero : ∀ᶠ n in atTop, ∀ v ∈ cellsMeeting (G n) (ball x₀ R),
      cellSource (G n) (posDensity D (cutoffSource χ u)) (posDensity D (-cutoffSource χ u)) v = 0 := by
    filter_upwards [hmesh] with n hn v hv
    have hsub : ((G n).cell v).carrier ⊆ ball x₀ (R + ρ) := fun y hy => hnear n hn.1 hn.2 v (Or.inl hv) y hy
    have h₁ : posDensity D (cutoffSource χ u) ((G n).cell v).carrier = 0 :=
      measure_mono_null hsub (posDensity_eq_zero isOpen_ball.measurableSet hFball)
    have h₂ : posDensity D (-cutoffSource χ u) ((G n).cell v).carrier = 0 :=
      measure_mono_null hsub (posDensity_eq_zero isOpen_ball.measurableSet fun x hx => by simp [hFball x hx])
    simp [cellSource, cellMass, h₁, h₂]
  -- the cases
  have hcase : (HasBoundedDensity D ((c : ℝ≥0∞) • μ) ∧ (d = 2 ∨ ((∀ n, Finite (G n).V) ∧ VolumeCondition G) ∨ ShapeCondition G)) ∨
      ((∀ n, Finite (G n).V) ∧ ShapeCondition G) := by
    rcases hJ.case with ⟨hμ, hc⟩ | hc
    · refine Or.inl ⟨⟨fun _ => c, measurable_const, fun _ => c.coe_nonneg, ⟨c, fun _ => le_rfl⟩, ?_⟩, hc⟩
      rw [hμ, withDensity_const, ENNReal.ofReal_coe_nnreal]
    · exact Or.inr hc
  have hconcl := linftyConclusion_of_cases hS hG hα0 hα1 huC hwC hμ' hν₁ hν₂ hνd hzero hcase
  obtain ⟨V, s, Mu, Mg, Md, hs, hseq⟩ := exists_seqHypotheses hS hG huC hwC hμ' hν₁ hν₂
  -- the discrete problem
  filter_upwards [hun, hseq, hconcl η hη, hmesh, hzero] with n hmin hn hc hm hsrc v hv
  obtain ⟨-, H, -⟩ := hn
  have hfin := hG.locallyFinite n
  have hAU : cellsMeeting (G n) (ball x₀ R) ⊆ cellsMeeting (G n) U₀ := fun _ hv => hv.mono (inter_subset_inter_right _ hBU₀)
  have hkill : (fun v : closedCellsMeeting (G n) U₀ => c * refKilling (G n) U₀ μ v) =
      fun v : closedCellsMeeting (G n) U₀ => cellKilling (G n) ((c : ℝ≥0∞) • μ) v := by
    funext v
    simp [refKilling, cellKilling, ENNReal.toNNReal_mul]
  rw [hkill] at hmin
  have hAB : ∀ w ∈ ballBoundary (G n) U₀ (ball x₀ R), (w : (G n).V) ∉ cellsMeeting (G n) (ball x₀ R) := fun w hw => hw.1
  have hCM := IsKilledMinimizer.isCellMinimizer_extend hAU hAB hmin
  have hval : ∀ w ∈ closedCellsMeeting (G n) (ball x₀ R), χ ((G n).pos w) * u ((G n).pos w) = u ((G n).pos w) := fun w hw => by
    rw [hχ1 _ (hnear n hm.1 hm.2 w hw _ (interior_subset ((G n).pos_mem_interior w))), one_mul]
  have hext : ∀ w ∈ (G n).vertexBoundary (cellsMeeting (G n) (ball x₀ R)),
      extendCells (G n) U₀ (un n) w = χ ((G n).pos w) * u ((G n).pos w) := fun w hw => by
    have hwc : w ∈ closedCellsMeeting (G n) U₀ := vertexBoundary_subset_closedCellsMeeting (G n) U₀ hAU hw
    have hext' := extendCells_coe (T := G n) (U := U₀) (un n) ⟨w, hwc⟩
    have hb : (⟨w, hwc⟩ : closedCellsMeeting (G n) U₀) ∈ ballBoundary (G n) U₀ (ball x₀ R) := hw
    have hun' := hmin.eqOn hb
    rw [hval w (Or.inr hw)]
    exact hext'.trans hun'
  have hacc := H.mesh.cellsAccessible H.setup H.subset
  have hDS := (hCM.isDiscreteSolution hacc ⟨Mu, fun w hw => by
    rw [hext w hw]
    exact H.abs_uC_le (Or.inr hw)⟩).congr_source fun w hw => (hsrc w hw).symm
  have hfinal := hc _ hDS hext v (Or.inl hv)
  rw [hval v (Or.inl hv), extendCells_coe] at hfinal
  exact hfinal

end ParameterizedWalk
