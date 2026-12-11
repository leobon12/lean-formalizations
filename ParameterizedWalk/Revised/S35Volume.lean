import ParameterizedWalk.Revised.S35Bounds
import ParameterizedWalk.LInfty.Regularity
import ParameterizedWalk.Revised.Setting

/-!
# §5.4 of the revised paper: Theorem 5.5 (`L^∞` convergence under the volume condition)

Packet PW2-S35. Revised paper (7 Dec 2026), §5.4, PDF p. 36. The library's sequence form `linftyConclusion_of_volume`
assumes the global `VolumeCondition` (all cells, global mesh) and a tiling sequence with `T.domain = D \ X`; Theorem 5.5 is
stated with the mesh and the minimal volume over `V̄_n[U]` only. This file proves it from the one-tiling bound
`EnergyHypotheses.abs_sub_le_of_volume`, applied with `D := V` for each large `n`.

* `Domains5 U V D`: the domains of the setup of §§3–5 (`U ⋐ V ⋐ D`, `d(∂U, ∂V) > ½ d(∂U, ∂D)`);
* `IsTiling5 T D`: a bounded (locally finite) orthogonal tiling graph covering `D` with zero perimeter at `∞`;
* `minVolume T U = min_{v ∈ V̄[U]} Vol_d(P_v)` (as the infimum; it is a positive minimum exactly when it is positive);
* `finite_of_le_volume`: cells of volume `≥ c > 0` inside a set of finite volume are finitely many;
* `thm55`: Theorem 5.5 (with the existence of the solutions of (5.51) for large `n`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open BouRabeeGwynne

namespace ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-- **The domains of the setup of §§3–5** (PDF pp. 16, 25, 30): `U ⊆ ℝ^d` a bounded connected domain, `D` an open
neighbourhood of `Ū`, `V` open with `U ⋐ V ⋐ D` and `d(∂U, ∂V) > ½ d(∂U, ∂D)`; `d ≥ 2`. -/
structure Domains5 (U V D : Set (Euc d)) : Prop where
  two_le : 2 ≤ d
  isOpen_U : IsOpen U
  isConnected_U : IsConnected U
  isBounded_U : Bornology.IsBounded U
  isOpen_D : IsOpen D
  closure_subset : closure U ⊆ D
  isOpen_V : IsOpen V
  closure_U_subset_V : closure U ⊆ V
  isCompact_closure_V : IsCompact (closure V)
  closure_V_subset : closure V ⊆ D
  dist_lt : setEDist (frontier U) (frontier D) / 2 < setEDist (frontier U) (frontier V)

/-- **A tiling of §§3–5**: a bounded orthogonal tiling graph (locally finite, `⋃_v P_v` bounded) covering `D` with zero
perimeter at `∞`. -/
structure IsTiling5 (T : OrthogonalTiling d) (D : Set (Euc d)) : Prop where
  locallyFinite : GraphLocallyFinite T
  isBounded_cells : Bornology.IsBounded (⋃ v, (T.cell v).carrier)
  covers : CoversWithZeroPerimeter T D

/-- `m = min_{v ∈ V̄[U]} Vol_d(P_v)` (Theorem 5.5), as the infimum of the real volumes. -/
noncomputable def minVolume (T : OrthogonalTiling d) (U : Set (Euc d)) : ℝ :=
  ⨅ v : closedCellsMeeting T U, (volume (T.cell v).carrier).toReal

lemma minVolume_le (T : OrthogonalTiling d) (U : Set (Euc d)) (v : closedCellsMeeting T U) :
    minVolume T U ≤ (volume (T.cell v).carrier).toReal :=
  ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact ENNReal.toReal_nonneg⟩ v

/-- Cells of volume at least `c > 0` inside a set of finite volume are finitely many. -/
lemma finite_of_le_volume {T : OrthogonalTiling d} {S : Set T.V} {c : ℝ} (hc : 0 < c) {K : Set (Euc d)}
    (hK : volume K < ⊤) (hvol : ∀ v ∈ S, ENNReal.ofReal c ≤ volume (T.cell v).carrier)
    (hsub : ∀ v ∈ S, (T.cell v).carrier ⊆ K) : S.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt ((volume K).toReal / c)
  obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have hU : volume (⋃ v ∈ t, (T.cell v).carrier) = ∑ v ∈ t, volume (T.cell v).carrier :=
    measure_biUnion_finset₀ (fun v _ w _ hvw => aedisjoint_cell hvw)
      (fun v _ => (T.cell v).compact.isClosed.measurableSet.nullMeasurableSet)
  have hle : ∑ v ∈ t, volume (T.cell v).carrier ≤ volume K :=
    hU ▸ measure_mono (iUnion₂_subset fun v hv => hsub v (hts hv))
  have hge : t.card • ENNReal.ofReal c ≤ ∑ v ∈ t, volume (T.cell v).carrier :=
    Finset.card_nsmul_le_sum t _ _ fun v hv => hvol v (hts hv)
  rw [htc, nsmul_eq_mul] at hge
  have h1 : (n : ℝ≥0∞) * ENNReal.ofReal c ≤ volume K := hge.trans hle
  have h2 := ENNReal.toReal_mono hK.ne h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc.le] at h2
  rw [div_lt_iff₀ hc] at hn
  linarith

namespace Domains5

variable {U V D : Set (Euc d)} (hS : Domains5 U V D)
include hS

lemma one_le_d : 1 ≤ d := by have := hS.two_le; omega

lemma U_subset_V : U ⊆ V := subset_closure.trans hS.closure_U_subset_V

lemma V_subset_D : V ⊆ D := subset_closure.trans hS.closure_V_subset

lemma isBounded_V : Bornology.IsBounded V := hS.isCompact_closure_V.isBounded.subset subset_closure

lemma setEDist_ne_top : setEDist (frontier U) (frontier V) ≠ ⊤ :=
  S35.setEDist_ne_top (frontier_nonempty hS.one_le_d hS.isConnected_U.nonempty hS.isBounded_U)
    (frontier_nonempty hS.one_le_d (hS.isConnected_U.nonempty.mono hS.U_subset_V) hS.isBounded_V)

lemma frontierDist_pos : 0 < frontierDist U V := by
  have h1 : (0 : ℝ≥0∞) < setEDist (frontier U) (frontier V) := lt_of_le_of_lt (by positivity) hS.dist_lt
  exact ENNReal.toReal_pos h1.ne' hS.setEDist_ne_top

end Domains5

/-- **Theorem 5.5** (`L^∞` convergence under the volume condition (5.50)), with the existence of the solutions of (5.51)
for all large `n`. -/
theorem thm55 {U V D : Set (Euc d)} (hS : Domains5 U V D) {G : ℕ → OrthogonalTiling d}
    (hG : ∀ n, IsTiling5 (G n) D) (hmesh : Tendsto (fun n => meshReal (G n) U) atTop (𝓝 0)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hpos : ∀ᶠ n in atTop, 0 < minVolume (G n) U)
    (hlim : Tendsto (fun n => meshReal (G n) U ^ α * Real.log (minVolume (G n) U)⁻¹) atTop (𝓝 0))
    {uC b f : Euc d → ℝ} (huC : ContDiffOn ℝ 1 uC D) (hb : DensityData D b f)
    (hw : IsWeakSolutionDensity D b f uC) :
    (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) U → ℝ, SolvesCellSystem (G n) U b f uC u) ∧
      ∀ u : (n : ℕ) → closedCellsMeeting (G n) U → ℝ, (∀ᶠ n in atTop, SolvesCellSystem (G n) U b f uC (u n)) →
        Tendsto (fun n => ⨆ v : closedCellsMeeting (G n) U, ENNReal.ofReal |u n v - uC ((G n).pos v)|) atTop
          (𝓝 0) := by
  have hd1 := hS.one_le_d
  have hDm := hS.isOpen_D.measurableSet
  -- regularity on a bounded neighbourhood `W` of `closure V`
  obtain ⟨W, s, hs, hWo, hWc, hWD, hth⟩ := exists_open_thickening hS.isCompact_closure_V hS.isOpen_D
    hS.closure_V_subset
  have hVW : closure V ⊆ W := by
    have := hth 0 (by linarith)
    rwa [mul_zero, Metric.cthickening_zero] at this
  have hWD' : W ⊆ D := subset_closure.trans hWD
  have hWb : Bornology.IsBounded W := hWc.isBounded.subset subset_closure
  obtain ⟨Mf₀, hMf₀0, hMf₀⟩ := hb.bounded_f'
  obtain ⟨Mb₀, hMb₀0, hMb₀⟩ := hb.bounded_b'
  have hreg : IsC1HolderOn uC W α.toNNReal :=
    boundedDensityRegularity d W hS.two_le hWo hWb (hb.μ W) (hb.ν₁ W) (hb.ν₂ W) uC (hb.hasBoundedDensity W)
      (hb.hasBoundedSignedDensity W) (huC.mono hWD') ⟨0, _, decayCondition_withDensity hd1 W hMf₀0 hMf₀⟩
      ⟨0, _, decayCondition_withDensity hd1 W hMf₀0 (c := fun x => -hb.f' x) fun x => by
        rw [abs_neg]; exact hMf₀ x⟩
      (hb.isWeakSolution hw hWD' hDm) α hα0 hα1
  obtain ⟨Mu, Mg, Md, hMu, hMg, hMd, hR⟩ := IsC1HolderOn.exists_regularOn hreg hWo
    (hS.isCompact_closure_V) hVW
  have hcoe : ((α.toNNReal : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα0.le
  rw [hcoe] at hR
  -- the hypotheses of the library for each large `n`
  set c := frontierDist U V with hc
  have hc0 : 0 < c := hS.frontierDist_pos
  have hofc : ENNReal.ofReal c = setEDist (frontier U) (frontier V) := ENNReal.ofReal_toReal hS.setEDist_ne_top
  have hd4 : (0 : ℝ) < d / 4 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd1
    positivity
  have hsmallε : ∀ᶠ n in atTop, gammaConst d Mg Md * meshReal (G n) U ^ (2 * α) < d / 4 := by
    have h2 := hmesh.rpow_const (p := 2 * α) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h2
    have h3 := h2.const_mul (gammaConst d Mg Md)
    rw [mul_zero] at h3
    exact h3.eventually (gt_mem_nhds hd4)
  have hmeshc : ∀ᶠ n in atTop, meshReal (G n) U < c / 2 := hmesh.eventually (gt_mem_nhds (by positivity))
  have hmesh1 : ∀ᶠ n in atTop, meshReal (G n) U < 1 := hmesh.eventually (gt_mem_nhds one_pos)
  -- per tiling
  have hmeshOn : ∀ n, meshOn (G n) (closedCellsMeeting (G n) U) ≠ ⊤ := fun n => by
    refine ne_top_of_le_ne_top (hG n).isBounded_cells.ediam_ne_top (iSup₂_le fun v _ => ?_)
    exact Metric.ediam_mono (subset_iUnion (fun v => ((G n).cell v).carrier) v)
  have hdist : ∀ n, ∀ v ∈ closedCellsMeeting (G n) U, ∀ x ∈ ((G n).cell v).carrier,
      ∀ y ∈ ((G n).cell v).carrier, dist x y ≤ meshReal (G n) U := fun n v hv x hx y hy =>
    dist_le_toReal_meshOn (G n) (hmeshOn n) hv hx hy
  have hEH : ∀ n, meshReal (G n) U < c / 2 →
      EnergyHypotheses (withDomain (G n) V (((hG n).covers.mono hS.V_subset_D).1)) U V V (meshReal (G n) U) uC
        Mu Mg Md α (hb.μ V) (hb.ν₁ V) (hb.ν₂ V) := by
    intro n hn
    have hmc : MeshCondition (G n) U V (meshReal (G n) U) := by
      refine ⟨hdist n, cthickening_subset_of_lt_iInf_edist hS.isOpen_V hS.U_subset_V
        (by have := meshReal_nonneg (G n) U; positivity) ?_⟩
      change ENNReal.ofReal _ < setEDist (frontier U) (frontier V)
      rw [← hofc, ENNReal.ofReal_lt_ofReal_iff hc0]
      linarith
    exact { setup := energySetup_withDomain hS.two_le (hG n).covers hS.isOpen_V hS.isBounded_V hS.V_subset_D
              (hG n).isBounded_cells
            mesh := ⟨hmc.dist_le, hmc.cthickening_subset⟩
            subset := subset_rfl
            contDiffOn := huC.mono hS.V_subset_D
            regular := hR
            alpha_nonneg := hα0.le
            Mu_nonneg := hMu
            Mg_nonneg := hMg
            Md_nonneg := hMd
            weak := hb.isWeakSolution hw hS.V_subset_D hDm
            decay_μ := ⟨0, _, decayCondition_withDensity hd1 V hMb₀0 hMb₀⟩
            decay_ν₁ := ⟨0, _, decayCondition_withDensity hd1 V hMf₀0 hMf₀⟩
            decay_ν₂ := ⟨0, _, decayCondition_withDensity hd1 V hMf₀0 (c := fun x => -hb.f' x) fun x => by
              rw [abs_neg]; exact hMf₀ x⟩ }
  -- the cells of `V̄_n[U]` lie in `V`, and `V_n[U]` is finite
  have hcellV : ∀ n, meshReal (G n) U < c / 2 → ∀ v ∈ closedCellsMeeting (G n) U, ((G n).cell v).carrier ⊆ V :=
    fun n hn v hv => (hEH n hn).mesh.cell_subset hv
  have hfinite : ∀ n, meshReal (G n) U < c / 2 → 0 < minVolume (G n) U → (cellsMeeting (G n) U).Finite := by
    intro n hn hm
    refine finite_of_le_volume hm hS.isBounded_V.measure_lt_top (fun v hv => ?_)
      (fun v hv => hcellV n hn v (subset_closedCellsMeeting _ _ hv))
    have := minVolume_le (G n) U ⟨v, subset_closedCellsMeeting _ _ hv⟩
    rw [← ENNReal.ofReal_toReal ((G n).cell v).compact.measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal this
  refine ⟨?_, fun u hu => ?_⟩
  · -- existence
    filter_upwards [hmeshc, hpos] with n hn hm
    have H := hEH n hn
    have hfin : GraphLocallyFinite (withDomain (G n) V (((hG n).covers.mono hS.V_subset_D).1)) :=
      (hG n).locallyFinite
    obtain ⟨u', hu', hoff⟩ := H.solvable_of_finite hfin (hfinite n hn hm) _ subset_rfl
    refine ⟨fun v => u' (v : (G n).V), fun v hv => ?_, fun v hv => hoff v hv.1⟩
    have hvc := subset_closedCellsMeeting (G n) U hv
    have heq := hu'.neg_laplacian_add_eq hv
    have hL : discreteLaplacian (G n) (extendZero (closedCellsMeeting (G n) U) fun v => u' (v : (G n).V)) v =
        discreteLaplacian (G n) u' v :=
      Revised.discreteLaplacian_congr_of_mem hv fun w hw => by rw [extendZero_of_mem _ hw]
    rw [hL]
    have hk : ((cellKilling (G n) (hb.μ V) v : ℝ≥0) : ℝ) = cellIntegral (G n) b v :=
      hb.cellMass_μ (G n) hS.V_subset_D (hcellV n hn v hvc)
    have hs' : cellSource (G n) (hb.ν₁ V) (hb.ν₂ V) v = cellIntegral (G n) f v :=
      hb.cellSource_eq (G n) hS.V_subset_D (hcellV n hn v hvc)
    change -discreteLaplacian (G n) u' v + ((cellKilling (G n) (hb.μ V) v : ℝ≥0) : ℝ) * u' v =
      cellSource (G n) (hb.ν₁ V) (hb.ν₂ V) v at heq
    rw [hk, hs'] at heq
    exact heq
  · -- convergence
    set C₁ := (2 * domainDiam V * √(gammaConst d Mg Md) + 1 + 2) * (|Real.logb 2 (domainArea V (hb.μ V))| + 4)
      with hC₁
    have hC₁0 : 0 ≤ C₁ := by
      have : 0 ≤ domainDiam V := (zero_le_one).trans (one_le_domainDiam V)
      positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : Tendsto (fun n => meshReal (G n) U ^ α) atTop (𝓝 0) := by
      have := hmesh.rpow_const (p := α) (Or.inr hα0.le)
      rwa [Real.zero_rpow hα0.ne'] at this
    have habs : Tendsto (fun n => |meshReal (G n) U ^ α * Real.log (minVolume (G n) U)⁻¹|) atTop (𝓝 0) := by
      have := hlim.abs
      rwa [abs_zero] at this
    have hB : Tendsto (fun n => C₁ * ((|meshReal (G n) U ^ α * Real.log (minVolume (G n) U)⁻¹| +
        meshReal (G n) U ^ α * Real.log 2) / Real.log 2)) atTop (𝓝 (C₁ * ((0 + 0 * Real.log 2) / Real.log 2))) :=
      ((habs.add (hpow.mul_const _)).div_const _).const_mul _
    simp only [zero_mul, add_zero, zero_div, mul_zero] at hB
    refine Revised.tendsto_zero_of_forall_eventually_le fun η hη => ?_
    filter_upwards [hu, hmeshc, hpos, hmesh1, hsmallε, hB.eventually (gt_mem_nhds hη)] with n hun hn hm hn1 hsm hBn
    have H := hEH n hn
    have hfin : GraphLocallyFinite (withDomain (G n) V (((hG n).covers.mono hS.V_subset_D).1)) :=
      (hG n).locallyFinite
    have hAf := hfinite n hn hm
    -- the solution as a discrete solution
    have hsol : IsDiscreteSolution (withDomain (G n) V (((hG n).covers.mono hS.V_subset_D).1)) hfin
        (cellKilling (G n) (hb.μ V)) (cellsMeeting (G n) U) (cellSource (G n) (hb.ν₁ V) (hb.ν₂ V))
        (extendZero _ (u n)) := by
      refine isDiscreteSolution_of_finite (T := withDomain (G n) V (((hG n).covers.mono hS.V_subset_D).1)) hAf
        fun v hv => ?_
      have hvc := subset_closedCellsMeeting (G n) U hv
      change -discreteLaplacian (G n) (extendZero _ (u n)) v + ((cellKilling (G n) (hb.μ V) v : ℝ≥0) : ℝ) *
        extendZero _ (u n) v = cellSource (G n) (hb.ν₁ V) (hb.ν₂ V) v
      have hk : ((cellKilling (G n) (hb.μ V) v : ℝ≥0) : ℝ) = cellIntegral (G n) b v :=
        hb.cellMass_μ (G n) hS.V_subset_D (hcellV n hn v hvc)
      rw [hk, hb.cellSource_eq (G n) hS.V_subset_D (hcellV n hn v hvc), extendZero_of_mem _ hvc]
      exact hun.1 v hv
    have hbd : ∀ v ∈ boundaryCellsMeeting (G n) U, extendZero _ (u n) v = uC ((G n).pos v) := fun v hv => by
      rw [extendZero_of_mem _ (Or.inr hv)]
      exact hun.2 v hv
    -- the threshold `y`
    set m := minVolume (G n) U with hmdef
    set y := min m (1 / 2) with hy
    have hy0 : 0 < y := lt_min hm (by norm_num)
    have hy2 : y ≤ 1 / 2 := min_le_right _ _
    have hyvol : ∀ v ∈ cellsMeeting (G n) U, ENNReal.ofReal y ≤ volume ((G n).cell v).carrier := fun v hv => by
      rw [← ENNReal.ofReal_toReal ((G n).cell v).compact.measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
        (minVolume_le (G n) U ⟨v, subset_closedCellsMeeting _ _ hv⟩))
    have hε : 0 < meshReal (G n) U := by
      have hne : (cellsMeeting (G n) U).Nonempty := ParameterizedWalk.cellsMeeting_nonempty (G n) hS.two_le
        (hG n).covers.2 hS.isOpen_U hS.isConnected_U.nonempty
        ((hG n).covers.mono (subset_closure.trans hS.closure_subset)).1
      obtain ⟨v, hv⟩ := hne
      have h1 : ENNReal.ofReal (Metric.diam ((G n).cell v).carrier) ≤ meshOn (G n) (closedCellsMeeting (G n) U) := by
        rw [Metric.diam, ENNReal.ofReal_toReal ((G n).cell v).compact.isBounded.ediam_ne_top]
        exact ediam_le_meshOn (G n) (subset_closedCellsMeeting _ _ hv)
      exact (diam_cell_pos hd1 (G n) v).trans_le ((ENNReal.ofReal_le_iff_le_toReal (hmeshOn n)).1 h1)
    have hlogb : Real.logb 2 y⁻¹ ≤ (|Real.log m⁻¹| + Real.log 2) / Real.log 2 := by
      rw [Real.logb]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      rcases le_total m (1 / 2) with h | h
      · rw [hy, min_eq_left h]
        have := le_abs_self (Real.log m⁻¹)
        linarith
      · rw [hy, min_eq_right h, one_div, inv_inv]
        have := abs_nonneg (Real.log m⁻¹)
        linarith
    refine iSup_le fun v => ?_
    have hv := H.abs_sub_le_of_volume hfin hα0 hα1.le hε hn1.le hsm.le hy0 hy2 hyvol
      (H.solvable_of_finite hfin hAf) hsol hbd v.2
    have hv' : |extendZero (closedCellsMeeting (G n) U) (u n) v - uC ((G n).pos v)| ≤
        C₁ * (meshReal (G n) U ^ α * Real.logb 2 y⁻¹) := hv
    rw [extendZero_coe] at hv'
    refine ENNReal.ofReal_le_ofReal (hv'.trans (le_trans ?_ hBn.le))
    refine mul_le_mul_of_nonneg_left ?_ hC₁0
    have hpow0 : 0 ≤ meshReal (G n) U ^ α := Real.rpow_nonneg hε.le _
    calc meshReal (G n) U ^ α * Real.logb 2 y⁻¹
        ≤ meshReal (G n) U ^ α * ((|Real.log m⁻¹| + Real.log 2) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlogb hpow0
      _ = _ := by
          rw [abs_mul, abs_of_nonneg hpow0]
          ring

end ParameterizedWalk.Revised.S35
