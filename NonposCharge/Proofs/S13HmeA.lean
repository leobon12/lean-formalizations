import NonposCharge.Proofs.S12Glo
import NonposCharge.Proofs.S13Res
import NonposCharge.Checks.S13

/-!
# Proposition 13.4 (`prop:hmeas`), first part: deterministic facts

* `isOuterLimit_of_mem`: (10.2) holds for every element of `𝒦(D)`; so `(D(·,·;F))_F` is a Borel function of each `M ∈ 𝒦(D)`.
* `dSharp_of_mem`: `D^♯ = D` for `M ∈ 𝒦(D)` and lsc `D`.
* `residKernel_unique`: the function `Ψ` of Lemma 13.1(a) is unique.
* `tendsto_nhdsSet_iff_infDist`: convergence to a compact set in terms of the distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Hme13
open S10Loc S10Lim Glo12

variable {d : ℕ}

theorem isOuterLimit_of_mem {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {M : FamLSC d} (hM : M ∈ sandwichSet D) : IsOuterLimit D M := by
  intro F p
  refine le_antisymm ?_ (iSup₂_le fun F' hF' => hM.2 F' F hF' p)
  have hsub : ∀ n : ℕ, ∃ F' : Polycube d, F.Inside F' ∧ (F' : Set (Space d)) ⊆ supNhd F (1 / ((n : ℝ) + 1)) := fun n => by
    have ho : IsOpen (⋃ x ∈ (F : Set (Space d)), obox x (1 / ((n : ℝ) + 1))) := isOpen_biUnion fun x _ => HigherDimLFPP.DGZ.isOpen_obox _ _
    obtain ⟨F', h1, h2, -⟩ := exists_polycube F.isCompact (isConnected_polycube F) ho fun x hx =>
      mem_iUnion₂.2 ⟨x, hx, fun i => by simpa using (by positivity : (0 : ℝ) < n + 1)⟩
    refine ⟨F', h1, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (h2 hx)
    exact ⟨y, hy, fun i => (hxy i).le⟩
  choose F' hF' hF's using hsub
  have hG : ⋂ n : ℕ, supNhd (F : Set (Space d)) (1 / ((n : ℝ) + 1)) = F := by
    refine subset_antisymm (fun x hx => ?_) (subset_iInter fun n => Bind.mem_supNhd_self (by positivity))
    by_contra hxF
    obtain ⟨r, hr, h1⟩ := exists_supNhd_sub F.isCompact (isOpen_compl_singleton (x := x)) fun y hy hyx => hxF (hyx ▸ hy)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact h1 (Bind.supNhd_mono subset_rfl hn.le (mem_iInter.1 hx n)) rfl
  have h1 := intDist_le_liminf hD (fun n => Bind.isCompact_supNhd F.isCompact (1 / ((n : ℝ) + 1)))
    (fun m n hmn => Bind.supNhd_mono subset_rfl (by gcongr)) hG (tendsto_const_nhds (x := (p.1 : Space d)))
    (tendsto_const_nhds (x := (p.2 : Space d)))
  refine h1.trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans (liminf_const _).le)
  refine (Bind.intDist_anti _ (hF's n) _ _).trans ?_
  exact (hM.1 (F' n) (⟨p.1, interior_subset (hF' n p.1.2)⟩, ⟨p.2, interior_subset (hF' n p.2.2)⟩)).trans
    (le_iSup₂_of_le (f := fun (F' : Polycube d) (h : F.Inside F') => M F' (⟨p.1, interior_subset (h p.1.2)⟩, ⟨p.2, interior_subset (h p.2.2)⟩)) (F' n) (hF' n) le_rfl)

/-- What `aemeasurable_famMet` needs. -/
theorem famMet_props {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {M : FamLSC d} (hM : M ∈ sandwichSet D) :
    IsLocallyRegular (famMet M) ∧ (famMet M).fam = psi M := by
  have e := famMet_of_mem hD hM
  have h1 : IsLocallyRegular (famMet M) := e ▸ hD
  exact ⟨h1, S10Loc.famMet_fam h1 (e ▸ isOuterLimit_of_mem hD hM)⟩

theorem dSharp_of_mem {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hl : LowerSemicontinuous fun p : Space d × Space d => D p) {M : FamLSC d}
    (hM : M ∈ sandwichSet D) (p : Space d × Space d) : dSharp M p = D p :=
  le_antisymm ((dSharp_le M p).trans_eq (famInf_of_mem hD hM p)) (le_dSharp M hl (fun q => (famInf_of_mem hD hM q).ge) p)

/-! ### The kernel `Ψ` is unique -/

theorem residKernel_unique [NeZero d] {K : NoiseKernel d} (Ψ Ψ' : ResidKernel K) : Ψ = Ψ' := by
  have h : ∀ Ψ : ResidKernel K, ∀ w, Ψ.toFun w = S13Res.cpi d * cosHat (S13Res.m0 K) w := fun Ψ w => by
    have hi : Integrable Ψ.toFun := by
      obtain ⟨C, hC⟩ := Ψ.decay 0
      refine ((integrable_one_add_norm (E := Space d) (μ := volume) (r := (d : ℝ) + 1) (by simp)).const_mul C).mono' Ψ.smooth.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have := hC x
      rwa [norm_iteratedFDeriv_zero] at this
    have e : cosHat Ψ.toFun = S13Res.m0 K := funext Ψ.fourier
    have h1 := S13Res.cosHat_inversion Ψ.smooth.continuous hi (fun y => Ψ.radial _ _ (norm_neg y)) (e ▸ S13Res.integrable_m0 K) w
    rw [← h1, e]
  have e : Ψ.toFun = Ψ'.toFun := funext fun w => (h Ψ w).trans (h Ψ' w).symm
  cases Ψ; cases Ψ'; cases e; rfl

/-! ### Convergence to a compact set -/

theorem tendsto_nhdsSet_iff_infDist {X ι : Type*} [PseudoMetricSpace X] {C : Set X} (hC : IsCompact C) (hne : C.Nonempty) {l : Filter ι} {x : ι → X} :
    Tendsto x l (𝓝ˢ C) ↔ Tendsto (fun i => Metric.infDist (x i) C) l (𝓝 0) := by
  have hb := Metric.hasBasis_nhdsSet_thickening hC
  rw [hb.tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ => eventually_congr (Eventually.of_forall fun i => ?_)
  rw [Metric.mem_thickening_iff_infDist_lt hne, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]

/-- All cluster points of a sequence which tends to a compact set are in the set. -/
theorem mem_of_mapClusterPt {X ι : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} (hC : IsCompact C) {l : Filter ι} {x : ι → X}
    (h : Tendsto x l (𝓝ˢ C)) {a : X} (ha : MapClusterPt a l x) : a ∈ C := by
  by_contra hn
  have h1 : Disjoint (𝓝 a) (𝓝ˢ C) := by
    rw [← nhdsSet_singleton]
    exact (SeparatedNhds.of_isCompact_isCompact isCompact_singleton hC (disjoint_singleton_left.2 hn)).disjoint_nhdsSet
  exact (ha.clusterPt.neBot).ne (h1.mono_right h).eq_bot

/-- The polynomial `0`: no weight. -/
theorem weylMet_polyZero {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (ξ : ℝ) :
    (weylMet D fun x => Real.exp (ξ * polyFun (0 : MvPolynomial (Fin d) ℚ) x)) = D := by
  have e : (fun x : Space d => Real.exp (ξ * polyFun (0 : MvPolynomial (Fin d) ℚ) x)) = fun _ => 1 := by
    funext x; simp [polyFun]
  rw [e]
  exact (Nor.weylMet_const hD 1).trans (Nor.smulMet_one D)

end NonposCharge.Proofs.Hme13
