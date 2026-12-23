import NonposCharge.Proofs.S10LocC
import NonposCharge.Proofs.S04LawSand
import NonposCharge.Proofs.S10LimB

/-!
# Theorem 12.10 (`thm:global`), second part: the deterministic steps

* `good_mem_sandwichSet`, `famMet_of_mem`: limits of the internal metrics of a `Good` sequence are in `𝒦(D)`, `D` their infimum; every element of `𝒦(D)` has the infimum `D`.
* `exists_weyl_limit`: weights (b).
* `exists_approx_limit`: the convergence in `LSC` for one outcome, with the confinement (a).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Glo12
open S10Loc

variable {d : ℕ}

theorem good_mem_sandwichSet {D : ℕ → ExtMetric (Space d)} {M : FamLSC d} (hD : Good D) (hM : Tendsto (fun n => (D n).fam) atTop (𝓝 M)) :
    M ∈ sandwichSet (famMet M) := by
  have hM' := tendsto_pi_nhds.1 hM
  refine ⟨fun F p => ?_, fun F F₀ h p => ?_⟩
  · rw [← ev_eq M p]
    exact hD.intDist_le_ev hM' F p.1 p.2
  · have h1 := hD.ev_le_intDist hM' h p.1 p.2
    rwa [ev_eq M (F := F) (⟨p.1, interior_subset (h p.1.2)⟩, ⟨p.2, interior_subset (h p.2.2)⟩)] at h1

theorem intDist_univ {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (x y : Space d) : intDist D univ x y = D (x, y) := by
  rw [intDist, show D.pt '' univ = univ from image_univ_of_surjective fun z => ⟨D.val z, rfl⟩]
  exact hD.isLength x y

theorem famInf_of_mem {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {M : FamLSC d} (hM : M ∈ sandwichSet D) (p : Space d × Space d) :
    famInf M p = D p := by
  have h := sandwich_iInf hD hM isOpen_univ p.1 p.2
  rw [intDist_univ hD] at h
  rw [← h]
  exact iInf_congr fun F => (iInf_pos (f := fun _ : (F : Set (Space d)) ⊆ univ => ⨅ (hx : p.1 ∈ F.1) (hy : p.2 ∈ F.1), M F (⟨p.1, hx⟩, ⟨p.2, hy⟩))
    (subset_univ _)).symm

theorem famMet_of_mem {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {M : FamLSC d} (hM : M ∈ sandwichSet D) : famMet M = D := by
  have h : famInf M = D.dist := funext fun p => famInf_of_mem hD hM p
  refine ExtMetric.ext fun p => ?_
  rw [famMet_apply (h ▸ D.isExtMetric), famInf_of_mem hD hM]

theorem good_comp {D : ℕ → ExtMetric (Space d)} (hD : Good D) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Good fun n => D (φ n) where
  reg n := hD.reg _
  esc V hV ϱ hϱ := by
    obtain ⟨δ, hδ, h⟩ := hD.esc V hV ϱ hϱ
    exact ⟨δ, hδ, fun n => h (φ n)⟩
  spl V hV y r ε hr hε := by
    obtain ⟨η, hη, h⟩ := hD.spl V hV y r ε hr hε
    exact ⟨η, hη, hφ.eventually h⟩

/-- **Weights.** If all limits of `(D_n^F)_F` are in `𝒦(D₀)`, then a subsequence of `((e^g · D_n)^F)_F` converges to an element of `𝒦(e^g · D₀)`. -/
theorem exists_weyl_limit {D : ℕ → ExtMetric (Space d)} (hD : Good D) {D₀ : ExtMetric (Space d)} (hD₀ : IsLocallyRegular D₀)
    (hcl : ∀ (φ : ℕ → ℕ) (M : FamLSC d), StrictMono φ → Tendsto (fun n => (D (φ n)).fam) atTop (𝓝 M) → M ∈ sandwichSet D₀) (g : C(Space d, ℝ)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M' ∈ sandwichSet (weylMet D₀ (ew g)), Tendsto (fun n => (weylMet (D (ψ n)) (ew g)).fam) atTop (𝓝 M') := by
  obtain ⟨M, φ, hφ, hM⟩ := exists_subseq_fam fun n => (D n).fam
  obtain ⟨M', χ, hχ, hM'⟩ := exists_subseq_fam fun n => (weylMet (D (φ n)) (ew g)).fam
  have hMχ : Tendsto (fun n => (D (φ (χ n))).fam) atTop (𝓝 M) := hM.comp hχ.tendsto_atTop
  have hG := good_comp hD ((hφ.comp hχ).tendsto_atTop)
  have hw : Good fun n => weylMet (D (φ (χ n))) (ew g) := hG.weyl (g := fun _ => g) (g₀ := g) tendsto_const_nhds
  have h1 : famMet M' = weylMet (famMet M) (ew g) := hG.famMet_weyl (tendsto_pi_nhds.1 hMχ) (g := fun _ => g) (g₀ := g) tendsto_const_nhds
    (tendsto_pi_nhds.1 hM')
  have h2 : famMet M = D₀ := famMet_of_mem hD₀ (hcl φ M hφ hM)
  refine ⟨fun n => φ (χ n), hφ.comp hχ, M', ?_, hM'⟩
  rw [← h2, ← h1]
  exact good_mem_sandwichSet hw hM'

theorem exists_nat_cbox {u : ℕ → Space d} {x : Space d} (hu : Tendsto u atTop (𝓝 x)) : ∃ R : ℕ, ∀ n, u n ∈ cbox (0 : Space d) R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge r
  refine ⟨R, fun n i => ?_⟩
  rw [PiLp.zero_apply, sub_zero]
  exact (PiLp.norm_apply_le (u n) i).trans ((hr _ ⟨n, rfl⟩).trans hR)

/-- **Convergence in `LSC`** for one outcome. `hconf` is the confinement. -/
theorem exists_approx_limit {D : ℕ → ExtMetric (Space d)} (hD : ∀ n, IsLocallyRegular (D n)) {D₀ : ExtMetric (Space d)} (hD₀ : IsLocallyRegular D₀)
    {M : FamLSC d} (hM : Tendsto (fun n => (D n).fam) atTop (𝓝 M)) (hMD : M ∈ sandwichSet D₀)
    (hconf : ∀ R A k : ℕ, ∃ m : ℕ, ∀ᶠ n in atTop, ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, D n (x, y) ≤ A →
      intDist (D n) (cbox 0 ((2 : ℝ) ^ m)) x y ≤ D n (x, y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)))
    {X : ℕ → LSC d} {Y : LSC d} (hX : ∀ n p, X n p = D n p) (hY : ∀ p, Y p = D₀ p) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => X (ψ n)) atTop (𝓝 Y) := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have := S10Lim.secondCountable_of_compact (LSC d)
  obtain ⟨E, ψ, hψ, hE⟩ := CompactSpace.tendsto_subseq X
  have hreg : ∀ n, IsLocallyRegular (D (ψ n)) := fun n => hD _
  have hMψ := tendsto_pi_nhds.1 (hM.comp hψ.tendsto_atTop)
  have hE' := (lsc_tendsto_iff _ _).1 hE
  suffices h : E = Y from ⟨ψ, hψ, h ▸ hE⟩
  refine Appendix.EpigraphFun.ext fun p => le_antisymm ?_ ?_
  · -- recovery sequences of `M^F`
    rw [hY]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rw [← famInf_of_mem hD₀ hMD p] at hc
    obtain ⟨F, hF⟩ := iInf_lt_iff.1 hc
    obtain ⟨u, v, hu, hv, h⟩ := apr_ev hreg hMψ (F := F) (x := p.1) (y := p.2) (hF.trans_le le_top)
    refine (hE'.1 (fun n => (u n, v n)) p (hu.prodMk_nhds hv)).trans ?_
    refine liminf_le_of_frequently_le' ((h c hF).mono fun n hn => ?_).frequently
    change X (ψ n) (u n, v n) ≤ c
    rw [hX]
    exact (le_intDist _ _ _ _).trans hn.le
  · -- confinement
    rw [hY]
    rcases eq_top_or_lt_top (E p) with h | hfin
    · rw [h]; exact le_top
    obtain ⟨q, hq, hq'⟩ := hE'.2 p
    have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hq
    have hq2 : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hq
    obtain ⟨R₁, hR₁⟩ := exists_nat_cbox hq1
    obtain ⟨R₂, hR₂⟩ := exists_nat_cbox hq2
    obtain ⟨A, hA⟩ := ENNReal.exists_nat_gt hfin.ne
    have key : ∀ k : ℕ, D₀ p ≤ E p + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k => by
      obtain ⟨m, hm⟩ := hconf (max R₁ R₂) A k
      have hcut : ev M (bigPoly d m) p.1 p.2 ≤ E p + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
        refine ev_le_of_filter hreg hMψ le_rfl hq1 hq2 (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩) fun c' hc' => ?_
        filter_upwards [hψ.tendsto_atTop.eventually hm, hq'.eventually (gt_mem_nhds hA), (hq'.add_const _).eventually (gt_mem_nhds hc')] with n h1 h2 h3
        have h4 : X (ψ n) (q n) = D (ψ n) ((q n).1, (q n).2) := hX _ _
        simp only [Function.comp_apply] at h2 h3
        rw [h4] at h2 h3
        exact (h1 _ (NonposCharge.cbox_mono _ (by exact_mod_cast le_max_left _ _) (hR₁ n)) _
          (NonposCharge.cbox_mono _ (by exact_mod_cast le_max_right _ _) (hR₂ n)) h2.le).trans h3.le
      obtain ⟨hx, hy⟩ := ev_mem (hcut.trans_lt (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩))
      refine le_trans ?_ hcut
      have h5 := hMD.1 (bigPoly d m) (⟨p.1, hx⟩, ⟨p.2, hy⟩)
      rw [← ev_eq M (F := bigPoly d m) (⟨p.1, hx⟩, ⟨p.2, hy⟩)] at h5
      exact (le_intDist D₀ _ _ _).trans h5
    have h6 : Tendsto (fun k : ℕ => E p + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 (E p + ENNReal.ofReal 0)) :=
      (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).const_add _
    rw [ENNReal.ofReal_zero, add_zero] at h6
    exact ge_of_tendsto' h6 key

end NonposCharge.Proofs.Glo12
