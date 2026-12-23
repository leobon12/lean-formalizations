import NonposCharge.Proofs.S10LclA
import NonposCharge.Proofs.S10CanD
import NonposCharge.Proofs.S10SysG
import NonposCharge.Proofs.S04LawCube

/-!
# Proposition 10.5 (`prop:canonsystem`), (S4), second part: locality

* `measurable_tilt_local`: for `j ≤ t` and a polycube `F ⊂ U` the internal metric of `e^{-ξH_j}·d_t` on `F` is a function of the noise in `(U + B(0,R 2^{-j})) × (0,2^{-j}]`.
* `resPsi_eq`: for a limit of good metrics the internal metric of `famMet M` on `F ⊂ U` is a Borel function `resPsi` of the functions `M^G`, `G ⊂ U`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Lcl
open S10Loc Sys

variable {d : ℕ}

/-! ### The approximations -/

section Approx

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `e^{-ξH_j} · d_t` -/
def tl (S : Setup K P) (ξ : ℝ) (j : ℕ) (t : ℝ≥0) (ω : Ω) : ExtMetric (Space d) :=
  weylMet (S.dMet ξ t ω) fun x => Real.exp (ξ * (-S.sharp (j : ℝ≥0) ω) x)

theorem measurable_tl (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) (j : ℕ) (t : ℝ≥0) : Measurable fun ω => (tl S ξ j t ω).fam :=
  measurable_weyl_dMet_fam S hξ t (f := fun ω => -S.sharp (j : ℝ≥0) ω)
    (ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp _)) x).neg)

omit [NeZero d] in
/-- A random variable which is almost surely equal to a function of the noise in `E` is a function of the noise in `E`, by the completion. -/
theorem measurable_block_of_ae {G : Type*} [MeasurableSpace G] {W : WhiteNoiseIndex d → Ω → ℝ} {E : Set (ℝ × Space d)} {X Y : Ω → G}
    (hX : Measurable X) (hY : Measurable[noiseBlockSigma P W E] Y) (h : X =ᵐ[P] Y) : Measurable[noiseBlockSigma P W E] X := fun _ hs =>
  mem_of_ae_eq (wnsComplete_le _ P) (fun _ hN h0 => null_mem_wnsComplete hN h0) (hX hs) (hY hs) (h.preimage _)

theorem measurable_tilt_local (hd : 3 ≤ d) (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} (hU : IsOpen U)
    {j : ℕ} {t : ℝ≥0} (hjt : (j : ℝ≥0) ≤ t) (F : Polycube d) (hF : (F : Set (Space d)) ⊆ U) :
    Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] fun ω => (tl S ξ j t ω).fam F := by
  have hjt' : (j : ℝ) ≤ t := by exact_mod_cast hjt
  obtain ⟨χ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl F.isCompact.isClosed
    (Set.disjoint_left.2 fun x hx hx' => hx (hF hx'))
  let g : Ω → C(Space d, ℝ) := fun ω => χ * S.bandC j t ω
  have hsub : noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) ((2 : ℝ) ^ (-(t : ℝ))) ((2 : ℝ) ^ (-(j : ℝ))) ⊆ noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))) :=
    Set.prod_mono (Ioc_subset_Ioc_left (Real.rpow_pos_of_pos two_pos _).le) Subset.rfl
  have hg : Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] g := by
    refine (@ContinuousMap.measurable_iff_eval (Space d) ℝ _ _ _ _ _ _ _ _ Ω (noiseBlockSigma P S.W _) _).2 fun x => ?_
    have he : (fun ω => g ω x) = fun ω => χ x * S.H j t x ω := funext fun ω => congrArg (χ x * ·) (S.bandC_apply hjt' ω x)
    rw [he]
    by_cases hx : x ∈ U
    · have h2 := (measurable_noiseBlockSigma (S.measurable_H hjt' x) (bandKer_supported hR hx j t) ((S.band_le hjt').ae_eq x)).mono (noise_mono hsub) le_rfl
      exact Measurable.const_mul h2 (χ x)
    · have h2 : χ x = 0 := h0 hx
      simp only [h2, zero_mul]
      exact @measurable_const _ _ _ (_) _
  have hY : Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))]
      fun ω => (smulMet (toPos (S.a ξ t))⁻¹ (pathMet ξ (g ω))).fam F :=
    ((measurable_pi_apply F).comp (continuous_dMet_fam _ hξ).measurable).comp hg
  refine measurable_block_of_ae ((measurable_pi_apply F).comp (measurable_tl S hξ j t)) hY ?_
  filter_upwards [ae_band_split hd S t] with ω hω
  have h2 : ∀ x ∈ (F : Set (Space d)), (S.sharp t ω + -S.sharp (j : ℝ≥0) ω) x = g ω x := fun x hx => by
    have h3 : χ x = 1 := h1 hx
    have h4 : S.sharp t ω x = S.sharp (j : ℝ≥0) ω x + S.H j t x ω := hω j hjt x
    change S.sharp t ω x + -S.sharp (j : ℝ≥0) ω x = χ x * S.bandC j t ω x
    rw [h3, one_mul, S.bandC_apply hjt', h4]; ring
  change (tl S ξ j t ω).fam F = (smulMet (toPos (S.a ξ t))⁻¹ (pathMet ξ (g ω))).fam F
  rw [tl, weyl_dMet]
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [fam_smul_pathMet, fam_smul_pathMet]
  exact congrArg _ (le_antisymm (internal_pathMet_mono hξ (fun x hx => (h2 x hx).le) p) (internal_pathMet_mono hξ (fun x hx => (h2 x hx).ge) p))

end Approx

/-! ### The limit -/

theorem evF_eq (M : FamLSC d) (F : Polycube d) (x y : Space d) : evF F.1 (M F) x y = ev M F x y := by
  by_cases h : x ∈ F.1 ∧ y ∈ F.1
  · rw [evF, dite_eq_left h]
    exact (ev_eq M (F := F) (⟨x, h.1⟩, ⟨y, h.2⟩)).symm
  · rw [evF, dite_eq_right h]
    refine (top_le_iff.1 (not_lt.1 fun h' => h (ev_mem h'))).symm

/-- `m ↦ sup_{G ⋑ F, G ⊂ U} m^G` -/
def resPsi (U : Set (Space d)) (F : Polycube d) (m : Fam U) : LSCOn F.1 :=
  ⟨fun p => outD m F p.1 p.2, lsc_outD continuous_const (fun _ _ => isOpen_const) (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)⟩

theorem measurable_resPsi (U : Set (Space d)) (F : Polycube d) : Measurable (resPsi U F) := by
  refine S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : LowerSemicontinuous fun q : Fam U × K => outD q.1 F (q.2 : F.1 × F.1).1 (q.2 : F.1 × F.1).2 :=
    lsc_outD continuous_fst (fun _ _ => isOpen_const) (by fun_prop) (by fun_prop)
  have h2 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h1).measurable
  simp only [iInf_subtype']
  exact h2

theorem resPsi_eq {D : ℕ → ExtMetric (Space d)} {M : FamLSC d} (hD : Good D) (hM : ∀ F, Tendsto (fun n => (D n).fam F) atTop (𝓝 (M F)))
    {U : Set (Space d)} (hU : IsOpen U) {F : Polycube d} (hF : (F : Set (Space d)) ⊆ U) :
    (famMet M).fam F = resPsi U F fun G => M G.1 := by
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [(hD.isLocallyRegular hM).fam_apply F p]
  change intDist (famMet M) F p.1 p.2 = outD _ _ _ _
  refine le_antisymm ?_ (iSup₂_le fun G hG => (evF_eq M G.1 _ _).le.trans (hD.ev_le_intDist hM hG _ _))
  rw [hD.isOuterLimit hM F p]
  refine iSup₂_le fun F' hF' => ?_
  obtain ⟨G, h1, h2, -⟩ := exists_polycube F.isCompact (isConnected_polycube F) (hU.inter isOpen_interior) (subset_inter hF hF')
  have h3 : M F' (⟨p.1, interior_subset (hF' p.1.2)⟩, ⟨p.2, interior_subset (hF' p.2.2)⟩) = ev M F' p.1 p.2 :=
    (ev_eq M (F := F') (⟨p.1, interior_subset (hF' p.1.2)⟩, ⟨p.2, interior_subset (hF' p.2.2)⟩)).symm
  rw [h3]
  refine ((hD.ev_le_intDist hM (F := G) (fun x hx => (h2 hx).2) _ _).trans (hD.intDist_le_ev hM G _ _)).trans ?_
  rw [← evF_eq]
  exact le_iSup₂_of_le (f := fun (G : Idx U) (_ : (F : Set (Space d)) ⊆ interior (G.1 : Set (Space d))) => evF G.1.1 (M G.1) p.1 p.2)
    ⟨G, fun x hx => (h2 hx).1⟩ h1 le_rfl

end NonposCharge.Proofs.S10Lcl
