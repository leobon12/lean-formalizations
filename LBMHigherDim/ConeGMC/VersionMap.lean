import LBMHigherDim.ConeGMC.Diagonal
import LBMHigherDim.ConeGMC.Annulus
import LBMHigherDim.GMC.VagueSeq
import LBMHigherDim.Field.GMCScaling

/-!
# A Borel "version map" for GMC on `ℝ^d ∖ {0}` (blueprint L5, Lemma L5.19 (a), Definition L5.20)

For a sequence `ε_k > 0` and `α`, a deterministic Borel map `g ↦ versionOf α ε g` from distributions to Borel measures on
`ℝ^d` without atom at `0`, finite on the compacts of `ℝ^d ∖ {0}`:

* `gmcApproxDens α ε g x = ε^{α²/2} e^{α g_ε(x)}` (the integrand of Definition L0.5, `IsGMCOf`);
* `cutApprox α j ε g = c_j(x) ε^{α²/2} e^{α g_ε(x)} dx` (`c_j = annulusCut d j`), made finite by `finCut` (`0` if infinite);
* `annulusLim α ε j g` = the vague limit (GMC/VagueSeq `vagueLim`) of `k ↦ finCut (cutApprox α j (ε k) g)`;
* `versionOf α ε g = Σ_j (annulusLim α ε j g)|_{A_j}` (`A_j = logAnnulus d j`).

Proved here: measurability (`measurable_versionOf`, `measurable_integral_versionOf`), `versionOf_zero`, `versionOf_lt_top`,
and the identification `versionOf_eq` (if every `annulusLim` is `c_j µ` and `µ{0} = 0`, then `versionOf = µ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The approximating densities and measures -/

/-- The density `ε^{α²/2} e^{α g_ε(x)}` of Definition L0.5. -/
noncomputable def gmcApproxDens (α ε : ℝ) (g : DistRd d) (x : Rd d) : ℝ :=
  ε ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg g ε x)

theorem gmcApproxDens_nonneg (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (g : DistRd d) (x : Rd d) : 0 ≤ gmcApproxDens α ε g x :=
  mul_nonneg (Real.rpow_nonneg hε _) (Real.exp_pos _).le

theorem measurable_gmcApproxDens (α ε : ℝ) : Measurable fun p : DistRd d × Rd d => gmcApproxDens α ε p.1 p.2 := by
  have h : Measurable fun p : DistRd d × Rd d => sphereAvg p.1 ε p.2 :=
    Measurable.comp (f := fun p : DistRd d × Rd d => ((p.1, ε, p.2) : DistRd d × ℝ × Rd d)) measurable_sphereAvg
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact measurable_const.mul (h.const_mul α).exp

/-- The cut approximation `c_j(x) ε^{α²/2} e^{α g_ε(x)} dx`. -/
noncomputable def cutApprox (α : ℝ) (j : ℤ) (ε : ℝ) (g : DistRd d) : Measure (Rd d) :=
  volume.withDensity fun x => ENNReal.ofReal (annulusCut d j x * gmcApproxDens α ε g x)

theorem measurable_cutDens (α : ℝ) (j : ℤ) (ε : ℝ) :
    Measurable fun p : DistRd d × Rd d => annulusCut d j p.2 * gmcApproxDens α ε p.1 p.2 :=
  ((continuous_annulusCut j).measurable.comp measurable_snd).mul (measurable_gmcApproxDens α ε)

theorem cutApprox_univ (α : ℝ) (j : ℤ) (ε : ℝ) (g : DistRd d) :
    cutApprox α j ε g univ = ∫⁻ x, ENNReal.ofReal (annulusCut d j x * gmcApproxDens α ε g x) := by
  rw [cutApprox, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem measurable_cutApprox_univ (α : ℝ) (j : ℤ) (ε : ℝ) :
    Measurable fun g : DistRd d => cutApprox α j ε g univ := by
  simp_rw [cutApprox_univ]
  exact (measurable_cutDens α j ε).ennreal_ofReal.lintegral_prod_right'

theorem integral_cutApprox (α : ℝ) (j : ℤ) {ε : ℝ} (hε : 0 ≤ ε) (g : DistRd d) (f : Rd d → ℝ) :
    ∫ x, f x ∂(cutApprox α j ε g) = ∫ x, f x * annulusCut d j x * gmcApproxDens α ε g x := by
  have hm : Measurable fun x => ENNReal.ofReal (annulusCut d j x * gmcApproxDens α ε g x) :=
    ((measurable_cutDens α j ε).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [cutApprox, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (annulusCut_nonneg j x) (gmcApproxDens_nonneg α hε g x)), smul_eq_mul]
  ring

/-- `x ↦ ∫ f d(cutApprox α j ε g)` in the form of Definition L0.5's functional, for the test function `f c_j`. -/
theorem measurable_integral_cutApprox (α : ℝ) (j : ℤ) {ε : ℝ} (hε : 0 ≤ ε) {f : Rd d → ℝ} (hf : Measurable f) :
    Measurable fun g : DistRd d => ∫ x, f x ∂(cutApprox α j ε g) := by
  simp_rw [integral_cutApprox α j hε]
  have h : Measurable fun p : DistRd d × Rd d => f p.2 * annulusCut d j p.2 * gmcApproxDens α ε p.1 p.2 :=
    ((hf.comp measurable_snd).mul ((continuous_annulusCut j).measurable.comp measurable_snd)).mul
      (measurable_gmcApproxDens α ε)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Rd d)))).measurable

/-! ### Making a measure finite -/

open Classical in
/-- A measure, replaced by `0` when it is infinite. -/
noncomputable def finCut (μ : Measure (Rd d)) : Measure (Rd d) := if μ univ < ⊤ then μ else 0

theorem finCut_of_lt_top {μ : Measure (Rd d)} (h : μ univ < ⊤) : finCut μ = μ := by
  rw [finCut, if_pos h]

theorem finCut_of_not {μ : Measure (Rd d)} (h : ¬μ univ < ⊤) : finCut μ = 0 := by
  rw [finCut, if_neg h]

instance isFiniteMeasure_finCut (μ : Measure (Rd d)) : IsFiniteMeasure (finCut μ) := by
  by_cases h : μ univ < ⊤
  · rw [finCut_of_lt_top h]; exact ⟨h⟩
  · rw [finCut_of_not h]; infer_instance

theorem measurable_integral_finCut_cutApprox (α : ℝ) (j : ℤ) {ε : ℝ} (hε : 0 ≤ ε) {f : Rd d → ℝ}
    (hf : Measurable f) : Measurable fun g : DistRd d => ∫ x, f x ∂(finCut (cutApprox α j ε g)) := by
  classical
  have e : (fun g : DistRd d => ∫ x, f x ∂(finCut (cutApprox α j ε g))) =
      fun g => if cutApprox α j ε g univ < ⊤ then ∫ x, f x ∂(cutApprox α j ε g) else 0 := by
    funext g
    by_cases h : cutApprox α j ε g univ < ⊤
    · rw [finCut_of_lt_top h, if_pos h]
    · rw [finCut_of_not h, if_neg h, integral_zero_measure]
  rw [e]
  exact Measurable.ite (measurableSet_lt (measurable_cutApprox_univ α j ε) measurable_const)
    (measurable_integral_cutApprox α j hε hf) measurable_const

/-! ### The vague limits on the annuli and the version map -/

/-- The vague limit of `k ↦ finCut (c_j ε_k^{α²/2} e^{α g_{ε_k}} dx)` (`0` if none). -/
noncomputable def annulusLim (α : ℝ) (ε : ℕ → ℝ) (j : ℤ) (g : DistRd d) : Measure (Rd d) :=
  vagueLim fun k => finCut (cutApprox α j (ε k) g)

instance isLocallyFiniteMeasure_annulusLim (α : ℝ) (ε : ℕ → ℝ) (j : ℤ) (g : DistRd d) :
    IsLocallyFiniteMeasure (annulusLim α ε j g) :=
  isLocallyFiniteMeasure_vagueLim _

theorem measurable_annulusLim (α : ℝ) {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (j : ℤ) :
    Measurable (annulusLim (d := d) α ε j) :=
  measurable_vagueLim (μs := fun k g => finCut (cutApprox α j (ε k) g)) (fun _ _ => inferInstance)
    fun k _ hf _ => measurable_integral_finCut_cutApprox α j (hε k) hf.measurable

/-- **The version map** `g ↦ Σ_j (annulusLim α ε j g)|_{A_j}`. -/
noncomputable def versionOf (α : ℝ) (ε : ℕ → ℝ) (g : DistRd d) : Measure (Rd d) :=
  Measure.sum fun j : ℤ => (annulusLim α ε j g).restrict (logAnnulus d j)

theorem versionOf_apply (α : ℝ) (ε : ℕ → ℝ) (g : DistRd d) {B : Set (Rd d)} (hB : MeasurableSet B) :
    versionOf α ε g B = ∑' j : ℤ, annulusLim α ε j g (B ∩ logAnnulus d j) := by
  rw [versionOf, Measure.sum_apply _ hB]
  simp_rw [Measure.restrict_apply hB]

theorem measurable_versionOf (α : ℝ) {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) : Measurable (versionOf (d := d) α ε) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [versionOf_apply α ε _ hB]
  exact Measurable.ennreal_tsum fun j =>
    (Measure.measurable_coe (hB.inter (measurableSet_logAnnulus j))).comp (measurable_annulusLim α hε j)

theorem versionOf_zero (α : ℝ) (ε : ℕ → ℝ) (g : DistRd d) : versionOf α ε g {0} = 0 := by
  rw [versionOf_apply α ε g (measurableSet_singleton 0)]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  have e : ({0} : Set (Rd d)) ∩ logAnnulus d j = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => zero_notMem_logAnnulus j (mem_singleton_iff.1 hx.1 ▸ hx.2)
  rw [e, measure_empty]

/-- The version map is finite on the compact subsets of `ℝ^d ∖ {0}` (every `g`). -/
theorem versionOf_lt_top (α : ℝ) (ε : ℕ → ℝ) (g : DistRd d) {K : Set (Rd d)} (hK : IsCompact K)
    (hK0 : K ⊆ {0}ᶜ) : versionOf α ε g K < ⊤ := by
  obtain ⟨s, hs⟩ := exists_finset_logAnnulus hK hK0
  rw [versionOf_apply α ε g hK.measurableSet, tsum_eq_sum fun j hj => by rw [hs j hj, measure_empty]]
  refine ENNReal.sum_lt_top.2 fun j _ => ?_
  exact (measure_mono inter_subset_left).trans_lt hK.measure_lt_top

/-- `g ↦ ∫ ψ d(versionOf α ε g)` is measurable for `ψ ∈ C_c(ℝ^d ∖ {0})`. -/
theorem measurable_integral_versionOf (α : ℝ) {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) {ψ : Rd d → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ {0}ᶜ) :
    Measurable fun g : DistRd d => ∫ x, ψ x ∂(versionOf α ε g) := by
  set K := tsupport ψ with hK
  have hKm : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hres : Measurable fun g : DistRd d => (versionOf α ε g).restrict K := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp_rw [Measure.restrict_apply hB]
    exact (Measure.measurable_coe (hB.inter hKm)).comp (measurable_versionOf α hε)
  have e : ∀ g : DistRd d, ∫ x, ψ x ∂(versionOf α ε g) =
      (∫⁻ x, ENNReal.ofReal (ψ x) ∂((versionOf α ε g).restrict K)).toReal -
        (∫⁻ x, ENNReal.ofReal (-ψ x) ∂((versionOf α ε g).restrict K)).toReal := by
    intro g
    have hfin : IsFiniteMeasure ((versionOf α ε g).restrict K) :=
      isFiniteMeasure_restrict.2 (versionOf_lt_top α ε g hψc hψU).ne
    rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hψ.integrable_of_hasCompactSupport hψc),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport hx]
  simp_rw [e]
  exact ((Measure.measurable_lintegral hψ.measurable.ennreal_ofReal).comp hres).ennreal_toReal.sub
    ((Measure.measurable_lintegral hψ.measurable.neg.ennreal_ofReal).comp hres).ennreal_toReal

/-- **Identification**: if every `annulusLim α ε j g` is `c_j µ` and `µ{0} = 0`, then `versionOf α ε g = µ`. -/
theorem versionOf_eq {α : ℝ} {ε : ℕ → ℝ} {g : DistRd d} {μ : Measure (Rd d)} (hμ0 : μ {0} = 0)
    (h : ∀ j, annulusLim α ε j g = μ.withDensity fun x => ENNReal.ofReal (annulusCut d j x)) :
    versionOf α ε g = μ := by
  have hj : ∀ j, (annulusLim α ε j g).restrict (logAnnulus d j) = μ.restrict (logAnnulus d j) := by
    intro j
    ext B hB
    have hBA := hB.inter (measurableSet_logAnnulus (d := d) j)
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB, h j, withDensity_apply _ hBA]
    rw [setLIntegral_congr_fun hBA fun x hx => by rw [annulusCut_eq_one hx.2, ENNReal.ofReal_one],
      setLIntegral_one]
  rw [versionOf]
  simp_rw [hj]
  rw [← Measure.restrict_iUnion pairwise_disjoint_logAnnulus measurableSet_logAnnulus, iUnion_logAnnulus]
  ext B hB
  rw [Measure.restrict_apply hB, ← sdiff_eq, measure_sdiff_null hμ0]

end LBMHigherDim
