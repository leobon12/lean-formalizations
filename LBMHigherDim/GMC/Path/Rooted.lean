import LBMHigherDim.GMC.Path.RootedExp
import LBMHigherDim.GMC.Path.ExpMoment
import GMCTilings.Voronoi.Enumerate
import LBMHigherDim.Field.SphPath
import LBMHigherDim.GMC.FirstMoment

/-!
# The rooted measure of the canonical GMC (blueprint L1, Prop L1.13 (4), weighted form, triple `(ℝ^d, Leb, id)`; GMC-11)

**`lintegral_canonGMC_rooted`**: on the canonical space, for every Borel `F ≥ 0` on `DistRd d × ℝ^d`,
`E ∫ F(g, z) Ψ_α(g)(dz) = ∫ w_α(z) E F(g + αK(z,·), z) dz`, given (N1) `CanonIsGMCOfInput d α` and the first moment.
**`IsNormalizedLGF.lintegral_canonGMC_rooted`** is the same for every normalized LGF.

Proof (the blueprint's): for a bounded Borel `T` and Borel `D`, the finite measures on `ℝ^J` (`J` a finite set of test
functions) `A ↦ E[1_A((g,φ)_{φ ∈ J}) µ_g(D ∩ T)]` and `A ↦ ∫_{D ∩ T} w_α(z) P((g + αK(z,·), φ)_{φ∈J} ∈ A) dz` have the same
exponential moments (`lintegral_exp_mul_canonGMC`: a linear functional of the pairings is the pairing with one test function,
`dualTest`), hence are equal (`ext_of_lintegral_exp_eq`); GMCTilings' monotone class step `lintegral_kernel_eq_of_rect` gives
the formula on `T`, and `T = B(0,n) ↑ ℝ^d`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Linear functionals of finitely many pairings -/

open Classical in
/-- The test function `Σ_{φ ∈ J} L(e_φ) φ` representing a linear functional `L` of the pairings with `J`. -/
noncomputable def dualTest (J : Finset (TestRd d)) (L : StrongDual ℝ (J → ℝ)) : TestRd d :=
  ∑ i : J, L (fun j => if i = j then 1 else 0) • (i : TestRd d)

open Classical in
theorem apply_pairF (J : Finset (TestRd d)) (L : StrongDual ℝ (J → ℝ)) (g : DistRd d) :
    L (GMCTilings.pairF J g) = g (dualTest J L) := by
  rw [show L (GMCTilings.pairF J g) = L.toLinearMap (GMCTilings.pairF J g) from rfl,
    LinearMap.pi_apply_eq_sum_univ, dualTest, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-! ### The kernel `g ↦ Ψ_α(g)` -/

/-- `g ↦ Ψ_α(g)` as an s-finite kernel (GMCTilings' `Voronoi.locKernel`, as for `gmcKer`). -/
noncomputable def canonKer (α : ℝ) : Kernel (DistRd d) (Rd d) :=
  GMCTilings.Voronoi.locKernel.comap (canonGMC α) (measurable_canonGMC' α)

instance (α : ℝ) : IsSFiniteKernel (canonKer (d := d) α) := by
  unfold canonKer
  infer_instance

theorem canonKer_apply (hd : 2 ≤ d) (α : ℝ) (g : DistRd d) : canonKer α g = canonGMC α g := by
  have := isLocallyFiniteMeasure_canonGMC hd α g
  rw [canonKer, Kernel.comap_apply, GMCTilings.Voronoi.locKernel_apply,
    GMCTilings.Voronoi.locPart_eq fun R => (isCompact_closedBall _ _).measure_lt_top.ne]

/-! ### Finiteness on bounded sets -/

theorem setLIntegral_ofReal_lt_top {f : Rd d → ℝ} (hf : Continuous f) {T : Set (Rd d)} (hT : Bornology.IsBounded T) :
    ∫⁻ x in T, ENNReal.ofReal (f x) < ⊤ := by
  obtain ⟨R, hR⟩ := hT.subset_closedBall (0 : Rd d)
  calc ∫⁻ x in T, ENNReal.ofReal (f x) ≤ ∫⁻ x in closedBall (0 : Rd d) R, ENNReal.ofReal (f x) :=
        lintegral_mono_set hR
    _ < ⊤ := (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).lintegral_lt_top

/-! ### The rectangles -/

section Rect

variable {α : ℝ}

/-- The two measures of the rectangle identity coincide. -/
theorem rect_measures_eq (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (J : Finset (TestRd d)) {S : Set (Rd d)} (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ((normLGFLaw d).withDensity fun g => canonGMC α g S).map (GMCTilings.pairF J) =
      (((volume.restrict S).withDensity fun z => ENNReal.ofReal (gmcWeight d α z)).prod (normLGFLaw d)).map
        (fun p : Rd d × DistRd d => GMCTilings.pairF J (p.2 + GMCTilings.Normalizer.insF α p.1)) := by
  have := (normLGFLaw_spec d hd).1
  have hpJ := GMCTilings.measurable_pairF (d := d) J
  have hsh : Measurable fun p : Rd d × DistRd d => p.2 + GMCTilings.Normalizer.insF α p.1 :=
    GMCTilings.Normalizer.measurable_add_insF hd α measurable_snd measurable_fst
  have hw := (measurable_gmcWeight d α).ennreal_ofReal
  set μS : Measure (Rd d) := (volume.restrict S).withDensity fun z => ENNReal.ofReal (gmcWeight d α z) with hμS
  -- integrals against the two measures
  have h1 : ∀ G : (J → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ x, G x ∂(((normLGFLaw d).withDensity fun g => canonGMC α g S).map (GMCTilings.pairF J)) =
        ∫⁻ g, canonGMC α g S * G (GMCTilings.pairF J g) ∂(normLGFLaw d) := fun G hG => by
    rw [lintegral_map hG hpJ]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_canonGMC_apply α hS) (hG.comp hpJ)
  have h2 : ∀ G : (J → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ x, G x ∂((μS.prod (normLGFLaw d)).map
        (fun p : Rd d × DistRd d => GMCTilings.pairF J (p.2 + GMCTilings.Normalizer.insF α p.1))) =
        ∫⁻ z in S, ENNReal.ofReal (gmcWeight d α z) *
          ∫⁻ g, G (GMCTilings.pairF J (g + GMCTilings.Normalizer.insF α z)) ∂(normLGFLaw d) := fun G hG => by
    have hc : Measurable fun p : Rd d × DistRd d => G (GMCTilings.pairF J (p.2 + GMCTilings.Normalizer.insF α p.1)) :=
      hG.comp (hpJ.comp hsh)
    have hm2 : Measurable fun p : Rd d × DistRd d => GMCTilings.pairF J (p.2 + GMCTilings.Normalizer.insF α p.1) :=
      hpJ.comp hsh
    rw [lintegral_map hG hm2, lintegral_prod _ hc.aemeasurable, hμS]
    exact lintegral_withDensity_eq_lintegral_mul _ hw hc.lintegral_prod_right'
  -- the exponential moments
  have hexp : ∀ L : StrongDual ℝ (J → ℝ),
      ∫⁻ g, canonGMC α g S * ENNReal.ofReal (Real.exp (L (GMCTilings.pairF J g))) ∂(normLGFLaw d) =
        ∫⁻ z in S, ENNReal.ofReal (gmcWeight d α z) *
          ∫⁻ g, ENNReal.ofReal (Real.exp (L (GMCTilings.pairF J (g + GMCTilings.Normalizer.insF α z)))) ∂(normLGFLaw d) := by
    intro L
    simp_rw [apply_pairF, mul_comm (canonGMC α _ S)]
    exact lintegral_exp_mul_canonGMC hd hin hfm (dualTest J L) hS
  have hfinS : ∫⁻ z in S, ENNReal.ofReal (gmcWeight d α z) ≠ ⊤ :=
    (setLIntegral_ofReal_lt_top (continuous_gmcWeight hd α) hSb).ne
  have hexpfin : ∀ L : StrongDual ℝ (J → ℝ),
      ∫⁻ g, canonGMC α g S * ENNReal.ofReal (Real.exp (L (GMCTilings.pairF J g))) ∂(normLGFLaw d) ≠ ⊤ := by
    intro L
    rw [hexp L]
    simp_rw [apply_pairF, lintegral_exp_pairing_insF hd α _ (dualTest J L)]
    have hc : Continuous fun z => gmcWeight d α z * (Real.exp (α * kernelPotC d (dualTest J L) z) *
        Real.exp (GMCTilings.covBil (dualTest J L) (dualTest J L) / 2)) :=
      (continuous_gmcWeight hd α).mul ((Real.continuous_exp.comp (continuous_const.mul
        (kernelPotC d (dualTest J L)).continuous)).mul continuous_const)
    refine ne_top_of_le_ne_top (setLIntegral_ofReal_lt_top hc hSb).ne (le_of_eq (lintegral_congr fun z => ?_))
    rw [ENNReal.ofReal_mul (gmcWeight_pos d α z).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hfin1 : IsFiniteMeasure (((normLGFLaw d).withDensity fun g => canonGMC α g S).map (GMCTilings.pairF J)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hpJ MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hfm S hS]
    exact lt_top_iff_ne_top.2 hfinS
  have hfin2 : IsFiniteMeasure ((μS.prod (normLGFLaw d)).map
      (fun p : Rd d × DistRd d => GMCTilings.pairF J (p.2 + GMCTilings.Normalizer.insF α p.1))) := by
    refine ⟨?_⟩
    have := h2 (fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one, one_mul] at this
    rw [this]
    exact lt_top_iff_ne_top.2 hfinS
  refine ext_of_lintegral_exp_eq (fun L => ?_) (fun L => ?_)
  · have hG : Measurable fun x : J → ℝ => ENNReal.ofReal (Real.exp (L x)) :=
      (Real.measurable_exp.comp L.continuous.measurable).ennreal_ofReal
    rw [h1 _ hG, h2 _ hG]
    exact hexp L
  · have hG : Measurable fun x : J → ℝ => ENNReal.ofReal (Real.exp (L x)) :=
      (Real.measurable_exp.comp L.continuous.measurable).ennreal_ofReal
    rw [h1 _ hG]
    exact hexpfin L

end Rect

section Main

variable {α : ℝ}

/-- The first moment on the canonical space in the `L²` phase (GMC2's `lintegral_canonGMC_apply`). -/
theorem canonFirstMoment_of_sq_lt (hd : 2 ≤ d) (hα : α ^ 2 < d) : CanonFirstMoment d α := by
  have := (normLGFLaw_spec d hd).1
  exact fun A hA => lintegral_canonGMC_apply hd hα (normLGFLaw_spec d hd).2.1 hA

/-- **The rectangle identity** for a bounded continuous function of finitely many pairings and a bounded Borel `S`. -/
theorem lintegral_pairF_mul_canonGMC (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    (J : Finset (TestRd d)) (f : (J → ℝ) →ᵇ ℝ≥0) {S : Set (Rd d)} (hS : MeasurableSet S)
    (hSb : Bornology.IsBounded S) :
    ∫⁻ g, (f (GMCTilings.pairF J g) : ℝ≥0∞) * canonGMC α g S ∂(normLGFLaw d) =
      ∫⁻ z in S, ENNReal.ofReal (gmcWeight d α z) *
        ∫⁻ g, (f (GMCTilings.pairF J (g + GMCTilings.Normalizer.insF α z)) : ℝ≥0∞) ∂(normLGFLaw d) := by
  have := (normLGFLaw_spec d hd).1
  have hpJ := GMCTilings.measurable_pairF (d := d) J
  have hsh : Measurable fun p : Rd d × DistRd d => p.2 + GMCTilings.Normalizer.insF α p.1 :=
    GMCTilings.Normalizer.measurable_add_insF hd α measurable_snd measurable_fst
  have hG : Measurable fun x : J → ℝ => (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hm2 : Measurable fun p : Rd d × DistRd d => GMCTilings.pairF J (p.2 + GMCTilings.Normalizer.insF α p.1) :=
    hpJ.comp hsh
  have hc : Measurable fun p : Rd d × DistRd d =>
      (f (GMCTilings.pairF J (p.2 + GMCTilings.Normalizer.insF α p.1)) : ℝ≥0∞) := hG.comp hm2
  have e := congrArg (fun μ => ∫⁻ x, (f x : ℝ≥0∞) ∂μ) (rect_measures_eq hd hin hfm J hS hSb)
  rw [lintegral_map hG hpJ, lintegral_map hG hm2, lintegral_prod _ hc.aemeasurable] at e
  have e2 : ∫⁻ a, (f (GMCTilings.pairF J a) : ℝ≥0∞) ∂((normLGFLaw d).withDensity fun g => canonGMC α g S) =
      ∫⁻ g, canonGMC α g S * (f (GMCTilings.pairF J g) : ℝ≥0∞) ∂(normLGFLaw d) :=
    lintegral_withDensity_eq_lintegral_mul _ (measurable_canonGMC_apply α hS) (hG.comp hpJ)
  have e3 : ∫⁻ x, ∫⁻ y, (f (GMCTilings.pairF J (y + GMCTilings.Normalizer.insF α x)) : ℝ≥0∞) ∂(normLGFLaw d)
        ∂((volume.restrict S).withDensity fun z => ENNReal.ofReal (gmcWeight d α z)) =
      ∫⁻ z in S, ENNReal.ofReal (gmcWeight d α z) *
        ∫⁻ g, (f (GMCTilings.pairF J (g + GMCTilings.Normalizer.insF α z)) : ℝ≥0∞) ∂(normLGFLaw d) :=
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gmcWeight d α).ennreal_ofReal hc.lintegral_prod_right'
  calc ∫⁻ g, (f (GMCTilings.pairF J g) : ℝ≥0∞) * canonGMC α g S ∂(normLGFLaw d)
      = ∫⁻ g, canonGMC α g S * (f (GMCTilings.pairF J g) : ℝ≥0∞) ∂(normLGFLaw d) :=
        lintegral_congr fun g => mul_comm _ _
    _ = _ := e2.symm
    _ = _ := e
    _ = _ := e3

/-- **The rooted measure on a bounded Borel set** `T`. -/
theorem lintegral_canonGMC_rooted_restrict (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α)
    (hfm : CanonFirstMoment d α) {T : Set (Rd d)} (hT : MeasurableSet T) (hTb : Bornology.IsBounded T)
    {F : DistRd d × Rd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, ∫⁻ z in T, F (g, z) ∂(canonGMC α g) ∂(normLGFLaw d) =
      ∫⁻ z in T, ENNReal.ofReal (gmcWeight d α z) *
        ∫⁻ g, F (g + GMCTilings.Normalizer.insF α z, z) ∂(normLGFLaw d) := by
  have := (normLGFLaw_spec d hd).1
  have hsh : Measurable fun q : Rd d × DistRd d => q.2 + GMCTilings.Normalizer.insF α q.1 :=
    GMCTilings.Normalizer.measurable_add_insF hd α measurable_snd measurable_fst
  have hκ : ∀ g, ((canonKer α).restrict hT) g = (canonGMC α g).restrict T := fun g => by
    rw [Kernel.restrict_apply, canonKer_apply hd]
  have hfin : ∫⁻ g, ((canonKer α).restrict hT) g univ ∂(normLGFLaw d) ≠ ⊤ := by
    simp_rw [hκ, Measure.restrict_apply_univ]
    rw [hfm T hT]
    exact (setLIntegral_ofReal_lt_top (continuous_gmcWeight hd α) hTb).ne
  have key := GMCTilings.lintegral_kernel_eq_of_rect (d := d) (Z := Rd d) (𝒟 := {s | MeasurableSet s})
    MeasurableSpace.generateFrom_measurableSet MeasurableSpace.isPiSystem_measurableSet (by simp only [Set.mem_ofPred_eq, MeasurableSet.univ])
    (Q := normLGFLaw d) (κ := (canonKer α).restrict hT) (ν := volume.restrict T)
    (W := fun z => ENNReal.ofReal (gmcWeight d α z)) (measurable_gmcWeight d α).ennreal_ofReal
    (S := fun z => GMCTilings.Normalizer.insF α z) hsh hfin (fun J f D hD' => by
      have hD : MeasurableSet D := hD'
      simp only [hκ, Measure.restrict_apply hD, Measure.restrict_restrict hD]
      exact lintegral_pairF_mul_canonGMC hd hin hfm J f (hD.inter hT) (hTb.subset inter_subset_right)) hF
  simpa only [hκ] using key

/-- Monotone convergence over the balls `B(0,n)`. -/
theorem iSup_setLIntegral_ball (μ : Measure (Rd d)) {f : Rd d → ℝ≥0∞} (hf : Measurable f) :
    ⨆ n : ℕ, ∫⁻ z in ball (0 : Rd d) n, f z ∂μ = ∫⁻ z, f z ∂μ := by
  simp_rw [← lintegral_indicator measurableSet_ball]
  rw [← lintegral_iSup (fun n => hf.indicator measurableSet_ball)]
  · congr 1
    funext z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    refine le_antisymm (iSup_le fun m => indicator_le_self _ _ _) (le_iSup_of_le n ?_)
    rw [indicator_of_mem (by rw [mem_ball_zero_iff]; exact hn)]
  · intro a b hab z
    exact indicator_le_indicator_of_subset (ball_subset_ball (by exact_mod_cast hab)) (fun _ => zero_le) z

/-- **The rooted measure (Prop L1.13 (4), weighted form, triple `(ℝ^d, Leb, id)`), canonical space.** -/
theorem lintegral_canonGMC_rooted (hd : 2 ≤ d) (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α)
    {F : DistRd d × Rd d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, ∫⁻ z, F (g, z) ∂(canonGMC α g) ∂(normLGFLaw d) =
      ∫⁻ z, ENNReal.ofReal (gmcWeight d α z) *
        ∫⁻ g, F (g + GMCTilings.Normalizer.insF α z, z) ∂(normLGFLaw d) := by
  have := (normLGFLaw_spec d hd).1
  have hsh : Measurable fun q : Rd d × DistRd d => (q.2 + GMCTilings.Normalizer.insF α q.1, q.1) :=
    (GMCTilings.Normalizer.measurable_add_insF hd α measurable_snd measurable_fst).prodMk measurable_fst
  have hR : Measurable fun z => ENNReal.ofReal (gmcWeight d α z) *
      ∫⁻ g, F (g + GMCTilings.Normalizer.insF α z, z) ∂(normLGFLaw d) :=
    (measurable_gmcWeight d α).ennreal_ofReal.mul (hF.comp hsh).lintegral_prod_right'
  have hmeasL : ∀ n : ℕ, Measurable fun g : DistRd d => ∫⁻ z in ball (0 : Rd d) n, F (g, z) ∂(canonGMC α g) := by
    intro n
    have hFn : Measurable fun p : DistRd d × Rd d => (ball (0 : Rd d) n).indicator (fun z => F (p.1, z)) p.2 := by
      have : (fun p : DistRd d × Rd d => (ball (0 : Rd d) n).indicator (fun z => F (p.1, z)) p.2) =
          (univ ×ˢ ball (0 : Rd d) n).indicator F := by
        funext p
        by_cases hp : p.2 ∈ ball (0 : Rd d) n <;> simp [indicator, hp, mem_prod]
      rw [this]
      exact hF.indicator (MeasurableSet.univ.prod measurableSet_ball)
    have hk := hFn.lintegral_kernel_prod_right' (κ := canonKer (d := d) α)
    simp_rw [canonKer_apply hd] at hk
    simpa only [lintegral_indicator measurableSet_ball] using hk
  calc ∫⁻ g, ∫⁻ z, F (g, z) ∂(canonGMC α g) ∂(normLGFLaw d)
      = ∫⁻ g, ⨆ n : ℕ, ∫⁻ z in ball (0 : Rd d) n, F (g, z) ∂(canonGMC α g) ∂(normLGFLaw d) := by
        refine lintegral_congr fun g => ?_
        have hFg : Measurable fun z => F (g, z) := hF.comp measurable_prodMk_left
        exact (iSup_setLIntegral_ball _ hFg).symm
    _ = ⨆ n : ℕ, ∫⁻ g, ∫⁻ z in ball (0 : Rd d) n, F (g, z) ∂(canonGMC α g) ∂(normLGFLaw d) :=
        lintegral_iSup hmeasL fun a b hab g => lintegral_mono_set (ball_subset_ball (by exact_mod_cast hab))
    _ = ⨆ n : ℕ, ∫⁻ z in ball (0 : Rd d) n, ENNReal.ofReal (gmcWeight d α z) *
          ∫⁻ g, F (g + GMCTilings.Normalizer.insF α z, z) ∂(normLGFLaw d) :=
        iSup_congr fun n => lintegral_canonGMC_rooted_restrict hd hin hfm measurableSet_ball isBounded_ball hF
    _ = _ := iSup_setLIntegral_ball _ hR

/-- **The rooted measure (Prop L1.13 (4), weighted form, triple `(ℝ^d, Leb, id)`; GMC-11)** for every normalized LGF:
`E ∫ F(h, z) Ψ_α(h)(dz) = ∫ w_α(z) E F(h + αK(z,·), z) dz` for every Borel `F ≥ 0`. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.lintegral_canonGMC_rooted (hd : 2 ≤ d)
    (hin : CanonIsGMCOfInput.{0} d α) (hfm : CanonFirstMoment d α) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {F : DistRd d × Rd d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ z, F (h ω, z) ∂(canonGMC α (h ω)) ∂P =
      ∫⁻ z, ENNReal.ofReal (gmcWeight d α z) * ∫⁻ ω, F (h ω + GMCTilings.Normalizer.insF α z, z) ∂P := by
  have hmh := hh.1.measurable
  have hlaw := hh.map_eq_normLGFLaw hd
  have hL : Measurable fun g : DistRd d => ∫⁻ z, F (g, z) ∂(canonGMC α g) := by
    have hk := hF.lintegral_kernel_prod_right' (κ := canonKer (d := d) α)
    simpa only [canonKer_apply hd] using hk
  rw [← lintegral_map hL hmh, hlaw, LBMHigherDim.lintegral_canonGMC_rooted hd hin hfm hF]
  refine lintegral_congr fun z => ?_
  congr 1
  have hFz : Measurable fun g : DistRd d => F (g + GMCTilings.Normalizer.insF α z, z) :=
    hF.comp ((GMCTilings.Normalizer.measurable_add_insF hd α measurable_id measurable_const).prodMk measurable_const)
  rw [← hlaw, lintegral_map hFz hmh]

end Main

end LBMHigherDim
