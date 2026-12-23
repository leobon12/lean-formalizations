import NonposCharge.Proofs.S08MeanKer

/-!
# Proposition 8.5 (`prop:conc`), part 7: the density of one graph

`gm K ξ a n A u f q = ∫_A Φ e^{ξ f_n(z)} k_{0,n,z+u}(q) ℋ¹(dz)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ}

/-- `∫_A Φ e^{ξ f_n(z)} k_{0,n,z+u}(q) ℋ¹(dz)` -/
def gm (K : NoiseKernel d) (ξ : ℝ) (a n : ℕ) (A : Set (Space d)) (u : Space d) (f : Fld d) (q : ℝ × Space d) : ℝ :=
  ∫ z in A, dens ξ a (f n) z * bk K n (z + u) q ∂(H1 d)

variable (K : NoiseKernel d) (ξ : ℝ) (a n : ℕ)

theorem measurable_dens' : Measurable fun p : Fld d × Space d => dens ξ a (p.1 n) p.2 := by
  have h1 : Continuous fun p : Fld d × Space d => p.1 n p.2 := ((continuous_apply n).comp continuous_fst).eval continuous_snd
  have h2 : Measurable fun x : Space d => phiW a x := by
    have h3 := measurable_dens 0 a (f := fun _ : Space d => (0 : ℝ)) continuous_const
    have h4 : dens 0 a (fun _ : Space d => (0 : ℝ)) = fun x => phiW a x := by funext x; simp [dens]
    rwa [h4] at h3
  exact (h2.comp measurable_snd).mul (Real.measurable_exp.comp (h1.measurable.const_mul ξ))

theorem measurable_param {X U T : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace T] [Add U] [MeasurableAdd₂ U] (μ : Measure U) [SFinite μ] {F : X → U → ℝ}
    (hF : Measurable (Function.uncurry F)) {H : U → T → ℝ} (hH : Measurable (Function.uncurry H)) :
    Measurable fun p : (U × X) × T => ∫ z, F p.1.2 z * H (z + p.1.1) p.2 ∂μ := by
  have e1 : Measurable fun p : ((U × X) × T) × U => (p.1.1.2, p.2) := measurable_fst.fst.snd.prodMk measurable_snd
  have e2 : Measurable fun p : ((U × X) × T) × U => (p.2 + p.1.1.1, p.1.2) := (measurable_snd.add measurable_fst.fst.fst).prodMk measurable_fst.snd
  have h : Measurable fun p : ((U × X) × T) × U => F p.1.1.2 p.2 * H (p.2 + p.1.1.1) p.1.2 := (hF.comp e1).mul (hH.comp e2)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_gm {A : Set (Space d)} (hA : A ∈ segGraphs d) : Measurable fun p : (Space d × Fld d) × (ℝ × Space d) => gm K ξ a n A p.1.1 p.1.2 p.2 := by
  have := isFinite_graph hA
  exact measurable_param ((H1 d).restrict A) (F := fun (f : Fld d) z => dens ξ a (f n) z) (measurable_dens' ξ a n) (H := bk K n) (measurable_bk K n)

variable {K ξ a n}

theorem gm_nonneg (A : Set (Space d)) (u : Space d) (f : Fld d) (q : ℝ × Space d) : 0 ≤ gm K ξ a n A u f q :=
  integral_nonneg fun _ => mul_nonneg (dens_nonneg _ _ _ _) (bk_nonneg _ _ _ _)

theorem integrableOn_gm {A : Set (Space d)} (hA : A ∈ segGraphs d) (u : Space d) (f : Fld d) (q : ℝ × Space d) :
    IntegrableOn (fun z => dens ξ a (f n) z * bk K n (z + u) q) A (H1 d) := by
  obtain ⟨B, -, hB⟩ := exists_bk_bound K n
  exact (integrableOn_dens ξ a (f n) hA).mul_bdd (c := B) (((measurable_bk K n).comp ((measurable_id.add_const u).prodMk measurable_const)).aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (bk_nonneg _ _ _ _)]; exact hB _ _)

theorem gm_le {B : ℝ} (hB : ∀ z q, bk K n z q ≤ B) {A : Set (Space d)} (hA : A ∈ segGraphs d) (u : Space d) (f : Fld d) (q : ℝ × Space d) :
    gm K ξ a n A u f q ≤ lr ξ a n f A * B := by
  rw [lr_eq, ← integral_mul_const]
  exact integral_mono (integrableOn_gm hA u f q) ((integrableOn_dens ξ a (f n) hA).mul_const _) fun z => mul_le_mul_of_nonneg_left (hB _ _) (dens_nonneg _ _ _ _)

theorem gm_region {R : ℝ} (hR : IsKernelRadius K R) {A : Set (Space d)} (hA : A ∈ segGraphs d) {u : Space d} (hu : u ∈ cbox (0 : Space d) 1) (f : Fld d)
    {q : ℝ × Space d} (hq : q ∉ region d n R) : gm K ξ a n A u f q = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  rw [bk_region hR n (hA.2.1 hz) hu hq, mul_zero]

/-- Fubini's theorem. -/
theorem integral_gm {R : ℝ} (hR : IsKernelRadius K R) {A : Set (Space d)} (hA : A ∈ segGraphs d) {u : Space d} (hu : u ∈ cbox (0 : Space d) 1) (f : Fld d)
    (v : WhiteNoiseIndex d) : ξ * ∫ q, gm K ξ a n A u f q * v q = dlen K ξ a n f A (tr u v) := by
  have := isFinite_graph hA
  obtain ⟨B, hB0, hB⟩ := exists_bk_bound K n
  have hAm := (measurableSet_graph hA).measurableSet
  have hvi : Integrable (fun q => (region d n R).indicator (fun _ => B) q * |v q|) :=
    (memLp_indicator_const 2 (measurableSet_region n R) B (Or.inr (volume_region n R))).integrable_mul (Lp.memLp v).abs
  have h1 : Integrable (fun p : Space d × (ℝ × Space d) => dens ξ a (f n) p.1 * bk K n (p.1 + u) p.2 * v p.2) (((H1 d).restrict A).prod volume) := by
    refine ((integrableOn_dens ξ a (f n) hA).mul_prod hvi).mono' ?_ ?_
    · exact ((((measurable_dens ξ a (f n).continuous).comp measurable_fst).mul ((measurable_bk K n).comp ((measurable_fst.add_const u).prodMk measurable_snd))).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable v).comp_snd
    · have h2 : ∀ᵐ p ∂(((H1 d).restrict A).prod (volume : Measure (ℝ × Space d))), p.1 ∈ A :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hAm)
      filter_upwards [h2] with p hp
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (dens_nonneg _ _ _ _), Real.norm_of_nonneg (bk_nonneg _ _ _ _), Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (dens_nonneg _ _ _ _)
      by_cases hq : p.2 ∈ region d n R
      · rw [indicator_of_mem hq]; exact hB _ _
      · rw [indicator_of_notMem hq, bk_region hR n (hA.2.1 hp) hu hq]
  rw [dlen]
  congr 1
  calc ∫ q, gm K ξ a n A u f q * v q = ∫ q : ℝ × Space d, ∫ z in A, dens ξ a (f n) z * bk K n (z + u) q * v q ∂(H1 d) := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ z in A, (∫ q : ℝ × Space d, dens ξ a (f n) z * bk K n (z + u) q * v q) ∂(H1 d) := (integral_integral_swap (f := fun z q => dens ξ a (f n) z * bk K n (z + u) q * v q) h1).symm
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change ∫ q : ℝ × Space d, dens ξ a (f n) z * bk K n (z + u) q * v q = dens ξ a (f n) z * ⟪tr u v, bandKer K 0 (n : ℝ) z⟫
        rw [inner_tr, inner_bandKer_eq_integral, ← integral_const_mul]
        simp only [mul_assoc]

end NonposCharge.Proofs.Mean
