import NonposCharge.Defs.S10
import NonposCharge.Proofs.S02IndLocal
import NonposCharge.Proofs.S02IndOrth

/-!
# Lemma 14.2 (`lem:axstructure`): resampling the noise off a region

`cutN hA f = 1_A f`. If `W`, `W'` are independent white noises, then `f ↦ W(1_A f) + W'(1_{A^c} f)` is a white noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `1_A f` in `L²`. -/
def cutN {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (f : WhiteNoiseIndex d) : WhiteNoiseIndex d :=
  ((Lp.memLp f).indicator hA).toLp _

theorem coeFn_cutN {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (f : WhiteNoiseIndex d) :
    (cutN hA f : ℝ × Space d → ℝ) =ᵐ[volume] A.indicator f := MemLp.coeFn_toLp _

theorem cutN_add {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (f g : WhiteNoiseIndex d) :
    cutN hA (f + g) = cutN hA f + cutN hA g := by
  apply Lp.ext
  filter_upwards [coeFn_cutN hA (f + g), coeFn_cutN hA f, coeFn_cutN hA g, Lp.coeFn_add f g,
    Lp.coeFn_add (cutN hA f) (cutN hA g)] with p h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3]
  by_cases hp : p ∈ A
  · simp only [indicator_of_mem hp, h4, Pi.add_apply]
  · simp only [indicator_of_notMem hp, add_zero]

theorem cutN_smul {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (c : ℝ) (f : WhiteNoiseIndex d) :
    cutN hA (c • f) = c • cutN hA f := by
  apply Lp.ext
  filter_upwards [coeFn_cutN hA (c • f), coeFn_cutN hA f, Lp.coeFn_smul c f, Lp.coeFn_smul c (cutN hA f)] with p h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2]
  by_cases hp : p ∈ A
  · simp only [indicator_of_mem hp, h3, Pi.smul_apply]
  · simp only [indicator_of_notMem hp, smul_zero]

/-- `1_A` as a linear map. -/
def cutL {A : Set (ℝ × Space d)} (hA : MeasurableSet A) : WhiteNoiseIndex d →ₗ[ℝ] WhiteNoiseIndex d where
  toFun := cutN hA
  map_add' := cutN_add hA
  map_smul' := cutN_smul hA

theorem cutN_add_compl {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (f : WhiteNoiseIndex d) :
    cutN hA f + cutN hA.compl f = f := by
  apply Lp.ext
  filter_upwards [coeFn_cutN hA f, coeFn_cutN hA.compl f, Lp.coeFn_add (cutN hA f) (cutN hA.compl f)] with p h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]
  exact congrFun (indicator_self_add_compl A (f : ℝ × Space d → ℝ)) p

/-- `1_A f` vanishes off `A`. -/
theorem cutN_supported {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (f : WhiteNoiseIndex d) :
    ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → cutN hA f p = 0 := by
  filter_upwards [coeFn_cutN hA f] with p h hp
  rw [h, indicator_of_notMem hp]

/-- If `f` vanishes off `A`, then `1_{A^c} f = 0`. -/
theorem cutN_compl_eq_zero {A : Set (ℝ × Space d)} (hA : MeasurableSet A) {f : WhiteNoiseIndex d}
    (hf : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f p = 0) : cutN hA.compl f = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_cutN hA.compl f, hf, Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × Space d))] with p h1 h2 h3
  rw [h1, h3]
  by_cases hp : p ∈ A
  · exact indicator_of_notMem (not_not.2 hp : p ∉ Aᶜ) _
  · rw [indicator_of_mem hp, h2 hp]; rfl

theorem cutN_eq_self {A : Set (ℝ × Space d)} (hA : MeasurableSet A) {f : WhiteNoiseIndex d}
    (hf : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f p = 0) : cutN hA f = f := by
  have h := cutN_add_compl hA f
  rwa [cutN_compl_eq_zero hA hf, add_zero] at h

theorem inner_cutN {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (f : WhiteNoiseIndex d) :
    ⟪cutN hA f, cutN hA.compl f⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [cutN_supported hA f, cutN_supported hA.compl f] with p h1 h2
  by_cases hp : p ∈ A
  · rw [h2 (not_not.2 hp : p ∉ Aᶜ), inner_zero_right]; rfl
  · rw [h1 hp, inner_zero_left]; rfl

theorem norm_sq_cutN {A : Set (ℝ × Space d)} (hA : MeasurableSet A) (f : WhiteNoiseIndex d) :
    ‖f‖ ^ 2 = ‖cutN hA f‖ ^ 2 + ‖cutN hA.compl f‖ ^ 2 := by
  have h := norm_add_sq_real (cutN hA f) (cutN hA.compl f)
  rwa [cutN_add_compl, inner_cutN, mul_zero, add_zero] at h

theorem cutN_sum {A : Set (ℝ × Space d)} (hA : MeasurableSet A) {ι : Type} [Fintype ι] (f : ι → WhiteNoiseIndex d) (c : ι → ℝ) :
    cutN hA (∑ i, c i • f i) = ∑ i, c i • cutN hA (f i) := by
  have h := map_sum (cutL hA) (fun i => c i • f i) Finset.univ
  simp only [map_smul] at h
  exact h

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- The noise `W` in `A` together with an independent copy of the noise in the complement is a white noise. -/
theorem isWhiteNoise_glue {W : WhiteNoiseIndex d → Ω → ℝ} {W' : WhiteNoiseIndex d → Ω' → ℝ} (hW : IsWhiteNoise P W)
    (hW' : IsWhiteNoise P' W') {A : Set (ℝ × Space d)} (hA : MeasurableSet A) :
    IsWhiteNoise (P.prod P') fun f p => W (cutN hA f) p.1 + W' (cutN hA.compl f) p.2 := by
  have := hW.isProbabilityMeasure
  have := hW'.isProbabilityMeasure
  refine ⟨fun f => ((hW.measurable _).comp measurable_fst).add ((hW'.measurable _).comp measurable_snd), fun {ι} _ f c => ?_⟩
  have h1 := hW.hasLaw (fun i => cutN hA (f i)) c
  have h2 := hW'.hasLaw (fun i => cutN hA.compl (f i)) c
  rw [← cutN_sum] at h1 h2
  have m1 : Measurable fun ω => ∑ i, c i * W (cutN hA (f i)) ω :=
    Finset.measurable_fun_sum _ fun i _ => (hW.measurable _).const_mul _
  have m2 : Measurable fun ω => ∑ i, c i * W' (cutN hA.compl (f i)) ω :=
    Finset.measurable_fun_sum _ fun i _ => (hW'.measurable _).const_mul _
  have h1' := h1.comp (P := P.prod P') (X := Prod.fst) ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have h2' := h2.comp (P := P.prod P') (X := Prod.snd) ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hi : IndepFun ((fun ω => ∑ i, c i * W (cutN hA (f i)) ω) ∘ Prod.fst)
      ((fun ω => ∑ i, c i * W' (cutN hA.compl (f i)) ω) ∘ Prod.snd) (P.prod P') := indepFun_prod m1 m2
  have h := gaussianReal_add_gaussianReal_of_indepFun hi h1' h2'
  rw [add_zero, ← Real.toNNReal_add (sq_nonneg _) (sq_nonneg _), ← norm_sq_cutN] at h
  have he : (fun p : Ω × Ω' => ∑ i, c i * (W (cutN hA (f i)) p.1 + W' (cutN hA.compl (f i)) p.2)) =
      ((fun ω => ∑ i, c i * W (cutN hA (f i)) ω) ∘ Prod.fst) + ((fun ω => ∑ i, c i * W' (cutN hA.compl (f i)) ω) ∘ Prod.snd) := by
    funext p
    simp only [Pi.add_apply, Function.comp_apply, mul_add, Finset.sum_add_distrib]
  rw [he]
  exact ⟨((m1.comp measurable_fst).add (m2.comp measurable_snd)).aemeasurable, h⟩

/-- A white noise which is a function of `T` is a white noise for the law of `T`. -/
theorem isWhiteNoise_map {W : WhiteNoiseIndex d → Ω' → ℝ} (hm : ∀ f, Measurable (W f)) {T : Ω → Ω'} (hT : Measurable T)
    (hW : IsWhiteNoise P fun f ω => W f (T ω)) : IsWhiteNoise (P.map T) W := by
  refine ⟨hm, fun {ι} _ f c => ?_⟩
  have m1 : Measurable fun ω => ∑ i, c i * W (f i) ω := Finset.measurable_fun_sum _ fun i _ => (hm _).const_mul _
  refine ⟨m1.aemeasurable, ?_⟩
  rw [Measure.map_map m1 hT]
  exact (hW.hasLaw f c).map_eq

theorem whiteNoise_zero {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) : ∀ᵐ ω ∂P, W 0 ω = 0 := by
  filter_upwards [hW.sub_ae 0 0] with ω h
  rwa [sub_zero, sub_self] at h

end NonposCharge.Proofs
