import InteractingSLE.Spec.ZhanGT4.A1RefCDBrownian
import InteractingSLE.Spec.Restart.StoppedContBM

/-!
# Filling the complement of the A.1 live event with independent Brownian noise

The image process is required to have its conditional Brownian law only on the live
event. Its zero extension must be adapted. The fallback is Brownian in the joint
filtration; an independent Brownian factor supplies this through the existing product
filtration theorem. The construction also handles a null live event.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped NNReal ENNReal

namespace InteractingSLE.ZhanGT4.A1RefCD

open Sec2.Restart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓖 : Filtration ℝ≥0 mΩ} {X β : ℝ≥0 → Ω → ℝ} {F : Set Ω}

/-- Ordered Brownian increments have variance `t - s`. -/
theorem hasLaw_increment (hB : IsFilteredBrownianReal 𝓖 β P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => β t ω - β s ω) (gaussianReal 0 (t - s)) P := by
  have hv : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.coe_injective
    simp only [coe_nndist, Real.dist_eq, NNReal.coe_sub hst]
    exact abs_of_nonneg (sub_nonneg.2 hst)
  have h := hB.1.toIsPreBrownianReal.hasLaw_sub t s
  change HasLaw (fun ω => β t ω - β s ω)
    (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P at h
  rw [hv] at h
  exact h

/-- A conditional Brownian image law yields the unnormalized increment law on the live event. -/
theorem measure_increment_inter_of_cond [IsProbabilityMeasure P]
    (hF : MeasurableSet[𝓖 0] F) (hX : IsFilteredBrownianReal 𝓖 X (P[|F]))
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓖 s] A)
    {S : Set ℝ} (hS : MeasurableSet S) :
    P (F ∩ ((fun ω => X t ω - X s ω) ⁻¹' S ∩ A)) =
      gaussianReal 0 (t - s) S * P (F ∩ A) := by
  have hFm : MeasurableSet F := 𝓖.le 0 _ hF
  have hm : Measurable (fun ω => X t ω - X s ω) :=
    (hX.2.1 t |>.mono (𝓖.le t) le_rfl).sub (hX.2.1 s |>.mono (𝓖.le s) le_rfl)
  have hL := congrArg (fun μ : Measure ℝ => μ S) (hasLaw_increment hX hst).map_eq
  rw [Measure.map_apply hm hS] at hL
  rw [← cond_mul_eq_inter hFm _ P,
    (Indep_iff _ _ _).1 (hX.2.2 s t hst) _ _ ⟨S, hS, rfl⟩ hA,
    hL, mul_assoc, cond_mul_eq_inter hFm A P]

/-- A conditional almost-sure assertion holds on the event under the original measure. -/
theorem ae_imp_of_ae_cond [IsFiniteMeasure P] (hFm : MeasurableSet F)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂P[|F], p ω) :
    ∀ᵐ ω ∂P, ω ∈ F → p ω := by
  have hr : ∀ᵐ ω ∂P.restrict F, p ω := by
    apply (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top P F))).1
    exact hp
  exact (ae_restrict_iff' hFm).1 hr

/-- Glue conditional Gaussian increments to Brownian noise on the complementary event. -/
theorem isFilteredBrownianReal_glue_of_event_law [IsProbabilityMeasure P]
    (hF : MeasurableSet[𝓖 0] F)
    (ha : Adapted 𝓖 (fun t ω => if ω ∈ F then X t ω else 0))
    (hβ : IsFilteredBrownianReal 𝓖 β P)
    (h0 : ∀ᵐ ω ∂P, ω ∈ F → X 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, ω ∈ F → Continuous (X · ω))
    (hlaw : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[𝓖 s] A →
      ∀ S : Set ℝ, MeasurableSet S →
        P (F ∩ ((fun ω => X t ω - X s ω) ⁻¹' S ∩ A)) =
          gaussianReal 0 (t - s) S * P (F ∩ A)) :
    IsFilteredBrownianReal 𝓖 (fun t ω => if ω ∈ F then X t ω else β t ω) P := by
  classical
  let B : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ F then X t ω else β t ω
  have hFt : ∀ t, MeasurableSet[𝓖 t] F := fun t => 𝓖.mono zero_le _ hF
  have hFm : MeasurableSet F := 𝓖.le 0 _ hF
  have hBa : Adapted 𝓖 B := fun t => by
    have he : B t = fun ω => if ω ∈ F then (if ω ∈ F then X t ω else 0) else β t ω := by
      funext ω; by_cases hω : ω ∈ F <;> simp only [B, hω, ↓reduceIte]
    rw [he]
    exact Measurable.ite (hFt t) (ha t) (hβ.2.1 t)
  have hBm : ∀ t, Measurable (B t) := fun t => (hBa t).mono (𝓖.le t) le_rfl
  have key (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓖 s] A)
      (S : Set ℝ) (hS : MeasurableSet S) :
      P ((fun ω => B t ω - B s ω) ⁻¹' S ∩ A) = gaussianReal 0 (t - s) S * P A := by
    have he : (fun ω => B t ω - B s ω) ⁻¹' S ∩ A =
        (F ∩ ((fun ω => X t ω - X s ω) ⁻¹' S ∩ A)) ∪
        (Fᶜ ∩ ((fun ω => β t ω - β s ω) ⁻¹' S ∩ A)) := by
      ext ω; by_cases hω : ω ∈ F <;> simp [B, hω, and_comm]
    have hdis : Disjoint (F ∩ ((fun ω => X t ω - X s ω) ⁻¹' S ∩ A))
        (Fᶜ ∩ ((fun ω => β t ω - β s ω) ⁻¹' S ∩ A)) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have hβm : Measurable (fun ω => β t ω - β s ω) := (hβ.2.1 t |>.mono (𝓖.le t) le_rfl).sub
      (hβ.2.1 s |>.mono (𝓖.le s) le_rfl)
    have hL := congrArg (fun μ : Measure ℝ => μ S) (hasLaw_increment hβ hst).map_eq
    rw [Measure.map_apply hβm hS] at hL
    have heβ : Fᶜ ∩ ((fun ω => β t ω - β s ω) ⁻¹' S ∩ A) =
        (fun ω => β t ω - β s ω) ⁻¹' S ∩ (Fᶜ ∩ A) := inter_left_comm _ _ _
    rw [he, measure_union hdis (hFm.compl.inter ((hβm hS).inter (𝓖.le s _ hA))),
      hlaw s t hst A hA S hS, heβ,
      (Indep_iff _ _ _).1 (hβ.2.2 s t hst) _ _ ⟨S, hS, rfl⟩ ((hFt s).compl.inter hA),
      hL, ← mul_add]
    congr 1
    rw [← measure_union (disjoint_compl_right.mono inter_subset_left inter_subset_left)
      (hFm.compl.inter (𝓖.le s _ hA)), ← union_inter_distrib_right, union_compl_self, univ_inter]
  apply isFilteredBrownianReal_of_gaussian_increments hBa
  · filter_upwards [h0, hβ.1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hx hb
    by_cases hω : ω ∈ F
    · simpa only [B, hω, ↓reduceIte] using hx hω
    · simpa only [B, hω, ↓reduceIte] using hb
  · filter_upwards [hc, hβ.1.cont] with ω hx hb
    by_cases hω : ω ∈ F
    · simpa only [B, hω, ↓reduceIte] using hx hω
    · simpa only [B, hω, ↓reduceIte] using hb
  · intro s t hst
    refine ⟨((hBm t).sub (hBm s)).aemeasurable, ?_⟩
    ext S hS
    rw [Measure.map_apply (f := fun ω => B t ω - B s ω) ((hBm t).sub (hBm s)) hS]
    simpa only [inter_univ, measure_univ, mul_one] using key s t hst univ MeasurableSet.univ S hS
  · intro s t hst
    rw [Indep_iff]
    rintro _ A ⟨S, hS, rfl⟩ hA
    rw [key s t hst A hA S hS]
    have hm := key s t hst univ MeasurableSet.univ S hS
    simpa only [inter_univ, measure_univ, mul_one] using congrArg (fun c => c * P A) hm.symm

/-- The image process need only be Brownian conditionally on a nonnull live event. -/
theorem isFilteredBrownianReal_glue [IsProbabilityMeasure P]
    (hF : MeasurableSet[𝓖 0] F)
    (ha : Adapted 𝓖 (fun t ω => if ω ∈ F then X t ω else 0))
    (hβ : IsFilteredBrownianReal 𝓖 β P)
    (hX : P F ≠ 0 → IsFilteredBrownianReal 𝓖 X (P[|F])) :
    IsFilteredBrownianReal 𝓖 (fun t ω => if ω ∈ F then X t ω else β t ω) P := by
  have hFm : MeasurableSet F := 𝓖.le 0 _ hF
  have hnull (hF0 : P F = 0) : ∀ᵐ ω ∂P, ω ∉ F := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hF0
  apply isFilteredBrownianReal_glue_of_event_law hF ha hβ
  · by_cases hF0 : P F = 0
    · exact (hnull hF0).mono fun _ hω h => (hω h).elim
    · exact ae_imp_of_ae_cond hFm (hX hF0).1.toIsPreBrownianReal.eval_zero_ae_eq_zero
  · by_cases hF0 : P F = 0
    · exact (hnull hF0).mono fun _ hω h => (hω h).elim
    · exact ae_imp_of_ae_cond hFm (hX hF0).1.cont
  · intro s t hst A hA S hS
    by_cases hF0 : P F = 0
    · rw [measure_mono_null inter_subset_left hF0,
        measure_mono_null inter_subset_left hF0, mul_zero]
    · exact measure_increment_inter_of_cond hF (hX hF0) hst hA hS

/-- The shifted Brownian path is independent of each initial σ-algebra in the filtration. -/
theorem indep_initial_shifted_path (hB : IsFilteredBrownianReal 𝓖 β P)
    {𝓔 : MeasurableSpace Ω} (h𝓔 : 𝓔 ≤ 𝓖 0) :
    Indep 𝓔 (MeasurableSpace.comap
      (QuantumZipper.StrongMarkov.smPath β (fun _ => (0 : ℝ≥0))) MeasurableSpace.pi) P :=
  indep_of_indep_of_le_left (indep_future hB 0) h𝓔

/-- Independence from the initial σ-algebra for the whole, unshifted Brownian path. -/
theorem indep_initial_path (hB : IsFilteredBrownianReal 𝓖 β P)
    {𝓔 : MeasurableSpace Ω} (h𝓔 : 𝓔 ≤ 𝓖 0) :
    Indep 𝓔 (MeasurableSpace.comap (fun ω t => β t ω) MeasurableSpace.pi) P := by
  have hind := indep_initial_shifted_path hB h𝓔
  have he : (fun ω t => β t ω) =ᵐ[P]
      QuantumZipper.StrongMarkov.smPath β (fun _ => (0 : ℝ≥0)) := by
    filter_upwards [hB.1.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    funext t
    simp only [QuantumZipper.StrongMarkov.smPath, QuantumZipper.StrongMarkov.smShift,
      zero_add, hω, sub_zero]
  rw [Indep_iff] at hind ⊢
  rintro A _ hA ⟨S, hS, rfl⟩
  have heS := he.preimage S
  rw [measure_congr (EventuallyEqSet.inter (by rfl) heS), measure_congr heS]
  exact hind _ _ hA ⟨S, hS, rfl⟩

end InteractingSLE.ZhanGT4.A1RefCD
