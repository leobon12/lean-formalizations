import NonposCharge.Defs.S16
import NonposCharge.Proofs.S14StrNoise
import PositiveQMetric.Bridges.F0.CoordinateRealization
import PositiveQMetric.S14.BridgedSrcPinId
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Lemma 16.1 (`lem:realize`): from the noise to the law

The noise is realized on `Distribution d × (ℕ → ℝ)`, a space in `Type`, with the law of `(h, coordinates of W)`; there the field of the noise
is almost surely the first coordinate. The rest is the regular conditional law of the coordinates given `h`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.Bridges HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- A property of the first coordinate which holds a.s. for the joint law of `(X,Y)` holds a.s. for the law of `X`; `A` need not be measurable. -/
theorem ae_fst_of_ae_joint {Ω₀ E F : Type*} [MeasurableSpace Ω₀] [MeasurableSpace E] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {X : Ω₀ → E} {Y : Ω₀ → F} (hX : Measurable X) (hY : Measurable Y) (A : Set E)
    (h : ∀ᵐ p ∂(P₀.map fun ω => (X ω, Y ω)), p.1 ∈ A) : ∀ᵐ x ∂(P₀.map X), x ∈ A := by
  have e : (P₀.map X) ⊗ₘ condDistrib Y X P₀ = P₀.map fun ω => (X ω, Y ω) :=
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable
  rw [← e] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with x hx
  exact hx.exists.choose_spec

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A process which is a.s. equal to a white noise, for each index, is a white noise. -/
theorem isWhiteNoise_congr {W W' : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (hm : ∀ f, Measurable (W' f))
    (h : ∀ f, W' f =ᵐ[P] W f) : IsWhiteNoise P W' := by
  refine ⟨hm, fun {ι} _ f c => (hW.hasLaw f c).congr ?_⟩
  filter_upwards [ae_all_iff.2 fun i => h (f i)] with ω hω
  exact Finset.sum_congr rfl fun i _ => by rw [hω i]

/-- Setups with a.s. equal noises, one of them pulled back by a map `T`, have a.s. equal fields. -/
theorem h_comp_ae_eq [NeZero d] {K : NoiseKernel d} {Ω' : Type*} [MeasurableSpace Ω'] {T : Ω → Ω'} (hT : Measurable T) (S : Setup K P)
    (S' : Setup K (P.map T)) (h : ∀ f, (fun ω => S'.W f (T ω)) =ᵐ[P] S.W f) : ∀ᵐ ω ∂P, S'.h (T ω) = S.h ω := by
  have h1 : (fun ω => S'.Hfine (T ω)) =ᵐ[P] S.Hfine := by
    refine S14.distribution_ae_eq_of_pairings fun φ => ?_
    filter_upwards [ae_of_ae_map hT.aemeasurable (S'.fine.ae_pairing φ), h (fineVector K ⟨1, zero_lt_one⟩ φ), S.fine.ae_pairing φ] with ω e1 e2 e3
    exact e1.trans (e2.trans e3.symm)
  have h2 : IsCoarseVersion P S.W K fun x ω => S'.g (T ω) x := by
    refine ⟨fun ω => (S'.g (T ω)).continuous, fun x => (S'.coarse.measurable x).comp hT, fun x => ?_⟩
    filter_upwards [ae_of_ae_map hT.aemeasurable (S'.coarse.ae_eq x), h (coarseVector K ⟨1, zero_lt_one⟩ x)] with ω e1 e2
    exact e1.trans e2
  filter_upwards [h1, h2.ae_eq_forall S.coarse] with ω e1 e2
  have e2 : S'.g (T ω) = S.g ω := ContinuousMap.ext e2
  simp only [Setup.h, Setup.G, Setup.sphereConst, fineCoarseSum, e1, e2]

/-- **Lemma 16.1** (`lem:realize`), from the noise to the law. The assumption `3 ≤ d` is needed for the measurability of `h` only. -/
theorem ae_mem_of_noise [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} (A : Set (Distribution d))
    (hA : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, S.h ω ∈ A)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (h' : Ω₁ → Distribution d) (hm : Measurable h') (hlaw : P₁.map h' = P₀.map S₀.h) :
    ∀ᵐ ω ∂P₁, h' ω ∈ A := by
  have := S₀.isProbabilityMeasure
  have mh : Measurable S₀.h := (S₀.isNormalizedLGF_h hd).1.measurable
  let Y : Ω₀ → ℕ → ℝ := fun ω i => S₀.W (coordBasis d i) ω
  have mY : Measurable Y := measurable_pi_iff.2 fun i => S₀.whiteNoise.measurable _
  let T : Ω₀ → Distribution d × (ℕ → ℝ) := fun ω => (S₀.h ω, Y ω)
  have mT : Measurable T := mh.prodMk mY
  let W' : WhiteNoiseIndex d → Distribution d × (ℕ → ℝ) → ℝ := fun f p => coordLim (coordBasis d) f p.2
  have mW : ∀ f, Measurable (W' f) := fun f => (measurable_coordLim _ f).comp measurable_snd
  have hWT : ∀ f, (fun ω => W' f (T ω)) =ᵐ[P₀] S₀.W f := fun f => ae_coordLim_eq S₀.whiteNoise hasCoordExpansion_coordBasis f
  have hW' : IsWhiteNoise (P₀.map T) W' := isWhiteNoise_map mW mT (isWhiteNoise_congr S₀.whiteNoise (fun f => (mW f).comp mT) hWT)
  obtain ⟨S', hS'⟩ := Setup.exists_setup hW' K
  have e : ∀ᵐ ω ∂P₀, S'.h (T ω) = S₀.h ω := h_comp_ae_eq mT S₀ S' (by rw [hS']; exact hWT)
  have mh' : Measurable S'.h := (S'.isNormalizedLGF_h hd).1.measurable
  have e' : S'.h =ᵐ[P₀.map T] Prod.fst := S14.distribution_ae_eq_of_pairings fun φ => by
    have m1 : Measurable fun p => S'.h p φ := (measurable_distOn_apply φ).comp mh'
    have m2 : Measurable fun p : Distribution d × (ℕ → ℝ) => p.1 φ := (measurable_distOn_apply φ).comp measurable_fst
    refine (ae_map_iff mT.aemeasurable (measurableSet_eq_fun m1 m2)).2 ?_
    filter_upwards [e] with ω h
    exact congrArg (fun η : Distribution d => η φ) h
  have h1 : ∀ᵐ x ∂(P₀.map S₀.h), x ∈ A := by
    refine ae_fst_of_ae_joint P₀ mh mY A ?_
    filter_upwards [hA S', e'] with p h1 h2
    rwa [h2] at h1
  exact ae_of_ae_map hm.aemeasurable (hlaw ▸ h1)

end NonposCharge.Proofs
