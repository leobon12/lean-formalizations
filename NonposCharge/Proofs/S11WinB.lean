import NonposCharge.Proofs.S11WinA
import NonposCharge.Proofs.S08MeanSpl
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Lemma 11.3 (`lem:windows`), part 2: the increment of the coarse field

`incr S b z` is `x ↦ H_b(z + 2^{-b}x) - H_b(z)`. Its law does not depend on `z` and on the version of the noise (`law_incr`), and by (S3) it is independent of `(W^{z,b}, D^{z,b}, E^{z,b})`. So the pair has the law of
`(c, (W|_{u ≤ 1}, D°, E°))` for a window of type `(b, θ^b ω)` (`law_pair`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Win
open NonposCharge.Proofs.Sys

variable {d : ℕ}

abbrev Ct (d : ℕ) := C(Space d, ℝ)

instance : PolishSpace (Ct d) := inferInstance

/-- A dense sequence of points. -/
def sq (d : ℕ) : ℕ → Space d := denseSeq (Space d)

/-- The values at the points of the dense sequence. -/
def evC (f : Ct d) : ℕ → ℝ := fun n => f (sq d n)

theorem evC_emb : MeasurableEmbedding (evC : Ct d → ℕ → ℝ) := by
  have hc : Continuous (evC : Ct d → _) := by unfold evC; fun_prop
  refine hc.measurableEmbedding fun f g h => ?_
  have h1 : (f : Space d → ℝ) = g := f.continuous.ext_on (denseRange_denseSeq _) g.continuous (by
    rintro _ ⟨n, rfl⟩; exact congrFun h n)
  exact ContinuousMap.ext fun x => congrFun h1 x

variable [NeZero d] {K : NoiseKernel d}

section Setup

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `x ↦ H_b(z + 2^{-b}x) - H_b(z)` -/
def incr (S : Setup K P) (b : ℕ) (z : Space d) (p : Ω) : Ct d :=
  ⟨fun x => S.H 0 b (z + (2 : ℝ) ^ (-(b : ℝ)) • x) p - S.H 0 b z p,
    ((S.continuous_H (Nat.cast_nonneg b) p).comp (by fun_prop : Continuous fun x : Space d => z + (2 : ℝ) ^ (-(b : ℝ)) • x)).sub continuous_const⟩

theorem incr_apply (S : Setup K P) (b : ℕ) (z : Space d) (p : Ω) (x : Space d) :
    incr S b z p x = S.H 0 b (z + (2 : ℝ) ^ (-(b : ℝ)) • x) p - S.H 0 b z p := rfl

theorem measurable_incr (S : Setup K P) (b : ℕ) (z : Space d) : Measurable (incr S b z) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (S.measurable_H (Nat.cast_nonneg b) _).sub (S.measurable_H (Nat.cast_nonneg b) _)

/-- The increment in terms of the noise. -/
theorem ae_incr (S : Setup K P) (b : ℕ) (z x : Space d) :
    (fun p => incr S b z p x) =ᵐ[P] fun p => S.W (bandKer K 0 b (z + (2 : ℝ) ^ (-(b : ℝ)) • x)) p - S.W (bandKer K 0 b z) p := by
  have h : ∀ x : Space d, ∀ᵐ p ∂P, S.H 0 b x p = S.W (bandKer K 0 b x) p := fun x => (S.band_le (Nat.cast_nonneg b : (0 : ℝ) ≤ b)).ae_eq x
  filter_upwards [h (z + (2 : ℝ) ^ (-(b : ℝ)) • x), h z] with p h1 h2
  rw [incr_apply, h1, h2]

/-- Stationarity. -/
theorem law_incr {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') (b : ℕ) (z : Space d) :
    P.map (incr S b z) = P'.map (incr S' b 0) := by
  have hW := S.whiteNoise
  have hW' := S'.whiteNoise
  have key : (P.map (incr S b z)).map evC = (P'.map (incr S' b 0)).map evC := by
    rw [Measure.map_map evC_emb.measurable (measurable_incr S b z), Measure.map_map evC_emb.measurable (measurable_incr S' b 0)]
    refine (hW.comp_linearIsometryEquiv (Mean.tr z).symm).map_eq_of_ae_eq hW'
      (fun n : ℕ => bandKer K 0 b ((2 : ℝ) ^ (-(b : ℝ)) • sq d n) - bandKer K 0 b 0)
      (X := fun n p => incr S b z p (sq d n)) (X' := fun n p => incr S' b 0 p (sq d n))
      (fun n => (measurable_pi_apply n).comp (evC_emb.measurable.comp (measurable_incr S b z)))
      (fun n => (measurable_pi_apply n).comp (evC_emb.measurable.comp (measurable_incr S' b 0))) (fun n => ?_) fun n => ?_
    · filter_upwards [ae_incr S b z (sq d n), hW.sub_ae ((Mean.tr z).symm (bandKer K 0 b ((2 : ℝ) ^ (-(b : ℝ)) • sq d n))) ((Mean.tr z).symm (bandKer K 0 b 0))]
        with p h1 h2
      have h3 : bandKer K 0 b z = (Mean.tr z).symm (bandKer K 0 b 0) := by rw [← Mean.bandKer_add, zero_add]
      rw [h1, map_sub, h2, add_comm z, Mean.bandKer_add, h3]
    · filter_upwards [ae_incr S' b 0 (sq d n), hW'.sub_ae (bandKer K 0 b ((2 : ℝ) ^ (-(b : ℝ)) • sq d n)) (bandKer K 0 b 0)] with p h1 h2
      rw [h1, h2, zero_add]
  have h3 := congrArg (Measure.comap (evC : Ct d → ℕ → ℝ)) key
  rwa [evC_emb.comap_map, evC_emb.comap_map] at h3

/-- `H_b` depends on the noise at the scales `(2^{-b},1]`. -/
def kb (K : NoiseKernel d) (b : ℕ) (x : Space d) : supportedNoiseVectors (d := d) (Ioi ((2 : ℝ) ^ (-(b : ℝ))) ×ˢ univ) :=
  ⟨bandKer K 0 b x, by
    obtain ⟨R, hR⟩ := exists_isKernelRadius K
    have h := bandKer_supported hR (mem_univ x) 0 b
    change ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ Ioi ((2 : ℝ) ^ (-(b : ℝ))) ×ˢ univ → bandKer K 0 b x p = 0
    filter_upwards [h] with p hp hn
    exact hp fun h1 => hn ⟨h1.1.1, mem_univ _⟩⟩

end Setup

variable {ξ : ℝ} {O : Type*}

theorem indep_incr {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) (b : ℕ) {z : Space d} (hz : IsDyadic z) :
    IndepFun (incr V.1 b z) (Nor.zoomX ξ (A.kD b ω) (A.kE b ω) (V.1.H 0 b) z b) (A.law ω) := by
  have h1 : IndepFun (Nor.zoomX ξ (A.kD b ω) (A.kE b ω) (V.1.H 0 b) z b)
      (fullNoiseRestriction V.1.W (Ioi ((2 : ℝ) ^ (-(b : ℝ))) ×ˢ univ)) (A.law ω) := (hA.scaling ω V b z hz).1
  let ψ : (supportedNoiseVectors (d := d) (Ioi ((2 : ℝ) ^ (-(b : ℝ))) ×ˢ univ) → ℝ) → ℕ → ℝ :=
    fun r n => r (kb K b (z + (2 : ℝ) ^ (-(b : ℝ)) • sq d n)) - r (kb K b z)
  have hψ : Measurable ψ := measurable_pi_iff.2 fun n => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have h2 := h1.symm.comp hψ measurable_id
  have h3 : ψ ∘ fullNoiseRestriction V.1.W (Ioi ((2 : ℝ) ^ (-(b : ℝ))) ×ˢ univ) =ᵐ[A.law ω] evC ∘ incr V.1 b z := by
    filter_upwards [ae_all_iff.2 fun n : ℕ => ae_incr V.1 b z (sq d n)] with p hp
    funext n
    exact (hp n).symm
  have h4 := h2.congr h3 EventuallyEq.rfl
  rw [IndepFun_iff_Indep] at h4 ⊢
  rw [← MeasurableSpace.comap_comp, evC_emb.comap_eq] at h4
  exact h4

/-- The part of a window used by its triple. -/
def lowP (p : Ct d × Triple d) : Ct d × Low d := (p.1, (lowNoise p.2.1, p.2.2))

omit [NeZero d] in
theorem measurable_lowP : Measurable (lowP : Ct d × Triple d → Ct d × Low d) := measurable_id.prodMap Nor.measurable_low

theorem coarseC_eq {A : ScaleData d O} {ω : O} (V : A.Field K ω) (b : ℕ) : V.coarseC b = incr V.1 b 0 := by
  funext p
  refine ContinuousMap.ext fun x => ?_
  rw [incr_apply, zero_add]; rfl

theorem law_pair {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V' : A.Field K ω) (b : ℕ) {z : Space d} (hz : IsDyadic z)
    (V : A.Field K (A.shift^[b] ω)) :
    AEMeasurable (fun p => (incr V'.1 b z p, Nor.zoomX ξ (A.kD b ω) (A.kE b ω) (V'.1.H 0 b) z b p)) (A.law ω) ∧
    (A.law ω).map (fun p => (incr V'.1 b z p, Nor.zoomX ξ (A.kD b ω) (A.kE b ω) (V'.1.H 0 b) z b p)) = (V.windowLaw b).map lowP := by
  have := hA.isProbabilityMeasure ω
  have := hA.isProbabilityMeasure (A.shift^[b] ω)
  have hX := Nor.aemeasurable_zoomX hA ω V' b hz
  have hXl : (A.law ω).map (Nor.zoomX ξ (A.kD b ω) (A.kE b ω) (V'.1.H 0 b) z b) = _ := (hA.scaling ω V' b z hz).2
  have hi := (measurable_incr V'.1 b z).aemeasurable (μ := A.law ω)
  have hi' := (measurable_incr V.1 b 0).aemeasurable (μ := A.law (A.shift^[b] ω))
  have := Measure.isFiniteMeasure_map (A.law (A.shift^[b] ω)) (incr V.1 b 0)
  refine ⟨hi.prodMk hX, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hi hX).1 (indep_incr hA ω V' b hz), hXl, law_incr V'.1 V.1, ScaleData.Field.windowLaw, coarseC_eq]
  have h := Measure.map_prod_map ((A.law (A.shift^[b] ω)).map (incr V.1 b 0)) (A.law (A.shift^[b] ω)) measurable_id (Nor.measurable_low (d := d))
  rw [Measure.map_id] at h
  exact h

end NonposCharge.Proofs.Win
