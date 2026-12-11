import PositiveQMetric.S14.BridgedSrcPinFree

/-!
# PR-SV-14 round 6: the pin of `SrcMeshPinFree` is the pin of the sample's field

`SrcMeshPinFree` rescales the pinned limit metric by `e^{ξπ}` with `π = srcPinN (noise)`, the pin
of the pre-pinned field `srcHc` realized from the retained noise coordinates. This file shows that
the coupling's limiting field IS `srcHc(noise) − π` almost surely (`i09h1_eq_srcField_ae`). So the
rescaled metric is the metric of the pre-pinned field (Weyl), and its labels are the pin-free
factors `F_b` of ASM-5's A1. This supports the satisfiability of `SrcMeshPinFree.hind`.

* `distribution_ae_eq_of_pairings`: two random distributions with a.s. equal pairings (each test
  separately) are a.s. equal (countably many generating pairings, `injective_distOn_pairings`);
* `src_field_eq_noise_ae`: on the source model, `srcField = S13.srcField (srcHc ∘ noise)` a.s.;
* `i09h1_eq_srcField_ae`: the same on the single-replica space of every coupling (joint law
  `noiseLim_field_law`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly

/-- Two random distributions whose pairings agree a.s. (test by test) agree a.s. -/
theorem distribution_ae_eq_of_pairings {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → Distribution d} (h : ∀ φ : Test d, (fun ω => X ω φ) =ᵐ[P] fun ω => Y ω φ) :
    X =ᵐ[P] Y := by
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ × ℕ, X ω (HigherDimLQGMetric.distGen ⊤ j) =
      Y ω (HigherDimLQGMetric.distGen ⊤ j) := ae_all_iff.mpr fun j => h _
  filter_upwards [hall] with ω hω
  exact HigherDimLQGMetric.injective_distOn_pairings ⊤ (funext hω)

theorem measurable_srcField_srcHc (d : ℕ) [NeZero d] : Measurable (S13.srcField (srcHc d)) :=
  HigherDimLQGMetric.Measurable.addConst (measurable_srcHc d)
    ((HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (measurable_srcHc d)).neg

/-- On the source model the pre-pinned field is a.s. the one realized from the noise coordinates,
so the source field is `srcHc(noise) − π(noise)`. -/
theorem src_field_eq_noise_ae (d : ℕ) [NeZero d] :
    ∀ᵐ ω ∂srcP, srcField d ω = S13.srcField (srcHc d) (fun n => srcNoise d n ω) := by
  have hH : srcH d =ᵐ[srcP] fun ω => srcHc d (fun n => srcNoise d n ω) := by
    refine distribution_ae_eq_of_pairings fun φ => ?_
    have h2 : ∀ᵐ ω ∂srcP, srcHc d (fun n => srcNoise d n ω) φ =
        srcWc d (testNoiseVector (srcKernel d) (smoothPinnedTest φ)) (fun n => srcNoise d n ω) :=
      ae_of_ae_map (measurable_srcNoiseVec d).aemeasurable (srcHc_pairing d φ)
    filter_upwards [srcH_pairing d φ, h2,
      srcWc_ae d (testNoiseVector (srcKernel d) (smoothPinnedTest φ))] with ω h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [hH] with ω hω
  show S13.srcField (srcH d) ω = _
  simp only [S13.srcField, S13.srcPin, hω]

/-- **The pin of `SrcMeshPinFree` is the pin of the sample's field**: under the single-replica law
of every source coupling, the limiting field is `srcHc(noise) − π(noise)` a.s. -/
theorem i09h1_eq_srcField_ae {p : Parameters} [NeZero p.d] {ε : ℕ → Scale} {I2 : S11Prop112 p ε}
    {I8 : S11Prop82 p ε} (C : SrcCoupling p ε I2 I8) :
    ∀ᵐ ws ∂i09P1 C, i09h1 C ws = S13.srcField (srcHc p.d) ws.1 := by
  let S : Set ((ℕ → ℝ) × Distribution p.d) := {y | y.2 = S13.srcField (srcHc p.d) y.1}
  have hS : MeasurableSet S := by
    have hSeq : S = ⋂ j : ℕ × ℕ, {y : (ℕ → ℝ) × Distribution p.d |
        y.2 (HigherDimLQGMetric.distGen ⊤ j) =
          S13.srcField (srcHc p.d) y.1 (HigherDimLQGMetric.distGen ⊤ j)} := by
      ext y
      rw [mem_iInter]
      constructor
      · intro h j
        show y.2 (HigherDimLQGMetric.distGen ⊤ j) =
          S13.srcField (srcHc p.d) y.1 (HigherDimLQGMetric.distGen ⊤ j)
        have h' : y.2 = S13.srcField (srcHc p.d) y.1 := h
        rw [h']
      · intro h
        exact HigherDimLQGMetric.injective_distOn_pairings ⊤ (funext h)
    rw [hSeq]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun
      ((HigherDimLQGMetric.measurable_distOn_apply _).comp measurable_snd)
      ((HigherDimLQGMetric.measurable_distOn_apply _).comp
        ((measurable_srcField_srcHc p.d).comp measurable_fst))
  let τ : SrcΩ → (ℕ → ℝ) × Distribution p.d := fun ω => ((fun n => srcNoise p.d n ω), srcField p.d ω)
  have hτ : Measurable τ := (measurable_srcNoiseVec p.d).prodMk (srcField_measurable p.d)
  let ρ : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → (ℕ → ℝ) × Distribution p.d :=
    fun ws => (ws.1, C.toPairing.base.hlim ws.2)
  have hρ : Measurable ρ :=
    measurable_fst.prodMk (C.toPairing.base.measurable_hlim.comp measurable_snd)
  have hmap : (i09P1 C).map ρ = srcP.map τ := by
    unfold i09P1
    rw [Measure.map_map (f := fun s => (C.noiseLim s, s)) hρ
      (C.measurable_noiseLim.prodMk measurable_id)]
    exact C.noiseLim_field_law
  have himg : ∀ᵐ y ∂srcP.map τ, y ∈ S :=
    (ae_map_iff hτ.aemeasurable hS).mpr ((src_field_eq_noise_ae p.d).mono fun ω h => h)
  rw [← hmap] at himg
  exact ae_of_ae_map hρ.aemeasurable himg

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.src_field_eq_noise_ae
#print axioms PositiveQMetric.S14.i09h1_eq_srcField_ae
