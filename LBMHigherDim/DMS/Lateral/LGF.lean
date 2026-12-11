import LBMHigherDim.DMS.Lateral.Regular
import LBMHigherDim.Field.SphereUnif
import LBMHigherDim.ConeLBM.Anchors
import GMCTilings.Rerooting.Height
import Mathlib

/-!
# The whole-space LGF and the regular set; the lateral identification (blueprint L5B, Lemma L5B.17(d), Lemma L5B.20(c))

For a whole-space LGF `h` (any, possibly random, additive constant; `d ≥ 2`):
* `ae_tendstoUniformlyOn_sphereAvgSeq_lgf_aux` (Lemma L4.4a, with the prototype's `Copy.sphereAvgSeq`): FIELD's
  `IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq`;
* `ae_mem_regularFieldSet_self`: a.s. `h ∈ E` (L4.4a on the compact sets `[1/m, m] × {0}`);
* `ae_isSublinear_radialPath_lgf`: a.s. the radial path of `h` is sublinear (`radialPath h = S^0(h) + h_1(0)` with FIELD's
  `map_sphPath` and CLBM's `ae_isSublinear_lgfRadialLaw`, every `d ≥ 2`);
* **`ae_mem_regularFieldSet_aux`** (Lemma L5B.20(c)): a.s. `h ∈ E`, `h_sph ∈ E` and `(h_sph)_r(0) = 0` for every `r > 0`;
* `sphericalPart_normAt_zero`: deterministic, `sphericalPart (h − h_1(0)) = sphericalPart h` when the defining limits of `h_r(0)`
  exist and `x ↦ h_{|x|}(0)` is locally integrable (the radial part absorbs the constant: Mathlib `Distribution.ofFun_add`);
* **`map_sphericalPart_lgf`** (Lemma L5B.17(d)): `Law(sphericalPart h) = sphericalLaw d` for every whole-space LGF `h`;
* `IsWholeSpaceLGF.comp_of_map_eq`: the predicate `IsWholeSpaceLGF` is a property of the law (transfer along a measurable map
  `f` with `P'.map f = P`), used to build the auxiliary space of a [DMS21] cone.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim.DMS.Lateral

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **Lemma L4.4a** in the prototype's form (with `Copy.sphereAvgSeq`), from FIELD's
`IsWholeSpaceLGF.ae_tendstoUniformlyOn_sphereAvgSeq`. -/
theorem ae_tendstoUniformlyOn_sphereAvgSeq_lgf_aux [IsProbabilityMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ K : Set (ℝ × Rd d), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      TendstoUniformlyOn (fun (n : ℕ) (p : ℝ × Rd d) => Copy.sphereAvgSeq (h ω) p.1 p.2 n)
        (fun p => sphereAvg (h ω) p.1 p.2) atTop K := by
  rw [Copy.sphereAvgSeq_eq]
  exact hh.ae_tendstoUniformlyOn_sphereAvgSeq hd

/-- A.s. `h ∈ E` (Lemma L4.4a on `[1/m, m] × {0}`). -/
theorem ae_mem_regularFieldSet_self (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) : ∀ᵐ ω ∂P, h ω ∈ regularFieldSet d := by
  filter_upwards [hh.ae_tendstoUniformlyOn_sphereAvgSeq hd] with ω hω
  intro m hm
  have hm0 : (0 : ℝ) < 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  set K : Set (ℝ × Rd d) := Icc (1 / (m : ℝ)) m ×ˢ {(0 : Rd d)} with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKs : K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d)) := fun p hp =>
    ⟨mem_Ioi.2 (hm0.trans_le hp.1.1), mem_univ _⟩
  have h1 := (hω K hKc hKs).comp (fun r : ℝ => ((r, (0 : Rd d)) : ℝ × Rd d))
  have h2 : Icc (1 / (m : ℝ)) m ⊆ (fun r : ℝ => ((r, (0 : Rd d)) : ℝ × Rd d)) ⁻¹' K := fun r hr =>
    ⟨hr, mem_singleton _⟩
  exact (h1.mono h2).uniformCauchySeqOn

/-- `S^0(f) = radialPath f − f_1(0)` when the radial profile is continuous. -/
theorem radialPath_eq_sphPath_add {f : DistRd d} (hc : Continuous (GMCTilings.radialProfile f)) :
    radialPath f = sphPath f 0 + ContinuousMap.const ℝ (sphereAvg f 1 0) := by
  have hc' : Continuous fun t : ℝ => sphereAvg f (Real.exp (-t)) 0 - sphereAvg f 1 0 := hc.sub continuous_const
  ext t
  rw [Cone.radialPath_apply hc]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  unfold sphPath
  rw [dite_eq_left_of_eq_true (eq_true hc')]
  simp only [ContinuousMap.coe_mk, GMCTilings.radialProfile]
  ring

/-- A.s. the radial path of a whole-space LGF (any additive constant) is sublinear. -/
theorem ae_isSublinear_radialPath_lgf [IsProbabilityMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, Cone.IsSublinear (radialPath (h ω)) := by
  have hS : ∀ᵐ ω ∂P, Cone.IsSublinear (sphPath (h ω) 0) := by
    have h1 := ae_isSublinear_lgfRadialLaw hd
    have h2 := map_sphPath hd hh 0
    rw [← h2] at h1
    exact (ae_map_iff (aemeasurable_sphPath' hd hh 0) Cone.measurableSet_isSublinear).1 h1
  have hR := Cone.isRegularField_of_lgf hd hh
  filter_upwards [hS, hR] with ω hω hreg
  rw [radialPath_eq_sphPath_add hreg.continuous]
  exact Rerooting.isSublinear_add_const hω _

/-- **Lemma L5B.20(c)**: a.s. `h ∈ E`, `h_sph ∈ E`, and `(h_sph)_r(0) = 0` for every `r > 0`. -/
theorem ae_mem_regularFieldSet_aux [IsProbabilityMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, h ω ∈ regularFieldSet d ∧ sphericalPart (h ω) ∈ regularFieldSet d ∧
      ∀ r : ℝ, 0 < r → sphereAvg (sphericalPart (h ω)) r 0 = 0 := by
  have hd1 : 1 ≤ d := by omega
  filter_upwards [ae_mem_regularFieldSet_self hd hh, ae_isSublinear_radialPath_lgf hd hh,
    Cone.isRegularField_of_lgf hd hh] with ω hE hS hreg
  have hL := Cone.locallyIntegrable_sphereAvg_norm hd1 hreg.continuous hS
  have hrad : radialPart (h ω) ∈ regularFieldSet d :=
    mem_regularFieldSet_ofFun_radial (R := fun r => sphereAvg (h ω) r 0) hd1 (continuousOn_sphereAvg_of_mem hE) hL
  refine ⟨hE, ?_, fun r hr => sphereAvg_eq_of_tendsto (Cone.tendsto_sphereAvgSeq_sphericalPart hd1 hreg hS hr)⟩
  have e : sphericalPart (h ω) = h ω + (-1 : ℝ) • radialPart (h ω) := by
    rw [sphericalPart, neg_one_smul, sub_eq_add_neg]
  rw [e]
  exact add_mem_regularFieldSet hE (smul_mem_regularFieldSet hrad _)

/-- Deterministic: `sphericalPart (h − h_1(0)) = sphericalPart h` when the defining limits of `h_r(0)` exist for all `r > 0` and
`x ↦ h_{|x|}(0)` is locally integrable. -/
theorem sphericalPart_normAt_zero (hd : 1 ≤ d) {g : DistRd d}
    (hconv : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 (sphereAvg g r 0)))
    (hL : LocallyIntegrable (fun x : Rd d => sphereAvg g ‖x‖ 0) volume) :
    sphericalPart (normAt 0 g) = sphericalPart g := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set c : ℝ := sphereAvg g 1 0 with hc
  have hK : normAt 0 g = g + ofCont (ContinuousMap.const (Rd d) (-c)) := by
    rw [normAt, affineComp_one_zero]
    rfl
  have hLon : LocallyIntegrableOn (fun x : Rd d => sphereAvg g ‖x‖ 0)
      ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume := Cone.locallyIntegrableOn_top_iff.2 hL
  have hLc : LocallyIntegrableOn (fun _ : Rd d => -c) ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume :=
    Cone.locallyIntegrableOn_top_iff.2 (locallyIntegrable_const _)
  have hrad : radialPart (normAt 0 g) = radialPart g + ofCont (ContinuousMap.const (Rd d) (-c)) := by
    have e1 : radialPart (normAt 0 g) =
        (Distribution.ofFun ⊤ ((fun x : Rd d => sphereAvg g ‖x‖ 0) + fun _ => -c) volume ⊤ : DistRd d) := by
      refine Cone.ofFun_congr_ae ?_
      filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [sphereAvg_normAt_zero hd ⟨_, hconv _ hx'⟩, Pi.add_apply, sub_eq_add_neg]
    rw [e1, Distribution.ofFun_add hLon hLc]
    rfl
  rw [sphericalPart, sphericalPart, hrad, hK, add_sub_add_right_eq_sub]

/-- **Lemma L5B.17(d)**: for every whole-space LGF `h` (any additive constant; `d ≥ 2`), `sphericalPart h` has the law
`sphericalLaw d`. -/
theorem map_sphericalPart_lgf [IsProbabilityMeasure P] (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    P.map (fun ω => sphericalPart (h ω)) = sphericalLaw d := by
  have hd1 : 1 ≤ d := by omega
  have hn := hh.isNormalizedLGF_normAt hd 0
  have hae : (fun ω => sphericalPart (h ω)) =ᵐ[P] fun ω => sphericalPart (normAt 0 (h ω)) := by
    filter_upwards [ae_isSublinear_radialPath_lgf hd hh, Cone.isRegularField_of_lgf hd hh] with ω hS hreg
    exact (sphericalPart_normAt_zero hd1 hreg.tendsto (Cone.locallyIntegrable_sphereAvg_norm hd1 hreg.continuous hS)).symm
  rw [Measure.map_congr hae]
  have hcomp : (fun ω => sphericalPart (normAt 0 (h ω))) = sphericalPart ∘ fun ω => normAt 0 (h ω) := rfl
  rw [hcomp, ← Measure.map_map Cone.measurable_sphericalPart hn.1.measurable, hn.map_eq_normLGFLaw hd]
  rfl

/-- `IsWholeSpaceLGF` is a property of the law: it transfers along a measurable `f` with `P'.map f = P`. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.comp_of_map_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (hh : IsWholeSpaceLGF h P) {f : Ω' → Ω} (hf : Measurable f) (hP : P'.map f = P) :
    IsWholeSpaceLGF (fun ω' => h (f ω')) P' := by
  have hev : ∀ φ : TestRd0 d, Measurable fun ω => h ω φ.1 := fun φ =>
    (measurable_distOn_apply φ.1).comp hh.measurable
  refine ⟨hh.measurable.comp hf, ⟨fun I => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have hY : Measurable fun ω => I.restrict fun φ : TestRd0 d => h ω φ.1 :=
      measurable_pi_iff.2 fun φ => hev φ.1
    have hG := hh.gaussian.hasGaussianLaw I
    refine ⟨(hY.comp hf).aemeasurable, ?_⟩
    have e : P'.map (fun ω' => I.restrict fun φ : TestRd0 d => h (f ω') φ.1) =
        P.map (fun ω => I.restrict fun φ : TestRd0 d => h ω φ.1) := by
      rw [← hP, Measure.map_map hY hf]
      rfl
    rw [e]
    exact hG.isGaussian_map
  · have := hh.centered φ
    rw [← hP, integral_map hf.aemeasurable (hev φ).aestronglyMeasurable] at this
    exact this
  · have := hh.covariance_eq φ ψ
    rw [← hP, covariance_map (hev φ).aestronglyMeasurable (hev ψ).aestronglyMeasurable hf.aemeasurable] at this
    exact this

end LBMHigherDim.DMS.Lateral
