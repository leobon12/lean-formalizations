import GMCTilings.Cone.Dilation

/-!
# The spherical law: T1 Lemma 1.D, the parts used by the cone

Under the normalized LGF `μ = normLGFLaw d` (reused from `HigherDimLQGMetric`, sealed):
* the radial profile is a.s. continuous, so `lgfRadialLaw d` is a probability law, with `S_0 = 0`;
* the sphere averages of the spherical part vanish at every radius, a.s.;
* `sphericalLaw d` is a probability law, invariant under the dilation `g ↦ g(r ·)` for each `r > 0` (T2's proof of Prop 2.3, "[2, (3.7)]").

The sublinearity of `S` is block A's (`hsub`). Everything else here comes from the law of the LGF and from the identities of `Cone/Dilation.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem isProbabilityMeasure_normLGFLaw (hd : 2 ≤ d) : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec d hd).1

theorem isWholeSpaceLGF_normLGFLaw (hd : 2 ≤ d) : IsWholeSpaceLGF id (normLGFLaw d) := (normLGFLaw_spec d hd).2.1.1

theorem ae_sphereAvg_one_normLGFLaw (hd : 2 ≤ d) : ∀ᵐ f ∂normLGFLaw d, sphereAvg f 1 0 = 0 := (normLGFLaw_spec d hd).2.1.2

/-- The limits exist at every radius and the profile is continuous, a.s. -/
structure IsRegularField (f : DistRd d) : Prop where
  tendsto : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq f r 0) atTop (𝓝 (sphereAvg f r 0))
  continuous : Continuous (radialProfile f)

theorem isRegularField_of_lgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) : ∀ᵐ ω ∂P, IsRegularField (h ω) := by
  have H := hh.ae_continuousOn_sphereAvg hd
  filter_upwards [H] with ω hω
  obtain ⟨hlim, hcont⟩ := hω
  refine ⟨fun r hr => hlim r hr 0, ?_⟩
  have hmap : Continuous fun t : ℝ => ((Real.exp (-t), (0 : Rd d)) : ℝ × Rd d) :=
    Continuous.prodMk (by fun_prop) continuous_const
  have h2 := hcont.comp_continuous hmap (fun t => Set.mem_prod.2 ⟨mem_Ioi.2 (Real.exp_pos _), mem_univ _⟩)
  exact h2

theorem ae_isRegularField_normLGFLaw (hd : 2 ≤ d) : ∀ᵐ f ∂normLGFLaw d, IsRegularField f :=
  isRegularField_of_lgf hd (isWholeSpaceLGF_normLGFLaw hd)

theorem aemeasurable_radialPath (hd : 2 ≤ d) : AEMeasurable (radialPath (d := d)) (normLGFLaw d) := by
  obtain ⟨T, hT, hTe⟩ := exists_measurable_radialPath (d := d)
  refine ⟨T, hT, ?_⟩
  filter_upwards [ae_isRegularField_normLGFLaw hd] with f hf
  exact (hTe f hf.continuous).symm

theorem isProbabilityMeasure_lgfRadialLaw (hd : 2 ≤ d) : IsProbabilityMeasure (lgfRadialLaw d) := by
  have := isProbabilityMeasure_normLGFLaw hd
  exact (Measure.isProbabilityMeasure_map_iff (aemeasurable_radialPath hd)).2 inferInstance

theorem radialPath_apply {f : DistRd d} (hc : Continuous (radialProfile f)) (t : ℝ) : radialPath f t = radialProfile f t := by
  simp [radialPath, hc]

/-- `S_0 = 0`, from the normalization of the LGF. -/
theorem ae_zero_lgfRadialLaw (hd : 2 ≤ d) : ∀ᵐ S ∂lgfRadialLaw d, S 0 = 0 := by
  have hC : MeasurableSet {S : C(ℝ, ℝ) | S 0 = 0} := measurableSet_eq_fun (measurable_eval_real 0) measurable_const
  refine (ae_map_iff (aemeasurable_radialPath hd) hC).2 ?_
  filter_upwards [ae_isRegularField_normLGFLaw hd, ae_sphereAvg_one_normLGFLaw hd] with f hf h1
  rw [radialPath_apply hf.continuous, radialProfile, neg_zero, Real.exp_zero, h1]

theorem isProbabilityMeasure_sphericalLaw (hd : 2 ≤ d) : IsProbabilityMeasure (sphericalLaw d) := by
  have := isProbabilityMeasure_normLGFLaw hd
  exact (Measure.isProbabilityMeasure_map_iff measurable_sphericalPart.aemeasurable).2 inferInstance

/-- Sublinearity of `S` transferred to the field. -/
theorem ae_sublinear_radialPath (hd : 2 ≤ d) (hsub : ∀ᵐ S ∂lgfRadialLaw d, IsSublinear S) :
    ∀ᵐ f ∂normLGFLaw d, IsSublinear (radialPath f) :=
  (ae_map_iff (aemeasurable_radialPath hd) measurableSet_isSublinear).1 hsub

/-- The profile as a function of the radius. -/
theorem sphereAvg_eq_radialValue_radialPath {f : DistRd d} (hc : Continuous (radialProfile f)) {s : ℝ} (hs : 0 < s) :
    sphereAvg f s 0 = radialValue 0 (radialPath f) s := by
  rw [radialValue, radialPath_apply hc, radialProfile, neg_neg, Real.exp_log hs, zero_mul, sub_zero]

theorem continuousOn_sphereAvg_radius {f : DistRd d} (hc : Continuous (radialProfile f)) :
    ContinuousOn (fun s => sphereAvg f s 0) (Ioi 0) :=
  (continuousOn_radialValue 0 (radialPath f)).congr fun _ hs => sphereAvg_eq_radialValue_radialPath hc hs

theorem locallyIntegrable_sphereAvg_norm (hd : 1 ≤ d) {f : DistRd d} (hc : Continuous (radialProfile f))
    (hS : IsSublinear (radialPath f)) : LocallyIntegrable (fun x : Rd d => sphereAvg f ‖x‖ 0) volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine (locallyIntegrable_radialFun hd 0 hS).congr ?_
  filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx
  exact (sphereAvg_eq_radialValue_radialPath hc (norm_pos_iff.2 hx)).symm

/-- `sphericalPart f` has vanishing sphere averages at every radius. -/
theorem tendsto_sphereAvgSeq_sphericalPart (hd : 1 ≤ d) {f : DistRd d} (hf : IsRegularField f)
    (hS : IsSublinear (radialPath f)) {r : ℝ} (hr : 0 < r) :
    Tendsto (sphereAvgSeq (sphericalPart f) r 0) atTop (𝓝 0) := by
  have h1 := hf.tendsto r hr
  have h2 := tendsto_sphereAvgSeq_ofFun_radial hd (continuousOn_sphereAvg_radius hf.continuous)
    (locallyIntegrable_sphereAvg_norm hd hf.continuous hS) hr
  have h3 := h1.sub h2
  rw [sub_self] at h3
  refine h3.congr fun n => ?_
  rw [sphericalPart, sphereAvgSeq_sub]
  rfl

/-! ### Dilation invariance -/

/-- `f(r ·) - f_r(0)`, the recentred dilation; it has the law of `f` under the normalized LGF. -/
noncomputable def pureDil (r : ℝ) (f : DistRd d) : DistRd d := addConst (affineComp r 0 f) (-sphereAvg f r 0)

theorem isWholeSpaceLGF_pureDil (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : IsWholeSpaceLGF (pureDil r) (normLGFLaw d) :=
  s8a_pureRescaled_isLGF (isWholeSpaceLGF_normLGFLaw hd) hr

theorem map_pureDil (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : (normLGFLaw d).map (pureDil r) = normLGFLaw d := by
  have h := s8a_map_pureRescaled_eq hd (isWholeSpaceLGF_normLGFLaw hd) hr
  have hc : (normLGFLaw d).map (fun ω : DistRd d => addConst (id ω) (-sphereAvg (id ω) 1 0)) = normLGFLaw d := by
    have hae : (fun ω : DistRd d => addConst (id ω) (-sphereAvg (id ω) 1 0)) =ᵐ[normLGFLaw d] id := by
      filter_upwards [ae_sphereAvg_one_normLGFLaw hd] with f hf
      simp [hf]
    rw [Measure.map_congr hae, Measure.map_id]
  exact h.trans hc

theorem ae_sphereAvg_pureDil (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ f ∂normLGFLaw d, ∀ s : ℝ, 0 < s → sphereAvg (pureDil r f) s 0 = sphereAvg f (r * s) 0 - sphereAvg f r 0 := by
  have hd1 : 1 ≤ d := by omega
  have hh := isWholeSpaceLGF_normLGFLaw hd
  have hAll : ∀ᵐ f ∂normLGFLaw d, ∀ q : {q : ℚ // (0 : ℝ) < q},
      sphereAvg (affineComp r 0 f) (q : ℚ) 0 = sphereAvg f (r * ((q : ℚ) : ℝ)) (r • 0 + 0) := by
    rw [ae_all_iff]
    intro q
    exact hh.ae_sphereAvg_affineComp hd hr 0 q.2 0
  have hreg1 := isRegularField_of_lgf hd hh
  have hreg2 := isRegularField_of_lgf hd (isWholeSpaceLGF_pureDil (d := d) hd hr)
  have hreg3 := isRegularField_of_lgf hd (hh.affineComp hr 0)
  filter_upwards [hAll, hreg1, hreg2, hreg3] with f hq hf1 hf2 hf3
  have hf1' : IsRegularField f := hf1
  have hf3' : IsRegularField (affineComp r 0 f) := hf3
  have hrat : EqOn (fun s => sphereAvg (pureDil r f) s 0) (fun s => sphereAvg f (r * s) 0 - sphereAvg f r 0)
      (Ioi 0 ∩ range ((↑) : ℚ → ℝ)) := by
    rintro _ ⟨hs, ⟨q, rfl⟩⟩
    have hs' : (0 : ℝ) < q := hs
    simp only [pureDil]
    rw [sphereAvg_addConst_of_tendsto hd1 (hf3'.tendsto _ hs'), hq ⟨q, hs'⟩]
    simp [sub_eq_add_neg]
  have hu : ContinuousOn (fun s => sphereAvg (pureDil r f) s 0) (Ioi 0) := continuousOn_sphereAvg_radius hf2.continuous
  have hv : ContinuousOn (fun s => sphereAvg f (r * s) 0 - sphereAvg f r 0) (Ioi 0) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine (continuousOn_sphereAvg_radius hf1'.continuous).comp (by fun_prop) fun s hs => ?_
    exact mul_pos hr hs
  have hdense : Ioi (0 : ℝ) ⊆ closure (Ioi 0 ∩ range ((↑) : ℚ → ℝ)) :=
    Dense.open_subset_closure_inter (Rat.denseRange_cast (𝕜 := ℝ)) isOpen_Ioi
  exact fun s hs => hrat.of_subset_closure hu hv inter_subset_left hdense hs

/-- The spherical part commutes with the dilation (T2's proof of Prop 2.3). -/
theorem ae_sphericalPart_pureDil (hd : 2 ≤ d) (hsub : ∀ᵐ S ∂lgfRadialLaw d, IsSublinear S) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ f ∂normLGFLaw d, sphericalPart (pureDil r f) = affineComp r 0 (sphericalPart f) := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  have hh := isWholeSpaceLGF_normLGFLaw hd
  have hm : Measurable (pureDil (d := d) r) := (isWholeSpaceLGF_pureDil (d := d) hd hr).measurable
  have hS1 := ae_sublinear_radialPath hd hsub
  have hS2 : ∀ᵐ f ∂normLGFLaw d, IsSublinear (radialPath (pureDil r f)) := by
    have h := ae_sublinear_radialPath hd hsub
    rw [← map_pureDil (d := d) hd hr] at h
    exact ae_of_ae_map hm.aemeasurable h
  have hreg2 := isRegularField_of_lgf hd (isWholeSpaceLGF_pureDil (d := d) hd hr)
  filter_upwards [hS1, hS2, ae_isRegularField_normLGFLaw hd, hreg2, ae_sphereAvg_pureDil hd hr] with f hs1 hs2 hf1 hf2 hrel
  have hF := locallyIntegrable_sphereAvg_norm hd1 hf1.continuous hs1
  have hF' := locallyIntegrable_sphereAvg_norm hd1 hf2.continuous hs2
  have hkey : addConst (affineComp r 0 (radialPart f)) (-sphereAvg f r 0) = radialPart (pureDil r f) := by
    refine addConst_affineComp_ofFun hF hF' hr ?_
    filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [hrel _ hy0, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    ring
  ext φ
  have e1 : sphericalPart (pureDil r f) φ = pureDil r f φ - radialPart (pureDil r f) φ := rfl
  have e2 : (f - radialPart f) (testAffinePull r 0 φ) = f (testAffinePull r 0 φ) - radialPart f (testAffinePull r 0 φ) := rfl
  rw [e1, ← hkey, pureDil, addConst_apply, addConst_apply, affineComp_apply, affineComp_apply, affineComp_apply, sphericalPart, e2]
  ring

/-- **Dilation invariance of the spherical law.** `g(r ·)` has the law of `g`, for each `r > 0`. -/
theorem map_affineComp_sphericalLaw (hd : 2 ≤ d) (hsub : ∀ᵐ S ∂lgfRadialLaw d, IsSublinear S) {r : ℝ} (hr : 0 < r) :
    (sphericalLaw d).map (affineComp r 0) = sphericalLaw d := by
  have hm : Measurable (pureDil (d := d) r) := (isWholeSpaceLGF_pureDil (d := d) hd hr).measurable
  have hdil : Measurable (affineComp (d := d) r 0) := measurable_affineComp r 0
  calc (sphericalLaw d).map (affineComp r 0)
      = (normLGFLaw d).map (affineComp r 0 ∘ sphericalPart) := by
        rw [sphericalLaw, Measure.map_map hdil measurable_sphericalPart]
    _ = (normLGFLaw d).map (sphericalPart ∘ pureDil r) := by
        refine Measure.map_congr ?_
        filter_upwards [ae_sphericalPart_pureDil hd hsub hr] with f hf
        exact hf.symm
    _ = ((normLGFLaw d).map (pureDil r)).map sphericalPart := (Measure.map_map measurable_sphericalPart hm).symm
    _ = sphericalLaw d := by rw [map_pureDil hd hr, sphericalLaw]

end Cone
end GMCTilings
