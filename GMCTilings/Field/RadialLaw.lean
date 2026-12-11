import GMCTilings.Field.MovingAverageLaw
import GMCTilings.Field.CovIdentity
import HigherDimLQGMetric.Frozen.NormLGFLawSpec

/-!
# (I1): the moving average of Brownian motion has the law of the sphere-average process

`lgfRadialLaw d`, the law of `t ↦ h_{e^{-t}}(0)` under the normalized whole-space LGF, is the law of `S_d(B)`, for every `d ≥ 3`. This replaces [1, Thm A] and [2, Thm A].
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The variance of a difference of two centred sphere averages (`d ≥ 3`): `φ(|t - s|)`. -/
theorem lgf_variance_radial {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d} {P : Measure Ω}
    (hd : 3 ≤ d) (hh : IsWholeSpaceLGF h P) (t s : ℝ) :
    Var[fun ω => sphereAvg (h ω) (Real.exp (-t)) 0 - sphereAvg (h ω) (Real.exp (-s)) 0; P] = phiMA d |t - s| := by
  have key : ∀ a b : ℝ, Var[fun ω => sphereAvg (h ω) (Real.exp (-a)) 0 - sphereAvg (h ω) (Real.exp (-b)) 0; P] =
      PhiF d (a - b) := fun a b => by
    rw [hh.variance_sphereAvg_sub_eq (by omega) (Real.exp_pos _) (Real.exp_pos _) 0 0]
    unfold PhiF
    have e1 : Real.log (Real.exp (-b) / Real.exp (-a)) = a - b := by
      rw [← Real.exp_sub, Real.log_exp]; ring
    rw [e1]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [zero_add, sub_zero]
    rw [smul_smul, ← Real.exp_neg, ← Real.exp_add]
    congr 2
    ring_nf
  rcases le_total s t with hst | hst
  · rw [key, abs_of_nonneg (by linarith)]
    exact PhiF_eq_phiMA hd (by linarith)
  · -- the symmetry of the variance
    have hsym : Var[fun ω => sphereAvg (h ω) (Real.exp (-t)) 0 - sphereAvg (h ω) (Real.exp (-s)) 0; P] =
        Var[fun ω => sphereAvg (h ω) (Real.exp (-s)) 0 - sphereAvg (h ω) (Real.exp (-t)) 0; P] := by
      have : (fun ω => sphereAvg (h ω) (Real.exp (-t)) 0 - sphereAvg (h ω) (Real.exp (-s)) 0) =
          -(fun ω => sphereAvg (h ω) (Real.exp (-s)) 0 - sphereAvg (h ω) (Real.exp (-t)) 0) := by
        funext ω; simp
      rw [this, variance_neg]
    rw [hsym, key, abs_of_nonpos (by linarith), neg_sub]
    exact PhiF_eq_phiMA hd (by linarith)

/-- A continuous, measurable version of the radial profile of an LGF. -/
theorem lgf_exists_radial_version {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d} {P : Measure Ω}
    (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∃ Y : Ω → C(ℝ, ℝ), Measurable Y ∧
      ∀ᵐ ω ∂P, (∀ t, Y ω t = sphereAvg (h ω) (Real.exp (-t)) 0) ∧ radialPath (h ω) = Y ω := by
  obtain ⟨Z, hZc, hZm, hZ⟩ := hh.exists_ae_tendsto_sphereAvgSeq hd
  have hq : Continuous fun t : ℝ => qPar (d := d) 0 (-t) 0 :=
    continuous_qPar.comp ((continuous_const (y := (0 : ℝ))).prodMk (continuous_neg.prodMk continuous_const))
  let Y : Ω → C(ℝ, ℝ) := fun ω => ⟨fun t => Z (qPar 0 (-t) 0) ω, (hZc ω).comp hq⟩
  refine ⟨Y, ContinuousMap.measurable_iff_eval.2 fun t => hZm _, ?_⟩
  filter_upwards [hZ] with ω hω
  have h1 : ∀ t, Y ω t = sphereAvg (h ω) (Real.exp (-t)) 0 := fun t => by
    have := hω (Real.exp (-t)) (Real.exp_pos _) 0
    rw [Real.log_exp] at this
    exact (sphereAvg_eq_of_tendsto this).symm
  refine ⟨h1, ?_⟩
  have hc : Continuous (radialProfile (h ω)) := by
    have : radialProfile (h ω) = Y ω := funext fun t => (h1 t).symm
    rw [this]
    exact (Y ω).continuous
  have e : radialProfile (h ω) = Y ω := funext fun t => (h1 t).symm
  ext t
  simp only [radialPath, hc, ↓reduceDIte]
  exact congrFun e t

/-- The law of the radial path is carried by the measurable version. -/
theorem aemeasurable_radialPath {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d} {P : Measure Ω}
    (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) : AEMeasurable (fun ω => radialPath (h ω)) P := by
  obtain ⟨Y, hYm, hY⟩ := lgf_exists_radial_version hd hh
  exact ⟨Y, hYm, by filter_upwards [hY] with ω hω using hω.2⟩

/-- The centered sphere averages form a Gaussian process. -/
theorem lgf_isGaussianProcess_radial {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistRd d} {P : Measure Ω}
    (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    IsGaussianProcess (fun t ω => sphereAvg (h ω) (Real.exp (-t)) 0 - sphereAvg (h ω) 1 0) P := by
  have := hh.isGaussianProcess_sphereAvg_sub hd
  let g : ℝ → SphPair d ⊕ TestRd0 d := fun t =>
    Sum.inl ⟨((Real.exp (-t), 0), (1, 0)), Real.exp_pos _, one_pos⟩
  exact this.comp_right g

/-- The law of the sphere-average process is a probability measure. -/
theorem isProbabilityMeasure_lgfRadialLaw (hd : 2 ≤ d) : IsProbabilityMeasure (lgfRadialLaw d) := by
  obtain ⟨h1, h2, -⟩ := normLGFLaw_spec d hd
  exact (Measure.isProbabilityMeasure_map_iff (aemeasurable_radialPath hd h2.1)).2 h1

/-- Polarization. -/
lemma covariance_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = (Var[X; P] + Var[Y; P] - Var[fun ω => X ω - Y ω; P]) / 2 := by
  rw [variance_fun_sub hX hY]
  ring

/-- **The characterization of the law of the sphere-average process**: a centered Gaussian random path with `Var(X_s - X_t) = φ(|s - t|)` and `Var(X_s) = φ(|s|)` has the law
`lgfRadialLaw d`. -/
theorem eq_lgfRadialLaw_of_gaussian (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → C(ℝ, ℝ)}
    (hXm : Measurable X) (hUG : IsGaussianProcess (fun t ω => X ω t) P) (hU0 : ∀ t, ∫ ω, X ω t ∂P = 0)
    (hUV : ∀ s t, Var[fun ω => X ω s - X ω t; P] = phiMA d |s - t|)
    (hUV0 : ∀ s, Var[fun ω => X ω s; P] = phiMA d |s|) :
    P.map X = lgfRadialLaw d := by
  have := hUG.isProbabilityMeasure
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hprob, hN, -⟩ := normLGFLaw_spec d hd2
  set μ := normLGFLaw d with hμ
  have hLGF : IsWholeSpaceLGF (id : DistRd d → DistRd d) μ := hN.1
  obtain ⟨Y, hYm, hY⟩ := lgf_exists_radial_version hd2 hLGF
  have hlaw : lgfRadialLaw d = μ.map Y :=
    Measure.map_congr (by filter_upwards [hY] with g hg using hg.2)
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 hprob
  rw [hlaw]
  have hUm : ∀ t, Measurable fun ω => X ω t := fun t =>
    (continuous_eval_const t).measurable.comp hXm
  have hU2 : ∀ t, MemLp (fun ω => X ω t) 2 P := fun t => (hUG.hasGaussianLaw_eval t).memLp_two
  -- the field side
  have hYe : ∀ t, (fun g => Y g t) =ᵐ[μ] fun g : DistRd d => sphereAvg g (Real.exp (-t)) 0 - sphereAvg g 1 0 :=
    fun t => by
      filter_upwards [hY, hN.2] with g hg h1
      have h1' : sphereAvg g 1 0 = 0 := h1
      rw [h1', sub_zero]
      exact hg.1 t
  have hYe' : ∀ t, (fun g => Y g t) =ᵐ[μ] fun g : DistRd d => sphereAvg g (Real.exp (-t)) 0 := fun t => by
    filter_upwards [hY] with g hg using hg.1 t
  have hVm : ∀ t, Measurable fun g => Y g t := fun t => (continuous_eval_const t).measurable.comp hYm
  have hVG : IsGaussianProcess (fun t g => Y g t) μ :=
    (lgf_isGaussianProcess_radial hd2 hLGF).congr fun t => (hYe t).symm
  have hV2 : ∀ t, MemLp (fun g => Y g t) 2 μ := fun t => (hVG.hasGaussianLaw_eval t).memLp_two
  have hV0 : ∀ t, ∫ g, Y g t ∂μ = 0 := fun t => by
    rw [integral_congr_ae (hYe t)]
    exact (hLGF.hasGaussianLaw_sphereAvg_sub hd2 (Real.exp_pos _) one_pos 0 0).2
  have hVV : ∀ s t, Var[fun g => Y g s - Y g t; μ] = phiMA d |s - t| := fun s t => by
    rw [← lgf_variance_radial hd hLGF s t]
    refine variance_congr ?_
    filter_upwards [hYe' s, hYe' t] with g h1 h2
    simp only [id]
    rw [h1, h2]
  have hVV0 : ∀ s, Var[fun g => Y g s; μ] = phiMA d |s| := fun s => by
    have h0 := lgf_variance_radial hd hLGF s 0
    rw [sub_zero] at h0
    rw [← h0]
    refine variance_congr ?_
    filter_upwards [hYe s] with g hg
    simp only [id]
    rw [hg, neg_zero, Real.exp_zero]
  refine ext_continuousMap_law fun I => ?_
  have hm : Measurable fun f : C(ℝ, ℝ) => I.restrict (fun t => f t) :=
    measurable_pi_iff.2 fun i => (continuous_eval_const i.1).measurable
  rw [Measure.map_map hm hXm, Measure.map_map hm hYm]
  exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec
    (U := fun (i : I) ω => X ω i.1) (V := fun (i : I) g => Y g i.1)
    (hUG.hasGaussianLaw I) (hVG.hasGaussianLaw I) (fun i => hUm i.1) (fun i => hVm i.1)
    (fun i => hU2 i.1) (fun i => hV2 i.1) (fun i => hU0 i.1) (fun i => hV0 i.1)
    (fun i j => by
      rw [covariance_eq_half (hU2 i.1) (hU2 j.1), covariance_eq_half (hV2 i.1) (hV2 j.1), hUV, hUV0, hUV0,
        hVV, hVV0, hVV0])

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

/-- The moving-average path, as a Gaussian process. -/
theorem isGaussianProcess_maPath (hd : 3 ≤ d) (hB : IsBMPath B P) :
    IsGaussianProcess (fun t ω => maPath d (B ω) t) P :=
  (isGaussianProcess_Sd hd hB).congr fun t => by
    filter_upwards [hB.ae_polyGrowth] with ω hω using (maPath_apply hd hω t).symm

/-- **(I1)**: the moving average `S_d(B)` of a two-sided Brownian motion has the law of the sphere-average process of the normalized
whole-space LGF, for every `d ≥ 3`. -/
theorem map_maPath_eq_lgfRadialLaw (hd : 3 ≤ d) (hB : IsBMPath B P) :
    P.map (fun ω => maPath d (B ω)) = lgfRadialLaw d := by
  have hUe : ∀ t, (fun ω => maPath d (B ω) t) =ᵐ[P] fun ω => Sd d (B ω) t := fun t => by
    filter_upwards [hB.ae_polyGrowth] with ω hω using maPath_apply hd hω t
  refine eq_lgfRadialLaw_of_gaussian hd ((measurable_maPath d).comp hB.measurable)
    (isGaussianProcess_maPath hd hB) (fun t => ?_) (fun s t => ?_) (fun s => ?_)
  · rw [integral_congr_ae (hUe t)]; exact integral_Sd hd hB t
  · rw [← variance_Sd_sub hd hB s t]
    refine variance_congr ?_
    filter_upwards [hUe s, hUe t] with ω h1 h2
    rw [h1, h2]
  · rw [← Sd_zero_eq s hB hd]
    exact variance_congr (hUe s)

/-- `S_d` under the canonical two-sided Wiener law. -/
theorem map_twoSidedWienerLaw_maPath (hd : 3 ≤ d) :
    twoSidedWienerLaw.map (maPath d) = lgfRadialLaw d :=
  map_maPath_eq_lgfRadialLaw hd isBMPath_id

/-! ### The law of `S` on path space -/

section LawFacts

/-- The evaluations under a pushforward. -/
lemma isGaussianProcess_map_eval {X : Ω → C(ℝ, ℝ)} (hXm : Measurable X)
    (hG : IsGaussianProcess (fun t ω => X ω t) P) :
    IsGaussianProcess (fun t (S : C(ℝ, ℝ)) => S t) (P.map X) := by
  have hev : ∀ t : ℝ, Measurable fun f : C(ℝ, ℝ) => f t := fun t => (continuous_eval_const t).measurable
  refine ⟨fun I => ⟨(measurable_pi_iff.2 fun (i : I) => hev i.1).aemeasurable, ?_⟩⟩
  have hm : Measurable fun f : C(ℝ, ℝ) => I.restrict (fun t => f t) :=
    measurable_pi_iff.2 fun i => hev i.1
  show IsGaussian (Measure.map (fun f : C(ℝ, ℝ) => I.restrict fun t => f t) (P.map X))
  rw [Measure.map_map hm hXm]
  exact (hG.hasGaussianLaw I).isGaussian_map

variable (hd : 3 ≤ d)
include hd

/-- Under `lgfRadialLaw d` the evaluations form a Gaussian process. -/
theorem isGaussianProcess_lgfRadialLaw : IsGaussianProcess (fun t (S : C(ℝ, ℝ)) => S t) (lgfRadialLaw d) := by
  rw [← map_twoSidedWienerLaw_maPath hd]
  exact isGaussianProcess_map_eval (measurable_maPath d) (isGaussianProcess_maPath hd isBMPath_id)

/-- `S` is centered. -/
theorem integral_eval_lgfRadialLaw (t : ℝ) : ∫ S : C(ℝ, ℝ), S t ∂(lgfRadialLaw d) = 0 := by
  rw [← map_twoSidedWienerLaw_maPath hd, integral_map (measurable_maPath d).aemeasurable
    (continuous_eval_const t).aestronglyMeasurable, integral_congr_ae (g := fun f => Sd d (id f : C(ℝ, ℝ)) t)]
  · exact integral_Sd hd isBMPath_id t
  · filter_upwards [isBMPath_id.ae_polyGrowth] with f hf
    exact maPath_apply hd hf t

/-- The variance of the increments of `S`. -/
theorem variance_sub_lgfRadialLaw (s t : ℝ) :
    Var[fun S : C(ℝ, ℝ) => S s - S t; lgfRadialLaw d] = phiMA d |s - t| := by
  obtain ⟨-, hN, -⟩ := normLGFLaw_spec d (by omega)
  obtain ⟨Y, hYm, hY⟩ := lgf_exists_radial_version (by omega) hN.1
  have hlaw : lgfRadialLaw d = (normLGFLaw d).map Y :=
    Measure.map_congr (by filter_upwards [hY] with g hg using hg.2)
  have hm : Measurable fun S : C(ℝ, ℝ) => S s - S t :=
    (continuous_eval_const s).measurable.sub (continuous_eval_const t).measurable
  rw [hlaw, variance_map hm.aemeasurable hYm.aemeasurable, ← lgf_variance_radial hd hN.1 s t]
  refine variance_congr ?_
  filter_upwards [hY] with g hg
  simp only [Function.comp, hg.1, id]

/-- The variance of `S`. -/
theorem variance_eval_lgfRadialLaw (s : ℝ) : Var[fun S : C(ℝ, ℝ) => S s; lgfRadialLaw d] = phiMA d |s| := by
  have h0 : ∀ᵐ S : C(ℝ, ℝ) ∂(lgfRadialLaw d), S 0 = 0 := by
    rw [← map_twoSidedWienerLaw_maPath hd, ae_map_iff (measurable_maPath d).aemeasurable
      (measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const)]
    filter_upwards [isBMPath_id.ae_polyGrowth] with f hf
    have hf' : PolyGrowth f := hf
    rw [maPath_apply hd hf', Sd_zero]
  have := variance_sub_lgfRadialLaw hd s 0
  rw [sub_zero] at this
  rw [← this]
  refine variance_congr ?_
  filter_upwards [h0] with S hS
  rw [hS, sub_zero]

/-- `S_0 = 0`, almost surely. -/
theorem ae_eval_zero_lgfRadialLaw : ∀ᵐ S : C(ℝ, ℝ) ∂(lgfRadialLaw d), S 0 = 0 := by
  rw [← map_twoSidedWienerLaw_maPath hd, ae_map_iff (measurable_maPath d).aemeasurable
    (measurableSet_eq_fun (continuous_eval_const 0).measurable measurable_const)]
  filter_upwards [isBMPath_id.ae_polyGrowth] with f hf
  have hf' : PolyGrowth f := hf
  rw [maPath_apply hd hf', Sd_zero]

omit hd in
lemma measurable_pathShift_field (r : ℝ) : Measurable (pathShift r) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (continuous_eval_const (r + t)).measurable.sub (continuous_eval_const r).measurable

/-- **Stationary increments of `S`**: `θ_r S` has the law of `S` (T2, after Lemma 2.B; `RadialLawInput.lgf_shift`). -/
theorem map_pathShift_lgfRadialLaw (r : ℝ) : (lgfRadialLaw d).map (pathShift r) = lgfRadialLaw d := by
  have hG := isGaussianProcess_lgfRadialLaw (d := d) hd
  have hL : ∀ t, MemLp (fun S : C(ℝ, ℝ) => S t) 2 (lgfRadialLaw d) := fun t => (hG.hasGaussianLaw_eval t).memLp_two
  have := hG.isProbabilityMeasure
  refine eq_lgfRadialLaw_of_gaussian hd (measurable_pathShift_field r) ?_ (fun t => ?_) (fun s t => ?_) (fun s => ?_)
  · refine hG.of_isGaussianProcess fun t => ?_
    let J : Finset ℝ := {r + t, r}
    exact ⟨J, { toFun := fun x => x ⟨r + t, by simp [J]⟩ - x ⟨r, by simp [J]⟩
                map_add' := fun x y => by simp only [Pi.add_apply]; ring
                map_smul' := fun c x => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                cont := by fun_prop }, fun ω => rfl⟩
  · show ∫ S : C(ℝ, ℝ), (S (r + t) - S r) ∂(lgfRadialLaw d) = 0
    rw [integral_sub ((hL _).integrable one_le_two) ((hL _).integrable one_le_two),
      integral_eval_lgfRadialLaw hd, integral_eval_lgfRadialLaw hd, sub_zero]
  · have e : (fun S : C(ℝ, ℝ) => pathShift r S s - pathShift r S t) = fun S => S (r + s) - S (r + t) := by
      funext S
      show S (r + s) - S r - (S (r + t) - S r) = _
      ring
    rw [e, variance_sub_lgfRadialLaw hd]
    congr 2
    ring
  · show Var[fun S : C(ℝ, ℝ) => S (r + s) - S r; lgfRadialLaw d] = _
    rw [variance_sub_lgfRadialLaw hd]
    congr 2
    ring

end LawFacts

/-- The reversal `t ↦ -ω(-t)`. -/
def pathRev (S : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => -S (-t), by fun_prop⟩

lemma measurable_pathRev : Measurable pathRev := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (continuous_eval_const (-t)).measurable.neg

/-- **(2.b)**: `(-S_{-t})_t` has the law of `(S_t)_t`. -/
theorem map_pathRev_lgfRadialLaw (hd : 3 ≤ d) : (lgfRadialLaw d).map pathRev = lgfRadialLaw d := by
  have hG := isGaussianProcess_lgfRadialLaw (d := d) hd
  have hL : ∀ t, MemLp (fun S : C(ℝ, ℝ) => S t) 2 (lgfRadialLaw d) := fun t => (hG.hasGaussianLaw_eval t).memLp_two
  have := hG.isProbabilityMeasure
  refine eq_lgfRadialLaw_of_gaussian hd measurable_pathRev ?_ (fun t => ?_) (fun s t => ?_) (fun s => ?_)
  · refine hG.of_isGaussianProcess fun t => ?_
    let J : Finset ℝ := {-t}
    exact ⟨J, { toFun := fun x => -x ⟨-t, by simp [J]⟩
                map_add' := fun x y => by simp only [Pi.add_apply]; ring
                map_smul' := fun c x => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                cont := by fun_prop }, fun ω => rfl⟩
  · show ∫ S : C(ℝ, ℝ), -S (-t) ∂(lgfRadialLaw d) = 0
    rw [integral_neg, integral_eval_lgfRadialLaw hd, neg_zero]
  · have e : (fun S : C(ℝ, ℝ) => pathRev S s - pathRev S t) = fun S => S (-t) - S (-s) := by
      funext S
      show -S (-s) - -S (-t) = _
      ring
    rw [e, variance_sub_lgfRadialLaw hd]
    congr 2
    ring
  · have e : (fun S : C(ℝ, ℝ) => pathRev S s) = -fun S => S (-s) := rfl
    rw [e, variance_neg, variance_eval_lgfRadialLaw hd, abs_neg]

/-- `Sublinear` is an equality-free statement about closed sets of paths. -/
lemma sublinear_iff (S : ℝ → ℝ) :
    Sublinear S ↔ ∀ m : ℕ, ∃ K : ℕ, ∀ t : ℝ, (K : ℝ) ≤ |t| → 1 ≤ |t| → |S t| ≤ |t| / ((m : ℝ) + 1) := by
  constructor
  · rintro ⟨h1, h2⟩ m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 h1 _ hm
    obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, ∀ t ≤ K₂, dist (S t / t) 0 < 1 / ((m : ℝ) + 1) := by
      have := (Metric.tendsto_nhds.1 h2 _ hm)
      exact (eventually_atBot.1 this)
    obtain ⟨K, hK⟩ := exists_nat_ge (max K₁ (-K₂))
    refine ⟨K, fun t ht h1t => ?_⟩
    have hpos : 0 < |t| := by linarith
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht hpos h1t ⊢
      have := hK₁ t (((le_max_left _ _).trans hK).trans ht)
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at this
      rw [div_eq_mul_one_div, mul_comm]
      exact this.le
    · rw [abs_of_nonpos h0] at ht hpos h1t ⊢
      have h3 : t ≤ K₂ := by
        have := ((le_max_right _ _).trans hK).trans ht
        linarith
      have := hK₂ t h3
      have ht0 : t ≠ 0 := by
        intro h; rw [h] at hpos; simp at hpos
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_nonpos h0, div_lt_iff₀ hpos] at this
      rw [div_eq_mul_one_div, mul_comm]
      exact this.le
  · intro h
    have key : ∀ ε > 0, ∃ K : ℝ, ∀ t, K ≤ |t| → |S t / t| < ε := fun ε hε => by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨K, hK⟩ := h m
      refine ⟨max K 1, fun t ht => ?_⟩
      have h1t : 1 ≤ |t| := (le_max_right _ _).trans ht
      have hpos : 0 < |t| := by linarith
      rw [abs_div, div_lt_iff₀ hpos]
      have := hK t ((le_max_left _ _).trans ht) h1t
      calc |S t| ≤ |t| / ((m : ℝ) + 1) := this
        _ = 1 / ((m : ℝ) + 1) * |t| := by ring
        _ < ε * |t| := mul_lt_mul_of_pos_right hm hpos
    refine ⟨Metric.tendsto_atTop.2 fun ε hε => ?_, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    · obtain ⟨K, hK⟩ := key ε hε
      refine ⟨max K 0, fun t ht => ?_⟩
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hK t (((le_max_left _ _).trans ht).trans (le_abs_self t))
    · obtain ⟨K, hK⟩ := key ε hε
      filter_upwards [eventually_le_atBot (-K)] with t ht
      rw [dist_zero_right, Real.norm_eq_abs]
      refine hK t ?_
      have := neg_le_abs t
      linarith

lemma measurableSet_sublinear : MeasurableSet {f : C(ℝ, ℝ) | Sublinear f} := by
  have e : {f : C(ℝ, ℝ) | Sublinear f} = ⋂ m : ℕ, ⋃ K : ℕ, ⋂ t : ℝ, ⋂ (_ : (K : ℝ) ≤ |t|), ⋂ (_ : 1 ≤ |t|),
      {f : C(ℝ, ℝ) | |f t| ≤ |t| / ((m : ℝ) + 1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact sublinear_iff f
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun K => ?_
  have hcl : IsClosed (⋂ t : ℝ, ⋂ (_ : (K : ℝ) ≤ |t|), ⋂ (_ : 1 ≤ |t|),
      {f : C(ℝ, ℝ) | |f t| ≤ |t| / ((m : ℝ) + 1)}) :=
    isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_abs.comp (continuous_eval_const t)) continuous_const
  exact hcl.measurableSet

/-- `S_d(B)` is sublinear, almost surely (Lemma 2.C). -/
theorem IsBMPath.ae_sublinear_maPath (hd : 3 ≤ d) (hB : IsBMPath B P) :
    ∀ᵐ ω ∂P, Sublinear (maPath d (B ω)) := by
  filter_upwards [hB.ae_sublinear] with ω hω
  have hp := hω.polyGrowth (B ω).continuous
  have e : (maPath d (B ω) : ℝ → ℝ) = Sd d (B ω) := funext (maPath_apply hd hp)
  rw [e]
  exact Sublinear.Sd hd (B ω).continuous hω

/-- **The sublinearity of the sphere-average process**, almost surely (T1, Def 1.C(c); the field half of `RadialLawInput`). -/
theorem ae_sublinear_lgfRadialLaw (hd : 3 ≤ d) : ∀ᵐ S : C(ℝ, ℝ) ∂(lgfRadialLaw d), Sublinear S := by
  rw [← map_twoSidedWienerLaw_maPath hd, ae_map_iff (measurable_maPath d).aemeasurable measurableSet_sublinear]
  exact isBMPath_id.ae_sublinear_maPath hd

end GMCTilings
