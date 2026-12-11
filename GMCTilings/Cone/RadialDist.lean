import GMCTilings.Cone.Drawdown
import HigherDimLQGMetric.Sec10.Pure
import HigherDimLQGMetric.Sphere.Cont
import HigherDimLQGMetric.Markov.LogPot

/-!
# Radial distributions and the split (`h = R[S] + g`)

`radialDist α S` is the distribution of the function `x ↦ S(-log|x|) - α log|x|`, written `R[ω]` in T2C. For `S` sublinear and `g` whose sphere averages vanish at every
radius, the distribution `h = R[S] + g` has sphere averages `h_r(0) = S(-log r) - α log r`, deterministically. Consequently `conePath α h = S` and `sphericalPart h = g`.
Also: the radial and spherical parts are Borel functions of `h`, for every `h`, and `radialPath` has a Borel modification.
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

/-! ### Measurable families of distributions given by functions -/

theorem locallyIntegrableOn_top_iff {f : Rd d → ℝ} :
    LocallyIntegrableOn f ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume ↔ LocallyIntegrable f volume := by
  rw [TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ]

/-- A jointly measurable family of functions gives a measurable family of distributions (the junk value `0` included). -/
theorem measurable_ofFun_family {X : Type*} [MeasurableSpace X] {F : X × Rd d → ℝ} (hF : Measurable F) :
    Measurable fun x => (Distribution.ofFun ⊤ (fun y => F (x, y)) volume ⊤ : DistRd d) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have hsec : ∀ x, Measurable fun y => F (x, y) := fun x => hF.comp measurable_prodMk_left
  have hset : {x | LocallyIntegrableOn (fun y => F (x, y)) ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume} =
      ⋂ k : ℕ, {x | ∫⁻ y in Metric.closedBall (0 : Rd d) k, ‖F (x, y)‖ₑ < ⊤} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, locallyIntegrableOn_top_iff]
    constructor
    · intro hL k
      exact (hL.integrableOn_isCompact (isCompact_closedBall _ _)).2
    · intro hk
      refine (locallyIntegrable_iff).2 fun K hK => ?_
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
      obtain ⟨k, hkR⟩ := exists_nat_ge R
      have hsub : K ⊆ Metric.closedBall (0 : Rd d) k := hR.trans (Metric.closedBall_subset_closedBall hkR)
      exact IntegrableOn.mono_set ⟨(hsec x).aestronglyMeasurable, hk k⟩ hsub
  have hG : MeasurableSet {x | LocallyIntegrableOn (fun y => F (x, y)) ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume} := by
    rw [hset]
    refine MeasurableSet.iInter fun k => measurableSet_lt ?_ measurable_const
    exact (hF.enorm).lintegral_prod_right'
  simp_rw [Distribution.ofFun_apply_eq_ite]
  refine Measurable.ite hG ?_ measurable_const
  have hint : StronglyMeasurable fun p : X × Rd d => φ p.2 • F p :=
    (((φ.continuous.measurable).comp measurable_snd).smul hF).stronglyMeasurable
  exact (hint.integral_prod_right' (ν := volume)).measurable

/-- `ofFun` depends only on the a.e. class of the function. -/
theorem ofFun_congr_ae {f f' : Rd d → ℝ} (h : f =ᵐ[volume] f') :
    (Distribution.ofFun ⊤ f volume ⊤ : DistRd d) = Distribution.ofFun ⊤ f' volume ⊤ := by
  by_cases hL : LocallyIntegrable f volume
  · have hL' : LocallyIntegrable f' volume := hL.congr h
    ext φ
    rw [Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 hL), Distribution.ofFun_apply (locallyIntegrableOn_top_iff.2 hL')]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx]
  · have hL' : ¬ LocallyIntegrable f' volume := fun h' => hL (h'.congr h.symm)
    rw [Distribution.ofFun_eq_zero (fun h' => hL (locallyIntegrableOn_top_iff.1 h')),
      Distribution.ofFun_eq_zero (fun h' => hL' (locallyIntegrableOn_top_iff.1 h'))]

/-! ### The radial function `R[S]` -/

/-- `S(-log s) - α log s`: the value of `R[S]` at `|x| = s`. -/
noncomputable def radialValue (α : ℝ) (S : C(ℝ, ℝ)) (s : ℝ) : ℝ := S (-Real.log s) - α * Real.log s

/-- `R[S]`, the distribution of `x ↦ S(-log|x|) - α log|x|`. -/
noncomputable def radialDist (α : ℝ) (S : C(ℝ, ℝ)) : DistRd d :=
  Distribution.ofFun ⊤ (fun x : Rd d => radialValue α S ‖x‖) volume ⊤

theorem continuousOn_radialValue (α : ℝ) (S : C(ℝ, ℝ)) : ContinuousOn (radialValue α S) (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono fun _ hs => ne_of_gt hs
  exact ((S.continuous.comp_continuousOn hlog.neg)).sub (continuousOn_const.mul hlog)

theorem radialValue_exp (α : ℝ) (S : C(ℝ, ℝ)) (t : ℝ) : radialValue α S (Real.exp (-t)) = S t + α * t := by
  simp only [radialValue, Real.log_exp, neg_neg]
  ring

theorem measurable_radialValue_uncurry (α : ℝ) : Measurable fun p : C(ℝ, ℝ) × ℝ => radialValue α p.1 p.2 := by
  unfold radialValue
  have heval : Measurable fun q : C(ℝ, ℝ) × ℝ => q.1 q.2 := (continuous_eval.measurable)
  have hlog : Measurable fun p : C(ℝ, ℝ) × ℝ => Real.log p.2 := Real.measurable_log.comp measurable_snd
  exact (heval.comp (measurable_fst.prodMk hlog.neg)).sub (hlog.const_mul α)

theorem measurable_radialFun_uncurry (α : ℝ) : Measurable fun p : C(ℝ, ℝ) × Rd d => radialValue α p.1 ‖p.2‖ :=
  (measurable_radialValue_uncurry α).comp (measurable_fst.prodMk measurable_snd.norm)

theorem measurable_radialDist (α : ℝ) : Measurable fun S : C(ℝ, ℝ) => (radialDist α S : DistRd d) :=
  measurable_ofFun_family (F := fun p : C(ℝ, ℝ) × Rd d => radialValue α p.1 ‖p.2‖) (measurable_radialFun_uncurry α)

/-- `R[S]` is locally integrable for sublinear `S`. -/
theorem locallyIntegrable_radialFun (hd : 1 ≤ d) (α : ℝ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) :
    LocallyIntegrable (fun x : Rd d => radialValue α S ‖x‖) volume := by
  obtain ⟨C, hC⟩ := hS 1 one_pos
  have hlog := markov_locallyIntegrable_log_norm (d := d) hd
  have hm : Measurable fun x : Rd d => radialValue α S ‖x‖ :=
    (measurable_radialFun_uncurry (d := d) α).comp measurable_prodMk_left
  have hg : LocallyIntegrable (fun x : Rd d => (1 + |α|) * ‖Real.log ‖x‖‖ + |C|) volume := by
    refine (locallyIntegrable_iff).2 fun K hK => ?_
    exact ((hlog.integrableOn_isCompact hK).norm.const_mul _).add (integrableOn_const hK.measure_lt_top.ne)
  refine hg.mono hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := hC (-Real.log ‖x‖)
  rw [abs_neg] at h1
  have h2 : |α * Real.log ‖x‖| = |α| * |Real.log ‖x‖| := abs_mul _ _
  have h3 : ‖radialValue α S ‖x‖‖ ≤ (1 + |α|) * |Real.log ‖x‖| + |C| := by
    rw [Real.norm_eq_abs, radialValue]
    have h4 := abs_sub (S (-Real.log ‖x‖)) (α * Real.log ‖x‖)
    have h5 := le_abs_self C
    nlinarith
  refine h3.trans (le_trans (le_of_eq ?_) (le_abs_self _))
  rw [Real.norm_eq_abs]

/-! ### Sphere averages -/

theorem tendsto_sphereAvgSeq_ofFun_radial (hd : 1 ≤ d) {R : ℝ → ℝ} (hc : ContinuousOn R (Ioi 0))
    (hL : LocallyIntegrable (fun x : Rd d => R ‖x‖) volume) {r : ℝ} (hr : 0 < r) :
    Tendsto (sphereAvgSeq (Distribution.ofFun ⊤ (fun x : Rd d => R ‖x‖) volume ⊤ : DistRd d) r 0) atTop (𝓝 (R r)) := by
  have hr2 : 0 < r / 2 := half_pos hr
  let f : C(Rd d, ℝ) := ⟨fun x => R (max ‖x‖ (r / 2)), hc.comp_continuous (by fun_prop) fun x =>
    lt_of_lt_of_le hr2 (le_max_right _ _)⟩
  have := isProbabilityMeasure_unitSphereProb hd
  have hLon : LocallyIntegrableOn (fun x : Rd d => R ‖x‖) ((⊤ : TopologicalSpace.Opens (Rd d)) : Set (Rd d)) volume :=
    locallyIntegrableOn_top_iff.2 hL
  -- for large `n` the two mollified values agree on the sphere
  have hpair : ∀ᶠ n : ℕ in atTop, sphereAvgSeq (Distribution.ofFun ⊤ (fun x : Rd d => R ‖x‖) volume ⊤ : DistRd d) r 0 n =
      sphereAvgSeq (ofCont f) r 0 n := by
    have hsmall : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ ≤ r / 2 := by
      have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
      exact (h.eventually_lt_const hr2).mono fun _ hn => hn.le
    filter_upwards [hsmall] with n hn
    unfold sphereAvgSeq
    refine integral_congr_ae ?_
    filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
    rw [Distribution.ofFun_apply hLon, ofCont_apply]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    by_cases hy : ((2 : ℝ) ^ n)⁻¹ ≤ ‖y - (0 + r • u)‖
    · rw [show (bumpTest n (0 + r • u)) y = 0 from bumpTest_eq_zero hy]
      simp
    · have hyu : ‖y - (0 + r • u)‖ < r / 2 := lt_of_lt_of_le (not_le.1 hy) hn
      have hnorm : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      rw [zero_add] at hyu
      have htri : ‖r • u‖ ≤ ‖y‖ + ‖y - r • u‖ := by
        calc ‖r • u‖ = ‖y - (y - r • u)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      rw [hnorm] at htri
      have hmax : max ‖y‖ (r / 2) = ‖y‖ := max_eq_left (by linarith)
      show _ * R ‖y‖ = _ * R (max ‖y‖ (r / 2))
      rw [hmax]
  have hlim : Tendsto (sphereAvgSeq (ofCont f) r 0) atTop (𝓝 (R r)) := by
    have h := tendsto_sphereAvgSeq_ofCont f r 0
    have heq : ∫ u, f (0 + r • u) ∂(unitSphereProb d) = R r := by
      have hae : (fun u => f (0 + r • u)) =ᵐ[unitSphereProb d] fun _ => R r := by
        filter_upwards [ae_unitSphereProb_norm_eq_one d] with u hu
        show R (max ‖0 + r • u‖ (r / 2)) = R r
        have hnorm : ‖0 + r • u‖ = r := by rw [zero_add, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
        rw [hnorm, max_eq_left (by linarith)]
      rw [integral_congr_ae hae]
      simp
    rwa [heq] at h
  exact hlim.congr' (hpair.mono fun _ hn => hn.symm)

variable {α : ℝ} {S : C(ℝ, ℝ)} {g : DistRd d}

/-- The sphere averages of `R[S] + g` when those of `g` vanish. -/
theorem tendsto_sphereAvgSeq_radialDist_add (hd : 1 ≤ d) (hS : IsSublinear S)
    (hg : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (sphereAvgSeq (radialDist α S + g) r 0) atTop (𝓝 (radialValue α S r)) := by
  have h1 := tendsto_sphereAvgSeq_ofFun_radial hd (continuousOn_radialValue α S) (locallyIntegrable_radialFun hd α hS) hr
  have h2 := h1.add (hg r hr)
  rw [add_zero] at h2
  refine h2.congr fun n => ?_
  rw [sphereAvgSeq_add]
  rfl

theorem sphereAvg_radialDist_add (hd : 1 ≤ d) (hS : IsSublinear S)
    (hg : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    sphereAvg (radialDist α S + g) r 0 = radialValue α S r :=
  sphereAvg_eq_of_tendsto (tendsto_sphereAvgSeq_radialDist_add hd hS hg hr)

theorem radialProfile_radialDist_add (hd : 1 ≤ d) (hS : IsSublinear S)
    (hg : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0)) (t : ℝ) :
    radialProfile (radialDist α S + g) t = S t + α * t := by
  rw [radialProfile, sphereAvg_radialDist_add hd hS hg (Real.exp_pos _), radialValue_exp]

theorem continuous_radialProfile_radialDist_add (hd : 1 ≤ d) (hS : IsSublinear S)
    (hg : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0)) :
    Continuous (radialProfile (radialDist α S + g)) := by
  have : radialProfile (radialDist α S + g) = fun t => S t + α * t :=
    funext (radialProfile_radialDist_add hd hS hg)
  rw [this]
  fun_prop

/-- When the profile is continuous, the cone path recovers it. -/
theorem conePath_apply {f : DistRd d} (hc : Continuous (radialProfile f)) (t : ℝ) :
    conePath α f t = radialProfile f t - α * t := by
  simp [conePath, radialPath, hc]

/-- `conePath α (R[S] + g) = S`. -/
theorem conePath_radialDist_add (hd : 1 ≤ d) (hS : IsSublinear S)
    (hg : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0)) :
    conePath α (radialDist α S + g) = S := by
  ext t
  rw [conePath_apply (continuous_radialProfile_radialDist_add hd hS hg), radialProfile_radialDist_add hd hS hg]
  ring

/-- `radialPart (R[S] + g) = R[S]`. -/
theorem radialPart_radialDist_add (hd : 1 ≤ d) (hS : IsSublinear S)
    (hg : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0)) :
    radialPart (radialDist α S + g) = radialDist α S := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ofFun_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx
  exact sphereAvg_radialDist_add hd hS hg (norm_pos_iff.2 hx)

/-- `sphericalPart (R[S] + g) = g`. -/
theorem sphericalPart_radialDist_add (hd : 1 ≤ d) (hS : IsSublinear S)
    (hg : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0)) :
    sphericalPart (radialDist α S + g) = g := by
  rw [sphericalPart, radialPart_radialDist_add hd hS hg, add_sub_cancel_left]

/-- **The reconstruction.** When the profile of `f` is continuous, `f = R[conePath α f] + sphericalPart f`. -/
theorem eq_radialDist_add_sphericalPart (hd : 1 ≤ d) {f : DistRd d} (hc : Continuous (radialProfile f)) :
    f = radialDist α (conePath α f) + sphericalPart f := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrad : radialPart f = radialDist α (conePath α f) := by
    refine ofFun_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure (Rd d)) 0] with x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hprof : radialProfile f (-Real.log ‖x‖) = sphereAvg f ‖x‖ 0 := by
      rw [radialProfile, neg_neg, Real.exp_log hpos]
    show sphereAvg f ‖x‖ 0 = radialValue α (conePath α f) ‖x‖
    rw [radialValue, conePath_apply hc, hprof]
    ring
  rw [sphericalPart, ← hrad, add_sub_cancel]

/-! ### Borel measurability of the split -/

theorem measurable_radialPart : Measurable (radialPart : DistRd d → DistRd d) := by
  have hm : Measurable fun p : DistRd d × Rd d => sphereAvg p.1 ‖p.2‖ 0 :=
    Measurable.comp (g := fun p : DistRd d × ℝ × Rd d => sphereAvg p.1 p.2.1 p.2.2)
      (f := fun p : DistRd d × Rd d => (p.1, ‖p.2‖, (0 : Rd d))) measurable_sphereAvg
      (measurable_fst.prodMk (measurable_snd.norm.prodMk measurable_const))
  exact measurable_ofFun_family (F := fun p : DistRd d × Rd d => sphereAvg p.1 ‖p.2‖ 0) hm

theorem measurable_sphericalPart : Measurable (sphericalPart : DistRd d → DistRd d) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  exact (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp measurable_radialPart)

theorem measurable_radialProfile_apply (t : ℝ) : Measurable fun f : DistRd d => radialProfile f t :=
  measurable_sphereAvg_left _ 0

/-- `radialPath` has a Borel modification. -/
theorem exists_measurable_radialPath : ∃ T : DistRd d → C(ℝ, ℝ), Measurable T ∧
    ∀ f, Continuous (radialProfile f) → T f = radialPath f := by
  classical
  let ρ : C(ℝ, ℝ) → (ℚ → ℝ) := fun S q => S q
  have hρm : Measurable ρ := measurable_pi_iff.2 fun q => measurable_eval_real _
  have hρi : Function.Injective ρ := by
    intro S S' h
    ext t
    exact Rat.denseRange_cast.induction_on (p := fun t => S t = S' t) t
      (isClosed_eq S.continuous S'.continuous) fun q => congrFun h q
  have hρe : MeasurableEmbedding ρ := hρm.measurableEmbedding hρi
  let Φ : DistRd d → (ℚ → ℝ) := fun f q => radialProfile f q
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun q => measurable_radialProfile_apply _
  refine ⟨Function.extend ρ id (fun _ => 0) ∘ Φ,
    (hρe.measurable_extend measurable_id measurable_const).comp hΦ, fun f hc => ?_⟩
  have hΦf : Φ f = ρ (radialPath f) := by
    funext q
    simp [Φ, ρ, radialPath, hc]
  rw [Function.comp_apply, hΦf, hρi.extend_apply]
  rfl

/-- `conePath` has a Borel modification. -/
theorem exists_measurable_conePath (α : ℝ) : ∃ T : DistRd d → C(ℝ, ℝ), Measurable T ∧
    ∀ f, Continuous (radialProfile f) → T f = conePath α f := by
  obtain ⟨T, hT, hTe⟩ := exists_measurable_radialPath (d := d)
  refine ⟨fun f => T f - ⟨fun t => α * t, by fun_prop⟩, ?_, fun f hf => ?_⟩
  · have hsub : Continuous fun S : C(ℝ, ℝ) => S - (⟨fun t => α * t, by fun_prop⟩ : C(ℝ, ℝ)) := by fun_prop
    exact hsub.measurable.comp hT
  · simp only [conePath, hTe f hf]

end Cone
end GMCTilings
