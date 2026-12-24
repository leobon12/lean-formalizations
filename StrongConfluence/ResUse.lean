import StrongConfluence.ResMain

/-!
# The resampling: forms for later use

* `Coef.repin`: the frame for the field pinned by a density `ρ'` with `(g_i, ρ') = 0`; `coef_pinned`: for the noise and a pin which vanishes on a ball which contains all supports (`exists_pin_off`). A pin which meets the supports is NOT allowed: the constant `(h,ρ')` would
  depend on the coefficients. `nrm_pinned`: the metrics of the two normalizations differ by one factor.
* `coef_one`: the frame for a single label (the preliminary estimate)
* `Coef.of_ae_ae`: Fubini on the fibre (the reference path): if for almost every `(R,a)` a property holds, it holds almost surely
* `weight_mono`: the clipped weights increase in every fresh variable (the descriptions of the reference path)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open PositiveQMetric hiding Test
open NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (ofCont ofCont_apply measurable_distOn_apply)
open StrongConfluence.Nrm StrongConfluence.Noi
open scoped ENNReal NNReal

namespace StrongConfluence.Res

variable {d : ℕ} {I : Type*} [Fintype I] {ξ q : ℝ} {ρ ρ' : PinDensity (Space d)} {D : Dist (Space d) → LSCMetric (Space d)} {g : I → Nrm.Test d}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} {Z : Ω → I → ℝ} {R : Ω → Dist (Space d)}

theorem repin_comb (hg : ∀ i, ∫ x, ρ'.toFun x * g i x = 0) (r : Dist (Space d)) (t : I → ℝ) : Lfp.repin ρ' (addF r (comb g t)) = addF (Lfp.repin ρ' r) (comb g t) := by
  have h1 : (addF r (comb g t)) ρ'.toFun = r ρ'.toFun := by rw [comb_pair]; simp [hg]
  rw [Lfp.repin, h1, Lfp.repin, Lfp.addF_right_comm]

/-- the frame for a pin which does not see the test functions -/
theorem Coef.repin [IsProbabilityMeasure P] (H : Coef P h g Z R) (hg : ∀ i, ∫ x, ρ'.toFun x * g i x = 0) : Coef P (fun ω => Lfp.repin ρ' (h ω)) g Z fun ω => Lfp.repin ρ' (R ω) := by
  have := H.isProb
  have hr := Lfp.measurable_repin ρ'
  refine ⟨(Pin.isPinnedField_repin ρ' H.field).field, hr.comp H.rest, H.coef, ?_, H.eq.mono fun ω h1 => by rw [h1, repin_comb hg]⟩
  have hm : Measurable fun p : Dist (Space d) × (I → ℝ) => (Lfp.repin ρ' p.1, p.2) := (hr.comp measurable_fst).prodMk measurable_snd
  have h1 := congrArg (Measure.map fun p : Dist (Space d) × (I → ℝ) => (Lfp.repin ρ' p.1, p.2)) H.law
  rw [Measure.map_map hm (H.rest.prodMk H.coef)] at h1
  refine h1.trans ?_
  have h2 := Measure.map_prod_map (P.map R) (Γ I) (f := Lfp.repin ρ') (g := id) hr measurable_id
  rw [Measure.map_id, Measure.map_map hr H.rest] at h2
  exact h2.symm

/-- pins which vanish on a given ball -/
theorem exists_pin_off (hd : 0 < d) (r : ℝ) : ∃ ρ' : PinDensity (Space d), ∀ x : Space d, ‖x‖ ≤ r → ρ'.toFun x = 0 := by
  let c : Space d := EuclideanSpace.single ⟨0, hd⟩ (|r| + 2)
  have hc : ‖c‖ = |r| + 2 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  let φ : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨⟨⟨φ.normed volume, φ.contDiff_normed, φ.hasCompactSupport_normed, fun _ _ => mem_univ _⟩, fun x => φ.nonneg_normed x, φ.integral_normed⟩, fun x hx => ?_⟩
  change φ.normed volume x = 0
  have h1 : 1 ≤ dist x c := by
    have h2 := norm_sub_norm_le c x
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    linarith [le_abs_self r]
  rw [ContDiffBump.normed_def, φ.zero_of_le_dist h1, zero_div]

/-- the frame for the noise and a pin which vanishes on the supports -/
theorem coef_pinned [NeZero d] {K : NoiseKernel d} (S : Setup K P) (Q : Par K) (J : Finset (Idx d)) (hJ : ∀ i ∈ J, 3 / 2 * Q.A * side i.1 ≤ 1) (hρ : ∀ i ∈ J, ∀ x ∈ cbox (ctr i.1) (Q.C * side i.1), ρ'.toFun x = 0) :
    Coef P (pinned S ρ') (fun i : J => Q.g i) (fun ω (i : J) => S.W (Q.e i) ω) fun ω => Lfp.repin ρ' (rst S (fun i : J => Q.e i) (fun i : J => Q.g i) ω) := by
  have := S.whiteNoise.isProbabilityMeasure
  refine (coef_field S Q J hJ).repin fun i => integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ cbox (ctr i.1.1) (Q.C * side i.1.1)
  · change ρ'.toFun x * _ = 0
    rw [hρ i i.2 x hx, zero_mul]
  · change _ * Q.g i x = 0
    rw [Q.g_eq_zero _ hx, mul_zero]

/-- the two normalizations of the background give metrics which differ by one factor, for all shifts at once -/
theorem nrm_pinned [NeZero d] {K : NoiseKernel d} (S : Setup K P) (ω : Ω) (f : Nrm.Test d) (x : Space d × Space d) :
    nrm ξ ρ D (addF (pinned S ρ' ω) f) x = ENNReal.ofReal (Real.exp (ξ * -(field S ω ρ'.toFun))) * nrm ξ ρ D (addF (field S ω) f) x := by
  change nrm ξ ρ D (addF (addF (field S ω) fun _ => -(field S ω ρ'.toFun)) f) x = _
  rw [Lfp.addF_right_comm, nrm_addC]

/-- one label -/
theorem coef_one [NeZero d] {K : NoiseKernel d} (S : Setup K P) (Q : Par K) (i : Idx d) (hi : 3 / 2 * Q.A * side i.1 ≤ 1) :
    Coef P (field S) (fun _ : Unit => Q.g i) (fun ω _ => S.W (Q.e i) ω) (rst S (fun _ : Unit => Q.e i) fun _ => Q.g i) :=
  coef_of_boxed S (e := fun _ : Unit => Q.e i) ⟨fun _ => Q.orthonormal_e.1 i, fun a b h => absurd (Subsingleton.elim a b) h⟩ (fun _ => Q.isBoxed_e i) fun _ => Q.bump_Ici_one _ (side_pos _) _ hi 0

/-- **Fubini on the fibre**: what holds for almost every rest and Lebesgue-almost every coefficient vector holds almost surely. -/
theorem Coef.of_ae_ae [IsProbabilityMeasure P] (H : Coef P h g Z R) {s : Set (Dist (Space d) × (I → ℝ))} (hs : NullMeasurableSet s ((P.map R).prod volume)) (h1 : ∀ᵐ r ∂P.map R, ∀ᵐ a : I → ℝ, (r, a) ∈ s) :
    ∀ᵐ ω ∂P, (R ω, Z ω) ∈ s := by
  have := H.isProb
  refine ae_of_ae_map (H.rest.prodMk H.coef).aemeasurable ?_
  rw [H.law]
  exact ((Measure.AbsolutelyContinuous.refl (P.map R)).prod Γ_ac_volume).ae_le (ae_prod_of_forall hs h1)

/-- the exponents of the clipped weights are increasing in the fresh variables (so the weights are, for `ξ ≥ 0`) -/
theorem weight_mono {b T : ℝ} (hb : 0 ≤ b) (hg : ∀ i x, 0 ≤ g i x) (z₀ : I → ℝ) {z z' : I → ℝ} (hz : z ≤ z') (x : Space d) : comb g (sft b z₀ (clip T z)) x ≤ comb g (sft b z₀ (clip T z')) x := by
  rw [comb_apply, comb_apply]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hg i x)
  have h1 : clip T z i ≤ clip T z' i := max_le_max le_rfl (min_le_min (hz i) le_rfl)
  have := mul_le_mul_of_nonneg_left h1 hb
  simp only [sft]; linarith

end StrongConfluence.Res
