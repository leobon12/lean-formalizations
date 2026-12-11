import GMCTilings.GMC.ConeInputs
import GMCTilings.GMC.InsertOpen

/-!
# T1 Proposition 1.I, T3 Lemmas 4.C(b,c), 4.K(a,c) and Corollary 4.L

* `gmc_rescale`, `IsNormalizedLGF.map_rescale`, `gmc_recentre`: Proposition 1.I(a), Lemma 4.K(a).
* `IsCovField.lintegral_gmc_eq`, `IsCovField.lintegral_gmc_mul_eq`, and their test function forms: Lemma 4.C(b), (c).
* `ae_gmc_singleton_cone`, `ae_cone_measures`: Proposition 1.I(d), Corollary 4.L.
* `isGMCLimitOn_sphericalPart`, `ae_isGMCLimitOn_sphericalPart_cone`: Proposition 1.I(d), second sentence, Lemma 4.K(c).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings

open HigherDimLQGMetric Cone
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- (D1) with `Q = 0`, as an identity of measures. -/
theorem gmc_rescale {β : ℝ} (z : Rd d) {r : ℝ} (hr : 0 < r) (c : ℝ) {f : DistRd d} (hf : ∃ μ, IsGMCLimit β f μ) :
    gmc β (addConst (affineComp r z f) c) =
      ENNReal.ofReal (Real.exp (β * c) * r ^ (-(β ^ 2 / 2) - d)) • (gmc β f).map (fun x => r⁻¹ • (x - z)) := by
  have h := isGMCLimit_coneMove (β := β) (Q := 0) z hr c f hf
  have e : GMCTilings.coneMove 0 z r c f = addConst (affineComp r z f) c := by
    simp only [GMCTilings.coneMove, zero_mul, zero_add]
  have e2 : β * 0 - β ^ 2 / 2 - (d : ℝ) = -(β ^ 2 / 2) - d := by ring
  rw [e, e2] at h
  exact gmc_eq_of_isGMCLimit h

/-- **Proposition 1.I(a), Lemma 4.K(a), the formula.** `μ_{H^{z,r},β} = e^{-β H_r(z)} r^{-d-β²/2} (T_{z,r}^{-1})_# μ_{H,β}`. -/
theorem gmc_recentre {β : ℝ} (z : Rd d) {r : ℝ} (hr : 0 < r) {f : DistRd d} (hf : ∃ μ, IsGMCLimit β f μ) :
    gmc β (addConst (affineComp r z f) (-sphereAvg f r z)) =
      ENNReal.ofReal (Real.exp (β * -sphereAvg f r z) * r ^ (-(β ^ 2 / 2) - d)) • (gmc β f).map (fun x => r⁻¹ • (x - z)) :=
  gmc_rescale z hr _ hf

/-! ### Lemma 4.C(b), (c) -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **Lemma 4.C(b)** on a bounded open set: `E μ(U) = ∫_U q_β`. -/
theorem IsCovField.lintegral_gmc_eq (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {U : Set (Rd d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) : ∫⁻ ω, gmc β (h ω) U ∂P = ∫⁻ z in U, ENNReal.ofReal (qK β z) := by
  have := hh.isProb
  have := hh.lintegral_bc_gmc_open hd hβ (J := Empty) Empty.elim (BoundedContinuousFunction.const _ 1) hU hUb
  simpa using this

/-- **Lemma 4.C(c)** on bounded open sets: `E[μ(U₁) μ(U₂)] = ∬ q_β(v) q_β(w) e^{β² C(v,w)}`. -/
theorem IsCovField.lintegral_gmc_mul_eq (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {U₁ U₂ : Set (Rd d)} (hU₁ : IsOpen U₁)
    (hU₁b : Bornology.IsBounded U₁) (hU₂ : IsOpen U₂) (hU₂b : Bornology.IsBounded U₂) :
    ∫⁻ ω, gmc β (h ω) U₁ * gmc β (h ω) U₂ ∂P = ∫⁻ p in U₁ ×ˢ U₂, ENNReal.ofReal (q2K β p.1 p.2) := by
  have := hh.isProb
  have := hh.lintegral_bc_gmc_mul_open hd hβ (J := Empty) Empty.elim (BoundedContinuousFunction.const _ 1) hU₁ hU₁b hU₂ hU₂b
  simpa using this

/-- **Lemma 4.C(b)**, at a nonnegative test function. -/
theorem IsCovField.lintegral_ofReal_integral_gmc_eq (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {ψ : Rd d → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, ψ x ∂gmc β (h ω)) ∂P = ∫⁻ z, ENNReal.ofReal (ψ z * qK β z) := by
  have := hh.isProb
  have := hh.lintegral_bc_gmc hd hβ (J := Empty) Empty.elim (BoundedContinuousFunction.const _ 1) hψ hψc hψ0
  simpa using this

/-- **Lemma 4.C(c)**, at nonnegative test functions. -/
theorem IsCovField.lintegral_ofReal_integral_gmc_mul_eq (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {ψ₁ ψ₂ : Rd d → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₁c : HasCompactSupport ψ₁) (hψ₁0 : ∀ x, 0 ≤ ψ₁ x) (hψ₂ : Continuous ψ₂) (hψ₂c : HasCompactSupport ψ₂)
    (hψ₂0 : ∀ x, 0 ≤ ψ₂ x) :
    ∫⁻ ω, ENNReal.ofReal ((∫ x, ψ₁ x ∂gmc β (h ω)) * ∫ x, ψ₂ x ∂gmc β (h ω)) ∂P =
      ∫⁻ p : Rd d × Rd d, ENNReal.ofReal (ψ₁ p.1 * ψ₂ p.2 * q2K β p.1 p.2) := by
  have := hh.isProb
  have := hh.lintegral_bc_gmc_mul hd hβ (J := Empty) Empty.elim (BoundedContinuousFunction.const _ 1) hψ₁ hψ₁c hψ₁0 hψ₂ hψ₂c hψ₂0
  simpa using this

end Moments

/-! ### No atom at the root -/

/-- The fields with a GMC limit and no atom at `0`. -/
def gmcAtomFree (β : ℝ) : Set (DistRd d) := {f | (∃ μ, IsGMCLimit β f μ) ∧ gmc β f {0} = 0}

theorem measurableSet_gmcAtomFree (β : ℝ) : MeasurableSet (gmcAtomFree (d := d) β) := by
  have e : gmcAtomFree (d := d) β = {f : DistRd d | ∃ μ, IsGMCLimit β f μ} ∩ (fun f : DistRd d => gmc β f {0}) ⁻¹' {0} := by
    ext f
    simp [gmcAtomFree]
  rw [e]
  have hm : Measurable fun f : DistRd d => gmc β f ({0} : Set (Rd d)) :=
    (Measure.measurable_coe (measurableSet_singleton _)).comp (measurable_gmc β)
  exact (measurableSet_gmcExists β).inter (hm (measurableSet_singleton _))

theorem gmcAtomFree_invariant (β : ℝ) {f : DistRd d} (hf : f ∈ gmcAtomFree (d := d) β) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    addConst (affineComp s 0 f) c ∈ gmcAtomFree (d := d) β := by
  have e1 : addConst (affineComp s 0 f) c = GMCTilings.coneMove 0 0 s c f := by
    simp only [GMCTilings.coneMove, zero_mul, zero_add]
  have hlim := isGMCLimit_coneMove (β := β) (Q := 0) (0 : Rd d) hs c f hf.1
  refine ⟨e1 ▸ ⟨_, hlim⟩, ?_⟩
  rw [e1, gmc_eq_of_isGMCLimit hlim, Measure.smul_apply, smul_eq_mul]
  have hg : Measurable fun x : Rd d => s⁻¹ • (x - (0 : Rd d)) := by fun_prop
  rw [Measure.map_apply hg (measurableSet_singleton _)]
  have hpre : (fun x : Rd d => s⁻¹ • (x - (0 : Rd d))) ⁻¹' {0} = {0} := by
    ext x
    simp [hs.ne']
  rw [hpre, hf.2, mul_zero]

/-- **Proposition 1.I(d), Corollary 4.L.** `μ_{h,β}({0}) = 0` on the cone. -/
theorem ae_gmc_singleton_cone {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {β : ℝ} (hβ0 : 0 ≤ β * alpha d γ) (hβ1 : β ^ 2 + β * alpha d γ < 1) (hβ2 : β ^ 2 < 1) :
    ∀ᵐ ω ∂P, h ω ∈ gmcAtomFree (d := d) β := by
  have hd := hγ.three_le
  have hd2 : 2 ≤ d := by omega
  have hn : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec d hd2).2.1
  have hC := IsNormalizedLGF.isCovField hd2 hn
  refine ae_mem_of_invariant hd hγ.kappa_pos H (measurableSet_gmcAtomFree β) ?_ ?_
  · intro f hf t _ c
    exact gmcAtomFree_invariant β hf (Real.exp_pos _) c
  · filter_upwards [hC.ae_gmc_insW hd hβ0 hβ1 hβ2 (0 : Rd d)] with f hf
    exact ⟨⟨_, hf.2.1⟩, hf.2.2.2.1⟩

/-- **Corollary 4.L, Proposition 1.I(d).** On the cone, almost surely, the limits for `β ∈ {γ, α}` exist and have no atom at the root. -/
theorem ae_cone_measures {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, IsGMCLimit γ (h ω) (gmc γ (h ω)) ∧ IsGMCLimit (alpha d γ) (h ω) (gmc (alpha d γ) (h ω)) ∧
      gmc γ (h ω) {0} = 0 ∧ gmc (alpha d γ) (h ω) {0} = 0 := by
  have h0 := hγ.pos
  have ha := hγ.alpha_pos
  have hl := hγ.alpha_lt_gamma
  have h2 := hγ.gamma_sq_lt_sixteenth
  have e1 : γ * alpha d γ ≤ γ ^ 2 := by nlinarith
  have e2 : alpha d γ * alpha d γ ≤ γ ^ 2 := by nlinarith
  have e3 : alpha d γ ^ 2 ≤ γ ^ 2 := by nlinarith
  filter_upwards [ae_gmc_singleton_cone hγ H (β := γ) (by positivity) (by linarith) (by linarith),
    ae_gmc_singleton_cone hγ H (β := alpha d γ) (by positivity) (by linarith) (by linarith)] with ω h1 h2
  exact ⟨gmc_isGMCLimit h1.1, gmc_isGMCLimit h2.1, h1.2, h2.2⟩

/-! ### The spherical part -/

/-- **Proposition 1.I(d), second sentence; Lemma 4.K(c).** By (D2): on an open set off the root, the limit of the spherical part exists, and the measure of
the field is `e^{β R[S]}` times it. -/
theorem isGMCLimitOn_sphericalPart (hd : 1 ≤ d) (α β : ℝ) {f : DistRd d} (hc : Continuous (radialProfile f)) (hS : IsSublinear (conePath α f))
    {U : Set (Rd d)} (hU : IsOpen U) (h0 : (0 : Rd d) ∉ U) {μ : Measure (Rd d)} (hμ : IsGMCLimitOn β f U μ) :
    IsGMCLimitOn β (sphericalPart f) U
        (μ.withDensity fun x => ENNReal.ofReal (Real.exp (β * -radialValue α (conePath α f) ‖x‖))) ∧
      μ = (μ.withDensity fun x => ENNReal.ofReal (Real.exp (β * -radialValue α (conePath α f) ‖x‖))).withDensity
        fun x => ENNReal.ofReal (Real.exp (β * radialValue α (conePath α f) ‖x‖)) := by
  set S := conePath α f with hSdef
  have hRl := locallyIntegrable_radialFun (d := d) hd α hS
  have hRm : Measurable fun x : Rd d => radialValue α S ‖x‖ := (measurable_radialFun_uncurry α).comp (measurable_const.prodMk measurable_id)
  have hRc : ContinuousOn (fun x : Rd d => radialValue α S ‖x‖) U :=
    (continuousOn_radialValue α S).comp continuous_norm.continuousOn fun x hx => norm_pos_iff.2 (ne_of_mem_of_not_mem hx h0)
  have e : f = radialDist α S + sphericalPart f := eq_radialDist_add_sphericalPart hd hc
  have e2 : sphericalPart f = f + distOfFun (fun x : Rd d => -radialValue α S ‖x‖) := by
    rw [distOfFun_neg hRl]
    have e3 : distOfFun (fun x : Rd d => radialValue α S ‖x‖) = radialDist α S := rfl
    rw [e3, ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm]
    exact e.symm
  refine ⟨?_, ?_⟩
  · rw [e2]
    exact hμ.addFun hU (f := fun x : Rd d => -radialValue α S ‖x‖) hRm.neg hRl.neg hRc.neg
  · have hm1 : Measurable fun x : Rd d => ENNReal.ofReal (Real.exp (β * -radialValue α S ‖x‖)) := by fun_prop
    have hm2 : Measurable fun x : Rd d => ENNReal.ofReal (Real.exp (β * radialValue α S ‖x‖)) := by fun_prop
    rw [← withDensity_mul _ hm1 hm2]
    have e3 : ((fun x : Rd d => ENNReal.ofReal (Real.exp (β * -radialValue α S ‖x‖))) *
        fun x : Rd d => ENNReal.ofReal (Real.exp (β * radialValue α S ‖x‖))) = 1 := by
      funext x
      simp only [Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    rw [e3, withDensity_one]

/-- **Proposition 1.I(d), second sentence**, on the cone. -/
theorem ae_isGMCLimitOn_sphericalPart_cone {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {h : Ω → DistRd d} (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {β : ℝ} (hlim : ∀ᵐ ω ∂P, IsGMCLimit β (h ω) (gmc β (h ω))) :
    ∀ᵐ ω ∂P, IsGMCLimitOn β (sphericalPart (h ω)) {0}ᶜ
        ((gmc β (h ω)).withDensity fun x => ENNReal.ofReal (Real.exp (β * -radialValue (alpha d γ) (conePath (alpha d γ) (h ω)) ‖x‖))) ∧
      gmc β (h ω) = ((gmc β (h ω)).withDensity fun x =>
        ENNReal.ofReal (Real.exp (β * -radialValue (alpha d γ) (conePath (alpha d γ) (h ω)) ‖x‖))).withDensity
          fun x => ENNReal.ofReal (Real.exp (β * radialValue (alpha d γ) (conePath (alpha d γ) (h ω)) ‖x‖)) := by
  have hd := hγ.three_le
  have hd1 : 1 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw (d := d) hd
  have hsub : ∀ᵐ ω ∂P, IsSublinear (conePath (alpha d γ) (h ω)) := by
    have h0 := hA.ae_sublinear_coneRadialLaw hγ.kappa_pos
    rw [← H.radial_law] at h0
    exact ae_of_ae_map (IsAlphaQuantumCone.aemeasurable_conePath H) h0
  filter_upwards [hlim, hsub, H.continuous_radial] with ω h1 h2 h3
  exact isGMCLimitOn_sphericalPart hd1 _ β h3 h2 (isOpen_compl_singleton) (by simp) (h1.isGMCLimitOn _)

/-- **Lemma 4.K(c)**, for the field `H`: `α = 0` in `isGMCLimitOn_sphericalPart`. -/
theorem ae_isGMCLimitOn_sphericalPart_lgf (hd : 3 ≤ d) {β : ℝ} (hβ : β ^ 2 + 2 < d) :
    ∀ᵐ f ∂normLGFLaw d, IsGMCLimitOn β (sphericalPart f) {0}ᶜ
        ((gmc β f).withDensity fun x => ENNReal.ofReal (Real.exp (β * -radialValue 0 (conePath 0 f) ‖x‖))) ∧
      gmc β f = ((gmc β f).withDensity fun x => ENNReal.ofReal (Real.exp (β * -radialValue 0 (conePath 0 f) ‖x‖))).withDensity
          fun x => ENNReal.ofReal (Real.exp (β * radialValue 0 (conePath 0 f) ‖x‖)) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw (d := d) hd
  have hC : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  filter_upwards [hC.ae_exists_isGMCLimit hd hβ, ae_isRegularField_normLGFLaw hd2, ae_sublinear_radialPath hd2 hA.sublinear] with f h1 h2 h3
  have e1 : conePath 0 f = radialPath f := by
    ext t
    simp [conePath]
  exact isGMCLimitOn_sphericalPart hd1 0 β h2.continuous (e1 ▸ h3) isOpen_compl_singleton (by simp) ((gmc_isGMCLimit h1).isGMCLimitOn _)

end GMCTilings
