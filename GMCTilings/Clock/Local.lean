import GMCTilings.Clock.Markov
import GMCTilings.GMC.Vague
import GMCTilings.GMC.Limit
import GMCTilings.Cone.Spherical

/-!
# The local form of the clock, invariance under continuous functions (block E)

`dblClock β g δ ε z q = ∫ f(y) D_δ[g](y) dy`, with `f = pathKernel ε z q`: the double mollification of the clock. `localClock` is its upper limit as `δ → 0`, and it is the clock
approximation of `μ` as soon as the GMC of `g` exists (`localClock_of_isGMCLimit`). This functional is defined for **every** distribution, it is jointly measurable in the
distribution and the path (`measurable_localClock`), and it changes by at most bounded factors when a function continuous near the path is added (`localClock_add_le`). So the event
`ZeroEvent β z q = {liminf_k L_k = 0}` is invariant (`mem_zeroEvent_add_iff`). This is what lets the positivity of the clock pass between the log-correlated field, its spherical part and the
cone (`mem_zeroEvent_sphericalPart_iff`), in place of T4 Lemma 5.E(ii): the spherical part may have no GMC at `0`, and no such object is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- `∫ f(y) D_δ[g](y) dy`, with `f(y) = ∫_0^q ρ_ε(z_u - y) du`. -/
noncomputable def dblClock (β : ℝ) (g : DistRd d) (δ ε : ℝ) (z : BrownianPath d) (q : ℝ≥0) : ℝ :=
  gmcInt β g δ (pathKernel ε z q)

/-- The scales `1/(j+1)`. -/
noncomputable def invScale (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹

theorem invScale_pos (j : ℕ) : 0 < invScale j := by unfold invScale; positivity

theorem tendsto_invScale : Tendsto invScale atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall invScale_pos⟩
  show Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- `L(g, ε) = limsup_{δ → 0} ∫ f D_δ[g]`. -/
noncomputable def localClock (β : ℝ) (g : DistRd d) (ε : ℝ) (z : BrownianPath d) (q : ℝ≥0) : ℝ≥0∞ :=
  limsup (fun j : ℕ => ENNReal.ofReal (dblClock β g (invScale j) ε z q)) atTop

/-- `{g : liminf_k L(g, 2^{-k}) = 0}`. -/
def ZeroEvent (β : ℝ) (z : BrownianPath d) (q : ℝ≥0) : Set (DistRd d) :=
  {g | liminf (fun k : ℕ => localClock β g ((1 / 2) ^ k) z q) atTop = 0}

/-- **The clock through the local functional**, when the GMC exists. -/
theorem localClock_of_isGMCLimit {β : ℝ} {g : DistRd d} {μ : Measure (Euc d)} (hμ : IsGMCLimit β g μ) {ε : ℝ} (hε : 0 < ε)
    (z : BrownianPath d) (q : ℝ≥0) : localClock β g ε z q = ENNReal.ofReal (clockApprox μ ε z q) := by
  have := hμ.1
  rw [clockApprox_eq_integral_pathKernel μ hε]
  have h1 := (hμ.isGMCLimitOn univ).tendsto _ (continuous_pathKernel hε z q) (hasCompactSupport_pathKernel hε z q) (subset_univ _)
  have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal (dblClock β g (invScale j) ε z q)) atTop (𝓝 (ENNReal.ofReal (∫ y, pathKernel ε z q y ∂μ))) :=
    ENNReal.tendsto_ofReal (h1.comp tendsto_invScale)
  exact h2.limsup_eq

theorem liminf_eq_zero_of_le_const_mul {a b : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∀ᶠ k in atTop, a k ≤ C * b k)
    (hb : liminf b atTop = 0) : liminf a atTop = 0 := by
  refine le_antisymm ?_ zero_le
  calc liminf a atTop ≤ liminf (fun k => C * b k) atTop := liminf_le_liminf h
    _ = C * liminf b atTop := ENNReal.liminf_const_mul_of_ne_top hC
    _ = 0 := by rw [hb, mul_zero]

/-! ### Comparison under the addition of a function -/

section Add

variable {β : ℝ} {U : Set (Euc d)} {G : Euc d → ℝ}

/-- `f ≥ 0` carried by a compact set where `G^{(δ)}` is bounded by `L`: the integrals compare. -/
theorem gmcInt_add_distOfFun_le (g : DistRd d) (hG : LocallyIntegrable G) {δ : ℝ} (hδ : 0 < δ) {f : Euc d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) {K : Set (Euc d)} (hfK : ∀ x, x ∉ K → f x = 0) {L : ℝ}
    (hL : ∀ x ∈ K, |mollFun G δ x| ≤ L) :
    gmcInt β (g + distOfFun G) δ f ≤ Real.exp (|β| * L) * gmcInt β g δ f := by
  unfold gmcInt
  rw [← integral_const_mul]
  refine integral_mono (integrable_mul_gmcDens β _ hδ hf hfc) ((integrable_mul_gmcDens β g hδ hf hfc).const_mul _) fun x => ?_
  simp only
  rw [gmcDens_add_distOfFun β g hG δ x]
  by_cases hx : x ∈ K
  · have h1 : β * mollFun G δ x ≤ |β| * L :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hL x hx) (abs_nonneg _))
    have h2 := Real.exp_le_exp.2 h1
    have hD := (gmcDens_pos β g hδ x).le
    calc f x * (gmcDens β g δ x * Real.exp (β * mollFun G δ x))
        ≤ f x * (gmcDens β g δ x * Real.exp (|β| * L)) := by gcongr; exact hf0 x
      _ = _ := by ring
  · rw [hfK x hx]
    simp

/-- **Comparison of the local clocks**, when `G` is continuous near the path. -/
theorem localClock_add_le (hU : IsOpen U) (g : DistRd d) (hG : LocallyIntegrable G) (hGc : ContinuousOn G U) {z : BrownianPath d} {q : ℝ≥0}
    (hq : z '' Set.Iic q ⊆ U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      localClock β (g + distOfFun G) ε z q ≤ C * localClock β g ε z q := by
  obtain ⟨ε₀, hε₀, hsub⟩ := (isCompact_image_Iic z q).exists_cthickening_subset_open hU hq
  set K := cthickening ε₀ (z '' Set.Iic q) with hK
  have hKc : IsCompact K := (isCompact_image_Iic z q).cthickening
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hGc.mono hsub)
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_abs_mollFun_sub_le hU hKc hsub hG hGc one_pos
  set L := max M 0 + 1 with hL
  have hbound : ∀ δ, 0 < δ → δ < δ₀ → ∀ x ∈ K, |mollFun G δ x| ≤ L := by
    intro δ h1 h2 x hx
    have h3 := hδ δ h1 h2 x hx
    have h4 : |G x| ≤ max M 0 := (hM x hx).trans (le_max_left _ _)
    have h5 := abs_sub_abs_le_abs_sub (mollFun G δ x) (G x)
    rw [hL]
    linarith
  refine ⟨ENNReal.ofReal (Real.exp (|β| * L)), ENNReal.ofReal_ne_top, ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  unfold localClock
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine limsup_le_limsup ?_
  have hsmall : ∀ᶠ j : ℕ in atTop, invScale j < δ₀ := by
    have : Tendsto invScale atTop (𝓝 0) := tendsto_invScale.mono_right nhdsWithin_le_nhds
    exact this.eventually_lt_const hδ₀
  filter_upwards [hsmall] with j hj
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  refine gmcInt_add_distOfFun_le g hG (invScale_pos j) (continuous_pathKernel hε z q) (hasCompactSupport_pathKernel hε z q)
    (pathKernel_nonneg hε z q) (K := K) (fun x hx => pathKernel_eq_zero hε z q ?_) (hbound _ (invScale_pos j) hj)
  exact fun hmem => hx (cthickening_mono hεε₀ _ hmem)

theorem distOfFun_neg' {G : Euc d → ℝ} (hG : LocallyIntegrable G) : distOfFun (fun x => -G x) = -distOfFun G := distOfFun_neg hG

/-- **The invariance of the zero event**, for paths staying where `G` is continuous on `[0, q]`. -/
theorem mem_zeroEvent_add_iff (hU : IsOpen U) (g : DistRd d) (hG : LocallyIntegrable G) (hGc : ContinuousOn G U) {z : BrownianPath d} {q : ℝ≥0}
    (hq : z '' Set.Iic q ⊆ U) : g + distOfFun G ∈ ZeroEvent β z q ↔ g ∈ ZeroEvent β z q := by
  have key : ∀ (g' : DistRd d) {G' : Euc d → ℝ}, LocallyIntegrable G' → ContinuousOn G' U → g' ∈ ZeroEvent β z q → g' + distOfFun G' ∈ ZeroEvent β z q := by
    intro g' G' hG' hG'c hg'
    obtain ⟨C, hC, ε₀, hε₀, hle⟩ := localClock_add_le (β := β) hU g' hG' hG'c hq
    refine liminf_eq_zero_of_le_const_mul hC ?_ hg'
    have hscale : ∀ᶠ k : ℕ in atTop, ((1 / 2 : ℝ)) ^ k ≤ ε₀ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const hε₀).mono fun k hk => hk.le
    filter_upwards [hscale] with k hk
    exact hle _ (by positivity) hk
  refine ⟨fun h => ?_, key g hG hGc⟩
  have := key _ (G' := fun x => -G x) hG.neg hGc.neg h
  rwa [distOfFun_neg' hG, add_neg_cancel_right] at this

end Add

/-! ### The field and its spherical part -/

/-- **`f` and its spherical part** have the same zero events, for a path staying off `0` on `[0, q]` and `f` with continuous radial profile. -/
theorem mem_zeroEvent_sphericalPart_iff {β : ℝ} {f : DistRd d} (hc : Continuous (radialProfile f)) {z : BrownianPath d} {q : ℝ≥0}
    (hq : z '' Set.Iic q ⊆ {0}ᶜ) : f ∈ ZeroEvent β z q ↔ sphericalPart f ∈ ZeroEvent β z q := by
  set G : Euc d → ℝ := fun x => sphereAvg f ‖x‖ 0 with hGdef
  have hGc : ContinuousOn G {0}ᶜ := by
    refine (Cone.continuousOn_sphereAvg_radius hc).comp continuous_norm.continuousOn fun x hx => ?_
    exact norm_pos_iff.2 hx
  have hsum : sphericalPart f + distOfFun G = f := by
    have : distOfFun G = radialPart f := rfl
    rw [this, sphericalPart, sub_add_cancel]
  by_cases hG : LocallyIntegrable G
  · have := mem_zeroEvent_add_iff (β := β) isOpen_compl_singleton (sphericalPart f) hG hGc hq
    rw [hsum] at this
    exact this
  · have hzero : distOfFun G = 0 := by
      unfold distOfFun
      refine Distribution.ofFun_eq_zero fun hon => hG ?_
      have huniv : ((⊤ : TopologicalSpace.Opens (Euc d)) : Set (Euc d)) = univ := rfl
      rwa [huniv, locallyIntegrableOn_univ] at hon
    rw [hzero, add_zero] at hsum
    rw [hsum]

/-- Under the field, the invariance under continuous functions. -/
theorem addFun_mem_zeroEvent_iff {β : ℝ} (F : C(Rd d, ℝ)) (g : DistRd d) (z : BrownianPath d) (q : ℝ≥0) :
    addFun g F ∈ ZeroEvent β z q ↔ g ∈ ZeroEvent β z q := by
  have hF : LocallyIntegrable (F : Euc d → ℝ) := F.continuous.locallyIntegrable
  have h := mem_zeroEvent_add_iff (β := β) (U := univ) isOpen_univ g hF F.continuous.continuousOn (z := z) (q := q) (subset_univ _)
  exact h

/-! ### Measurability -/

section Measurable

theorem measurable_gmcDens_uncurry (β : ℝ) {δ : ℝ} (hδ : 0 < δ) : Measurable fun p : DistRd d × Rd d => gmcDens β p.1 δ p.2 := by
  unfold gmcDens
  have h1 := (measurable_mollField_uncurry (d := d) hδ).const_mul β
  exact measurable_const.mul h1.exp

theorem measurable_pathKernel_uncurry {ε : ℝ} (hε : 0 < ε) (q : ℝ≥0) :
    Measurable fun p : BrownianPath d × Euc d => pathKernel ε p.1 q p.2 := by
  have hm : ∀ y : Euc d, Measurable fun z : BrownianPath d => pathKernel ε z q y := fun y => by
    have hc : Continuous fun x : Euc d => (mollTest ε x y : ℝ) := by
      have e : (fun x : Euc d => (mollTest ε x y : ℝ)) = fun x => (ε ^ d)⁻¹ * rhoM d (ε⁻¹ • (y - x)) :=
        funext fun x => mollTest_apply_eq hε x y
      rw [e]
      exact continuous_const.mul (continuous_rhoM.comp ((continuous_const.sub continuous_id).const_smul ε⁻¹))
    exact measurable_timeIntegral_path hc q
  have := measurable_uncurry_of_continuous_of_measurable (u := fun (y : Euc d) (z : BrownianPath d) => pathKernel ε z q y)
    (fun z => continuous_pathKernel hε z q) hm
  exact this.comp measurable_swap

/-- **Joint measurability of the double-mollified clock.** -/
theorem measurable_dblClock (β : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (q : ℝ≥0) :
    Measurable fun p : DistRd d × BrownianPath d => dblClock β p.1 δ ε p.2 q := by
  unfold dblClock gmcInt
  have h1 : Measurable fun p : (DistRd d × BrownianPath d) × Euc d => pathKernel ε p.1.2 q p.2 * gmcDens β p.1.1 δ p.2 := by
    have h2 : Measurable fun p : (DistRd d × BrownianPath d) × Euc d => pathKernel ε p.1.2 q p.2 :=
      (measurable_pathKernel_uncurry (d := d) hε q).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h3 : Measurable fun p : (DistRd d × BrownianPath d) × Euc d => gmcDens β p.1.1 δ p.2 :=
      (measurable_gmcDens_uncurry (d := d) β hδ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact h2.mul h3
  exact h1.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_localClock (β : ℝ) {ε : ℝ} (hε : 0 < ε) (q : ℝ≥0) :
    Measurable fun p : DistRd d × BrownianPath d => localClock β p.1 ε p.2 q :=
  Measurable.limsup fun j => (measurable_dblClock β (invScale_pos j) hε q).ennreal_ofReal

theorem measurableSet_zeroEvent (β : ℝ) (q : ℝ≥0) : MeasurableSet {p : DistRd d × BrownianPath d | p.1 ∈ ZeroEvent β p.2 q} := by
  have : Measurable fun p : DistRd d × BrownianPath d => liminf (fun k : ℕ => localClock β p.1 ((1 / 2) ^ k) p.2 q) atTop :=
    Measurable.liminf fun k => measurable_localClock β (dyadic_pos k) q
  exact this (measurableSet_singleton 0)

theorem measurableSet_zeroEvent_path (β : ℝ) (z : BrownianPath d) (q : ℝ≥0) : MeasurableSet (ZeroEvent β z q) :=
  (measurable_id.prodMk measurable_const) (measurableSet_zeroEvent β q)

end Measurable

end GMCTilings
