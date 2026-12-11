import GMCTilings.Forgetting.RecordCompare
import GMCTilings.Field.ConeInput
import GMCTilings.Cone.Drawdown

/-!
# Theorem 2.4: asymptotic agreement of the radial exterior laws

With `P` the law of `S` and `P⋆` the law (2.2), `|P⋆(B) - P(B)| → 0` uniformly over `B ∈ σ(S_t : t ≤ -T)` as `T → ∞` (`tv_palmLaw_tailM`), and the tail of `P⋆` at `-∞` is trivial (`isTrivial_tailM_cone`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
open GMCTilings.Cone

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-- `S_t = -V_{-t}`, with `V = S_d(ω)`. -/
noncomputable def Sr (d : ℕ) (ω : C(ℝ, ℝ)) : C(ℝ, ℝ) := pathRev (maPath d ω)

lemma measurable_Sr (d : ℕ) : Measurable (Sr d) := measurable_pathRev.comp (measurable_maPath d)

lemma map_Sr (hd : 3 ≤ d) : twoSidedWienerLaw.map (Sr d) = lgfRadialLaw d := by
  have : twoSidedWienerLaw.map (Sr d) = (twoSidedWienerLaw.map (maPath d)).map pathRev := by
    rw [Measure.map_map measurable_pathRev (measurable_maPath d)]
    rfl
  rw [this, map_twoSidedWienerLaw_maPath hd, map_pathRev_lgfRadialLaw hd]

lemma ae_sublinear_law (hd : 3 ≤ d) : ∀ᵐ S ∂lgfRadialLaw d, IsSublinear S :=
  ((radialInput_lgfRadialLaw hd).recordLaw one_pos).sublinear

lemma ae_sublinear_Sr (hd : 3 ≤ d) : ∀ᵐ ω ∂twoSidedWienerLaw, IsSublinear (Sr d ω) := by
  have := ae_sublinear_law hd
  rw [← map_Sr hd, ae_map_iff (measurable_Sr d).aemeasurable measurableSet_isSublinear] at this
  exact this

/-- `∫ F dW = ∫∫ F(glue π y)`. -/
theorem lintegral_W2 {R : ℝ} (hR : 0 ≤ R) {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂twoSidedWienerLaw = ∫⁻ pa, ∫⁻ y, F (glue R pa y) ∂muF R ∂muP R := by
  have e : twoSidedWienerLaw = ((muP R).prod (muF R)).map fun p => glue R p.1 p.2 := by
    rw [← map_pair hR, Measure.map_map (measurable_glue R) (measurable_pair R)]
    have : (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => glue R p.1 p.2) ∘ (fun ω => (stopAt R ω, futAt R ω)) = id := by
      funext ω
      exact glue_stopAt_futAt R ω
    rw [this, Measure.map_id]
  conv_lhs => rw [e]
  rw [lintegral_map hF (measurable_glue R)]
  exact lintegral_prod (fun z : C(ℝ, ℝ) × C(ℝ, ℝ) => F (glue R z.1 z.2)) (hF.comp (measurable_glue R)).aemeasurable

lemma ae_ae_of_W2 {R : ℝ} (hR : 0 ≤ R) {p : C(ℝ, ℝ) → Prop} (hm : MeasurableSet {ω | p ω}) (h : ∀ᵐ ω ∂twoSidedWienerLaw, p ω) :
    ∀ᵐ pa ∂muP R, ∀ᵐ y ∂muF R, p (glue R pa y) := by
  have h0 : ∀ᵐ q ∂(muP R).prod (muF R), p (glue R q.1 q.2) := by
    have hm2 : MeasurableSet {q : C(ℝ, ℝ) × C(ℝ, ℝ) | p (glue R q.1 q.2)} := (measurable_glue R) hm
    rw [← map_pair hR, ae_map_iff (p := fun q => p (glue R q.1 q.2)) (measurable_pair R).aemeasurable hm2]
    filter_upwards [h] with ω hω
    simpa [glue_stopAt_futAt] using hω
  exact Measure.ae_ae_of_ae_prod h0

/-- The truncated path, as a function of the past. -/
noncomputable def SrL (d : ℕ) (R : ℝ) (pa : C(ℝ, ℝ)) : C(ℝ, ℝ) := stopLow R (pathRev (maPath d pa))

lemma stopLow_Sr_glue (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) {pa y : C(ℝ, ℝ)} (hpa : PolyGrowth pa) (hyG : PolyGrowth y) (hy : IsFlat y) :
    stopLow R (Sr d (glue R pa y)) = SrL d R pa := by
  have hω : PolyGrowth (glue R pa y) := polyGrowth_glue hpa hyG R
  have hpast : ∀ x, x ≤ R → glue R pa y x = pa x := fun x hx => by
    show pa x + y (x - R) = pa x
    rw [hy _ (by linarith), add_zero]
  ext t
  show -maPath d (glue R pa y) (-max t (-R)) = -maPath d pa (-max t (-R))
  have hv : -max t (-R) ≤ R := by linarith [le_max_right t (-R)]
  rw [maPath_apply hd hω, maPath_apply hd hpa, Sd_congr_past hR hpast hv]

/-- The bound of the mass on `(0,1]`, as a function of a path. -/
noncomputable def massB (d : ℕ) (κ : ℝ) (ω : C(ℝ, ℝ)) : ℝ≥0∞ := ENNReal.ofReal (κ + 2 * supBack (maPath d ω))

lemma measurable_massB (d : ℕ) (κ : ℝ) : Measurable (massB d κ) :=
  (measurable_const.add (measurable_const.mul (continuous_supBack.measurable.comp (measurable_maPath d)))).ennreal_ofReal

lemma lintegral_massB_lt_top (hd : 3 ≤ d) (κ : ℝ) : ∫⁻ ω, massB d κ ω ∂twoSidedWienerLaw < ⊤ := by
  have e : ∫⁻ ω, massB d κ ω ∂twoSidedWienerLaw = ∫⁻ S, ENNReal.ofReal (κ + 2 * supBack S) ∂lgfRadialLaw d := by
    have hm : Measurable fun S : C(ℝ, ℝ) => ENNReal.ofReal (κ + 2 * supBack S) :=
      (measurable_const.add (measurable_const.mul continuous_supBack.measurable)).ennreal_ofReal
    rw [← map_twoSidedWienerLaw_maPath hd, lintegral_map hm (measurable_maPath d)]
    rfl
  rw [e]
  have hle : ∀ S : C(ℝ, ℝ), ENNReal.ofReal (κ + 2 * supBack S) ≤ ENNReal.ofReal (|κ| + 1) + ENNReal.ofReal (supBack S ^ 2) := fun S => by
    rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := le_abs_self κ
    nlinarith [sq_nonneg (supBack S - 1), sq_nonneg (supBack S)]
  refine (lintegral_mono hle).trans_lt ?_
  have := (radial_lgf_prob d hd)
  rw [lintegral_add_right _ (continuous_supBack.measurable.pow_const 2).ennreal_ofReal, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, lintegral_supBack_sq_lt_top hd⟩

/-- The error of the truncation, on the Wiener space. -/
noncomputable def errR (d : ℕ) (κ R : ℝ) (ω : C(ℝ, ℝ)) : ℝ≥0∞ :=
  {ω | recordLevel κ (stopLow R (Sr d ω)) 0 ≠ recordLevel κ (Sr d ω) 0}.indicator (massB d κ) ω

lemma measurableSet_errEvent (d : ℕ) (κ R : ℝ) :
    MeasurableSet {ω : C(ℝ, ℝ) | recordLevel κ (stopLow R (Sr d ω)) 0 ≠ recordLevel κ (Sr d ω) 0} := by
  have h1 : Measurable fun ω : C(ℝ, ℝ) => recordLevel κ (stopLow R (Sr d ω)) 0 :=
    (measurable_recordLevel κ 0).comp ((measurable_stopLow R).comp (measurable_Sr d))
  have h2 : Measurable fun ω : C(ℝ, ℝ) => recordLevel κ (Sr d ω) 0 := (measurable_recordLevel κ 0).comp (measurable_Sr d)
  exact (measurableSet_eq_fun h1 h2).compl

lemma measurable_errR (d : ℕ) (κ R : ℝ) : Measurable (errR d κ R) :=
  (measurable_massB d κ).indicator (measurableSet_errEvent d κ R)

/-- The error of the truncation tends to `0`. -/
theorem tendsto_lintegral_errR (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun R : ℕ => ∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw) atTop (𝓝 0) := by
  have hlim : ∀ᵐ ω ∂twoSidedWienerLaw, Tendsto (fun R : ℕ => errR d κ R ω) atTop (𝓝 0) := by
    filter_upwards [ae_sublinear_Sr hd] with ω hω
    have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_recordLevel_stopLow hκ hω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with R hR
    have : ω ∉ {ω | recordLevel κ (stopLow (R : ℝ) (Sr d ω)) 0 ≠ recordLevel κ (Sr d ω) 0} := by
      simpa using hR
    rw [errR, indicator_of_notMem this]
  have := tendsto_lintegral_of_dominated_convergence (massB d κ) (fun R : ℕ => measurable_errR d κ R)
    (fun R : ℕ => ae_of_all _ fun ω => indicator_le_self _ _ ω) (lintegral_massB_lt_top hd κ).ne hlim
  simpa using this

/-- The comparison of `palmMass` with the truncated measure, pointwise. -/
theorem palmMass_compare {κ : ℝ} (hκ : 0 < κ) {R : ℝ} (hR : 0 ≤ R) {ω : C(ℝ, ℝ)} (hS : IsSublinear (Sr d ω))
    {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    palmMass κ (Ioc 0 1) B (Sr d ω) ≤
        recordMeasure κ (stopLow R (Sr d ω)) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d ω)) ⁻¹' B) + errR d κ R ω ∧
      recordMeasure κ (stopLow R (Sr d ω)) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d ω)) ⁻¹' B) ≤
        palmMass κ (Ioc 0 1) B (Sr d ω) + errR d κ R ω := by
  have hE : MeasurableSet ((fun t => pathShift t (Sr d ω)) ⁻¹' B) := (continuous_pathShift_time _).measurable hB
  rw [palmMass_eq hκ hS measurableSet_Ioc hB]
  by_cases h0 : recordLevel κ (stopLow R (Sr d ω)) 0 = recordLevel κ (Sr d ω) 0
  · have hrestr := recordMeasure_restrict_eq hκ hS hR h0
    have e : recordMeasure κ (stopLow R (Sr d ω)) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d ω)) ⁻¹' B) =
        recordMeasure κ (Sr d ω) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d ω)) ⁻¹' B) := by
      rw [inter_comm, ← Measure.restrict_apply hE, hrestr, Measure.restrict_apply hE]
    rw [e]
    exact ⟨le_self_add, le_self_add⟩
  · have hmem : ω ∈ {ω | recordLevel κ (stopLow R (Sr d ω)) 0 ≠ recordLevel κ (Sr d ω) 0} := h0
    have herr : errR d κ R ω = massB d κ ω := by rw [errR, indicator_of_mem hmem]
    rw [herr]
    have hb : ∀ u ∈ Icc (0 : ℝ) 1, |Sr d ω u| ≤ supBack (maPath d ω) := fun u hu => by
      show |-maPath d ω (-u)| ≤ _
      rw [abs_neg]
      exact abs_le_supBack _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hb' : ∀ u ∈ Icc (0 : ℝ) 1, |stopLow R (Sr d ω) u| ≤ supBack (maPath d ω) := fun u hu => by
      rw [stopLow_apply_of_le _ (by linarith [hu.1])]
      exact hb u hu
    constructor
    · exact ((measure_mono inter_subset_left).trans (recordMeasure_Ioc_le hκ hS hb)).trans le_add_self
    · exact ((measure_mono inter_subset_left).trans (recordMeasure_Ioc_le hκ (IsSublinear.stopLow hS R) hb')).trans le_add_self

/-! ### The comparison with `P`, given the past -/

/-- The conditional probability of the rerooted path, given the past. -/
noncomputable def aP (d : ℕ) (R t : ℝ) (B : Set C(ℝ, ℝ)) (pa : C(ℝ, ℝ)) : ℝ≥0∞ := muF R {y | pathShift t (Sr d (glue R pa y)) ∈ B}

lemma coord_pathShift_Sr (t T : ℝ) (ω : C(ℝ, ℝ)) (s : ℝ≥0) :
    pathShift t (Sr d ω) (-T - s) = -(maPath d ω (T - t + s) - maPath d ω (-t)) := by
  show -maPath d ω (-(t + (-T - s))) - -maPath d ω (-t) = _
  rw [show -(t + (-T - (s : ℝ))) = T - t + s by ring]
  ring

/-- The negated event. -/
def negSet (B : Set (ℝ≥0 → ℝ)) : Set (ℝ≥0 → ℝ) := {f | (fun s => -f s) ∈ B}

lemma measurableSet_negSet {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) : MeasurableSet (negSet B) :=
  (measurable_pi_iff.2 fun s => (measurable_pi_apply s).neg) hB

lemma aP_eq_futProb (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) {pa : C(ℝ, ℝ)} (hpa : IsStopped R pa ∧ PolyGrowth pa) {t T : ℝ} (ht : 0 ≤ t)
    (hT : R + t ≤ T) (B : Set (ℝ≥0 → ℝ)) :
    aP d R t ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) pa = futProb d R t (T - t - R) pa (negSet B) := by
  refine measure_congr ?_
  filter_upwards [ae_muF R] with y hy
  have e : (fun s : ℝ≥0 => pathShift t (Sr d (glue R pa y)) (-T - s)) = fun s => -futG d R t (T - t - R) pa y s := by
    funext s
    rw [coord_pathShift_Sr, maPath_glue_eq hd hR hpa.1 hy.1 hpa.2 hy.2 ht hT s]
  refine propext ?_
  show (fun s : ℝ≥0 => pathShift t (Sr d (glue R pa y)) (-T - s)) ∈ B ↔ _
  rw [e]
  rfl

lemma measurable_rerooted (d : ℕ) (t : ℝ) : Measurable fun ω => pathShift t (Sr d ω) :=
  (measurable_pathShift t).comp (measurable_Sr d)

/-- `P(B)` as the mixture of the conditional probabilities, for each `t`. -/
lemma law_eq_lintegral_aP (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    lgfRadialLaw d B = ∫⁻ pa, aP d R t B pa ∂muP R := by
  have e1 : lgfRadialLaw d B = twoSidedWienerLaw ((fun ω => pathShift t (Sr d ω)) ⁻¹' B) := by
    conv_lhs => rw [← map_pathShift_lgfRadialLaw (d := d) hd t, ← map_Sr hd]
    rw [Measure.map_apply (measurable_pathShift_field t) hB, Measure.map_apply (measurable_Sr d) (measurable_pathShift_field t hB)]
    rfl
  have hE : MeasurableSet ((fun ω => pathShift t (Sr d ω)) ⁻¹' B) := measurable_rerooted d t hB
  have := measure_inter_stopAt hR hE (G := univ) MeasurableSet.univ
  rw [preimage_univ, inter_univ, setLIntegral_univ] at this
  rw [e1, this]
  rfl

lemma measurable_Delta (d : ℕ) (u : ℝ) : Measurable (Delta d u) := by
  unfold Delta
  split_ifs
  · fun_prop
  · fun_prop

/-- The bound `g_{T,R}` of (2.10), as a mixture over the second past. -/
noncomputable def gHat (d : ℕ) (u R : ℝ) (pa : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ∫⁻ pa', ENNReal.ofReal (Delta d u (stateNorm d R pa + stateNorm d R pa')) ∂muP R

lemma measurable_gHat (d : ℕ) (u R : ℝ) : Measurable (gHat d u R) := by
  have : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => ENNReal.ofReal (Delta d u (stateNorm d R p.1 + stateNorm d R p.2)) :=
    ((measurable_Delta d u).comp (((measurable_stateNorm R).comp measurable_fst).add
      ((measurable_stateNorm R).comp measurable_snd))).ennreal_ofReal
  exact this.lintegral_prod_right'

lemma gHat_le_one (d : ℕ) (u R : ℝ) (pa : C(ℝ, ℝ)) : gHat d u R pa ≤ 1 := by
  unfold gHat
  calc _ ≤ ∫⁻ _, 1 ∂muP R := lintegral_mono fun pa' => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Delta_le_one _ _ _)
    _ = 1 := by simp

/-- (2.10): the conditional law of the rerooted exterior path is close to `P`, simultaneously in `t ∈ [0,1]`. -/
theorem aP_compare (hd : 3 ≤ d) {R u₀ T : ℝ} (hR : 0 ≤ R) (hu₀ : 3 ≤ u₀) (hT : u₀ = T - R - 1) {pa : C(ℝ, ℝ)}
    (hpa : IsStopped R pa ∧ PolyGrowth pa) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) :
    aP d R t ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) pa ≤ lgfRadialLaw d ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) + gHat d u₀ R pa ∧
      lgfRadialLaw d ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) ≤ aP d R t ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) pa + gHat d u₀ R pa := by
  set C := (fun (S : C(ℝ, ℝ)) (s : ℝ≥0) => S (-T - s)) ⁻¹' B with hC
  have hCm : MeasurableSet C := measurable_coordM T hB
  have hu : 3 ≤ T - t - R := by linarith [ht.2]
  have hTt : R + t ≤ T := by linarith
  have hmeasΔ : Measurable fun pa' => ENNReal.ofReal (Delta d u₀ (stateNorm d R pa + stateNorm d R pa')) :=
    ((measurable_Delta d u₀).comp (measurable_const.add (measurable_stateNorm R))).ennreal_ofReal
  have hanti : ∀ L, Delta d (T - t - R) L ≤ Delta d u₀ L := fun L => Delta_anti_left d L (by linarith [ht.2])
  have key : ∀ᵐ pa' ∂muP R, aP d R t C pa ≤ aP d R t C pa' + ENNReal.ofReal (Delta d u₀ (stateNorm d R pa + stateNorm d R pa')) ∧
      aP d R t C pa' ≤ aP d R t C pa + ENNReal.ofReal (Delta d u₀ (stateNorm d R pa + stateNorm d R pa')) := by
    filter_upwards [ae_muP R] with pa' hpa'
    rw [hC, aP_eq_futProb hd hR hpa ht.1 hTt, aP_eq_futProb hd hR hpa' ht.1 hTt]
    have hneg := measurableSet_negSet hB
    constructor
    · refine (futProb_le hd hu R hpa.2 hpa'.2 ht ht hneg).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hanti _)))
    · refine (futProb_le hd hu R hpa'.2 hpa.2 ht ht hneg).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      rw [add_comm]
      exact hanti _
  have hL := law_eq_lintegral_aP hd hR t hCm
  constructor
  · calc aP d R t C pa = ∫⁻ _, aP d R t C pa ∂muP R := by simp
      _ ≤ ∫⁻ pa', aP d R t C pa' + ENNReal.ofReal (Delta d u₀ (stateNorm d R pa + stateNorm d R pa')) ∂muP R :=
          lintegral_mono_ae (key.mono fun _ h => h.1)
      _ = lgfRadialLaw d C + gHat d u₀ R pa := by
          rw [lintegral_add_right _ hmeasΔ, ← hL]
          rfl
  · calc lgfRadialLaw d C = ∫⁻ pa', aP d R t C pa' ∂muP R := hL
      _ ≤ ∫⁻ pa', aP d R t C pa + ENNReal.ofReal (Delta d u₀ (stateNorm d R pa + stateNorm d R pa')) ∂muP R :=
          lintegral_mono_ae (key.mono fun _ h => h.2)
      _ = aP d R t C pa + gHat d u₀ R pa := by
          rw [lintegral_add_right _ hmeasΔ]
          simp
          rfl

/-! ### Integration against the record measure -/

instance sFinite_recordMeasure (κ : ℝ) (S : C(ℝ, ℝ)) : SFinite (recordMeasure κ S) := by
  unfold recordMeasure
  split_ifs <;> infer_instance

lemma measurableSet_rerooted_pair (d : ℕ) (R : ℝ) (pa : C(ℝ, ℝ)) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    MeasurableSet {q : ℝ × C(ℝ, ℝ) | pathShift q.1 (Sr d (glue R pa q.2)) ∈ B} := by
  have h1 : Measurable fun y : C(ℝ, ℝ) => Sr d (glue R pa y) :=
    (measurable_Sr d).comp ((measurable_glue R).comp (measurable_const.prodMk measurable_id))
  have h2 : Measurable fun q : ℝ × C(ℝ, ℝ) => pathShift q.1 (Sr d (glue R pa q.2)) :=
    measurable_pathShift_uncurry.comp (measurable_fst.prodMk (h1.comp measurable_snd))
  exact h2 hB

/-- Tonelli: the integral against a measure that depends on the past only. -/
lemma lintegral_section (d : ℕ) (R : ℝ) (pa : C(ℝ, ℝ)) (ν : Measure ℝ) [SFinite ν] {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    ∫⁻ y, ν (Ioc 0 1 ∩ (fun t => pathShift t (Sr d (glue R pa y))) ⁻¹' B) ∂muF R = ∫⁻ t in Ioc 0 1, aP d R t B pa ∂ν := by
  have hE := measurableSet_rerooted_pair d R pa hB
  have e1 := Measure.prod_apply (μ := ν.restrict (Ioc 0 1)) (ν := muF R) hE
  have e2 := Measure.prod_apply_symm (μ := ν.restrict (Ioc 0 1)) (ν := muF R) hE
  rw [e1] at e2
  refine Eq.trans ?_ e2.symm
  refine lintegral_congr fun y => ?_
  have hsec : MeasurableSet ((fun t => pathShift t (Sr d (glue R pa y))) ⁻¹' B) := (continuous_pathShift_time _).measurable hB
  rw [inter_comm]
  exact (Measure.restrict_apply hsec).symm

/-- The first integral. -/
noncomputable def hfun (d : ℕ) (κ R : ℝ) (B : Set C(ℝ, ℝ)) (pa : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ∫⁻ y, palmMass κ (Ioc 0 1) B (Sr d (glue R pa y)) ∂muF R

/-- The integral against the truncated measure. -/
noncomputable def h2fun (d : ℕ) (κ R : ℝ) (B : Set C(ℝ, ℝ)) (pa : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 1, aP d R t B pa ∂recordMeasure κ (SrL d R pa)

/-- The error, given the past. -/
noncomputable def efun (d : ℕ) (κ R : ℝ) (pa : C(ℝ, ℝ)) : ℝ≥0∞ := ∫⁻ y, errR d κ R (glue R pa y) ∂muF R

lemma measurable_efun (d : ℕ) (κ R : ℝ) : Measurable (efun d κ R) :=
  ((measurable_errR d κ R).comp (measurable_glue R)).lintegral_prod_right'

lemma lintegral_efun {d : ℕ} {κ R : ℝ} (hR : 0 ≤ R) : ∫⁻ pa, efun d κ R pa ∂muP R = ∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw :=
  (lintegral_W2 hR (measurable_errR d κ R)).symm

/-- `κ P⋆(B) = ∫ hfun`. -/
lemma lintegral_hfun (hd : 3 ≤ d) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    ∫⁻ pa, hfun d κ R B pa ∂muP R = ENNReal.ofReal κ * palmLaw (lgfRadialLaw d) κ B := by
  have hk0 : ENNReal.ofReal κ ≠ 0 := by simpa using hκ
  have hm : Measurable (palmMass κ (Ioc 0 1) B) := measurable_palmMass hκ measurableSet_Ioc hB
  rw [palmLaw_apply hκ (ae_sublinear_law hd) hB, ← mul_assoc, ENNReal.mul_inv_cancel hk0 ENNReal.ofReal_ne_top, one_mul]
  conv_rhs => rw [← map_Sr hd]
  rw [lintegral_map hm (measurable_Sr d)]
  exact (lintegral_W2 hR (hm.comp (measurable_Sr d))).symm

/-- The good pasts. -/
lemma ae_good_past (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ pa ∂muP R, (IsStopped R pa ∧ PolyGrowth pa) ∧ ∀ᵐ y ∂muF R, IsSublinear (Sr d (glue R pa y)) := by
  have hm : MeasurableSet {ω : C(ℝ, ℝ) | IsSublinear (Sr d ω)} := (measurable_Sr d) measurableSet_isSublinear
  filter_upwards [ae_muP R, ae_ae_of_W2 hR hm (ae_sublinear_Sr hd)] with pa h1 h2
  exact ⟨h1, h2⟩

/-- The comparison of the two integrals, given the past. -/
theorem compare_h (hd : 3 ≤ d) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) {pa : C(ℝ, ℝ)} (hpa : IsStopped R pa ∧ PolyGrowth pa)
    (hsub : ∀ᵐ y ∂muF R, IsSublinear (Sr d (glue R pa y))) {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    hfun d κ R B pa ≤ h2fun d κ R B pa + efun d κ R pa ∧ h2fun d κ R B pa ≤ hfun d κ R B pa + efun d κ R pa := by
  have hme : Measurable fun y => errR d κ R (glue R pa y) :=
    (measurable_errR d κ R).comp ((measurable_glue R).comp (measurable_const.prodMk measurable_id))
  have key : ∀ᵐ y ∂muF R, palmMass κ (Ioc 0 1) B (Sr d (glue R pa y)) ≤
        recordMeasure κ (SrL d R pa) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d (glue R pa y))) ⁻¹' B) + errR d κ R (glue R pa y) ∧
      recordMeasure κ (SrL d R pa) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d (glue R pa y))) ⁻¹' B) ≤
        palmMass κ (Ioc 0 1) B (Sr d (glue R pa y)) + errR d κ R (glue R pa y) := by
    filter_upwards [hsub, ae_muF R] with y hy hy2
    have h := palmMass_compare (R := R) hκ hR hy hB
    rwa [stopLow_Sr_glue hd hR hpa.2 hy2.2 hy2.1] at h
  have hsec := lintegral_section d R pa (recordMeasure κ (SrL d R pa)) hB
  constructor
  · calc hfun d κ R B pa ≤ ∫⁻ y, recordMeasure κ (SrL d R pa) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d (glue R pa y))) ⁻¹' B) +
          errR d κ R (glue R pa y) ∂muF R := lintegral_mono_ae (key.mono fun _ h => h.1)
      _ = _ := by rw [lintegral_add_right _ hme, hsec]; rfl
  · calc h2fun d κ R B pa = ∫⁻ y, recordMeasure κ (SrL d R pa) (Ioc 0 1 ∩ (fun t => pathShift t (Sr d (glue R pa y))) ⁻¹' B) ∂muF R := hsec.symm
      _ ≤ ∫⁻ y, palmMass κ (Ioc 0 1) B (Sr d (glue R pa y)) + errR d κ R (glue R pa y) ∂muF R :=
          lintegral_mono_ae (key.mono fun _ h => h.2)
      _ = _ := by rw [lintegral_add_right _ hme]; rfl

/-- The mass of the truncated measure. -/
lemma mass_SrL_le (hd : 3 ≤ d) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) {pa : C(ℝ, ℝ)} (hpa : IsStopped R pa ∧ PolyGrowth pa)
    (hsub : ∀ᵐ y ∂muF R, IsSublinear (Sr d (glue R pa y))) : recordMeasure κ (SrL d R pa) (Ioc 0 1) ≤ massB d κ pa := by
  obtain ⟨y, hy, hy2⟩ := (hsub.and (ae_muF R)).exists
  have hS : IsSublinear (SrL d R pa) := by
    rw [← stopLow_Sr_glue hd hR hpa.2 hy2.2 hy2.1]
    exact IsSublinear.stopLow hy R
  refine recordMeasure_Ioc_le hκ hS fun u hu => ?_
  rw [SrL, stopLow_apply_of_le _ (by linarith [hu.1])]
  show |-maPath d pa (-u)| ≤ _
  rw [abs_neg]
  exact abs_le_supBack _ ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- `h2fun` at the sure event is the mass. -/
lemma h2fun_univ (d : ℕ) (κ R : ℝ) (pa : C(ℝ, ℝ)) : h2fun d κ R univ pa = recordMeasure κ (SrL d R pa) (Ioc 0 1) := by
  simp [h2fun, aP]

/-- **Steps 3, 4 of Theorem 2.4.** -/
theorem palm_compare (hd : 3 ≤ d) {κ R T u₀ : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) (hu₀ : 3 ≤ u₀) (hT : u₀ = T - R - 1) {B : Set (ℝ≥0 → ℝ)}
    (hB : MeasurableSet B) :
    ENNReal.ofReal κ * palmLaw (lgfRadialLaw d) κ ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) ≤
        ENNReal.ofReal κ * lgfRadialLaw d ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) +
          (∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw + ∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw + ∫⁻ pa, massB d κ pa * gHat d u₀ R pa ∂muP R) ∧
      ENNReal.ofReal κ * lgfRadialLaw d ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) ≤
        ENNReal.ofReal κ * palmLaw (lgfRadialLaw d) κ ((fun S (s : ℝ≥0) => S (-T - s)) ⁻¹' B) +
          (∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw + ∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw + ∫⁻ pa, massB d κ pa * gHat d u₀ R pa ∂muP R) := by
  set C := (fun (S : C(ℝ, ℝ)) (s : ℝ≥0) => S (-T - s)) ⁻¹' B with hC
  have hCm : MeasurableSet C := measurable_coordM T hB
  set x := lgfRadialLaw d C with hx
  have := radial_lgf_prob d hd
  have hx1 : x ≤ 1 := prob_le_one
  have hxtop : x ≠ ⊤ := measure_ne_top _ _
  set κ' := ENNReal.ofReal κ with hκ'
  set eb := ∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw with heb
  set Mh := ∫⁻ pa, massB d κ pa * gHat d u₀ R pa ∂muP R with hMh
  have hmM : Measurable fun pa => massB d κ pa * gHat d u₀ R pa := (measurable_massB d κ).mul (measurable_gHat d u₀ R)
  let M : C(ℝ, ℝ) → ℝ≥0∞ := fun pa => recordMeasure κ (SrL d R pa) (Ioc 0 1)
  have hP1 : palmLaw (lgfRadialLaw d) κ univ = 1 := by
    have h := ((radialInput_lgfRadialLaw hd).recordLaw hκ).isProbabilityMeasure_palmLaw
    exact measure_univ
  have hgood := ae_good_past hd hR
  -- the mass
  have hM1 : ∫⁻ pa, M pa ∂muP R ≤ κ' + eb := by
    calc _ ≤ ∫⁻ pa, hfun d κ R univ pa + efun d κ R pa ∂muP R := lintegral_mono_ae (hgood.mono fun pa h => by
          rw [show M pa = h2fun d κ R univ pa from (h2fun_univ d κ R pa).symm]
          exact (compare_h hd hκ hR h.1 h.2 MeasurableSet.univ).2)
      _ = _ := by
          rw [lintegral_add_right _ (measurable_efun d κ R), lintegral_hfun hd hκ hR MeasurableSet.univ, hP1, mul_one,
            lintegral_efun hR]
  have hM2 : κ' ≤ ∫⁻ pa, M pa ∂muP R + eb := by
    have h0 : κ' = ∫⁻ pa, hfun d κ R univ pa ∂muP R := by
      rw [lintegral_hfun hd hκ hR MeasurableSet.univ, hP1, mul_one]
    rw [h0]
    calc _ ≤ ∫⁻ pa, M pa + efun d κ R pa ∂muP R := lintegral_mono_ae (hgood.mono fun pa h => by
          rw [show M pa = h2fun d κ R univ pa from (h2fun_univ d κ R pa).symm]
          exact (compare_h hd hκ hR h.1 h.2 MeasurableSet.univ).1)
      _ = _ := by rw [lintegral_add_right _ (measurable_efun d κ R), lintegral_efun hR]
  -- the bound of `h2fun`
  have h2up : ∀ᵐ pa ∂muP R, h2fun d κ R C pa ≤ M pa * x + massB d κ pa * gHat d u₀ R pa := by
    filter_upwards [hgood] with pa h
    calc h2fun d κ R C pa ≤ ∫⁻ _ in Ioc 0 1, x + gHat d u₀ R pa ∂recordMeasure κ (SrL d R pa) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht =>
            (aP_compare hd hR hu₀ hT h.1 ⟨ht.1.le, ht.2⟩ hB).1
      _ = (x + gHat d u₀ R pa) * M pa := by rw [setLIntegral_const]
      _ = M pa * x + M pa * gHat d u₀ R pa := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_left (mass_SrL_le hd hκ hR h.1 h.2) _)
  have h2low : ∀ᵐ pa ∂muP R, M pa * x ≤ h2fun d κ R C pa + massB d κ pa * gHat d u₀ R pa := by
    filter_upwards [hgood] with pa h
    have hmeasc : Measurable fun _ : ℝ => gHat d u₀ R pa := measurable_const
    calc M pa * x = ∫⁻ _ in Ioc 0 1, x ∂recordMeasure κ (SrL d R pa) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ t in Ioc 0 1, aP d R t C pa + gHat d u₀ R pa ∂recordMeasure κ (SrL d R pa) :=
          setLIntegral_mono' measurableSet_Ioc fun t ht =>
            (aP_compare hd hR hu₀ hT h.1 ⟨ht.1.le, ht.2⟩ hB).2
      _ = h2fun d κ R C pa + gHat d u₀ R pa * M pa := by
          rw [lintegral_add_right _ hmeasc, setLIntegral_const]
          rfl
      _ ≤ _ := by
          rw [mul_comm (gHat d u₀ R pa)]
          exact add_le_add le_rfl (mul_le_mul_left (mass_SrL_le hd hκ hR h.1 h.2) _)
  have hI2up : ∫⁻ pa, h2fun d κ R C pa ∂muP R ≤ (∫⁻ pa, M pa ∂muP R) * x + Mh := by
    calc _ ≤ ∫⁻ pa, M pa * x + massB d κ pa * gHat d u₀ R pa ∂muP R := lintegral_mono_ae h2up
      _ = _ := by rw [lintegral_add_right _ hmM, lintegral_mul_const' _ _ hxtop]
  have hI2low : (∫⁻ pa, M pa ∂muP R) * x ≤ ∫⁻ pa, h2fun d κ R C pa ∂muP R + Mh := by
    rw [← lintegral_mul_const' _ _ hxtop]
    calc _ ≤ ∫⁻ pa, h2fun d κ R C pa + massB d κ pa * gHat d u₀ R pa ∂muP R := lintegral_mono_ae h2low
      _ = _ := by rw [lintegral_add_right _ hmM]
  have hI1 := lintegral_hfun hd hκ hR (B := C) hCm
  have hup : ∫⁻ pa, hfun d κ R C pa ∂muP R ≤ ∫⁻ pa, h2fun d κ R C pa ∂muP R + eb := by
    calc _ ≤ ∫⁻ pa, h2fun d κ R C pa + efun d κ R pa ∂muP R :=
          lintegral_mono_ae (hgood.mono fun pa h => (compare_h hd hκ hR h.1 h.2 hCm).1)
      _ = _ := by rw [lintegral_add_right _ (measurable_efun d κ R), lintegral_efun hR]
  have hlow : ∫⁻ pa, h2fun d κ R C pa ∂muP R ≤ ∫⁻ pa, hfun d κ R C pa ∂muP R + eb := by
    calc _ ≤ ∫⁻ pa, hfun d κ R C pa + efun d κ R pa ∂muP R :=
          lintegral_mono_ae (hgood.mono fun pa h => (compare_h hd hκ hR h.1 h.2 hCm).2)
      _ = _ := by rw [lintegral_add_right _ (measurable_efun d κ R), lintegral_efun hR]
  rw [← hI1]
  have hexl : eb * x ≤ eb := by
    calc eb * x ≤ eb * 1 := mul_le_mul_right hx1 _
      _ = eb := mul_one _
  constructor
  · calc _ ≤ ∫⁻ pa, h2fun d κ R C pa ∂muP R + eb := hup
      _ ≤ (∫⁻ pa, M pa ∂muP R) * x + Mh + eb := add_le_add hI2up le_rfl
      _ ≤ (κ' + eb) * x + Mh + eb := add_le_add (add_le_add (mul_le_mul_left hM1 _) le_rfl) le_rfl
      _ = κ' * x + eb * x + Mh + eb := by ring
      _ ≤ κ' * x + eb + Mh + eb := add_le_add (add_le_add (add_le_add le_rfl hexl) le_rfl) le_rfl
      _ = _ := by ring
  · calc κ' * x ≤ (∫⁻ pa, M pa ∂muP R + eb) * x := mul_le_mul_left hM2 _
      _ = (∫⁻ pa, M pa ∂muP R) * x + eb * x := by ring
      _ ≤ (∫⁻ pa, h2fun d κ R C pa ∂muP R + Mh) + eb := add_le_add hI2low hexl
      _ ≤ (∫⁻ pa, hfun d κ R C pa ∂muP R + eb + Mh) + eb := add_le_add (add_le_add hlow le_rfl) le_rfl
      _ = _ := by ring

/-! ### The limits -/

lemma supBack_maPath_stopAt (hd : 3 ≤ d) {R : ℝ} (hR : 0 ≤ R) {ω : C(ℝ, ℝ)} (hω : PolyGrowth ω) :
    supBack (maPath d (stopAt R ω)) = supBack (maPath d ω) := by
  have hpast : ∀ x, x ≤ R → stopAt R ω x = ω x := fun x hx => by
    show ω (min x R) = ω x
    rw [min_eq_left hx]
  have : (maPath d (stopAt R ω)).restrict (Icc (-1 : ℝ) 0) = (maPath d ω).restrict (Icc (-1 : ℝ) 0) := by
    ext ⟨u, hu⟩
    show maPath d (stopAt R ω) u = maPath d ω u
    rw [maPath_apply hd (polyGrowth_stopAt hω R), maPath_apply hd hω, Sd_congr_past hR hpast (hu.2.trans hR)]
  simp only [supBack, this]

lemma lintegral_massB_muP_lt_top (hd : 3 ≤ d) (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) : ∫⁻ pa, massB d κ pa ∂muP R < ⊤ := by
  have e : ∫⁻ pa, massB d κ pa ∂muP R = ∫⁻ ω, massB d κ ω ∂twoSidedWienerLaw := by
    rw [muP, lintegral_map (measurable_massB d κ) (measurable_stopAt R)]
    refine lintegral_congr_ae ?_
    filter_upwards [isBMPath_id.ae_polyGrowth] with ω hω
    have hω' : PolyGrowth ω := hω
    simp only [massB]
    rw [supBack_maPath_stopAt hd hR hω']
  rw [e]
  exact lintegral_massB_lt_top hd κ

/-- The second error tends to `0` with the horizon. -/
theorem tendsto_lintegral_gHat (hd : 3 ≤ d) (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫⁻ pa, massB d κ pa * gHat d ((n : ℝ) - R - 1) R pa ∂muP R) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (n : ℝ) - R - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_atTop_add_const_right _ (-R) tendsto_natCast_atTop_atTop)
  have hin : ∀ pa, Tendsto (fun n : ℕ => gHat d ((n : ℝ) - R - 1) R pa) atTop (𝓝 0) := fun pa => by
    have := tendsto_lintegral_of_dominated_convergence (μ := muP R) (fun _ => (1 : ℝ≥0∞))
      (F := fun (n : ℕ) pa' => ENNReal.ofReal (Delta d ((n : ℝ) - R - 1) (stateNorm d R pa + stateNorm d R pa')))
      (f := fun _ => 0)
      (fun n => ((measurable_Delta d _).comp (measurable_const.add (measurable_stateNorm R))).ennreal_ofReal)
      (fun n => ae_of_all _ fun pa' => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Delta_le_one _ _ _))
      (by simp)
      (ae_of_all _ fun pa' => by
        have h1 := (tendsto_Delta d (stateNorm d R pa + stateNorm d R pa')).comp hu
        simpa using ENNReal.tendsto_ofReal h1)
    simpa [gHat] using this
  have := tendsto_lintegral_of_dominated_convergence (μ := muP R) (massB d κ)
    (F := fun (n : ℕ) pa => massB d κ pa * gHat d ((n : ℝ) - R - 1) R pa) (f := fun _ => 0)
    (fun n => (measurable_massB d κ).mul (measurable_gHat d _ R))
    (fun n => ae_of_all _ fun pa => by
      calc massB d κ pa * gHat d ((n : ℝ) - R - 1) R pa ≤ massB d κ pa * 1 := mul_le_mul_right (gHat_le_one _ _ _ _) _
        _ = massB d κ pa := mul_one _)
    (lintegral_massB_muP_lt_top hd κ hR).ne
    (ae_of_all _ fun pa => by
      have hne : massB d κ pa ≠ ⊤ := ENNReal.ofReal_ne_top
      have h2 := ENNReal.Tendsto.const_mul (a := massB d κ pa) (hin pa) (Or.inr hne)
      simpa using h2)
  simpa using this

/-- **Theorem 2.4, (2.7).** -/
theorem tv_palmLaw_tailM (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ C : Set C(ℝ, ℝ), MeasurableSet[tailM n] C →
      palmLaw (lgfRadialLaw d) κ C ≤ lgfRadialLaw d C + δ ∧ lgfRadialLaw d C ≤ palmLaw (lgfRadialLaw d) κ C + δ := by
  set κ' := ENNReal.ofReal κ with hκ'
  have hk0 : κ' ≠ 0 := by simpa [hκ'] using hκ
  have hktop : κ' ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨ε, hε, hε3⟩ : ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ε + ε + ε ≤ κ' * δ := by
    have hpos : κ' * δ ≠ 0 := mul_ne_zero hk0 hδ
    refine ⟨κ' * δ / 3, ENNReal.div_ne_zero.2 ⟨hpos, by simp⟩, ?_⟩
    have h3 : ((3 : ℝ≥0∞)) ≠ 0 := by simp
    have h3' : ((3 : ℝ≥0∞)) ≠ ⊤ := by simp
    calc κ' * δ / 3 + κ' * δ / 3 + κ' * δ / 3 = 3 * (κ' * δ / 3) := by ring
      _ = κ' * δ := ENNReal.mul_div_cancel h3 h3'
      _ ≤ _ := le_rfl
  have hεpos : 0 < ε := pos_iff_ne_zero.2 hε
  have h1 := tendsto_lintegral_errR hd hκ
  obtain ⟨R, hRe⟩ := (h1.eventually (gt_mem_nhds hεpos)).exists
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h2 := tendsto_lintegral_gHat hd κ hR
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hεpos))
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((R : ℝ) + 4)
  refine ⟨max n₁ n₂, fun n hn C hC => ?_⟩
  obtain ⟨B, hB, rfl⟩ := hC
  have hn2 : (R : ℝ) + 4 ≤ n := hn₂.trans (by exact_mod_cast (le_max_right n₁ n₂).trans hn)
  have hcmp := palm_compare hd hκ hR (u₀ := (n : ℝ) - R - 1) (T := n) (by linarith) rfl hB
  have hη : ∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw + ∫⁻ ω, errR d κ R ω ∂twoSidedWienerLaw +
      ∫⁻ pa, massB d κ pa * gHat d ((n : ℝ) - R - 1) R pa ∂muP R ≤ κ' * δ :=
    (add_le_add (add_le_add hRe.le hRe.le) (hn₁ n ((le_max_left _ _).trans hn)).le).trans hε3
  constructor
  · have := hcmp.1.trans (add_le_add le_rfl hη)
    rw [← mul_add] at this
    exact (ENNReal.mul_le_mul_iff_right hk0 hktop).1 this
  · have := hcmp.2.trans (add_le_add le_rfl hη)
    rw [← mul_add] at this
    exact (ENNReal.mul_le_mul_iff_right hk0 hktop).1 this

/-- **Theorem 2.4, the triviality.** The tail of `P⋆` at `-∞` is trivial. -/
theorem isTrivial_tailM_palm (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    QuantumZipper.GermZeroOne.IsTrivialSigma (⨅ n : ℕ, tailM n) (palmLaw (lgfRadialLaw d) κ) := by
  intro C hC
  have hCn : ∀ n : ℕ, MeasurableSet[tailM n] C := fun n => (MeasurableSpace.measurableSet_iInf.1 hC) n
  have hEq : palmLaw (lgfRadialLaw d) κ C = lgfRadialLaw d C := by
    refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨n₀, hn⟩ := tv_palmLaw_tailM hd hκ (δ := ε) (by exact_mod_cast hε.ne')
      exact (hn n₀ le_rfl C (hCn n₀)).1
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨n₀, hn⟩ := tv_palmLaw_tailM hd hκ (δ := ε) (by exact_mod_cast hε.ne')
      exact (hn n₀ le_rfl C (hCn n₀)).2
  rw [hEq]
  exact isTrivial_tailM hd C hC

end GMCTilings.Forgetting
