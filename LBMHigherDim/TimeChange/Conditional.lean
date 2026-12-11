import LBMHigherDim.TimeChange.StrongMarkov

/-!
# The conditional strong Markov property (blueprint L2A, Lemma L2A.1b (iii), (iv); target (a7)(ii))

* `integral_comp_eq_integral_kernel`: a general bridge from a `[0,∞]`-valued identity
  `∫⁻ Φ(G) dμ = ∫⁻ ∫⁻ Φ dκ dμ` (all Borel `Φ ≥ 0`) to the same identity for bounded Borel real `Ψ` (Bochner integrals);
* `measurableSet_tcStopSigma_iff`: for a `𝒢`-stopping time `S`, the prototype's `tcStopSigma (pcafClock ν) S` is exactly
  `{E Borel : E ∩ {S ≤ t} ∈ 𝒢_t ∀ t}` (its generating family is a σ-algebra); it contains Mathlib's `𝒢_S`;
* `hasStrongMarkovTC_of_integrated'`: the prototype's `hasStrongMarkovTC_of_integrated` (Lemma L2A.1b(iv)): the integrated
  form gives the conditional form, with the version `1_{S<∞} φ(Y_S)`, `Y` the `𝒢`-progressive process of
  `Filtration.lean` (L2A.1b(iii));
* `hasStrongMarkovTC'`: **target (a7)(ii)** for every `ν` satisfying Hypothesis L2A.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

/-! ### From `[0,∞]`-valued identities to bounded real integrands -/

/-- If `∫⁻ Φ(G ω) dμ = ∫⁻ ∫⁻ Φ d(κ ω) dμ` for every Borel `Φ ≥ 0`, then the same holds for bounded Borel `Ψ : P → ℝ` with
Bochner integrals. -/
theorem integral_comp_eq_integral_kernel {Ω P : Type*} [MeasurableSpace Ω] [MeasurableSpace P] {μ : Measure Ω}
    [IsFiniteMeasure μ] {G : Ω → P} (hG : Measurable G) {κ : Kernel Ω P} [IsMarkovKernel κ]
    (h : ∀ Φ : P → ℝ≥0∞, Measurable Φ → ∫⁻ ω, Φ (G ω) ∂μ = ∫⁻ ω, ∫⁻ p, Φ p ∂(κ ω) ∂μ)
    {Ψ : P → ℝ} (hΨ : Measurable Ψ) {C : ℝ} (hC : ∀ p, |Ψ p| ≤ C) :
    ∫ ω, Ψ (G ω) ∂μ = ∫ ω, ∫ p, Ψ p ∂(κ ω) ∂μ := by
  have hmeas : μ.map G = (μ ⊗ₘ κ).map Prod.snd := by
    ext A hA
    rw [Measure.map_apply hG hA, Measure.map_apply measurable_snd hA, ← univ_prod,
      Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ]
    have h1 := h (A.indicator 1) (measurable_one.indicator hA)
    simp only [lintegral_indicator_one hA] at h1
    rw [← h1, ← lintegral_indicator_one (hG hA)]
    rfl
  have hint : Integrable (fun q : Ω × P => Ψ q.2) (μ ⊗ₘ κ) :=
    Integrable.of_bound (hΨ.comp measurable_snd).aestronglyMeasurable C
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC q.2)
  rw [← integral_map hG.aemeasurable hΨ.aestronglyMeasurable, hmeas,
    integral_map measurable_snd.aemeasurable hΨ.aestronglyMeasurable, Measure.integral_compProd hint]

variable {d : ℕ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

/-! ### The σ-algebra `𝒢_S` of the prototype -/

/-- The family `{E Borel : E ∩ {S ≤ t} ∈ 𝒢_t ∀ t}` is a σ-algebra when `S` is a `𝒢`-stopping time. -/
@[instance_reducible] def tcStopSpace {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S) :
    MeasurableSpace (BrownianPath d) where
  MeasurableSet' E := MeasurableSet E ∧ ∀ t : ℝ≥0, MeasurableSet[tcFiltration ν t] (E ∩ {b | S b ≤ t})
  measurableSet_empty := ⟨MeasurableSet.empty, fun t => by rw [empty_inter]; exact @MeasurableSet.empty _ (tcFiltration ν t)⟩
  measurableSet_compl E hE := by
    refine ⟨hE.1.compl, fun t => ?_⟩
    have e : Eᶜ ∩ {b | S b ≤ t} = {b | S b ≤ t} \ (E ∩ {b | S b ≤ t}) := by
      ext b; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_ofPred_eq]; tauto
    rw [e]
    exact (hS t).diff (hE.2 t)
  measurableSet_iUnion E hE := by
    refine ⟨MeasurableSet.iUnion fun n => (hE n).1, fun t => ?_⟩
    rw [iUnion_inter]
    exact MeasurableSet.iUnion fun n => (hE n).2 t

theorem tcStopSigma_eq {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S) :
    tcStopSigma (pcafClock ν) S = tcStopSpace hS := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun E hE => ?_) fun E hE => ?_
  · exact ⟨hE.1, fun t => (measurableSet_tcFiltration_iff t _).2 (hE.2 t)⟩
  · exact MeasurableSpace.measurableSet_generateFrom ⟨hE.1, fun t => (measurableSet_tcFiltration_iff t _).1 (hE.2 t)⟩

theorem measurableSet_tcStopSigma_iff {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S)
    {E : Set (BrownianPath d)} :
    MeasurableSet[tcStopSigma (pcafClock ν) S] E ↔
      MeasurableSet E ∧ ∀ t : ℝ≥0, IsTimeChangeEvent (pcafClock ν) t (E ∩ {b | S b ≤ t}) := by
  rw [tcStopSigma_eq hS]
  exact and_congr Iff.rfl (forall_congr' fun t => measurableSet_tcFiltration_iff t _)

theorem tcStopSigma_le {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S) :
    tcStopSigma (pcafClock ν) S ≤ brownianPathMeasurableSpace d := by
  rw [tcStopSigma_eq hS]
  exact fun E hE => hE.1

/-- Mathlib's `𝒢_S` is contained in the prototype's. -/
theorem measurableSpace_le_tcStopSigma {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S) :
    hS.measurableSpace ≤ tcStopSigma (pcafClock ν) S := by
  rw [tcStopSigma_eq hS]
  exact fun E hE => ⟨hS.measurableSpace_le _ hE, fun t => hE.2 t⟩

theorem measurableSet_lt_top_stop {S : BrownianPath d → ℝ≥0∞} (hS : IsStoppingTime (tcFiltration ν) S) :
    MeasurableSet[hS.measurableSpace] {b | S b < ⊤} := by
  have e : {b | S b < ⊤} = ⋃ n : ℕ, {b | S b ≤ ((n : ℝ≥0) : ℝ≥0∞)} := by
    ext b
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
      exact ⟨n, by rw [ENNReal.coe_natCast]; exact hn.le⟩
    · rintro ⟨n, hle⟩
      exact hle.trans_lt ENNReal.coe_lt_top
  rw [e]
  exact MeasurableSet.iUnion fun n => hS.measurableSet_le' (n : ℝ≥0)

/-! ### The conditional form -/

theorem coordShift_path_apply (s t : ℝ≥0) (p : PathSpace d) : (coordShift s p).path t = p.path (s + t) := rfl

/-- `X_{S+·}` as a measurable map of the Brownian path (`X = tcPath ν`). -/
theorem measurable_coordShift_tcPath {S : BrownianPath d → ℝ≥0∞} (hS : Measurable S) :
    Measurable fun b => coordShift (S b).toNNReal (tcPath ν b) := by
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  simp only [coordShift_path_apply]
  have hj : Measurable (Function.uncurry fun (r : ℝ≥0) (b : BrownianPath d) => (tcPath ν b).path r) :=
    measurable_uncurry_of_continuous_of_measurable (fun b => (tcPath ν b).path.continuous)
      fun r => (PathSpace.measurable_eval r).comp measurable_tcPath
  have hf : Measurable fun b : BrownianPath d => ((S b).toNNReal + t, b) :=
    ((ENNReal.measurable_toNNReal.comp hS).add_const t).prodMk measurable_id
  have e : (fun b => (tcPath ν b).path ((S b).toNNReal + t)) =
      Function.uncurry (fun (r : ℝ≥0) (b : BrownianPath d) => (tcPath ν b).path r) ∘
        (fun b : BrownianPath d => ((S b).toNNReal + t, b)) := by
    funext b; simp only [Function.comp_apply, Function.uncurry_apply_pair]
  rw [e]
  exact hj.comp hf

/-- **Lemma L2A.1b(iv)** (prototype `hasStrongMarkovTC_of_integrated`): under Hypothesis L2A.1, the integrated strong
Markov property gives the conditional one, `E_x[Ψ(X_{S+·}) 1_{S<∞} | 𝒢_S] = 1_{S<∞} E_{X_S}[Ψ(X)]` `P_x`-a.s. The version
`1_{S<∞} φ(Y_S)` (`φ(y) = E_y Ψ(X)`) is `𝒢_S`-measurable because `Y` is `𝒢`-progressive (L2A.1b(iii)). -/
theorem hasStrongMarkovTC_of_integrated' (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤))
    (h : HasStrongMarkovTCIntegrated ν) : HasStrongMarkovTC ν := by
  have := hν.1
  intro x S hS Ψ hΨ hb
  obtain ⟨C, hC⟩ := hb
  have hS' : IsStoppingTime (tcFiltration ν) S := isStoppingTime_tcFiltration_iff.2 hS
  have hm := tcStopSigma_le hS'
  have hSm : Measurable S := hS'.measurable'
  have hlt : MeasurableSet {b | S b < ⊤} := measurableSet_lt hSm measurable_const
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ⟨ContinuousMap.const ℝ≥0 0⟩)
  set YS : BrownianPath d → Euc d := stoppedValue (tcY ν) S with hYS
  have hYSm' : Measurable[hS'.measurableSpace] YS := measurable_stoppedValue isStronglyProgressive_tcY hS'
  have hYSm : Measurable YS := hYSm'.mono hS'.measurableSpace_le le_rfl
  set κ : Kernel (BrownianPath d) (PathSpace d) := (tcKernel ν).comap YS hYSm with hκ
  set φ : Euc d → ℝ := fun y => ∫ p, Ψ p ∂(tcKernel ν y) with hφdef
  have hφ : Measurable φ := (hΨ.stronglyMeasurable.integral_kernel (κ := tcKernel ν)).measurable
  set G : BrownianPath d → PathSpace d := fun b => coordShift (S b).toNNReal (tcPath ν b) with hGdef
  have hG : Measurable G := measurable_coordShift_tcPath hSm
  have hgood := ae_mem_tcGoodSet hd hν hinc x
  have hfact : ∀ b ∈ tcGoodSet ν, S b < ⊤ → GMCTilings.lbmPath ν b = tcPath ν b ∧
      (GMCTilings.lbmPath ν b).path (S b).toNNReal = YS b := by
    intro b hb hSb
    refine ⟨lbmPath_eq_tcPath_of_mem hb, ?_⟩
    rw [lbmPath_eq_tcPath_of_mem hb, ← tcY_eq_tcPath_of_mem hb]
    change _ = tcY ν (S b).untopA b
    rw [untopA_eq_toNNReal hSb.ne]
  -- the measurable version `Z` of the right side
  set Z : BrownianPath d → ℝ := {b | S b < ⊤}.indicator fun b => φ (YS b) with hZdef
  have hZm' : Measurable[hS'.measurableSpace] Z := (hφ.comp hYSm').indicator (measurableSet_lt_top_stop hS')
  have hZm : Measurable[tcStopSigma (pcafClock ν) S] Z := hZm'.mono (measurableSpace_le_tcStopSigma hS') le_rfl
  have hZbd : ∀ b, ‖Z b‖ ≤ C := by
    intro b
    by_cases hSb : b ∈ {b : BrownianPath d | S b < ⊤}
    · rw [hZdef, indicator_of_mem hSb, Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ p, |Ψ p| ∂(tcKernel ν (YS b)) ≤ ∫ _p, C ∂(tcKernel ν (YS b)) :=
            integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _) (integrable_const C)
              (Eventually.of_forall hC)
        _ = C := by simp
    · rw [hZdef, indicator_of_notMem hSb, norm_zero]; exact hC0
  -- the left side, measurable version
  have hVae : (fun b => ({b | S b < ⊤} : Set (BrownianPath d)).indicator
      (fun b => Ψ (coordShift (S b).toNNReal (GMCTilings.lbmPath ν b))) b) =ᵐ[bm x]
      {b | S b < ⊤}.indicator (Ψ ∘ G) := by
    filter_upwards [hgood] with b hb
    by_cases hSb : b ∈ {b : BrownianPath d | S b < ⊤}
    · rw [indicator_of_mem hSb, indicator_of_mem hSb, Function.comp_apply, (hfact b hb hSb).1]
    · rw [indicator_of_notMem hSb, indicator_of_notMem hSb]
  have hVint : Integrable (fun b => ({b | S b < ⊤} : Set (BrownianPath d)).indicator
      (fun b => Ψ (coordShift (S b).toNNReal (GMCTilings.lbmPath ν b))) b) (bm x) := by
    refine Integrable.of_bound (((hΨ.comp hG).indicator hlt).aestronglyMeasurable.congr hVae.symm) C
      (Eventually.of_forall fun b => ?_)
    by_cases hSb : b ∈ {b : BrownianPath d | S b < ⊤}
    · rw [indicator_of_mem hSb, Real.norm_eq_abs]; exact hC _
    · rw [indicator_of_notMem hSb, norm_zero]; exact hC0
  -- `Z` equals the prototype's right side a.s.
  have hZW : Z =ᵐ[bm x] fun b => ({b | S b < ⊤} : Set (BrownianPath d)).indicator
      (fun b => ∫ p, Ψ p ∂(lbmLawFrom ν ((GMCTilings.lbmPath ν b).path (S b).toNNReal))) b := by
    filter_upwards [hgood] with b hb
    by_cases hSb : b ∈ {b : BrownianPath d | S b < ⊤}
    · rw [hZdef, indicator_of_mem hSb, indicator_of_mem hSb, lbmLawFrom_eq_tcKernel hd hν hinc,
        (hfact b hb hSb).2]
    · rw [hZdef, indicator_of_notMem hSb, indicator_of_notMem hSb]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hVint ?_ ?_ hZm.stronglyMeasurable.aestronglyMeasurable).symm.trans
    hZW
  · intro s _ _
    exact (Integrable.of_bound (hZm.mono hm le_rfl).aestronglyMeasurable C
      (Eventually.of_forall hZbd)).integrableOn
  · intro s hs _
    obtain ⟨hsm, hsTC⟩ := (measurableSet_tcStopSigma_iff hS').1 hs
    have hA : MeasurableSet (s ∩ {b | S b < ⊤}) := hsm.inter hlt
    rw [setIntegral_indicator hlt, setIntegral_indicator hlt]
    have hRV : ∫ b in s ∩ {b | S b < ⊤}, Ψ (coordShift (S b).toNNReal (GMCTilings.lbmPath ν b)) ∂(bm x) =
        ∫ b in s ∩ {b | S b < ⊤}, Ψ (G b) ∂(bm x) := by
      refine setIntegral_congr_ae hA ?_
      filter_upwards [hgood] with b hb hbA
      rw [(hfact b hb hbA.2).1]
    rw [hRV]
    -- the identity for `Φ ≥ 0`, from the integrated form
    have hΦ : ∀ Φ : PathSpace d → ℝ≥0∞, Measurable Φ →
        ∫⁻ b in s ∩ {b | S b < ⊤}, Φ (G b) ∂(bm x) = ∫⁻ b in s ∩ {b | S b < ⊤}, ∫⁻ p, Φ p ∂(κ b) ∂(bm x) := by
      intro Φ hΦm
      have hI := h x S hS s hsm hsTC Φ hΦm
      have hL : ∫⁻ b in s ∩ {b | S b < ⊤}, Φ (G b) ∂(bm x) =
          ∫⁻ b in s ∩ {b | S b < ⊤}, Φ (coordShift (S b).toNNReal (GMCTilings.lbmPath ν b)) ∂(bm x) := by
        refine setLIntegral_congr_fun_ae hA ?_
        filter_upwards [hgood] with b hb hbA
        rw [(hfact b hb hbA.2).1]
      have hR : ∫⁻ b in s ∩ {b | S b < ⊤},
            ∫⁻ p, Φ p ∂(lbmLawFrom ν ((GMCTilings.lbmPath ν b).path (S b).toNNReal)) ∂(bm x) =
          ∫⁻ b in s ∩ {b | S b < ⊤}, ∫⁻ p, Φ p ∂(κ b) ∂(bm x) := by
        refine setLIntegral_congr_fun_ae hA ?_
        filter_upwards [hgood] with b hb hbA
        rw [hκ, Kernel.comap_apply, lbmLawFrom_eq_tcKernel hd hν hinc, (hfact b hb hbA.2).2]
      rw [hL, hI, hR]
    have hI := integral_comp_eq_integral_kernel (μ := (bm x).restrict (s ∩ {b | S b < ⊤})) hG hΦ hΨ hC
    rw [hI]
    refine setIntegral_congr_fun hA fun b _ => ?_
    simp only [hκ, Kernel.comap_apply, hφdef]

/-- **Target (a7)(ii)** (L0's conditional form, rulings L19 (1), L22 (2)) for every `ν` satisfying Hypothesis L2A.1. -/
theorem hasStrongMarkovTC' (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν)
    (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤)) :
    HasStrongMarkovTC ν :=
  hasStrongMarkovTC_of_integrated' hd hν hinc (hasStrongMarkovTCIntegrated' hd hν hinc)

end LBMHigherDim
