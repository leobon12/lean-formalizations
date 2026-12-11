import ParameterizedWalk.Domain.P2FeynmanKac
import ParameterizedWalk.Domain.P2FeynmanKacMain
import ParameterizedWalk.Brownian.FeynmanKacCorollaries
import ParameterizedWalk.Revised.FullSupport

/-!
# The joint exit law on domains with exterior balls (packet PW2-P3; Paper Corollaries 9.12, 9.13)

For a bounded open set `U` with the uniform exterior ball condition (EB) (every bounded `C²` domain has it,
`IsBoundedC2Domain.exists_hasExteriorBalls`), a bounded open `D ⊇ Ū`, a measure `µ` with (9.1) and any PCAF `A` of `µ`
on `D` (`IsRevuzPCAF D µ A`):

* `continuousOn_closure_feynmanKacValue_const`, `continuousOn_closure_feynmanKacValue_of_isRevuzPCAF`:
  `z ↦ E_z[g(B_T) e^{-c A_T}]` is continuous on `Ū` for every `c ≥ 0` and bounded continuous `g` (the `g`-term of
  Lemma 9.10, PW2-P2's `continuousOn_closure_feynmanKacValue`, with the constant `c` in place of `1`);
* `tendsto_levyProkhorovEDist_pcafExitLaw`: the law `µ_z` of `(B_T, A_T)` under `P_z` is continuous in `z ∈ Ū` for the
  Lévy–Prokhorov distance (Corollary 9.12; the ball case is `tendsto_levyProkhorovEDist_exitLaw`);
* `exists_measure_pcafExitTime_le`: for full support and compact `K ⊆ U`,
  `lim_{r → 0} sup_{z ∈ K} P_z[A_T ≤ r] = 0` (Corollary 9.13; the ball case is `exists_measure_exit_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Metric InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk.P3

open BouRabeeGwynne

variable {d : ℕ}

/-! ### `z ↦ E_z[g(B_T) e^{-c A_T}]` is continuous on `Ū` -/

section Const

variable {U D : Set (Euc d)} {μ : Measure (Euc d)} {δ A c : ℝ} {g : Euc d → ℝ}

variable (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r)
  (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) (hμ : HasDecayBound μ δ A)
  (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (hc : 0 ≤ c) (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M)
include hd hU hb hEB hD hDb hμ hδ0 hδ1 hA hc hg hgM

/-- The mollified boundary-data terms with constant `c ≥ 0` are continuous on `Ū` (PW2-P2's
`continuousOn_closure_fkValue`, with `c` in place of `1`). -/
theorem continuousOn_closure_fkValue_const (k : ℕ) :
    ContinuousOn (fkValue (fkPotential (μ.restrict D) c k) g U) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  have hVc := continuous_fkPotential (μ := μ.restrict D) (c := c) hd1 k
  have hV0 := fkPotential_nonneg (μ := μ.restrict D) hd1 hc k
  have hVC := fkPotential_le (μ := μ.restrict D) hd1 hc k
  set V := fkPotential (μ.restrict D) c k with hV
  set C := c * (regularizedLaplacian d (dyadicScale k) 0 * (μ.restrict D).real univ) with hC
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have heq : ∀ x, fkValue V g U x = exitExpectation U g x -
      ∫ y, V y * fkValue V g U y ∂occupationMeasure U x := fun x =>
    fkValue_eq_sub hd1 hVc hV0 hVC hg.measurable hgM hU hb x
  have h1 := continuousOn_closure_exitExpectation hd hU hb hEB hg.measurable hgM hg.continuousOn
  have h2 := continuousOn_closure_integral_occupationMeasure hd hU hb hEB
    (hVc.measurable.mul (measurable_fkValue hVc hg.measurable hU)) (M := C * M) fun y => by
      show |V y * fkValue V g U y| ≤ C * M
      rw [abs_mul, abs_of_nonneg (hV0 y)]
      exact mul_le_mul (hVC y) (abs_fkValue_le hV0 hgM y) (abs_nonneg _) hC0
  exact (h1.sub h2).congr fun x _ => heq x

include hUD in
/-- **`z ↦ E_z[g(B_T) e^{-c A_T}]` is continuous on `Ū`** for the mollifier-limit PCAF `measurePCAF (µ|_D) D` and every
`c ≥ 0` (uniform limit of the mollified values, (9.5a)). -/
theorem continuousOn_closure_feynmanKacValue_const :
    ContinuousOn (feynmanKacValue (measurePCAF (μ.restrict D) D) c g U) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨e, he0, he⟩ := exists_abs_fkValue_sub_le hd hD hDb hμD h hc hg.measurable hgM hU
    (subset_closure.trans hUD)
  have hunif : TendstoUniformlyOn (fun k => fkValue (fkPotential (μ.restrict D) c k) g U)
      (feynmanKacValue (measurePCAF (μ.restrict D) D) c g U) atTop (closure U) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk y hy
    rw [Real.dist_eq, abs_sub_comm]
    exact (he k y (hUD hy)).trans_lt hk
  exact hunif.continuousOn (Frequently.of_forall fun k =>
    continuousOn_closure_fkValue_const hd hU hb hEB hD hDb hμ hδ0 hδ1 hA hc hg hgM k)

include hUD in
/-- **`z ↦ E_z[g(B_T) e^{-c A_T}]` is continuous on `Ū` for every PCAF `A'` of `µ` on `D`** (`IsRevuzPCAF D µ A'`):
on `Ū ⊆ D` the value agrees with the one for `measurePCAF (µ|_D) D` (uniqueness of the PCAF). -/
theorem continuousOn_closure_feynmanKacValue_of_isRevuzPCAF {A' : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hA' : IsRevuzPCAF D μ A') : ContinuousOn (feynmanKacValue A' c g U) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  refine (continuousOn_closure_feynmanKacValue_const hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hc hg
    hgM).congr fun x hx => ?_
  exact feynmanKacValue_eq_of_isRevuzPCAF hd hD hDb hμD h (isRevuzPCAF_restrict_iff.mpr hA') (hUD hx)

end Const

/-! ### The joint exit law `µ_z` (Corollary 9.12) -/

section ExitLaw

variable {U D : Set (Euc d)} {μ : Measure (Euc d)} {δ A : ℝ}

variable (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r)
  (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) (hμ : HasDecayBound μ δ A)
  (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) {A' : BrownianPath d → ℝ≥0 → ℝ≥0} (hA' : IsRevuzPCAF D μ A')

include hU hUD hA' in
/-- From `z ∈ Ū`, the law `µ_z` of `(B_T, A_T)` is a probability measure. -/
theorem isProbabilityMeasure_pcafExitLaw {z : Euc d} (hz : z ∈ closure U) :
    IsProbabilityMeasure (pcafExitLaw A' U z) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_exitLaw_map hA' hU (hUD hz))).2 inferInstance

include hU hb in
/-- From `z ∈ Ū`, the exit position `B_T` lies in `Ū`, so `µ_z` is carried by `{‖x‖ ≤ N} × [0, ∞)` for every `N` with
`Ū ⊆ B̄_N(0)`. -/
theorem pcafExitLaw_ballTime_compl (hd1 : 1 ≤ d) (hA' : IsRevuzPCAF D μ A') (hUD : closure U ⊆ D) {N : ℝ}
    (hN : closure U ⊆ closedBall (0 : Euc d) N) {z : Euc d} (hz : z ∈ closure U) :
    pcafExitLaw A' U z (ballTime d N)ᶜ = 0 := by
  rw [pcafExitLaw, Measure.map_apply_of_aemeasurable (aemeasurable_exitLaw_map hA' hU (hUD hz))
    (isClosed_ballTime N).measurableSet.compl]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_exit_mem_frontier_of_mem_closure hd1 hU hb hz] with ω hω
  simp only [mem_preimage, mem_compl_iff, ballTime, mem_ofPred_eq, not_not]
  have := hN (frontier_subset_closure hω)
  rwa [mem_closedBall, dist_zero_right] at this

include hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hA' in
/-- **Corollary 9.12 on (EB) domains, sequential form**: `z_n → z` in `Ū` implies `d_Pr(µ_{z_n}, µ_z) → 0`, where
`µ_z` is the law of `(B_T, A_T)` under `P_z` (`pcafExitLaw`), for any PCAF `A'` of `µ` on `D ⊇ Ū`. -/
theorem tendsto_levyProkhorovEDist_pcafExitLaw {zs : ℕ → Euc d} {z : Euc d} (hzs : ∀ n, zs n ∈ closure U)
    (hz : z ∈ closure U) (hlim : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun n => levyProkhorovEDist (pcafExitLaw A' U (zs n)) (pcafExitLaw A' U z)) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  have hA'D : IsRevuzPCAF D (μ.restrict D) A' := isRevuzPCAF_restrict_iff.mpr hA'
  have haem : ∀ y ∈ closure U, AEMeasurable (fun ω => (startAt y ω (pathExitTime U (startAt y ω)).toNNReal,
      A' (startAt y ω) (pathExitTime U (startAt y ω)).toNNReal)) (euclideanWienerLaw d) := fun y hy =>
    aemeasurable_exitLaw_map hA' hU (hUD hy)
  have : ∀ n, IsProbabilityMeasure (pcafExitLaw A' U (zs n)) := fun n =>
    isProbabilityMeasure_pcafExitLaw hU hUD hA' (hzs n)
  have := isProbabilityMeasure_pcafExitLaw hU hUD hA' hz
  obtain ⟨N, hN⟩ := hb.isCompact_closure.isBounded.subset_closedBall (0 : Euc d)
  have hball : ∀ y ∈ closure U, pcafExitLaw A' U y (ballTime d N)ᶜ = 0 := fun y hy =>
    pcafExitLaw_ballTime_compl hU hb hd1 hA' hUD hN hy
  obtain ⟨K, hK, hmoment⟩ := exists_lintegral_exit_le hd hDb h hA'D hU (subset_closure.trans hUD)
  have htail : ∀ (ε : ℝ≥0∞), 0 < ε → ∃ T : ℝ≥0, ∀ y ∈ closure U, pcafExitLaw A' U y {p | T < p.2} ≤ ε := by
    intro ε hε
    obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, K ≤ ε * (T : ℝ≥0∞) := by
      by_cases htop : ε = ⊤
      · refine ⟨1, ?_⟩
        rw [htop]
        simp
      · refine ⟨(K / ε).toNNReal, ?_⟩
        rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hK hε.ne'), ENNReal.mul_div_cancel hε.ne' htop]
    refine ⟨T + 1, fun y hy => ?_⟩
    have hmeas : MeasurableSet {p : Euc d × ℝ≥0 | T + 1 < p.2} := measurableSet_lt measurable_const measurable_snd
    rw [pcafExitLaw, Measure.map_apply_of_aemeasurable (haem y hy) hmeas]
    set a : BrownianPath d → ℝ≥0∞ := fun ω => (A' (startAt y ω) (pathExitTime U (startAt y ω)).toNNReal : ℝ≥0∞)
      with ha
    have haa : AEMeasurable a (euclideanWienerLaw d) := by
      refine (aemeasurable_comp_time hA'.measurable ?_ ?_).coe_nnreal_ennreal
      · filter_upwards [hA'.pathwise y (hUD hy)] with ω hω using hω.2.2.1
      · exact (isStoppingTime_pathExitTime hU y).measurable'.ennreal_toNNReal
    have hsub : (fun ω => (startAt y ω (pathExitTime U (startAt y ω)).toNNReal,
        A' (startAt y ω) (pathExitTime U (startAt y ω)).toNNReal)) ⁻¹' {p | T + 1 < p.2} ⊆
        {ω | ((T + 1 : ℝ≥0) : ℝ≥0∞) ≤ a ω} := fun ω hω => by
      simp only [mem_preimage, mem_ofPred_eq] at hω
      simp only [ha, mem_ofPred_eq]
      exact ENNReal.coe_le_coe.mpr hω.le
    have hMarkov := mul_meas_ge_le_lintegral₀ haa ((T + 1 : ℝ≥0) : ℝ≥0∞)
    have hle : ((T + 1 : ℝ≥0) : ℝ≥0∞) * euclideanWienerLaw d {ω | ((T + 1 : ℝ≥0) : ℝ≥0∞) ≤ a ω} ≤
        ε * ((T + 1 : ℝ≥0) : ℝ≥0∞) := by
      refine hMarkov.trans ((hmoment y (hUD hy)).trans (hT.trans ?_))
      gcongr
      simp
    have hpos : ((T + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
    have hfin : ((T + 1 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    refine (measure_mono hsub).trans ?_
    rw [mul_comm ε] at hle
    exact (ENNReal.mul_le_mul_iff_right hpos hfin).1 hle
  -- the Laplace transforms are Feynman–Kac values with bounded continuous boundary data
  have hkernel : ∀ (l : Euc d) (s : ℝ≥0), ∃ g : Euc d → ℝ, Continuous g ∧ (∃ M : ℝ, ∀ y, |g y| ≤ M) ∧
      ∀ y ∈ closure U, ∫ p, laplaceKernel l s p ∂pcafExitLaw A' U y = feynmanKacValue A' s g U y := by
    intro l s
    have hφ : ContinuousOn (fun y : Euc d => Real.exp (-⟪l, y⟫_ℝ)) (closure U) :=
      (Real.continuous_exp.comp (continuous_const.inner continuous_id).neg).continuousOn
    obtain ⟨g, hg, hgM, hgeq⟩ := exists_continuous_bounded_extension hb.isCompact_closure hφ
    refine ⟨g, hg, hgM, fun y hy => ?_⟩
    rw [pcafExitLaw, integral_map (haem y hy) (continuous_laplaceKernel l s).aestronglyMeasurable,
      feynmanKacValue]
    refine integral_congr_ae ?_
    filter_upwards [ae_exit_mem_frontier_of_mem_closure hd1 hU hb hy] with ω hω
    rw [hgeq _ (frontier_subset_closure hω), laplaceKernel, ← Real.exp_add]
    congr 1
    ring
  refine tendsto_levyProkhorovEDist_of_laplace (N := N) _ _ (fun n => hball _ (hzs n)) (hball _ hz) ?_ ?_
  · intro ε hε
    obtain ⟨T, hT⟩ := htail ε hε
    exact ⟨T, fun n => hT _ (hzs n), hT _ hz⟩
  · intro l s
    obtain ⟨g, hg, ⟨M, hgM⟩, heq⟩ := hkernel l s
    have hcont := continuousOn_closure_feynmanKacValue_of_isRevuzPCAF hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA
      s.coe_nonneg hg hgM hA'
    have htend : Tendsto (fun n => feynmanKacValue A' s g U (zs n)) atTop
        (𝓝 (feynmanKacValue A' s g U z)) :=
      (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hzs⟩)
    rw [heq z hz]
    exact htend.congr fun n => (heq _ (hzs n)).symm

include hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hA' in
/-- **Corollary 9.12 on (EB) domains**: `z ↦ µ_z` is continuous on `Ū` for the Lévy–Prokhorov distance. -/
theorem tendsto_nhdsWithin_levyProkhorovEDist_pcafExitLaw {z : Euc d} (hz : z ∈ closure U) :
    Tendsto (fun y => levyProkhorovEDist (pcafExitLaw A' U y) (pcafExitLaw A' U z)) (𝓝[closure U] z) (𝓝 0) := by
  classical
  refine tendsto_iff_seq_tendsto.2 fun zs hzs => ?_
  obtain ⟨hlim, hev⟩ := tendsto_nhdsWithin_iff.1 hzs
  set zs' : ℕ → Euc d := fun n => if zs n ∈ closure U then zs n else z with hzs'
  have hmem : ∀ n, zs' n ∈ closure U := fun n => by
    simp only [hzs']
    split_ifs with h
    · exact h
    · exact hz
  have heq : zs' =ᶠ[atTop] zs := by
    filter_upwards [hev] with n hn
    simp [hzs', hn]
  have hlim' : Tendsto zs' atTop (𝓝 z) := hlim.congr' heq.symm
  have := tendsto_levyProkhorovEDist_pcafExitLaw hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hA' hmem hz hlim'
  refine this.congr' ?_
  filter_upwards [heq] with n hn
  simp only [Function.comp_apply, hn]

end ExitLaw

/-! ### Uniform positivity of `A_T` (Corollary 9.13) -/

section ExitTime

variable {U D : Set (Euc d)} {μ : Measure (Euc d)} {δ A : ℝ}

variable (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r)
  (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) (hμ : HasDecayBound μ δ A)
  (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) {A' : BrownianPath d → ℝ≥0 → ℝ≥0} (hA' : IsRevuzPCAF D μ A')

include hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hA' in
/-- **Corollary 9.13 on (EB) domains, `ε`-`r` form**: for a PCAF `A'` of `µ` on `D ⊇ Ū` with full support and a compact
`K ⊆ U`, for every `η > 0` there is `r > 0` with `P_z[A'_T ≤ r] ≤ η` for all `z ∈ K`. Proof (as for balls,
`exists_measure_exit_le`): the exponentials `v_n(z) = E_z[e^{-n A'_T}]` are continuous on `Ū`
(`continuousOn_closure_feynmanKacValue_of_isRevuzPCAF` with `g ≡ 1`), decrease in `n`, and tend to `0` pointwise on `U`
(`A'_T > 0` a.s. by full support, `T > 0` from `z ∈ U`); Dini's theorem on `K`, then `P[A'_T ≤ r] ≤ e^{nr} v_n`. -/
theorem exists_measure_pcafExitTime_le (hf : HasFullSupport D A') {K : Set (Euc d)} (hK : IsCompact K)
    (hKU : K ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, euclideanWienerLaw d
      {ω | (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ) ≤ r} ≤ ENNReal.ofReal η := by
  have hd1 : 1 ≤ d := by omega
  have hτm : ∀ z, Measurable fun ω => (pathExitTime U (startAt z ω)).toNNReal := fun z =>
    (isStoppingTime_pathExitTime hU z).measurable'.ennreal_toNNReal
  have hAm : ∀ z ∈ D, AEMeasurable (fun ω => A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal)
      (euclideanWienerLaw d) := fun z hz => aemeasurable_comp_time hA'.measurable
    (by filter_upwards [hA'.pathwise z hz] with ω hω using hω.2.2.1) (hτm z)
  -- the exponentials
  set v : ℕ → Euc d → ℝ := fun n z => feynmanKacValue A' n (fun _ => (1 : ℝ)) U z with hv
  have hexpr : ∀ n z, v n z =
      ∫ ω, Real.exp (-((n : ℝ) * (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ)))
        ∂euclideanWienerLaw d := by
    intro n z
    simp only [hv, feynmanKacValue, one_mul]
  have hIm : ∀ (n : ℕ) z, z ∈ D → AEStronglyMeasurable (fun ω => Real.exp (-((n : ℝ) *
      (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ)))) (euclideanWienerLaw d) := fun n z hz =>
    (Real.measurable_exp.comp_aemeasurable (((hAm z hz).coe_nnreal_real.const_mul (n : ℝ)).neg)).aestronglyMeasurable
  have hle1 : ∀ (n : ℕ) (a : ℝ≥0), ‖Real.exp (-((n : ℝ) * (a : ℝ)))‖ ≤ 1 := fun n a => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hIi : ∀ (n : ℕ) z, z ∈ D → Integrable (fun ω => Real.exp (-((n : ℝ) *
      (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ)))) (euclideanWienerLaw d) :=
    fun n z hz => Integrable.of_bound (C := 1) (hIm n z hz) (Eventually.of_forall fun ω => hle1 n _)
  -- Dini
  have hcont : ∀ n, ContinuousOn (v n) K := fun n =>
    (continuousOn_closure_feynmanKacValue_of_isRevuzPCAF hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA
      (Nat.cast_nonneg n) continuous_const (M := 1) (fun _ => by simp) hA').mono
      (hKU.trans subset_closure)
  have hanti : ∀ z ∈ K, Antitone fun n => v n z := by
    intro z hz m n hmn
    have hzD : z ∈ D := hUD (subset_closure (hKU hz))
    simp only
    rw [hexpr m z, hexpr n z]
    refine integral_mono (hIi n z hzD) (hIi m z hzD) fun ω => ?_
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact mul_le_mul_of_nonneg_right this (NNReal.coe_nonneg _)
  have hlim : ∀ z ∈ K, Tendsto (fun n => v n z) atTop (𝓝 0) := by
    intro z hz
    have hzU := hKU hz
    have hzD : z ∈ D := hUD (subset_closure hzU)
    have hval : (fun n => v n z) = fun n : ℕ => ∫ ω, Real.exp (-((n : ℝ) *
        (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ))) ∂euclideanWienerLaw d :=
      funext fun n => hexpr n z
    rw [hval]
    have := tendsto_integral_of_dominated_convergence (μ := euclideanWienerLaw d) (f := fun _ => (0 : ℝ))
      (fun _ => (1 : ℝ)) (fun n => hIm n z hzD) (integrable_const 1)
      (fun n => Eventually.of_forall fun ω => hle1 n _) (by
        filter_upwards [hf z hzD, ae_startAt_zero z, ae_pathExitTime_ne_top hd1 hb z]
          with ω hω h0 hfin
        obtain ⟨t, ht0, ht⟩ := exists_pos_le_pathExitTime (W := U) hU (f := startAt z ω)
          (by rw [h0]; exact hzU)
        have hpos : 0 < (pathExitTime U (startAt z ω)).toNNReal := by
          refine ht0.trans_le ?_
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
          exact ht
        have ha := hω _ hpos
        have ha' : (0 : ℝ) < (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ) :=
          NNReal.coe_pos.mpr ha
        have htop : Tendsto (fun n : ℕ => (n : ℝ) *
            (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const ha'
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop))
    simpa using this
  have hDini := Antitone.tendstoUniformlyOn_of_forall_tendsto hK hcont hanti (f := fun _ => (0 : ℝ))
    continuousOn_const hlim
  rw [Metric.tendstoUniformlyOn_iff] at hDini
  obtain ⟨n, hn⟩ := (hDini (η / 2) (half_pos hη)).exists
  refine ⟨Real.log 2 / ((n : ℝ) + 1), by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity,
    fun z hz => ?_⟩
  set r : ℝ := Real.log 2 / ((n : ℝ) + 1) with hr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr0 : 0 < r := by positivity
  have hnr : (n : ℝ) * r ≤ Real.log 2 := by
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hr, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hexp2 : Real.exp ((n : ℝ) * r) ≤ 2 := by
    calc Real.exp ((n : ℝ) * r) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hnr
      _ = 2 := Real.exp_log (by norm_num)
  have hzD : z ∈ D := hUD (subset_closure (hKU hz))
  have hvz := hn z hz
  rw [Real.dist_eq, zero_sub, abs_neg, hexpr n z] at hvz
  have hfi := (hIi n z hzD).const_mul (Real.exp ((n : ℝ) * r))
  set F : BrownianPath d → ℝ := fun ω => Real.exp ((n : ℝ) * r) * Real.exp (-((n : ℝ) *
      (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ))) with hF
  have hFnn : ∀ ω, 0 ≤ F ω := fun ω => by positivity
  have hsub : {ω | (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ) ≤ r} ⊆
      {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hF]
    simp only
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (n : ℝ) * (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ) ≤ (n : ℝ) * r :=
      mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg n)
    linarith
  have hFm : AEMeasurable (fun ω => ENNReal.ofReal (F ω)) (euclideanWienerLaw d) :=
    hfi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc euclideanWienerLaw d _ ≤ euclideanWienerLaw d {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ω)} := measure_mono hsub
    _ = 1 * euclideanWienerLaw d {ω | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ω)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (F ω) ∂euclideanWienerLaw d := mul_meas_ge_le_lintegral₀ hFm 1
    _ = ENNReal.ofReal (∫ ω, F ω ∂euclideanWienerLaw d) :=
        (ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hFnn)).symm
    _ ≤ ENNReal.ofReal η := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hF, integral_const_mul]
        have h1 : 0 ≤ ∫ ω, Real.exp (-((n : ℝ) *
          (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ))) ∂euclideanWienerLaw d :=
          integral_nonneg fun ω => (Real.exp_pos _).le
        rw [abs_of_nonneg h1] at hvz
        nlinarith [Real.exp_pos ((n : ℝ) * r)]

include hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hA' in
/-- **Corollary 9.13 on (EB) domains, limit form**: `lim_{ε → 0⁺} sup_{z ∈ K} P_z[A'_T ≤ ε] = 0`. -/
theorem tendsto_iSup_measure_pcafExitTime_le (hf : HasFullSupport D A') {K : Set (Euc d)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    Tendsto (fun ε : ℝ => ⨆ z ∈ K, euclideanWienerLaw d
      {ω | (A' (startAt z ω) (pathExitTime U (startAt z ω)).toNNReal : ℝ) ≤ ε}) (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε' hε' => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε' := by
    by_cases htop : ε' = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨r, hr, hbound⟩ := exists_measure_pcafExitTime_le hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hA' hf hK hKU hη
  filter_upwards [Ioc_mem_nhdsGT hr] with ε hε
  refine iSup₂_le fun z hz => le_trans (measure_mono fun ω hω => ?_) ((hbound z hz).trans hηε)
  simp only [mem_ofPred_eq] at hω ⊢
  exact hω.trans hε.2

end ExitTime

end ParameterizedWalk.P3
