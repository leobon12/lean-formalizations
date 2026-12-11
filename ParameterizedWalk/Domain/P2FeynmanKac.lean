import ParameterizedWalk.Domain.P2Barrier
import ParameterizedWalk.Domain.P2Markov
import ParameterizedWalk.Brownian.FeynmanKacLimit
import ParameterizedWalk.Domain.DecayLemmas

/-!
# The continuous Feynman–Kac formula on (EB) domains (Paper Lemma 9.10, packet PW2-P2), part 1

For a bounded open set `U` with the uniform exterior ball condition, a bounded open `D ⊇ Ū`, measures `µ, ν ≥ 0`
with (9.1) (same `δ`), continuous bounded data `g`, and the PCAFs `A^µ = measurePCAF (µ|_D) D`,
`A^ν = measurePCAF (ν|_D) D`, the function

`u(x) = E_x[∫_0^T e^{-A^µ_t} dA^ν_t] + E_x[g(B_T) e^{-A^µ_T}]`

is continuous on `Ū`, equals `g` on `∂U` and satisfies `u + G_U[uµ] = h_g + G_U[ν]` on `U` ((9.26–27)), hence
`-Δu + uµ = ν` in `𝒟'(U)`.

Route (blueprint Remark 9.10.C, generalized from balls): the mollified problems with continuous potentials
`V_k = µ^{(2^{-k})}`, `W_k = ν^{(2^{-k})}` satisfy integral equations by the Markov property
(`fkValue_eq_sub`, `sourceValue_eq_sub`), their solutions are continuous on `Ū` (`P2Barrier`, Lemma 9.9 for
bounded densities), and they converge uniformly on `Ū` to the PCAF expressions ((9.5a)).

This file, part 1: occupation densities and the boundary-data term `u^g(x) = E_x[g(B_T) e^{-A^µ_T}]`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Occupation densities -/

section Occupation

variable {U : Set (Euc d)}

/-- Off `U`, the occupation measure vanishes. -/
theorem occupationMeasure_eq_zero_of_notMem (hU : IsOpen U) {x : Euc d} (hx : x ∉ U) :
    occupationMeasure U x = 0 := by
  rw [← Measure.measure_univ_eq_zero, occupationMeasure_univ hU]
  have hae : (fun ω => pathExitTime U (startAt x ω)) =ᵐ[euclideanWienerLaw d] fun _ => 0 := by
    filter_upwards [ae_startAt_zero x] with ω h0
    exact pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hx)
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- The measure `ψ⁺ dy` of the positive part of a density. -/
noncomputable def posPartMeasure (ψ : Euc d → ℝ) : Measure (Euc d) :=
  volume.withDensity fun y => ((ψ y).toNNReal : ℝ≥0∞)

/-- `ψ⁺ dy|_U` satisfies (9.1) for a bounded density `ψ` and bounded `U`. -/
theorem hasDecayBound_posPartMeasure_restrict (hd : 1 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {ψ : Euc d → ℝ} {M : ℝ} (hψM : ∀ y, |ψ y| ≤ M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδd : δ ≤ d) :
    HasDecayBound ((posPartMeasure ψ).restrict U) δ
      (M * max (volume.real (ball (0 : Euc d) 1)) (volume.real U)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hψM 0)
  rw [posPartMeasure, restrict_withDensity hU.measurableSet]
  refine (hasDecayBound_volume_restrict hd hb hδ0 hδd).withDensity hM0 fun y => ?_
  rw [← ENNReal.ofReal]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hψM y))

/-- For `x ∈ U`, `∫_U G_U(x,y) dσ(y)` for `σ = ψ⁺ dy` is `∫_U G_U(x,y) ψ⁺(y) dy`. -/
theorem domainGreenPotential_posPartMeasure {ψ : Euc d → ℝ} (hψ : Measurable ψ) (hU : IsOpen U)
    (x : Euc d) :
    domainGreenPotential U (posPartMeasure ψ) x = ∫ y in U, domainGreen U x y * max (ψ y) 0 := by
  rw [domainGreenPotential, posPartMeasure, setIntegral_withDensity_eq_setIntegral_smul
    hψ.real_toNNReal _ hU.measurableSet]
  refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal', mul_comm]

/-- **Green potentials of bounded densities are continuous on `Ū`** (Lemma 9.9 for `ψ dy`): for `ψ` bounded and
measurable, `x ↦ ∫ ψ dm_x` (`= ∫_U G_U(x,y) ψ(y) dy` on `U`, `0` off `U`) is continuous on `Ū` under (EB). -/
theorem continuousOn_closure_integral_occupationMeasure (hd : 2 ≤ d) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r) {ψ : Euc d → ℝ} (hψ : Measurable ψ)
    {M : ℝ} (hψM : ∀ y, |ψ y| ≤ M) :
    ContinuousOn (fun x => ∫ y, ψ y ∂occupationMeasure U x) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (1 / 2 : ℝ) ≤ d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hψM 0)
  have hψn : ∀ y, |-ψ y| ≤ M := fun y => by rw [abs_neg]; exact hψM y
  have hdec₁ := hasDecayBound_posPartMeasure_restrict hd1 hU hb hψM (by norm_num : (0 : ℝ) ≤ 1 / 2) hd'
  have hdec₂ := hasDecayBound_posPartMeasure_restrict hd1 hU hb hψn (by norm_num : (0 : ℝ) ≤ 1 / 2) hd'
  have hA0 : 0 ≤ M * max (volume.real (ball (0 : Euc d) 1)) (volume.real U) :=
    mul_nonneg hM0 (le_trans measureReal_nonneg (le_max_right _ _))
  have hc₁ := continuousOn_closure_domainGreenPotential hd hU hb hEB hdec₁ (by norm_num) (by norm_num) hA0
  have hc₂ := continuousOn_closure_domainGreenPotential hd hU hb hEB hdec₂ (by norm_num) (by norm_num) hA0
  refine (hc₁.sub hc₂).congr fun x _ => ?_
  by_cases hxU : x ∈ U
  · have hGi : Integrable (domainGreen U x) (volume.restrict U) :=
      integrable_domainGreen_volume hd hb hU subset_rfl hxU
    have hi₁ : Integrable (fun y => domainGreen U x y * max (ψ y) 0) (volume.restrict U) := by
      refine (hGi.mul_bdd (c := M) ?_ ?_)
      · exact (hψ.max measurable_const).aestronglyMeasurable
      · exact Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans (hψM y)) hM0
    have hi₂ : Integrable (fun y => domainGreen U x y * max (-ψ y) 0) (volume.restrict U) := by
      refine (hGi.mul_bdd (c := M) ?_ ?_)
      · exact (hψ.neg.max measurable_const).aestronglyMeasurable
      · exact Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans (hψn y)) hM0
    simp only [Pi.sub_apply]
    rw [integral_occupationMeasure_eq_domainGreen hd hU hb hxU, domainGreenPotential_posPartMeasure hψ hU,
      domainGreenPotential_posPartMeasure (ψ := fun y => -ψ y) hψ.neg hU, ← integral_sub hi₁ hi₂]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  · simp only [Pi.sub_apply]
    rw [occupationMeasure_eq_zero_of_notMem hU hxU, integral_zero_measure,
      domainGreenPotential_of_notMem hxU, domainGreenPotential_of_notMem hxU, sub_zero]

end Occupation

/-! ### The PCAF data of `µ|_D` -/

section Setup

variable {D : Set (Euc d)} {μ : Measure (Euc d)} {δ A : ℝ}

/-- The PCAF construction applies to `µ|_D`: no mass off `D`, the decay condition (1.14) on `D`, finiteness. -/
theorem setup_restrict (hd : 1 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : HasDecayBound μ δ A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) :
    (μ.restrict D) Dᶜ = 0 ∧ DecayCondition D (μ.restrict D) δ A ∧ IsFiniteMeasure (μ.restrict D) := by
  have h0 : (μ.restrict D) Dᶜ = 0 := by
    rw [Measure.restrict_apply' hD.measurableSet, compl_inter_self, measure_empty]
  have h1 := hμ.decayCondition hδ0 hδ1 hA D
  exact ⟨h0, h1, (h1.setup hd hDb h0).1⟩

end Setup

/-! ### The boundary-data term `u^g(x) = E_x[g(B_T) e^{-A^µ_T}]` -/

section GTerm

variable {U D : Set (Euc d)} {μ : Measure (Euc d)} {δ A : ℝ} {g : Euc d → ℝ}

/-- Off `U`, `E_x[g(B_T) e^{-cA_T}] = g(x)` (the exit time vanishes, `A_0 = 0`). -/
theorem feynmanKacValue_measurePCAF_of_notMem {c : ℝ} {x : Euc d} (hx : x ∉ U) :
    feynmanKacValue (measurePCAF μ D) c g U x = g x := by
  have hae : (fun ω => g (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) *
      Real.exp (-(c * (measurePCAF μ D (startAt x ω) (pathExitTime U (startAt x ω)).toNNReal : ℝ))))
      =ᵐ[euclideanWienerLaw d] fun _ => g x := by
    filter_upwards [ae_startAt_zero x] with ω h0
    have hτ : pathExitTime U (startAt x ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hx)
    simp [hτ, h0]
  rw [feynmanKacValue, integral_congr_ae hae]
  simp

/-- `|E_x[g(B_T) e^{-cA_T}]| ≤ sup |g|` for `c ≥ 0`. -/
theorem abs_feynmanKacValue_le' {A' : BrownianPath d → ℝ≥0 → ℝ≥0} {c : ℝ} (hc : 0 ≤ c) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (x : Euc d) : |feynmanKacValue A' c g U x| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := euclideanWienerLaw d)
    (f := fun ω => g (startAt x ω (pathExitTime U (startAt x ω)).toNNReal) *
      Real.exp (-(c * (A' (startAt x ω) (pathExitTime U (startAt x ω)).toNNReal : ℝ))))
    (C := M) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h0 : 0 ≤ c * (A' (startAt x ω) (pathExitTime U (startAt x ω)).toNNReal : ℝ) :=
        mul_nonneg hc (NNReal.coe_nonneg _)
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans (hM _))
  simpa [feynmanKacValue, probReal_univ] using this

variable (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r)
  (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) (hμ : HasDecayBound μ δ A)
  (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (hg : Continuous g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M)
include hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hg hgM

omit hUD in
/-- The mollified boundary-data terms `u^g_k` are continuous on `Ū`. -/
theorem continuousOn_closure_fkValue (k : ℕ) :
    ContinuousOn (fkValue (fkPotential (μ.restrict D) 1 k) g U) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  have hVc := continuous_fkPotential (μ := μ.restrict D) (c := 1) hd1 k
  have hV0 := fkPotential_nonneg (μ := μ.restrict D) hd1 zero_le_one k
  have hVC := fkPotential_le (μ := μ.restrict D) hd1 zero_le_one k
  set V := fkPotential (μ.restrict D) 1 k with hV
  set C := 1 * (regularizedLaplacian d (dyadicScale k) 0 * (μ.restrict D).real univ) with hC
  have hC0 : 0 ≤ C := (hV0 0).trans (hVC 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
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

/-- **`u^g` is continuous on `Ū`** (uniform limit of `u^g_k`, (9.5a)). -/
theorem continuousOn_closure_feynmanKacValue :
    ContinuousOn (feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨e, he0, he⟩ := exists_abs_fkValue_sub_le hd hD hDb hμD h zero_le_one hg.measurable hgM hU
    (subset_closure.trans hUD)
  have hunif : TendstoUniformlyOn (fun k => fkValue (fkPotential (μ.restrict D) 1 k) g U)
      (feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U) atTop (closure U) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk y hy
    rw [Real.dist_eq, abs_sub_comm]
    exact (he k y (hUD hy)).trans_lt hk
  exact hunif.continuousOn (Frequently.of_forall fun k =>
    continuousOn_closure_fkValue hd hU hb hEB hD hDb hμ hδ0 hδ1 hA hg hgM k)

/-- `u^g` is continuous on `ℝ^d` (it is `g` off `U`). -/
theorem continuous_feynmanKacValue_of_hasExteriorBalls :
    Continuous (feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U) := by
  have hcl := continuousOn_closure_feynmanKacValue hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hg hgM
  have hout : ContinuousOn (feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U) Uᶜ :=
    hg.continuousOn.congr fun y hy => feynmanKacValue_measurePCAF_of_notMem hy
  have hun : closure U ∪ Uᶜ = univ := by
    rw [eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ U
    · exact Or.inl (subset_closure hy)
    · exact Or.inr hy
  have := hcl.union_of_isClosed hout isClosed_closure hU.isClosed_compl
  rw [hun] at this
  exact continuousOn_univ.1 this

/-- **The integral equation for `u^g`** ((9.26–27) for `ν = 0`): `u^g + G_U[u^g µ] = h_g` on `U`, where
`h_g = E_·[g(B_T)]` is the harmonic extension of `g`. -/
theorem feynmanKacValue_add_eq_exitExpectation {x : Euc d} (hx : x ∈ U) :
    feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U x +
        ∫ y in U, domainGreen U x y * feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U y ∂μ =
      exitExpectation U g x := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, h, hfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  have hUD' : U ⊆ D := subset_closure.trans hUD
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  obtain ⟨e, he0, he⟩ := exists_abs_fkValue_sub_le hd hD hDb hμD h zero_le_one hg.measurable hgM hU hUD'
  set u := feynmanKacValue (measurePCAF (μ.restrict D) D) 1 g U with hu
  have huc : Continuous u :=
    continuous_feynmanKacValue_of_hasExteriorBalls hd hU hb hEB hD hDb hUD hμ hδ0 hδ1 hA hg hgM
  have hub : ∀ y, |u y| ≤ M := abs_feynmanKacValue_le' zero_le_one hgM
  set uk : ℕ → Euc d → ℝ := fun k => fkValue (fkPotential (μ.restrict D) 1 k) g U with huk
  set m := occupationMeasure U x with hm
  have hmfin : IsFiniteMeasure m := isFiniteMeasure_occupationMeasure hd1 hU hb x
  have hmW : ∀ᵐ y ∂m, y ∈ U := by
    rw [ae_iff]
    exact occupationMeasure_compl hU x
  have hdens : ∀ k, Continuous (measureDensity (μ.restrict D) (dyadicScale k)) := fun k =>
    continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hdbd : ∀ k y, |measureDensity (μ.restrict D) (dyadicScale k) y| ≤
      regularizedLaplacian d (dyadicScale k) 0 * (μ.restrict D).real univ := fun k y => by
    rw [abs_of_nonneg (measureDensity_nonneg hd1 (dyadicScale_ne_zero k) y)]
    exact measureDensity_le hd1 (dyadicScale_ne_zero k) y
  have hdi : ∀ k, Integrable (measureDensity (μ.restrict D) (dyadicScale k)) m := fun k =>
    Integrable.of_bound (C := regularizedLaplacian d (dyadicScale k) 0 * (μ.restrict D).real univ)
      (hdens k).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hdbd k y)
  have hukm : ∀ k, Measurable (uk k) := fun k =>
    measurable_fkValue (continuous_fkPotential hd1 k) hg.measurable hU
  have hukb : ∀ k y, |uk k y| ≤ M := fun k y => abs_fkValue_le (fkPotential_nonneg hd1 zero_le_one k) hgM y
  have hi₁ : ∀ k, Integrable (fun y => uk k y * measureDensity (μ.restrict D) (dyadicScale k) y) m := fun k => by
    refine (hdi k).bdd_mul (c := M) (hukm k).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hukb k y
  have hi₂ : ∀ k, Integrable (fun y => u y * measureDensity (μ.restrict D) (dyadicScale k) y) m := fun k => by
    refine (hdi k).bdd_mul (c := M) huc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hub y
  have heq : ∀ k, uk k x = exitExpectation U g x -
      ∫ y, uk k y * measureDensity (μ.restrict D) (dyadicScale k) y ∂m := by
    intro k
    rw [huk]
    simp only
    rw [fkValue_eq_sub hd1 (continuous_fkPotential hd1 k) (fkPotential_nonneg hd1 zero_le_one k)
      (fkPotential_le hd1 zero_le_one k) hg.measurable hgM hU hb x]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [fkPotential, one_mul]
    ring
  have hLeft : Tendsto (fun k => uk k x) atTop (𝓝 (u x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) he0
    rw [Real.norm_eq_abs]
    exact he k x (hUD' hx)
  have hT1 : Tendsto (fun k => ∫ y, u y * measureDensity (μ.restrict D) (dyadicScale k) y ∂m) atTop
      (𝓝 (∫ y in U, domainGreen U x y * u y ∂(μ.restrict D))) :=
    tendsto_integral_mul_density_occupationMeasure hd hD hDb hμD h hU hUD' hx huc hub
  have hT2 : Tendsto (fun k => ∫ y, measureDensity (μ.restrict D) (dyadicScale k) y ∂m) atTop
      (𝓝 (∫ y in U, domainGreen U x y * 1 ∂(μ.restrict D))) := by
    have := tendsto_integral_mul_density_occupationMeasure hd hD hDb hμD h hU hUD' hx
      (ψ := fun _ => (1 : ℝ)) continuous_const (M := 1) (by simp)
    simpa using this
  have hT3 : Tendsto (fun k => ∫ y, uk k y * measureDensity (μ.restrict D) (dyadicScale k) y ∂m) atTop
      (𝓝 (∫ y in U, domainGreen U x y * u y ∂(μ.restrict D))) := by
    have hdiffint : Tendsto (fun k => (∫ y, uk k y * measureDensity (μ.restrict D) (dyadicScale k) y ∂m) -
        ∫ y, u y * measureDensity (μ.restrict D) (dyadicScale k) y ∂m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb' : Tendsto (fun k => e k * ∫ y, measureDensity (μ.restrict D) (dyadicScale k) y ∂m) atTop
          (𝓝 0) := by
        simpa using he0.mul hT2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb'
      rw [← integral_sub (hi₁ k) (hi₂ k)]
      refine (norm_integral_le_of_norm_le ((hdi k).const_mul (e k)) ?_).trans
        (le_of_eq (integral_const_mul _ _))
      filter_upwards [hmW] with y hy
      have hd0 := measureDensity_nonneg (μ := μ.restrict D) hd1 (dyadicScale_ne_zero k) y
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_right (he k y (hUD' hy)) hd0
    simpa using hdiffint.add hT1
  have hRight := (tendsto_const_nhds (x := exitExpectation U g x)).sub hT3
  have hlim := tendsto_nhds_unique (hLeft.congr heq) hRight
  have hres : ∫ y in U, domainGreen U x y * u y ∂(μ.restrict D) = ∫ y in U, domainGreen U x y * u y ∂μ := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.2 hUD']
  rw [hlim, hres]
  ring

end GTerm

end ParameterizedWalk
