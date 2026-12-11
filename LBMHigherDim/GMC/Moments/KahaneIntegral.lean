import LBMHigherDim.GMC.Moments.KahaneFinite
import LBMHigherDim.GMC.Moments.Gamma

/-!
# Kahane's convexity inequality for Wick chaos masses (blueprint L1, Cor L1.6; L1B, Lemma L1B.1)

Setting: `E` a separable metric space, `ν` a finite Borel measure carried by a compact set `K` (`ν Kᶜ = 0`), `X`, `Y`
centred Gaussian fields on `E` (`IsCGField`) with continuous covariance functions `C_X`, `C_Y`, and `C_X ≤ C_Y + c` on
`K × K` (`c ≥ 0`). With `I^X = ∫ e^{X(t) − C_X(t,t)/2} ν(dt)` (`chaosMass`):

* `integral_chaosMass_rpow_le` / `lintegral_chaosMass_rpow_le`: `E (I^X)^q ≤ e^{q(q−1)c/2} E (I^Y)^q` for `q ≥ 1`;
* `integral_exp_neg_chaosMass_le`: `E e^{−s I^X} ≤ E e^{−s e^{G − c/2} I^Y}`, `G ~ N(0,c)` independent (Laplace form);
* `lintegral_chaosMass_rpow_neg_le`: `E (I^X)^{−q} ≤ e^{q(q+1)c/2} E (I^Y)^{−q}` in `[0, ∞]` for `q > 0`.

`c = 0` is Cor L1.6 / Lemma L1B.1 as printed; the constant `c` is the comparison "up to an additive constant" used in
Lemma L1.15 and Lemma L1B.2 (there realized by the independent Gaussian `√c N`).

Proof (Cor L1.6): Riemann sums over the selectors `SimpleFunc.nearestPt e N` of a dense sequence `e` of `K`
(`KahaneFinite.lean`), `L²` convergence by dominated convergence (`tendsto_lintegral_sq_riemann`), uniform moment bounds by
Jensen (`WickMass.lean`), and `Converge.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
variable {X : Ω → E → ℝ} {C : E → E → ℝ}

theorem ae_mem_of_compl_eq_zero {ν : Measure E} {K : Set E} (hνK : ν Kᶜ = 0) : ∀ᵐ t ∂ν, t ∈ K :=
  ae_iff.2 (by rw [← hνK]; rfl)

/-- **`L²` convergence of the Riemann sums** (blueprint L1, proof of Cor L1.6). -/
theorem tendsto_lintegral_sq_riemann (hX : IsCGField P X C) (hC : Continuous (Function.uncurry C))
    {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} (hK : IsCompact K) (hνK : ν Kᶜ = 0) {e : ℕ → E}
    (he : ∀ n, e n ∈ K) (hKe : K ⊆ closure (range e)) :
    Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal (((chaosMassAt ν C (SimpleFunc.nearestPt e N) (X ω)).toReal -
      (chaosMass ν C (X ω)).toReal) ^ 2) ∂P) atTop (𝓝 0) := by
  set π : ℕ → E → E := fun N => SimpleFunc.nearestPt e N with hπ
  have hπK : ∀ N t, π N t ∈ K := fun N t => by
    obtain ⟨n, hn⟩ := nearestPt_mem_range e N t
    rw [hπ]; simp only; rw [← hn]; exact he n
  have hCm : Measurable (Function.uncurry C) := hC.measurable
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ K ×ˢ K, C p.1 p.2 ≤ M := by
    obtain ⟨M, hM⟩ := (hK.prod hK).exists_bound_of_continuousOn hC.continuousOn
    exact ⟨M, fun p hp => (le_abs_self _).trans (by have := hM p hp; rwa [Real.norm_eq_abs] at this)⟩
  set F : ℕ → E → ℝ≥0∞ := fun N t => ENNReal.ofReal (Real.exp (C (π N t) (π N t)) -
    2 * Real.exp (C (π N t) t) + Real.exp (C t t)) with hF
  have hbound : ∀ N, ∫⁻ ω, ENNReal.ofReal (((chaosMassAt ν C (π N) (X ω)).toReal -
      (chaosMass ν C (X ω)).toReal) ^ 2) ∂P ≤ ν univ * ∫⁻ t, F N t ∂ν := fun N =>
    hX.lintegral_sq_toReal_sub_le (ν := ν) (SimpleFunc.measurable _) measurable_id
  have hFm : ∀ N, Measurable (F N) := fun N => by
    have h1 : Measurable fun t => C (π N t) (π N t) :=
      hCm.comp ((SimpleFunc.measurable _).prodMk (SimpleFunc.measurable _))
    have h2 : Measurable fun t => C (π N t) t := hCm.comp ((SimpleFunc.measurable _).prodMk measurable_id)
    have h3 : Measurable fun t => C t t := hCm.comp (measurable_id.prodMk measurable_id)
    exact ENNReal.measurable_ofReal.comp (((Real.measurable_exp.comp h1).sub
      ((Real.measurable_exp.comp h2).const_mul 2)).add (Real.measurable_exp.comp h3))
  have hFle : ∀ N, ∀ᵐ t ∂ν, F N t ≤ ENNReal.ofReal (2 * Real.exp M) := fun N => by
    filter_upwards [ae_mem_of_compl_eq_zero hνK] with t ht
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Real.exp_le_exp.2 (hM (π N t, π N t) ⟨hπK N t, hπK N t⟩)
    have h3 := Real.exp_le_exp.2 (hM (t, t) ⟨ht, ht⟩)
    have h2 := Real.exp_pos (C (π N t) t)
    linarith
  have hFlim : ∀ᵐ t ∂ν, Tendsto (fun N => F N t) atTop (𝓝 0) := by
    filter_upwards [ae_mem_of_compl_eq_zero hνK] with t ht
    have hπt : Tendsto (fun N => π N t) atTop (𝓝 t) := SimpleFunc.tendsto_nearestPt (hKe ht)
    have hc1 : Tendsto (fun N => C (π N t) (π N t)) atTop (𝓝 (C t t)) :=
      (hC.tendsto (t, t)).comp (hπt.prodMk_nhds hπt)
    have hc2 : Tendsto (fun N => C (π N t) t) atTop (𝓝 (C t t)) :=
      (hC.tendsto (t, t)).comp (hπt.prodMk_nhds tendsto_const_nhds)
    have hlim : Tendsto (fun N => Real.exp (C (π N t) (π N t)) - 2 * Real.exp (C (π N t) t) +
        Real.exp (C t t)) atTop (𝓝 (Real.exp (C t t) - 2 * Real.exp (C t t) + Real.exp (C t t))) :=
      (((Real.continuous_exp.tendsto _).comp hc1).sub
        (((Real.continuous_exp.tendsto _).comp hc2).const_mul 2)).add tendsto_const_nhds
    have : Real.exp (C t t) - 2 * Real.exp (C t t) + Real.exp (C t t) = 0 := by ring
    rw [this] at hlim
    have := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    rw [ENNReal.ofReal_zero] at this
    exact this
  have hDCT := tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal (2 * Real.exp M))
    (fun N => (hFm N).aemeasurable) hFle
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hFlim
  rw [lintegral_zero] at hDCT
  have hR : Tendsto (fun N => ν univ * ∫⁻ t, F N t ∂ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hDCT (Or.inr (measure_ne_top ν univ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ => zero_le) hbound

/-- Uniform moment bounds for the real Wick masses over selectors carried by `K`. -/
theorem chaosMassAt_toReal_bounds (hX : IsCGField P X C) {ν : Measure E} [IsFiniteMeasure ν] {σ : E → E}
    (hσ : Measurable σ) {M : ℝ} (hM : ∀ᵐ t ∂ν, C (σ t) (σ t) ≤ M) {q : ℝ} (hq : 1 ≤ q) :
    Measurable (fun ω => (chaosMassAt ν C σ (X ω)).toReal) ∧
    Integrable (fun ω => (chaosMassAt ν C σ (X ω)).toReal ^ q) P ∧
    ∫⁻ ω, ENNReal.ofReal ((chaosMassAt ν C σ (X ω)).toReal ^ (2 * q - 2)) ∂P ≤
      1 + ν univ ^ (max 1 (2 * q - 2)) *
        ENNReal.ofReal (Real.exp ((max 1 (2 * q - 2) ^ 2 - max 1 (2 * q - 2)) * M / 2)) := by
  have hP := hX.isProbabilityMeasure
  have hm := (hX.measurable_chaosMassAt (ν := ν) hσ).ennreal_toReal
  have hofReal : ∀ (p : ℝ), 0 ≤ p → ∀ ω, ENNReal.ofReal ((chaosMassAt ν C σ (X ω)).toReal ^ p) ≤
      chaosMassAt ν C σ (X ω) ^ p := fun p hp ω => by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp
  refine ⟨hm, ?_, ?_⟩
  · have hq0 : 0 ≤ q := by linarith
    refine (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun ω => Real.rpow_nonneg ENNReal.toReal_nonneg _)).1 ?_
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono (hofReal q hq0)).trans
      (hX.lintegral_chaosMassAt_rpow_le hσ hM hq))
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 (measure_ne_top _ _)) ENNReal.ofReal_ne_top
  · set p' := max 1 (2 * q - 2)
    have hp' : 1 ≤ p' := le_max_left _ _
    have hpt : ∀ ω, ENNReal.ofReal ((chaosMassAt ν C σ (X ω)).toReal ^ (2 * q - 2)) ≤
        1 + chaosMassAt ν C σ (X ω) ^ p' := fun ω => by
      set x := (chaosMassAt ν C σ (X ω)).toReal
      have hx : 0 ≤ x := ENNReal.toReal_nonneg
      rcases le_total x 1 with h1 | h1
      · refine le_trans ?_ le_self_add
        rw [ENNReal.ofReal_le_one]
        exact Real.rpow_le_one hx h1 (by linarith)
      · refine le_trans ?_ le_add_self
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hofReal p' (by linarith) ω)
        exact Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)
    calc ∫⁻ ω, ENNReal.ofReal ((chaosMassAt ν C σ (X ω)).toReal ^ (2 * q - 2)) ∂P
        ≤ ∫⁻ ω, (1 + chaosMassAt ν C σ (X ω) ^ p') ∂P := lintegral_mono hpt
      _ = 1 + ∫⁻ ω, chaosMassAt ν C σ (X ω) ^ p' ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ _ := add_le_add le_rfl (hX.lintegral_chaosMassAt_rpow_le hσ hM hp')

theorem exists_diag_bound {K : Set E} (hK : IsCompact K) (hC : Continuous (Function.uncurry C)) :
    ∃ M, ∀ t ∈ K, C t t ≤ M := by
  obtain ⟨M, hM⟩ := (hK.prod hK).exists_bound_of_continuousOn hC.continuousOn
  exact ⟨M, fun t ht => (le_abs_self _).trans (by have := hM (t, t) ⟨ht, ht⟩; rwa [Real.norm_eq_abs] at this)⟩

theorem nearestPt_mem {K : Set E} {e : ℕ → E} (he : ∀ n, e n ∈ K) (N : ℕ) (t : E) :
    SimpleFunc.nearestPt e N t ∈ K := by
  obtain ⟨n, hn⟩ := nearestPt_mem_range e N t
  rw [← hn]; exact he n

/-- Convergence of the `q`-th moments of the Riemann sums (`q ≥ 1`). -/
theorem tendsto_integral_rpow_riemann (hX : IsCGField P X C) (hC : Continuous (Function.uncurry C))
    {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} (hK : IsCompact K) (hνK : ν Kᶜ = 0) {e : ℕ → E}
    (he : ∀ n, e n ∈ K) (hKe : K ⊆ closure (range e)) {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun N => ∫ ω, (chaosMassAt ν C (SimpleFunc.nearestPt e N) (X ω)).toReal ^ q ∂P) atTop
      (𝓝 (∫ ω, (chaosMass ν C (X ω)).toReal ^ q ∂P)) := by
  have hP := hX.isProbabilityMeasure
  obtain ⟨M, hM⟩ := exists_diag_bound hK hC
  have hA := fun N => chaosMassAt_toReal_bounds hX (ν := ν) (SimpleFunc.measurable (SimpleFunc.nearestPt e N))
    (M := M) (Eventually.of_forall fun t => hM _ (nearestPt_mem he N t)) hq
  have hB := chaosMassAt_toReal_bounds hX (ν := ν) measurable_id (M := M)
    ((ae_mem_of_compl_eq_zero hνK).mono fun t ht => hM t ht) hq
  refine tendsto_integral_rpow_of_sq (fun N ω => ENNReal.toReal_nonneg) (fun ω => ENNReal.toReal_nonneg)
    (fun N => (hA N).1) hB.1 (tendsto_lintegral_sq_riemann hX hC hK hνK he hKe) hq ?_ (fun N => (hA N).2.2)
    hB.2.2 (fun N => (hA N).2.1) hB.2.1
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)) ENNReal.ofReal_ne_top⟩

/-- Convergence of the Laplace transforms of the Riemann sums. -/
theorem tendsto_integral_exp_neg_riemann (hX : IsCGField P X C) (hC : Continuous (Function.uncurry C))
    {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} (hK : IsCompact K) (hνK : ν Kᶜ = 0) {e : ℕ → E}
    (he : ∀ n, e n ∈ K) (hKe : K ⊆ closure (range e)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N => ∫ ω, Real.exp (-(s * (chaosMassAt ν C (SimpleFunc.nearestPt e N) (X ω)).toReal)) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-(s * (chaosMass ν C (X ω)).toReal)) ∂P)) := by
  have hP := hX.isProbabilityMeasure
  exact tendsto_integral_exp_neg_of_sq (fun N ω => ENNReal.toReal_nonneg) (fun ω => ENNReal.toReal_nonneg)
    (fun N => (hX.measurable_chaosMassAt (ν := ν) (SimpleFunc.measurable _)).ennreal_toReal)
    (hX.measurable_chaosMassAt (ν := ν) measurable_id).ennreal_toReal
    (tendsto_lintegral_sq_riemann hX hC hK hνK he hKe) hs

variable {Y : Ω' → E → ℝ} {CX CY : E → E → ℝ}

theorem eq_zero_of_compl_empty {ν : Measure E} {K : Set E} (hνK : ν Kᶜ = 0) (hK : K = ∅) : ν = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← compl_empty, ← hK]; exact hνK

/-- **Kahane's convexity inequality for Wick chaos masses, `q ≥ 1`, comparison up to `+c`** (blueprint L1, Cor L1.6). -/
theorem integral_chaosMass_rpow_le {q : ℝ} (hq : 1 ≤ q) {ν : Measure E} [IsFiniteMeasure ν] {K : Set E}
    (hK : IsCompact K) (hνK : ν Kᶜ = 0) (hX : IsCGField P X CX) (hY : IsCGField P' Y CY)
    (hCX : Continuous (Function.uncurry CX)) (hCY : Continuous (Function.uncurry CY)) (c : ℝ≥0)
    (hcov : ∀ s ∈ K, ∀ t ∈ K, CX s t ≤ CY s t + c) :
    ∫ ω, (chaosMass ν CX (X ω)).toReal ^ q ∂P ≤
      Real.exp (q * (q - 1) * c / 2) * ∫ ω, (chaosMass ν CY (Y ω)).toReal ^ q ∂P' := by
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · have hν := eq_zero_of_compl_empty hνK hKe
    subst hν
    simp [chaosMass, chaosMassAt, Real.zero_rpow (by linarith : q ≠ 0)]
  obtain ⟨e, he, hKe⟩ := exists_dense_seq_of_isCompact hK hKne
  have hfin : ∀ N, ∫ ω, (chaosMassAt ν CX (SimpleFunc.nearestPt e N) (X ω)).toReal ^ q ∂P ≤
      Real.exp (q * (q - 1) * c / 2) * ∫ ω, (chaosMassAt ν CY (SimpleFunc.nearestPt e N) (Y ω)).toReal ^ q ∂P' :=
    fun N => by
    simp_rw [toReal_chaosMassAt_nearestPt]
    refine kahane_riemannSum_rpow hq _ (fun y => measureReal_nonneg) hX hY c fun y hy y' hy' => ?_
    obtain ⟨t, rfl⟩ := (SimpleFunc.mem_range.1 hy)
    obtain ⟨t', rfl⟩ := (SimpleFunc.mem_range.1 hy')
    exact hcov _ (nearestPt_mem he N t) _ (nearestPt_mem he N t')
  exact le_of_tendsto_of_tendsto' (tendsto_integral_rpow_riemann hX hCX hK hνK he hKe hq)
    ((tendsto_integral_rpow_riemann hY hCY hK hνK he hKe hq).const_mul _) hfin

theorem lintegral_chaosMass_rpow_eq {ν : Measure E} [IsFiniteMeasure ν] (hX : IsCGField P X C) {q : ℝ} (hq : 0 ≤ q)
    (hint : Integrable (fun ω => (chaosMass ν C (X ω)).toReal ^ q) P) :
    ∫⁻ ω, chaosMass ν C (X ω) ^ q ∂P = ENNReal.ofReal (∫ ω, (chaosMass ν C (X ω)).toReal ^ q ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => Real.rpow_nonneg
    ENNReal.toReal_nonneg _)]
  refine lintegral_congr_ae ((hX.ae_chaosMassAt_lt_top (ν := ν) measurable_id).mono fun ω hω => ?_)
  simp only
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq]
  exact congrArg (· ^ q) (ENNReal.ofReal_toReal hω.ne).symm

/-- **Kahane's convexity inequality for Wick chaos masses, `q ≥ 1`, in `[0, ∞]`** (blueprint L1, Cor L1.6). -/
theorem lintegral_chaosMass_rpow_le {q : ℝ} (hq : 1 ≤ q) {ν : Measure E} [IsFiniteMeasure ν] {K : Set E}
    (hK : IsCompact K) (hνK : ν Kᶜ = 0) (hX : IsCGField P X CX) (hY : IsCGField P' Y CY)
    (hCX : Continuous (Function.uncurry CX)) (hCY : Continuous (Function.uncurry CY)) (c : ℝ≥0)
    (hcov : ∀ s ∈ K, ∀ t ∈ K, CX s t ≤ CY s t + c) :
    ∫⁻ ω, chaosMass ν CX (X ω) ^ q ∂P ≤
      ENNReal.ofReal (Real.exp (q * (q - 1) * c / 2)) * ∫⁻ ω, chaosMass ν CY (Y ω) ^ q ∂P' := by
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  obtain ⟨MX, hMX⟩ := exists_diag_bound hK hCX
  obtain ⟨MY, hMY⟩ := exists_diag_bound hK hCY
  have hiX := (chaosMassAt_toReal_bounds hX (ν := ν) measurable_id (M := MX)
    ((ae_mem_of_compl_eq_zero hνK).mono fun t ht => hMX t ht) hq).2.1
  have hiY := (chaosMassAt_toReal_bounds hY (ν := ν) measurable_id (M := MY)
    ((ae_mem_of_compl_eq_zero hνK).mono fun t ht => hMY t ht) hq).2.1
  rw [lintegral_chaosMass_rpow_eq hX (by linarith) hiX, lintegral_chaosMass_rpow_eq hY (by linarith) hiY,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (integral_chaosMass_rpow_le hq hK hνK hX hY hCX hCY c hcov)

theorem lintegral_ofReal_exp_sq_gaussian_ne_top (c : ℝ≥0) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (w - c / 2) ^ 2) ∂(gaussianReal 0 c) ≠ ⊤ := by
  have hi : Integrable (fun w : ℝ => Real.exp (-(c : ℝ)) * Real.exp (2 * w)) (gaussianReal 0 c) :=
    (integrable_exp_mul_gaussianReal 2).const_mul _
  have : ∀ w : ℝ, Real.exp (w - c / 2) ^ 2 = Real.exp (-(c : ℝ)) * Real.exp (2 * w) := fun w => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  simp_rw [this]
  exact hi.lintegral_lt_top.ne

/-- **Kahane's inequality for Laplace transforms of Wick chaos masses, comparison up to `+c`** (blueprint L1B,
Lemma L1B.1; `c = 0` is the printed form, `G = 0` a.s.): `E e^{−s I^X} ≤ E e^{−s e^{G − c/2} I^Y}`, `G ~ N(0, c)`. -/
theorem integral_exp_neg_chaosMass_le {s : ℝ} (hs : 0 ≤ s) {ν : Measure E} [IsFiniteMeasure ν] {K : Set E}
    (hK : IsCompact K) (hνK : ν Kᶜ = 0) (hX : IsCGField P X CX) (hY : IsCGField P' Y CY)
    (hCX : Continuous (Function.uncurry CX)) (hCY : Continuous (Function.uncurry CY)) (c : ℝ≥0)
    (hcov : ∀ s ∈ K, ∀ t ∈ K, CX s t ≤ CY s t + c) :
    ∫ ω, Real.exp (-(s * (chaosMass ν CX (X ω)).toReal)) ∂P ≤
      ∫ z, Real.exp (-(s * (Real.exp (z.2 - c / 2) * (chaosMass ν CY (Y z.1)).toReal)))
        ∂(P'.prod (gaussianReal 0 c)) := by
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · have hν := eq_zero_of_compl_empty hνK hKe
    subst hν
    simp [chaosMass, chaosMassAt]
  obtain ⟨e, he, hKe⟩ := exists_dense_seq_of_isCompact hK hKne
  have hfin : ∀ N, ∫ ω, Real.exp (-(s * (chaosMassAt ν CX (SimpleFunc.nearestPt e N) (X ω)).toReal)) ∂P ≤
      ∫ z, Real.exp (-(s * (Real.exp (z.2 - c / 2) *
        (chaosMassAt ν CY (SimpleFunc.nearestPt e N) (Y z.1)).toReal))) ∂(P'.prod (gaussianReal 0 c)) := fun N => by
    simp_rw [toReal_chaosMassAt_nearestPt]
    refine kahane_riemannSum_laplace hs _ (fun y => measureReal_nonneg) hX hY c fun y hy y' hy' => ?_
    obtain ⟨t, rfl⟩ := (SimpleFunc.mem_range.1 hy)
    obtain ⟨t', rfl⟩ := (SimpleFunc.mem_range.1 hy')
    exact hcov _ (nearestPt_mem he N t) _ (nearestPt_mem he N t')
  -- the comparison side on the product space
  set A : ℕ → Ω' → ℝ := fun N ω => (chaosMassAt ν CY (SimpleFunc.nearestPt e N) (Y ω)).toReal
  set B : Ω' → ℝ := fun ω => (chaosMass ν CY (Y ω)).toReal
  have hAm : ∀ N, Measurable (A N) := fun N =>
    (hY.measurable_chaosMassAt (ν := ν) (SimpleFunc.measurable _)).ennreal_toReal
  have hBm : Measurable B := (hY.measurable_chaosMassAt (ν := ν) measurable_id).ennreal_toReal
  have hgm : Measurable fun w : ℝ => Real.exp (w - c / 2) := by fun_prop
  have hL2 : Tendsto (fun N => ∫⁻ z, ENNReal.ofReal ((Real.exp (z.2 - c / 2) * A N z.1 -
      Real.exp (z.2 - c / 2) * B z.1) ^ 2) ∂(P'.prod (gaussianReal 0 c))) atTop (𝓝 0) := by
    have he2 : ∀ N, ∫⁻ z, ENNReal.ofReal ((Real.exp (z.2 - c / 2) * A N z.1 -
        Real.exp (z.2 - c / 2) * B z.1) ^ 2) ∂(P'.prod (gaussianReal 0 c)) =
        (∫⁻ ω, ENNReal.ofReal ((A N ω - B ω) ^ 2) ∂P') *
          ∫⁻ w, ENNReal.ofReal (Real.exp (w - c / 2) ^ 2) ∂(gaussianReal 0 c) := fun N => by
      have hf : AEMeasurable (fun ω => ENNReal.ofReal ((A N ω - B ω) ^ 2)) P' :=
        (ENNReal.measurable_ofReal.comp (((hAm N).sub hBm).pow_const 2)).aemeasurable
      have hg : AEMeasurable (fun w : ℝ => ENNReal.ofReal (Real.exp (w - c / 2) ^ 2)) (gaussianReal 0 c) :=
        (ENNReal.measurable_ofReal.comp (hgm.pow_const 2)).aemeasurable
      rw [← lintegral_prod_mul hf hg]
      refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    simp_rw [he2]
    have := ENNReal.Tendsto.mul_const (tendsto_lintegral_sq_riemann hY hCY hK hνK he hKe)
      (Or.inr (lintegral_ofReal_exp_sq_gaussian_ne_top c)) (b := ∫⁻ w, ENNReal.ofReal
        (Real.exp (w - c / 2) ^ 2) ∂(gaussianReal 0 c))
    simpa using this
  have hlimY := tendsto_integral_exp_neg_of_sq (P := P'.prod (gaussianReal 0 c))
    (a := fun N z => Real.exp (z.2 - c / 2) * A N z.1) (b := fun z => Real.exp (z.2 - c / 2) * B z.1)
    (fun N z => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    (fun z => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    (fun N => (hgm.comp measurable_snd).mul ((hAm N).comp measurable_fst))
    ((hgm.comp measurable_snd).mul (hBm.comp measurable_fst)) hL2 hs
  exact le_of_tendsto_of_tendsto' (tendsto_integral_exp_neg_riemann hX hCX hK hνK he hKe hs) hlimY hfin

theorem ofReal_exp_mul_rpow_neg (a : ℝ) {y : ℝ} (hy : 0 ≤ y) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (Real.exp a * y) ^ (-q) = ENNReal.ofReal (Real.exp (-(q * a))) * ENNReal.ofReal y ^ (-q) := by
  rcases hy.eq_or_lt with h0 | hpos
  · subst h0
    rw [mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (by simpa using Real.exp_pos _)]
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.mul_rpow_of_ne_zero (by simpa using Real.exp_pos _)
      (by simpa using hpos), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 3; ring

/-- **Kahane's inequality for negative moments of Wick chaos masses** (blueprint L1B, Lemma L1B.1, with `+c`):
`E (I^X)^{−q} ≤ e^{q(q+1)c/2} E (I^Y)^{−q}` in `[0, ∞]`, `q > 0`. -/
theorem lintegral_chaosMass_rpow_neg_le {q : ℝ} (hq : 0 < q) {ν : Measure E} [IsFiniteMeasure ν] {K : Set E}
    (hK : IsCompact K) (hνK : ν Kᶜ = 0) (hX : IsCGField P X CX) (hY : IsCGField P' Y CY)
    (hCX : Continuous (Function.uncurry CX)) (hCY : Continuous (Function.uncurry CY)) (c : ℝ≥0)
    (hcov : ∀ s ∈ K, ∀ t ∈ K, CX s t ≤ CY s t + c) :
    ∫⁻ ω, chaosMass ν CX (X ω) ^ (-q) ∂P ≤
      ENNReal.ofReal (Real.exp (q * (q + 1) * c / 2)) * ∫⁻ ω, chaosMass ν CY (Y ω) ^ (-q) ∂P' := by
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  have hfinX := hX.ae_chaosMassAt_lt_top (ν := ν) measurable_id
  have hfinY := hY.ae_chaosMassAt_lt_top (ν := ν) measurable_id
  have hXm := (hX.measurable_chaosMassAt (ν := ν) measurable_id).ennreal_toReal
  have hYm := (hY.measurable_chaosMassAt (ν := ν) measurable_id).ennreal_toReal
  have hgm : Measurable fun w : ℝ => Real.exp (w - c / 2) := by fun_prop
  have e1 : ∫⁻ ω, chaosMass ν CX (X ω) ^ (-q) ∂P = ∫⁻ ω, ENNReal.ofReal (chaosMass ν CX (X ω)).toReal ^ (-q) ∂P :=
    lintegral_congr_ae (hfinX.mono fun ω hω => congrArg (· ^ (-q)) (ENNReal.ofReal_toReal hω.ne).symm)
  have e2 : ∫⁻ ω, chaosMass ν CY (Y ω) ^ (-q) ∂P' = ∫⁻ ω, ENNReal.ofReal (chaosMass ν CY (Y ω)).toReal ^ (-q) ∂P' :=
    lintegral_congr_ae (hfinY.mono fun ω hω => congrArg (· ^ (-q)) (ENNReal.ofReal_toReal hω.ne).symm)
  rw [e1, e2]
  have hT := lintegral_rpow_neg_le_of_laplace (P := P) (P' := P'.prod (gaussianReal 0 c))
    (U := fun ω => (chaosMass ν CX (X ω)).toReal)
    (U' := fun z => Real.exp (z.2 - c / 2) * (chaosMass ν CY (Y z.1)).toReal) hXm.aemeasurable
    ((hgm.comp measurable_snd).mul (hYm.comp measurable_fst)).aemeasurable
    (Eventually.of_forall fun ω => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    (fun s hs => integral_exp_neg_chaosMass_le hs.le hK hνK hX hY hCX hCY c hcov) hq
  refine hT.trans (le_of_eq ?_)
  simp_rw [ofReal_exp_mul_rpow_neg _ ENNReal.toReal_nonneg hq]
  rw [show (fun z : Ω' × ℝ => ENNReal.ofReal (Real.exp (-(q * (z.2 - c / 2)))) *
      ENNReal.ofReal (chaosMass ν CY (Y z.1)).toReal ^ (-q)) = fun z =>
      ENNReal.ofReal (chaosMass ν CY (Y z.1)).toReal ^ (-q) * ENNReal.ofReal (Real.exp (-(q * (z.2 - c / 2))))
    from funext fun z => mul_comm _ _]
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (chaosMass ν CY (Y ω)).toReal ^ (-q)) P' :=
    ((ENNReal.measurable_ofReal.comp hYm).pow_const _).aemeasurable
  have hg : AEMeasurable (fun w : ℝ => ENNReal.ofReal (Real.exp (-(q * (w - c / 2))))) (gaussianReal 0 c) := by
    fun_prop
  rw [lintegral_prod_mul hf hg, mul_comm]
  congr 1
  have hint : Integrable (fun w : ℝ => Real.exp (q * c / 2) * Real.exp (-q * w)) (gaussianReal 0 c) :=
    (integrable_exp_mul_gaussianReal (-q)).const_mul _
  have hfun : ∀ w : ℝ, Real.exp (-(q * (w - c / 2))) = Real.exp (q * c / 2) * Real.exp (-q * w) := fun w => by
    rw [← Real.exp_add]; ring_nf
  simp_rw [hfun]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => by positivity),
    integral_const_mul]
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := c)) (-q)
  rw [mgf] at hm
  rw [hm, ← Real.exp_add]
  congr 2; ring

end LBMHigherDim
