import ParameterizedWalk.Domain.P2FeynmanKac

/-!
# The continuous Feynman–Kac formula on (EB) domains, part 2: the source term (packet PW2-P2)

Paper Lemma 9.10, (9.24), first term: `v(x) = E_x[∫_0^T e^{-A^µ_t} dA^ν_t]` (`stieltjesFKValue`), for
`A^µ = measurePCAF (µ|_D) D`, `A^ν = measurePCAF (ν|_D) D`, `ν ≥ 0` with (9.1).

* `sourceFunctional_eq_stieltjes`: for continuous potentials the Lebesgue integral
  `∫_0^T e^{-∫_0^t V} W(B_t) dt` is the Stieltjes integral `∫_0^T e^{-a} dc` with `a = ∫_0^· V(B)`, `c = ∫_0^· W(B)`;
* `abs_stieltjesExpIntegral_sub_le`: the pathwise comparison
  `|∫ e^{-a} dc - ∫ e^{-a'} dc'| ≤ min(1, S)(c(T) - c(0)) + 2S'`;
* the second-moment bound of the mollified clocks, uniform in the mollification (`exists_second_moment_bound`);
* `exists_abs_sourceValue_sub_le`: uniform `L¹` convergence of the mollified values `v_k` to `v` on `D`;
* continuity of `v` on `Ū` and the integral equation `v + G_U[vµ] = G_U[ν]` on `U`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `v(x) = E_x[∫_0^T e^{-A_t} dC_t]`, `T = τ_U`: the first term of (9.24) for two functionals `A`, `C`. -/
noncomputable def stieltjesFKValue (A C : BrownianPath d → ℝ≥0 → ℝ≥0) (U : Set (Euc d)) (x : Euc d) : ℝ :=
  ∫ ω, stieltjesExpIntegral (A (startAt x ω)) (C (startAt x ω)) (pathExitTime U (startAt x ω)).toNNReal
    ∂euclideanWienerLaw d

section Links

variable {V W : Euc d → ℝ} {U : Set (Euc d)}

/-- For continuous potentials, the source functional is the Stieltjes integral against the clock `∫_0^· W(f)`. -/
theorem sourceFunctional_eq_stieltjes (hV : Continuous V) (hV0 : ∀ y, 0 ≤ V y) (hW : Continuous W)
    (hW0 : ∀ y, 0 ≤ W y) (f : BrownianPath d) :
    sourceFunctional V W U f = stieltjesExpIntegral (timeIntegralPath fun u => V (f u))
      (timeIntegralPath fun u => W (f u)) (pathExitTime U f).toNNReal := by
  rw [stieltjesExpIntegral_timeIntegralPath (b := fun u => W (f u)) (hW.comp f.continuous) (fun _ => hW0 _),
    sourceFunctional]
  refine timeIntegral_congr fun u _ => ?_
  rw [coe_timeIntegralPath (b := fun u => V (f u)) (hV.comp f.continuous) (fun _ => hV0 _)]

/-- Before `τ_D`, the approximating functional is the plain time integral. -/
theorem pcafApprox_eq_timeIntegral {μ : Measure (Euc d)} {ε : ℝ} {D : Set (Euc d)} {f : BrownianPath d}
    {t : ℝ≥0} (h : (t : ℝ≥0∞) ≤ pathExitTime D f) :
    pcafApprox μ ε D f t = timeIntegral (fun u => measureDensity μ ε (f u)) t := by
  rw [pcafApprox, stopTimeAt_eq_of_le h]

/-- **The pathwise comparison** of two Stieltjes integrals:
`|∫ e^{-a} dc - ∫ e^{-a'} dc'| ≤ min(1, S)(c(τ) - c(0)) + 2S'` if `|a - a'| ≤ S`, `|c - c'| ≤ S'` on `[0, τ]`. -/
theorem abs_stieltjesExpIntegral_sub_le {a a' c c' : ℝ≥0 → ℝ≥0} {τ : ℝ≥0} (ha : Monotone a)
    (ha' : Monotone a') (hm : Monotone c) (hc : Continuous c) (hm' : Monotone c') (hc' : Continuous c')
    {S S' : ℝ} (hS : ∀ t ≤ τ, |(a t : ℝ) - a' t| ≤ S) (hS' : ∀ t ≤ τ, |(c t : ℝ) - c' t| ≤ S') :
    |stieltjesExpIntegral a c τ - stieltjesExpIntegral a' c' τ| ≤ min 1 S * ((c τ : ℝ) - c 0) + 2 * S' := by
  have h1 := abs_stieltjesExpIntegral_sub_le_left ha ha' hm hc hS
  have h2 := abs_stieltjesExpIntegral_sub_le_right ha' hm hc hm' hc' hS'
  calc |stieltjesExpIntegral a c τ - stieltjesExpIntegral a' c' τ|
      ≤ |stieltjesExpIntegral a c τ - stieltjesExpIntegral a' c τ| +
        |stieltjesExpIntegral a' c τ - stieltjesExpIntegral a' c' τ| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

end Links

/-! ### Moments of the mollified clocks -/

section Moments

variable {U D : Set (Euc d)} {ν : Measure (Euc d)} {δ B : ℝ}

/-- **Uniform first moments**: `sup_{k, y} E_y[∫_0^{τ_U} ν^{(2^{-k})}(B_s) ds] < ∞`. -/
theorem exists_first_moment_bound (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hν : HasDecayBound ν δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : 0 < B) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ (k : ℕ) (y : Euc d), ∫ ω, timeIntegral
      (fun u => measureDensity (ν.restrict D) (dyadicScale k) (startAt y ω u))
        (pathExitTime U (startAt y ω)).toNNReal ∂euclideanWienerLaw d ≤ M₁ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hνD, h, hfin⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  obtain ⟨-, R, A', hA', hDR, hρ, hglobal⟩ := h.setup hd1 hDb hνD
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_measureGradient_le hd hA'.le hδ1 hglobal
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : Euc d)
  set RU : ℝ := max R₀ 1 with hRU
  have hRU0 : 0 < RU := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hUR : U ⊆ ball 0 RU := hR₀.trans (ball_subset_ball (le_max_left _ _))
  refine ⟨Cg * (2 * RU), by positivity, fun k y => ?_⟩
  set W := measureDensity (ν.restrict D) (dyadicScale k) with hW
  have hWc : Continuous W := continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hW0 : ∀ z, 0 ≤ W z := measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hWC : ∀ z, W z ≤ regularizedLaplacian d (dyadicScale k) 0 * (ν.restrict D).real univ :=
    measureDensity_le hd1 (dyadicScale_ne_zero k)
  rw [← integral_occupationMeasure hd1 hU hb hWc hW0 hWC y]
  by_cases hy : y ∈ U
  · have hmfin := isFiniteMeasure_occupationMeasure hd1 hU hb y
    have hsub : U ⊆ ball y (2 * RU) := fun z hz => by
      have h1 := hUR hz
      have h2 := hUR hy
      rw [mem_ball, dist_zero_right] at h1 h2
      rw [mem_ball, dist_eq_norm]
      have := norm_sub_le z y
      linarith
    have hint : Integrable W (occupationMeasure U y) :=
      Integrable.of_bound (C := regularizedLaplacian d (dyadicScale k) 0 * (ν.restrict D).real univ)
        hWc.aestronglyMeasurable (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW0 z)]; exact hWC z)
    have hlin : ENNReal.ofReal (∫ z, W z ∂occupationMeasure U y) ≤ ENNReal.ofReal (Cg * (2 * RU)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hW0)]
      calc ∫⁻ z, ENNReal.ofReal (W z) ∂occupationMeasure U y
          ≤ ∫⁻ z, U.indicator (fun z => ENNReal.ofReal (W z)) z ∂occupationMeasure (ball y (2 * RU)) y :=
            lintegral_occupationMeasure_le_of_subset hU isOpen_ball hsub y hWc.measurable.ennreal_ofReal
        _ ≤ ∫⁻ z, ENNReal.ofReal (W z) ∂occupationMeasure (ball y (2 * RU)) y :=
            lintegral_mono fun z => indicator_le_self _ _ z
        _ ≤ ENNReal.ofReal (Cg * (2 * RU)) :=
            lintegral_measureDensity_occupationMeasure_ball_le hd hρ (dyadicScale_ne_zero k) (by positivity)
              (fun z => hCg _ (dyadicScale_ne_zero k) z) y
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlin
  · rw [occupationMeasure_eq_zero_of_notMem hU hy, integral_zero_measure]
    positivity

/-- **Uniform second moments** of the mollified clocks: `E_x[(∫_0^{τ_U} ν^{(2^{-k})}(B))²] ≤ 2 M₁²`. -/
theorem exists_second_moment_bound (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hν : HasDecayBound ν δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : 0 < B) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ (k : ℕ) (x : Euc d), ∫⁻ ω, ENNReal.ofReal (timeIntegral
      (fun u => measureDensity (ν.restrict D) (dyadicScale k) (startAt x ω u))
        (pathExitTime U (startAt x ω)).toNNReal ^ 2) ∂euclideanWienerLaw d ≤ ENNReal.ofReal M₂ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_first_moment_bound hd hU hb hD hDb hν hδ0 hδ1 hB
  obtain ⟨-, -, hfin⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  refine ⟨2 * M₁ * M₁, by positivity, fun k x => ?_⟩
  have hWc : Continuous (measureDensity (ν.restrict D) (dyadicScale k)) :=
    continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hW0 := measureDensity_nonneg (μ := ν.restrict D) hd1 (dyadicScale_ne_zero k)
  have hWC := measureDensity_le (μ := ν.restrict D) hd1 (dyadicScale_ne_zero k)
  refine (lintegral_sq_timeIntegral_exit_le hd1 hWc hW0 hWC hU hb (hM₁ k) x).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, mul_assoc,
    mul_assoc]
  gcongr
  exact hM₁ k x

end Moments

/-! ### Convergence of the mollified source values -/

section Convergence

variable {U D : Set (Euc d)} {μ ν : Measure (Euc d)} {δ A B : ℝ}

/-- Times before `τ_U` are before `τ_D`. -/
lemma coe_le_pathExitTime_of_le_exit (hUD : U ⊆ D) {f : BrownianPath d} {t : ℝ≥0}
    (ht : t ≤ (pathExitTime U f).toNNReal) : (t : ℝ≥0∞) ≤ pathExitTime D f :=
  (ENNReal.coe_le_coe.2 ht).trans (ENNReal.coe_toNNReal_le_self.trans (pathExitTime_le_of_subset hUD f))

/-- **The pathwise bound** behind the convergence of the mollified source values: with `S^µ`, `S^ν` dominating
`sup_t |A_t - A^k_t|` for `µ|_D`, `ν|_D`,
`|Ψ_k - Ψ| ≤ min(1, S^µ) ∫_0^T ν^{(k)}(B) + 2 S^ν`. -/
theorem ae_abs_sourceFunctional_sub_le (hd : 2 ≤ d) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : U ⊆ D) (hμ : HasDecayBound μ δ A) (hν : HasDecayBound ν δ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (hB : 0 < B) {x : Euc d} (hx : x ∈ D) (k : ℕ)
    {Uμ Uν : BrownianPath d → ℝ≥0∞}
    (hUμ : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, ENNReal.ofReal
      |(measurePCAF (μ.restrict D) D (startAt x ω) t : ℝ) -
        pcafApprox (μ.restrict D) (dyadicScale k) D (startAt x ω) t| ≤ Uμ ω)
    (hUν : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t : ℝ≥0, ENNReal.ofReal
      |(measurePCAF (ν.restrict D) D (startAt x ω) t : ℝ) -
        pcafApprox (ν.restrict D) (dyadicScale k) D (startAt x ω) t| ≤ Uν ω)
    (hUμf : ∀ᵐ ω ∂euclideanWienerLaw d, Uμ ω ≠ ⊤) (hUνf : ∀ᵐ ω ∂euclideanWienerLaw d, Uν ω ≠ ⊤) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      |sourceFunctional (measureDensity (μ.restrict D) (dyadicScale k))
          (measureDensity (ν.restrict D) (dyadicScale k)) U (startAt x ω) -
        stieltjesExpIntegral (measurePCAF (μ.restrict D) D (startAt x ω))
          (measurePCAF (ν.restrict D) D (startAt x ω)) (pathExitTime U (startAt x ω)).toNNReal| ≤
      min 1 (Uμ ω).toReal * timeIntegral (fun u => measureDensity (ν.restrict D) (dyadicScale k) (startAt x ω u))
        (pathExitTime U (startAt x ω)).toNNReal + 2 * (Uν ω).toReal := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, hμc, hμfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨hνD, hνc, hνfin⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  obtain ⟨-, Rμ, Aμ', hAμ', hDRμ, hρμ, hglobalμ⟩ := hμc.setup hd1 hDb hμD
  obtain ⟨-, Rν, Aν', hAν', hDRν, hρν, hglobalν⟩ := hνc.setup hd1 hDb hνD
  have hpwμ := measurePCAF_pathwise hd hρμ hAμ'.le hδ0.le hδ1 hglobalμ hD hDRμ x hx
  have hpwν := measurePCAF_pathwise hd hρν hAν'.le hδ0.le hδ1 hglobalν hD hDRν x hx
  set V := measureDensity (μ.restrict D) (dyadicScale k) with hV
  set W := measureDensity (ν.restrict D) (dyadicScale k) with hW
  have hVc : Continuous V := continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hWc : Continuous W := continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hV0 : ∀ y, 0 ≤ V y := measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hW0 : ∀ y, 0 ≤ W y := measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  filter_upwards [hpwμ, hpwν, hUμ, hUν, hUμf, hUνf] with ω hpμ hpν huμ huν hfμ hfν
  set f := startAt x ω with hf
  set τ := (pathExitTime U f).toNNReal with hτ
  rw [sourceFunctional_eq_stieltjes hVc hV0 hWc hW0]
  have hcm := monotone_timeIntegralPath (b := fun u => W (f u)) (hWc.comp f.continuous) (fun _ => hW0 _)
  have hcc := continuous_timeIntegralPath (b := fun u => W (f u)) (hWc.comp f.continuous)
  have ham := monotone_timeIntegralPath (b := fun u => V (f u)) (hVc.comp f.continuous) (fun _ => hV0 _)
  have hS : ∀ t ≤ τ, |((timeIntegralPath (fun u => V (f u)) t : ℝ≥0) : ℝ) -
      measurePCAF (μ.restrict D) D f t| ≤ (Uμ ω).toReal := by
    intro t ht
    rw [coe_timeIntegralPath (b := fun u => V (f u)) (hVc.comp f.continuous) (fun _ => hV0 _),
      ← pcafApprox_eq_timeIntegral (coe_le_pathExitTime_of_le_exit hUD ht), abs_sub_comm]
    exact (ENNReal.ofReal_le_iff_le_toReal hfμ).1 (huμ t)
  have hS' : ∀ t ≤ τ, |((timeIntegralPath (fun u => W (f u)) t : ℝ≥0) : ℝ) -
      measurePCAF (ν.restrict D) D f t| ≤ (Uν ω).toReal := by
    intro t ht
    rw [coe_timeIntegralPath (b := fun u => W (f u)) (hWc.comp f.continuous) (fun _ => hW0 _),
      ← pcafApprox_eq_timeIntegral (coe_le_pathExitTime_of_le_exit hUD ht), abs_sub_comm]
    exact (ENNReal.ofReal_le_iff_le_toReal hfν).1 (huν t)
  have h := abs_stieltjesExpIntegral_sub_le ham hpμ.2.1 hcm hcc hpν.2.1 hpν.2.2.1 hS hS'
  rw [coe_timeIntegralPath (b := fun u => W (f u)) (hWc.comp f.continuous) (fun _ => hW0 _),
    coe_timeIntegralPath (b := fun u => W (f u)) (hWc.comp f.continuous) (fun _ => hW0 _),
    timeIntegral_zero, sub_zero] at h
  exact h

/-- **Almost sure convergence** of the mollified source functionals to the Stieltjes functional. -/
theorem ae_tendsto_sourceFunctional (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : U ⊆ D)
    (hμ : HasDecayBound μ δ A) (hν : HasDecayBound ν δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A)
    (hB : 0 < B) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, Tendsto (fun k => sourceFunctional (measureDensity (μ.restrict D) (dyadicScale k))
        (measureDensity (ν.restrict D) (dyadicScale k)) U (startAt x ω)) atTop
      (𝓝 (stieltjesExpIntegral (measurePCAF (μ.restrict D) D (startAt x ω))
        (measurePCAF (ν.restrict D) D (startAt x ω)) (pathExitTime U (startAt x ω)).toNNReal)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, hμc, hμfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨hνD, hνc, hνfin⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  obtain ⟨-, Rμ, Aμ', hAμ', hDRμ, hρμ, hglobalμ⟩ := hμc.setup hd1 hDb hμD
  obtain ⟨-, Rν, Aν', hAν', hDRν, hρν, hglobalν⟩ := hνc.setup hd1 hDb hνD
  filter_upwards [ae_tendstoUniformly_pcafApprox hd hρμ hAμ'.le hδ0.le hδ1 hglobalμ hD hDRμ hx,
    ae_tendstoUniformly_pcafApprox hd hρν hAν'.le hδ0.le hδ1 hglobalν hD hDRν hx] with ω ⟨ℓμ, hℓμ⟩ ⟨ℓν, hℓν⟩
  set f := startAt x ω with hf
  set τ := (pathExitTime U f).toNNReal with hτ
  obtain ⟨hvalμ, -, hmonoμ, hcontμ, -, -⟩ := measurePCAF_path_of_tendstoUniformly hd1 hℓμ
  obtain ⟨hvalν, -, hmonoν, hcontν, -, -⟩ := measurePCAF_path_of_tendstoUniformly hd1 hℓν
  set V : ℕ → Euc d → ℝ := fun k => measureDensity (μ.restrict D) (dyadicScale k) with hV
  set W : ℕ → Euc d → ℝ := fun k => measureDensity (ν.restrict D) (dyadicScale k) with hW
  have hVc : ∀ k, Continuous (V k) := fun k => continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hWc : ∀ k, Continuous (W k) := fun k => continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hV0 : ∀ k y, 0 ≤ V k y := fun k => measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hW0 : ∀ k y, 0 ≤ W k y := fun k => measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set Cν : ℝ := (measurePCAF (ν.restrict D) D f τ : ℝ) with hCν
  have hCν0 : 0 ≤ Cν := NNReal.coe_nonneg _
  set η : ℝ := min 1 (ε / (Cν + 4)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / (Cν + 4) := min_le_right _ _
  obtain ⟨Nμ, hNμ⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hℓμ) η hη0)
  obtain ⟨Nν, hNν⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hℓν) η hη0)
  refine ⟨max Nμ Nν, fun k hk => ?_⟩
  have hkμ := hNμ k (le_of_max_le_left hk)
  have hkν := hNν k (le_of_max_le_right hk)
  have ham := monotone_timeIntegralPath (b := fun u => V k (f u)) ((hVc k).comp f.continuous) (fun _ => hV0 k _)
  have hcm := monotone_timeIntegralPath (b := fun u => W k (f u)) ((hWc k).comp f.continuous) (fun _ => hW0 k _)
  have hcc := continuous_timeIntegralPath (b := fun u => W k (f u)) ((hWc k).comp f.continuous)
  have hS : ∀ t ≤ τ, |((timeIntegralPath (fun u => V k (f u)) t : ℝ≥0) : ℝ) -
      measurePCAF (μ.restrict D) D f t| ≤ η := by
    intro t ht
    rw [coe_timeIntegralPath (b := fun u => V k (f u)) ((hVc k).comp f.continuous) (fun _ => hV0 k _),
      ← pcafApprox_eq_timeIntegral (coe_le_pathExitTime_of_le_exit hUD ht), hvalμ t, abs_sub_comm,
      ← Real.dist_eq]
    exact (hkμ t).le
  have hS' : ∀ t ≤ τ, |((timeIntegralPath (fun u => W k (f u)) t : ℝ≥0) : ℝ) -
      measurePCAF (ν.restrict D) D f t| ≤ η := by
    intro t ht
    rw [coe_timeIntegralPath (b := fun u => W k (f u)) ((hWc k).comp f.continuous) (fun _ => hW0 k _),
      ← pcafApprox_eq_timeIntegral (coe_le_pathExitTime_of_le_exit hUD ht), hvalν t, abs_sub_comm,
      ← Real.dist_eq]
    exact (hkν t).le
  have h := abs_stieltjesExpIntegral_sub_le ham hmonoμ hcm hcc hmonoν hcontν hS hS'
  have hcτ : ((timeIntegralPath (fun u => W k (f u)) τ : ℝ≥0) : ℝ) ≤ Cν + η := by
    have := hS' τ le_rfl
    rw [abs_le] at this
    linarith [this.2]
  have hc0 : ((timeIntegralPath (fun u => W k (f u)) 0 : ℝ≥0) : ℝ) = 0 := by
    rw [coe_timeIntegralPath (b := fun u => W k (f u)) ((hWc k).comp f.continuous) (fun _ => hW0 k _),
      timeIntegral_zero]
  rw [Real.dist_eq, sourceFunctional_eq_stieltjes (hVc k) (hV0 k) (hWc k) (hW0 k)]
  have hmin : min 1 η = η := min_eq_right hη1
  rw [hmin, hc0, sub_zero] at h
  calc _ ≤ η * ((timeIntegralPath (fun u => W k (f u)) τ : ℝ≥0) : ℝ) + 2 * η := h
    _ ≤ η * (Cν + 1) + 2 * η := by gcongr; linarith
    _ = η * (Cν + 3) := by ring
    _ ≤ ε / (Cν + 4) * (Cν + 3) := by gcongr
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Uniform `L¹` convergence of the mollified source values** on `D` ((9.5a) and the second moments):
`|v_k(x) - v(x)| ≤ e_k → 0` for `x ∈ D`; the Stieltjes functional is integrable. -/
theorem exists_abs_sourceValue_sub_le (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : U ⊆ D) (hμ : HasDecayBound μ δ A) (hν : HasDecayBound ν δ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ x ∈ D,
      Integrable (fun ω => stieltjesExpIntegral (measurePCAF (μ.restrict D) D (startAt x ω))
        (measurePCAF (ν.restrict D) D (startAt x ω)) (pathExitTime U (startAt x ω)).toNNReal)
        (euclideanWienerLaw d) ∧
      ∀ k, |sourceValue (measureDensity (μ.restrict D) (dyadicScale k))
          (measureDensity (ν.restrict D) (dyadicScale k)) U x -
        stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U x| ≤ e k := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, hμc, hμfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨hνD, hνc, hνfin⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  obtain ⟨-, Rμ, Aμ', hAμ', hDRμ, hρμ, hglobalμ⟩ := hμc.setup hd1 hDb hμD
  obtain ⟨-, Rν, Aν', hAν', hDRν, hρν, hglobalν⟩ := hνc.setup hd1 hDb hνD
  obtain ⟨bμ, hbμ0, hbμnn, hbμ⟩ :=
    exists_lintegral_abs_measurePCAF_sub_le hd hρμ hAμ'.le hδ0.le hδ1 hglobalμ hD hDRμ
  obtain ⟨bν, hbν0, hbνnn, hbν⟩ :=
    exists_lintegral_abs_measurePCAF_sub_le hd hρν hAν'.le hδ0.le hδ1 hglobalν hD hDRν
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_second_moment_bound hd hU hb hD hDb hν hδ0 hδ1 hB
  set η : ℕ → ℝ := fun k => Real.sqrt (bμ k + 1 / ((k : ℝ) + 1)) with hηdef
  have hηpos : ∀ k, 0 < η k := fun k => Real.sqrt_pos.2 (by have := hbμnn k; positivity)
  have hηsq : ∀ k, η k ^ 2 = bμ k + 1 / ((k : ℝ) + 1) := fun k =>
    Real.sq_sqrt (by have := hbμnn k; positivity)
  refine ⟨fun k => η k * (M₂ + 1) / 2 + 2 * bν k, ?_, fun x hx => ?_⟩
  · have h1 : Tendsto (fun k : ℕ => bμ k + 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 + 0)) :=
      hbμ0.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : Tendsto η atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      rwa [Real.sqrt_zero] at this
    have := ((h2.mul_const (M₂ + 1)).div_const 2).add (hbν0.const_mul 2)
    simpa using this
  set V : ℕ → Euc d → ℝ := fun k => measureDensity (μ.restrict D) (dyadicScale k) with hV
  set W : ℕ → Euc d → ℝ := fun k => measureDensity (ν.restrict D) (dyadicScale k) with hW
  have hVc : ∀ k, Continuous (V k) := fun k => continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hWc : ∀ k, Continuous (W k) := fun k => continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hV0 : ∀ k y, 0 ≤ V k y := fun k => measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hW0 : ∀ k y, 0 ≤ W k y := fun k => measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hWC : ∀ k y, W k y ≤ regularizedLaplacian d (dyadicScale k) 0 * (ν.restrict D).real univ := fun k =>
    measureDensity_le hd1 (dyadicScale_ne_zero k)
  set Ψ : BrownianPath d → ℝ := fun ω => stieltjesExpIntegral (measurePCAF (μ.restrict D) D (startAt x ω))
    (measurePCAF (ν.restrict D) D (startAt x ω)) (pathExitTime U (startAt x ω)).toNNReal with hΨ
  set Ψk : ℕ → BrownianPath d → ℝ := fun k ω => sourceFunctional (V k) (W k) U (startAt x ω) with hΨk
  have hΨki : ∀ k, Integrable (Ψk k) (euclideanWienerLaw d) := fun k =>
    integrable_sourceFunctional hd1 (hVc k) (hV0 k) (hWc k) (hW0 k) (hWC k) hU hb x
  have hΨm : AEStronglyMeasurable Ψ (euclideanWienerLaw d) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hΨki k).aestronglyMeasurable)
      (ae_tendsto_sourceFunctional hd hD hDb hUD hμ hν hδ0 hδ1 hA hB hx)
  -- the key `L¹` bound, for each `k`
  have hkey : ∀ k, ∫⁻ ω, ENNReal.ofReal |Ψk k ω - Ψ ω| ∂euclideanWienerLaw d ≤
      ENNReal.ofReal (η k * (M₂ + 1) / 2 + 2 * bν k) := by
    intro k
    obtain ⟨Uμ, hUμm, hUμi, hUμb⟩ := hbμ x hx k
    obtain ⟨Uν, hUνm, hUνi, hUνb⟩ := hbν x hx k
    have hUμf : ∀ᵐ ω ∂euclideanWienerLaw d, Uμ ω ≠ ⊤ :=
      (ae_lt_top hUμm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUμi)).mono fun _ h => h.ne
    have hUνf : ∀ᵐ ω ∂euclideanWienerLaw d, Uν ω ≠ ⊤ :=
      (ae_lt_top hUνm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUνi)).mono fun _ h => h.ne
    have hpb := ae_abs_sourceFunctional_sub_le hd hD hDb hUD hμ hν hδ0 hδ1 hA hB hx k hUμb hUνb hUμf hUνf
    set c : BrownianPath d → ℝ := fun ω => timeIntegral (fun u => W k (startAt x ω u))
      (pathExitTime U (startAt x ω)).toNNReal with hc
    have hcm : Measurable c := (measurable_timeIntegral_exit (hWc k) hU).comp (measurable_startAt x)
    have hc0 : ∀ ω, 0 ≤ c ω := fun ω => timeIntegral_nonneg_of_nonneg (hW0 k) _ _
    have hηk := hηpos k
    have hpt : ∀ᵐ ω ∂euclideanWienerLaw d, ENNReal.ofReal |Ψk k ω - Ψ ω| ≤
        ENNReal.ofReal (η k / 2) * ENNReal.ofReal (c ω ^ 2) +
          ENNReal.ofReal (1 / (2 * η k)) * ENNReal.ofReal (Uμ ω).toReal +
            2 * ENNReal.ofReal (Uν ω).toReal := by
      filter_upwards [hpb] with ω hω
      have hsμ : 0 ≤ (Uμ ω).toReal := ENNReal.toReal_nonneg
      have hsν : 0 ≤ (Uν ω).toReal := ENNReal.toReal_nonneg
      have hamgm : min 1 (Uμ ω).toReal * c ω ≤ η k / 2 * c ω ^ 2 + 1 / (2 * η k) * (Uμ ω).toReal := by
        set b := min 1 (Uμ ω).toReal
        have hb0 : 0 ≤ b := le_min zero_le_one hsμ
        have hb1 : b ≤ 1 := min_le_left _ _
        have hbs : b * b ≤ (Uμ ω).toReal := (mul_le_of_le_one_left hb0 hb1).trans (min_le_right _ _)
        have hsq : 0 ≤ (η k * c ω - b) ^ 2 := sq_nonneg _
        have : b * c ω ≤ η k / 2 * c ω ^ 2 + 1 / (2 * η k) * (b * b) := by
          have e : η k / 2 * c ω ^ 2 + 1 / (2 * η k) * (b * b) - b * c ω =
              (η k * c ω - b) ^ 2 / (2 * η k) := by
            field_simp
            ring
          have : 0 ≤ (η k * c ω - b) ^ 2 / (2 * η k) := by positivity
          linarith
        calc b * c ω ≤ η k / 2 * c ω ^ 2 + 1 / (2 * η k) * (b * b) := this
          _ ≤ η k / 2 * c ω ^ 2 + 1 / (2 * η k) * (Uμ ω).toReal := by gcongr
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (hω.trans ?_)
      linarith
    calc ∫⁻ ω, ENNReal.ofReal |Ψk k ω - Ψ ω| ∂euclideanWienerLaw d
        ≤ ∫⁻ ω, (ENNReal.ofReal (η k / 2) * ENNReal.ofReal (c ω ^ 2) +
          ENNReal.ofReal (1 / (2 * η k)) * ENNReal.ofReal (Uμ ω).toReal +
            2 * ENNReal.ofReal (Uν ω).toReal) ∂euclideanWienerLaw d := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (η k / 2) * ∫⁻ ω, ENNReal.ofReal (c ω ^ 2) ∂euclideanWienerLaw d +
          ENNReal.ofReal (1 / (2 * η k)) * ∫⁻ ω, ENNReal.ofReal (Uμ ω).toReal ∂euclideanWienerLaw d +
            2 * ∫⁻ ω, ENNReal.ofReal (Uν ω).toReal ∂euclideanWienerLaw d := by
        have hm2 : Measurable fun ω => ENNReal.ofReal (η k / 2) * ENNReal.ofReal (c ω ^ 2) :=
          (hcm.pow_const 2).ennreal_ofReal.const_mul _
        have hm1 : Measurable fun ω => ENNReal.ofReal (η k / 2) * ENNReal.ofReal (c ω ^ 2) +
            ENNReal.ofReal (1 / (2 * η k)) * ENNReal.ofReal (Uμ ω).toReal :=
          hm2.add (hUμm.ennreal_toReal.ennreal_ofReal.const_mul _)
        rw [lintegral_add_left hm1, lintegral_add_left hm2,
          lintegral_const_mul _ (hcm.pow_const 2).ennreal_ofReal,
          lintegral_const_mul _ hUμm.ennreal_toReal.ennreal_ofReal,
          lintegral_const_mul _ hUνm.ennreal_toReal.ennreal_ofReal]
      _ ≤ ENNReal.ofReal (η k / 2) * ENNReal.ofReal M₂ +
          ENNReal.ofReal (1 / (2 * η k)) * ENNReal.ofReal (bμ k) + 2 * ENNReal.ofReal (bν k) := by
        gcongr
        · exact hM₂ k x
        · exact (lintegral_mono fun ω => ENNReal.ofReal_toReal_le).trans hUμi
        · exact (lintegral_mono fun ω => ENNReal.ofReal_toReal_le).trans hUνi
      _ = ENNReal.ofReal (η k / 2 * M₂ + 1 / (2 * η k) * bμ k + 2 * bν k) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by have := hbμnn k; positivity),
          ← ENNReal.ofReal_add (by have := hbμnn k; positivity) (by have := hbνnn k; positivity)]
      _ ≤ ENNReal.ofReal (η k * (M₂ + 1) / 2 + 2 * bν k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hb : 1 / (2 * η k) * bμ k ≤ η k / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          have := hηsq k
          have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          nlinarith
        nlinarith
  -- integrability of `Ψ`
  have hΨi : Integrable Ψ (euclideanWienerLaw d) := by
    refine ⟨hΨm, ?_⟩
    have hfin0 := hkey 0
    unfold HasFiniteIntegral
    calc ∫⁻ ω, ‖Ψ ω‖ₑ ∂euclideanWienerLaw d
        ≤ ∫⁻ ω, (‖Ψk 0 ω‖ₑ + ENNReal.ofReal |Ψk 0 ω - Ψ ω|) ∂euclideanWienerLaw d := by
          refine lintegral_mono fun ω => ?_
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (abs_nonneg _)
            (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := abs_sub_abs_le_abs_sub (Ψk 0 ω) (Ψ ω)
          have := abs_sub_comm (Ψk 0 ω) (Ψ ω)
          linarith [abs_sub_abs_le_abs_sub (Ψ ω) (Ψk 0 ω)]
      _ = ∫⁻ ω, ‖Ψk 0 ω‖ₑ ∂euclideanWienerLaw d + ∫⁻ ω, ENNReal.ofReal |Ψk 0 ω - Ψ ω| ∂euclideanWienerLaw d :=
          lintegral_add_left' (hΨki 0).aestronglyMeasurable.enorm _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨(hΨki 0).2, lt_of_le_of_lt hfin0 ENNReal.ofReal_lt_top⟩
  refine ⟨hΨi, fun k => ?_⟩
  have he0 : 0 ≤ η k * (M₂ + 1) / 2 + 2 * bν k := by
    have := hηpos k; have := hbνnn k; positivity
  rw [sourceValue, stieltjesFKValue, ← integral_sub (hΨki k) hΨi, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal he0 ?_)
  refine le_trans (le_of_eq ?_) (hkey k)
  refine lintegral_congr fun ω => ?_
  rw [Real.norm_eq_abs]

end Convergence

/-! ### Continuity of `v` and the integral equation -/

section Limit

variable {U D : Set (Euc d)} {μ ν : Measure (Euc d)} {δ A B : ℝ}

/-- Off `U`, `v = 0` (the exit time vanishes). -/
theorem stieltjesFKValue_of_notMem {Aμ Aν : BrownianPath d → ℝ≥0 → ℝ≥0} {x : Euc d} (hx : x ∉ U) :
    stieltjesFKValue Aμ Aν U x = 0 := by
  have hae : (fun ω => stieltjesExpIntegral (Aμ (startAt x ω)) (Aν (startAt x ω))
      (pathExitTime U (startAt x ω)).toNNReal) =ᵐ[euclideanWienerLaw d] fun _ => 0 := by
    filter_upwards [ae_startAt_zero x] with ω h0
    have hτ : pathExitTime U (startAt x ω) = 0 :=
      pathExitTime_eq_zero_of_notMem (by rw [h0]; exact hx)
    simp [hτ, stieltjesExpIntegral]
  rw [stieltjesFKValue, integral_congr_ae hae, integral_zero]

variable (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r)
  (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) (hμ : HasDecayBound μ δ A)
  (hν : HasDecayBound ν δ B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A) (hB : 0 < B)
include hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB

omit hUD in
/-- The mollified source values are continuous on `Ū`. -/
theorem continuousOn_closure_sourceValue (k : ℕ) :
    ContinuousOn (sourceValue (measureDensity (μ.restrict D) (dyadicScale k))
      (measureDensity (ν.restrict D) (dyadicScale k)) U) (closure U) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hμD, hμc, hμfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨hνD, hνc, hνfin⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  set V := measureDensity (μ.restrict D) (dyadicScale k) with hV
  set W := measureDensity (ν.restrict D) (dyadicScale k) with hW
  have hVc : Continuous V := continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hWc : Continuous W := continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hV0 : ∀ y, 0 ≤ V y := measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hW0 : ∀ y, 0 ≤ W y := measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hVC := measureDensity_le (μ := μ.restrict D) hd1 (dyadicScale_ne_zero k)
  have hWC := measureDensity_le (μ := ν.restrict D) hd1 (dyadicScale_ne_zero k)
  set CV := regularizedLaplacian d (dyadicScale k) 0 * (μ.restrict D).real univ with hCV
  set CW := regularizedLaplacian d (dyadicScale k) 0 * (ν.restrict D).real univ with hCW
  have hCV0 : 0 ≤ CV := (hV0 0).trans (hVC 0)
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Euc d)
  have hvb : ∀ y, |sourceValue V W U y| ≤ CW * (R ^ 2 / (2 * d)) := fun y => by
    rw [abs_of_nonneg (sourceValue_nonneg hW0 y)]
    exact sourceValue_le hd1 hVc hV0 hWc hW0 hWC hU hR y
  have h1 := continuousOn_closure_integral_occupationMeasure hd hU hb hEB hWc.measurable
    (M := CW) fun y => by rw [abs_of_nonneg (hW0 y)]; exact hWC y
  have h2 := continuousOn_closure_integral_occupationMeasure hd hU hb hEB
    (hVc.measurable.mul (measurable_sourceValue hVc hWc hU)) (M := CV * (CW * (R ^ 2 / (2 * d))))
    fun y => by
      show |V y * sourceValue V W U y| ≤ _
      rw [abs_mul, abs_of_nonneg (hV0 y)]
      exact mul_le_mul (hVC y) (hvb y) (abs_nonneg _) hCV0
  exact (h1.sub h2).congr fun x _ => sourceValue_eq_sub hd1 hVc hV0 hVC hWc hW0 hWC hU hb x

/-- **`v` is continuous on `Ū`**, bounded, and `0` off `U`; hence continuous on `ℝ^d`. -/
theorem continuous_stieltjesFKValue :
    Continuous (stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U) ∧
      ∃ M : ℝ, ∀ y, |stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U y| ≤ M := by
  have hd1 : 1 ≤ d := by omega
  have hUD' : U ⊆ D := subset_closure.trans hUD
  obtain ⟨e, he0, he⟩ := exists_abs_sourceValue_sub_le hd hU hb hD hDb hUD' hμ hν hδ0 hδ1 hA hB
  set v := stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U with hv
  have hunif : TendstoUniformlyOn (fun k => sourceValue (measureDensity (μ.restrict D) (dyadicScale k))
      (measureDensity (ν.restrict D) (dyadicScale k)) U) v atTop (closure U) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk y hy
    rw [Real.dist_eq, abs_sub_comm]
    exact ((he y (hUD hy)).2 k).trans_lt hk
  have hcl : ContinuousOn v (closure U) := hunif.continuousOn (Frequently.of_forall fun k =>
    continuousOn_closure_sourceValue hd hU hb hEB hD hDb hμ hν hδ0 hδ1 hA hB k)
  have hout : ContinuousOn v Uᶜ := continuousOn_const.congr fun y hy => stieltjesFKValue_of_notMem hy
  have hun : closure U ∪ Uᶜ = univ := by
    rw [eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ U
    · exact Or.inl (subset_closure hy)
    · exact Or.inr hy
  have hcont : Continuous v := by
    have := hcl.union_of_isClosed hout isClosed_closure hU.isClosed_compl
    rw [hun] at this
    exact continuousOn_univ.1 this
  refine ⟨hcont, ?_⟩
  obtain ⟨C, hC⟩ := (hb.isCompact_closure).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, fun y => ?_⟩
  by_cases hy : y ∈ closure U
  · rw [← Real.norm_eq_abs]; exact (hC y hy).trans (le_max_left _ _)
  · have hyU : y ∉ U := fun h => hy (subset_closure h)
    rw [hv, stieltjesFKValue_of_notMem hyU, abs_zero]
    exact le_max_right _ _

/-- **The integral equation for `v`** ((9.26) with `g = 0`): `v + G_U[vµ] = G_U[ν]` on `U`. -/
theorem stieltjesFKValue_add_eq {x : Euc d} (hx : x ∈ U) :
    stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U x +
        ∫ y in U, domainGreen U x y *
          stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U y ∂μ =
      ∫ y in U, domainGreen U x y ∂ν := by
  have hd1 : 1 ≤ d := by omega
  have hUD' : U ⊆ D := subset_closure.trans hUD
  obtain ⟨hμD, hμc, hμfin⟩ := setup_restrict hd1 hD hDb hμ hδ0 hδ1 hA
  obtain ⟨hνD, hνc, hνfin⟩ := setup_restrict hd1 hD hDb hν hδ0 hδ1 hB
  obtain ⟨e, he0, he⟩ := exists_abs_sourceValue_sub_le hd hU hb hD hDb hUD' hμ hν hδ0 hδ1 hA hB
  obtain ⟨hvc, Mv, hMv⟩ := continuous_stieltjesFKValue hd hU hb hEB hD hDb hUD hμ hν hδ0 hδ1 hA hB
  set v := stieltjesFKValue (measurePCAF (μ.restrict D) D) (measurePCAF (ν.restrict D) D) U with hv
  set V : ℕ → Euc d → ℝ := fun k => measureDensity (μ.restrict D) (dyadicScale k) with hV
  set W : ℕ → Euc d → ℝ := fun k => measureDensity (ν.restrict D) (dyadicScale k) with hW
  set vk : ℕ → Euc d → ℝ := fun k => sourceValue (V k) (W k) U with hvk
  have hVc : ∀ k, Continuous (V k) := fun k => continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hWc : ∀ k, Continuous (W k) := fun k => continuous_measureDensity hd1 (dyadicScale_ne_zero k)
  have hV0 : ∀ k y, 0 ≤ V k y := fun k => measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hW0 : ∀ k y, 0 ≤ W k y := fun k => measureDensity_nonneg hd1 (dyadicScale_ne_zero k)
  have hVC : ∀ k y, V k y ≤ regularizedLaplacian d (dyadicScale k) 0 * (μ.restrict D).real univ := fun k =>
    measureDensity_le hd1 (dyadicScale_ne_zero k)
  have hWC : ∀ k y, W k y ≤ regularizedLaplacian d (dyadicScale k) 0 * (ν.restrict D).real univ := fun k =>
    measureDensity_le hd1 (dyadicScale_ne_zero k)
  set m := occupationMeasure U x with hm
  have hmfin : IsFiniteMeasure m := isFiniteMeasure_occupationMeasure hd1 hU hb x
  have hmW : ∀ᵐ y ∂m, y ∈ U := by
    rw [ae_iff]
    exact occupationMeasure_compl hU x
  have hVi : ∀ k, Integrable (V k) m := fun k =>
    Integrable.of_bound (C := regularizedLaplacian d (dyadicScale k) 0 * (μ.restrict D).real univ)
      (hVc k).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hV0 k y)]
        exact hVC k y)
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Euc d)
  have hvkb : ∀ k y, |vk k y| ≤ regularizedLaplacian d (dyadicScale k) 0 * (ν.restrict D).real univ *
      (R ^ 2 / (2 * d)) := fun k y => by
    rw [abs_of_nonneg (sourceValue_nonneg (hW0 k) y)]
    exact sourceValue_le hd1 (hVc k) (hV0 k) (hWc k) (hW0 k) (hWC k) hU hR y
  have hi₁ : ∀ k, Integrable (fun y => vk k y * V k y) m := fun k => by
    refine (hVi k).bdd_mul (c := regularizedLaplacian d (dyadicScale k) 0 * (ν.restrict D).real univ *
      (R ^ 2 / (2 * d))) (measurable_sourceValue (hVc k) (hWc k) hU).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hvkb k y
  have hi₂ : ∀ k, Integrable (fun y => v y * V k y) m := fun k => by
    refine (hVi k).bdd_mul (c := Mv) hvc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hMv y
  have heq : ∀ k, vk k x = (∫ y, 1 * W k y ∂m) - ∫ y, vk k y * V k y ∂m := by
    intro k
    rw [hvk]
    simp only [one_mul]
    rw [sourceValue_eq_sub hd1 (hVc k) (hV0 k) (hVC k) (hWc k) (hW0 k) (hWC k) hU hb x]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  have hLeft : Tendsto (fun k => vk k x) atTop (𝓝 (v x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) he0
    rw [Real.norm_eq_abs]
    exact (he x (hUD' hx)).2 k
  have hTν : Tendsto (fun k => ∫ y, 1 * W k y ∂m) atTop (𝓝 (∫ y in U, domainGreen U x y * 1 ∂(ν.restrict D))) :=
    tendsto_integral_mul_density_occupationMeasure hd hD hDb hνD hνc hU hUD' hx continuous_const (M := 1)
      (by simp)
  have hT1 : Tendsto (fun k => ∫ y, v y * V k y ∂m) atTop
      (𝓝 (∫ y in U, domainGreen U x y * v y ∂(μ.restrict D))) :=
    tendsto_integral_mul_density_occupationMeasure hd hD hDb hμD hμc hU hUD' hx hvc hMv
  have hT2 : Tendsto (fun k => ∫ y, V k y ∂m) atTop
      (𝓝 (∫ y in U, domainGreen U x y * 1 ∂(μ.restrict D))) := by
    have := tendsto_integral_mul_density_occupationMeasure hd hD hDb hμD hμc hU hUD' hx
      (ψ := fun _ => (1 : ℝ)) continuous_const (M := 1) (by simp)
    simpa using this
  have hT3 : Tendsto (fun k => ∫ y, vk k y * V k y ∂m) atTop
      (𝓝 (∫ y in U, domainGreen U x y * v y ∂(μ.restrict D))) := by
    have hdiffint : Tendsto (fun k => (∫ y, vk k y * V k y ∂m) - ∫ y, v y * V k y ∂m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb' : Tendsto (fun k => e k * ∫ y, V k y ∂m) atTop (𝓝 0) := by
        simpa using he0.mul hT2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb'
      rw [← integral_sub (hi₁ k) (hi₂ k)]
      refine (norm_integral_le_of_norm_le ((hVi k).const_mul (e k)) ?_).trans
        (le_of_eq (integral_const_mul _ _))
      filter_upwards [hmW] with y hy
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hV0 k y)]
      exact mul_le_mul_of_nonneg_right ((he y (hUD' hy)).2 k) (hV0 k y)
    simpa using hdiffint.add hT1
  have hlim := tendsto_nhds_unique (hLeft.congr heq) (hTν.sub hT3)
  have hresμ : ∫ y in U, domainGreen U x y * v y ∂(μ.restrict D) = ∫ y in U, domainGreen U x y * v y ∂μ := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.2 hUD']
  have hresν : ∫ y in U, domainGreen U x y * 1 ∂(ν.restrict D) = ∫ y in U, domainGreen U x y ∂ν := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.2 hUD']
    simp
  rw [hlim, hresμ, hresν]
  ring

end Limit

end ParameterizedWalk
