import ParameterizedWalk.Brownian.PCAFConstruction

/-!
# Deterministic properties of `measurePCAF` in the measure (packet PW2-C1)

`measurePCAF µ D f t = limsup_k A^{2^{-k}}_t(f)`, `A^ε_t(f) = ∫_0^{t ∧ τ_D(f)} µ^ε(f(s)) ds`, with the Poisson-type mollifier
`ψ_ε(v) = d ε² (|v|² + ε²)^{-d/2-1}/σ_d` (`regularizedLaplacian`). Facts used by the bridges of track T7 (plan in
`planning/paper/reports/PW2-C1.md`), all **pathwise**, for every path:

* `measureDensity_add`, `pcafApprox_add_measure`: the approximations are additive in `µ`;
* `measureDensity_mono`, `pcafApprox_mono_measure`: they are monotone in `µ`;
* `measureDensity_le_of_far`: far from where `µ` lives, `µ^ε ≤ d ε² r^{-d-2} µ(ℝ^d)/σ_d`;
* `measurePCAF_add_of_tendsto_zero`: adding a measure whose approximations vanish does not change the limit;
* **`measurePCAF_restrict_eq`**: before the exit time of an open set `O`, the PCAF of `µ` equals the PCAF of `µ|_O`
  (localisation);
* `measurePCAF_mono_of_tendsto`: monotonicity in `µ` where the larger approximations converge.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

section Density

variable {μ μ₁ μ₂ : Measure (Euc d)} {ε : ℝ}

theorem integrable_regularizedLaplacian_sub (hd : 1 ≤ d) (hε : ε ≠ 0) [IsFiniteMeasure μ] (x : Euc d) :
    Integrable (fun z => regularizedLaplacian d ε (x - z)) μ := by
  refine Integrable.of_bound (C := regularizedLaplacian d ε 0)
    ((continuous_regularizedLaplacian hε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (regularizedLaplacian_nonneg hd hε _)]
  exact regularizedLaplacian_le hd hε _

theorem measureDensity_add (hd : 1 ≤ d) (hε : ε ≠ 0) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (x : Euc d) :
    measureDensity (μ₁ + μ₂) ε x = measureDensity μ₁ ε x + measureDensity μ₂ ε x := by
  unfold measureDensity
  exact integral_add_measure (integrable_regularizedLaplacian_sub hd hε x)
    (integrable_regularizedLaplacian_sub hd hε x)

theorem measureDensity_mono (hd : 1 ≤ d) (hε : ε ≠ 0) [IsFiniteMeasure μ₂] (h : μ₁ ≤ μ₂) (x : Euc d) :
    measureDensity μ₁ ε x ≤ measureDensity μ₂ ε x := by
  unfold measureDensity
  exact integral_mono_measure h (Eventually.of_forall fun z => regularizedLaplacian_nonneg hd hε _)
    (integrable_regularizedLaplacian_sub hd hε x)

/-- Far from the support: `ψ_ε(v) ≤ d ε² r^{-d-2}/σ_d` for `|v| ≥ r > 0`. -/
theorem regularizedLaplacian_le_of_le_norm (hd : 1 ≤ d) (hε : ε ≠ 0) {r : ℝ} (hr : 0 < r) {v : Euc d}
    (hv : r ≤ ‖v‖) : regularizedLaplacian d ε v ≤ (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2) ^ (-(d : ℝ) / 2 - 1) := by
  have hσ := unitSphereArea_pos hd
  unfold regularizedLaplacian
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have : r ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hr.le hv 2
  nlinarith [sq_nonneg ε]

/-- Far from where `µ` lives, the mollified density is `O(ε²)`. -/
theorem measureDensity_le_of_far (hd : 1 ≤ d) (hε : ε ≠ 0) [IsFiniteMeasure μ] {S : Set (Euc d)} (hS : μ Sᶜ = 0)
    {r : ℝ} (hr : 0 < r) {x : Euc d} (hx : ∀ z ∈ S, r ≤ dist x z) :
    measureDensity μ ε x ≤ (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2) ^ (-(d : ℝ) / 2 - 1) * μ.real univ := by
  unfold measureDensity
  have hle : ∀ᵐ z ∂μ, regularizedLaplacian d ε (x - z) ≤
      (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2) ^ (-(d : ℝ) / 2 - 1) := by
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hS
    simp only [Set.mem_ofPred_eq, not_le] at hz
    intro hzS
    exact not_lt_of_ge (regularizedLaplacian_le_of_le_norm hd hε hr (by rw [← dist_eq_norm]; exact hx z hzS)) hz
  calc ∫ z, regularizedLaplacian d ε (x - z) ∂μ
      ≤ ∫ _z, (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2) ^ (-(d : ℝ) / 2 - 1) ∂μ :=
        integral_mono_ae (integrable_regularizedLaplacian_sub hd hε x) (integrable_const _) hle
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm, Measure.real]

end Density

section Approx

variable {μ μ₁ μ₂ : Measure (Euc d)} {ε : ℝ} {D : Set (Euc d)} {f : BrownianPath d} {t : ℝ≥0}

theorem pcafApprox_add_measure (hd : 1 ≤ d) (hε : ε ≠ 0) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    pcafApprox (μ₁ + μ₂) ε D f t = pcafApprox μ₁ ε D f t + pcafApprox μ₂ ε D f t := by
  unfold pcafApprox timeIntegral
  simp only [measureDensity_add hd hε]
  exact intervalIntegral.integral_add (intervalIntegrable_comp_toNNReal (continuous_density_comp hd hε f) _ _)
    (intervalIntegrable_comp_toNNReal (continuous_density_comp hd hε f) _ _)

theorem pcafApprox_mono_measure (hd : 1 ≤ d) (hε : ε ≠ 0) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ ≤ μ₂) :
    pcafApprox μ₁ ε D f t ≤ pcafApprox μ₂ ε D f t := by
  unfold pcafApprox timeIntegral
  exact intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
    (intervalIntegrable_comp_toNNReal (continuous_density_comp hd hε f) _ _)
    (intervalIntegrable_comp_toNNReal (continuous_density_comp hd hε f) _ _)
    fun u _ => measureDensity_mono hd hε h _

/-- If the path stays at distance `≥ r` from where `µ` lives up to time `t`, `A^ε_t ≤ t · O(ε²)`. -/
theorem pcafApprox_le_of_far (hd : 1 ≤ d) (hε : ε ≠ 0) [IsFiniteMeasure μ] {S : Set (Euc d)} (hS : μ Sᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hf : ∀ u ≤ t, ∀ z ∈ S, r ≤ dist (f u) z) :
    pcafApprox μ ε D f t ≤
      (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2) ^ (-(d : ℝ) / 2 - 1) * μ.real univ * t := by
  unfold pcafApprox
  have hb : ∀ u ≤ stopTimeAt (pathExitTime D) t f, |measureDensity μ ε (f u)| ≤
      (d : ℝ) * ε ^ 2 / unitSphereArea d * (r ^ 2) ^ (-(d : ℝ) / 2 - 1) * μ.real univ := by
    intro u hu
    rw [abs_of_nonneg (measureDensity_nonneg hd hε _)]
    exact measureDensity_le_of_far hd hε hS hr fun z hz => hf u (hu.trans (stopTimeAt_le _ _ _)) z hz
  refine (le_abs_self _).trans ((abs_timeIntegral_le hb).trans ?_)
  have hσ := unitSphereArea_pos hd
  refine mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (stopTimeAt_le _ _ _)) ?_
  positivity

/-- Along the dyadic scales the approximations of a measure living at distance `≥ r` from the path vanish. -/
theorem tendsto_pcafApprox_zero_of_far (hd : 1 ≤ d) [IsFiniteMeasure μ] {S : Set (Euc d)} (hS : μ Sᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hf : ∀ u ≤ t, ∀ z ∈ S, r ≤ dist (f u) z) :
    Tendsto (fun k => pcafApprox μ (dyadicScale k) D f t) atTop (𝓝 0) := by
  have hσ := unitSphereArea_pos hd
  set c : ℝ := (d : ℝ) / unitSphereArea d * (r ^ 2) ^ (-(d : ℝ) / 2 - 1) * μ.real univ * t with hc
  have hlim : Tendsto (fun k => c * dyadicScale k ^ 2) atTop (𝓝 (c * 0 ^ 2)) := by
    refine tendsto_const_nhds.mul (Tendsto.pow ?_ 2)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [show c * (0 : ℝ) ^ 2 = 0 by ring] at hlim
  refine squeeze_zero (fun k => pcafApprox_nonneg hd (dyadicScale_ne_zero k) f t) (fun k => ?_) hlim
  refine (pcafApprox_le_of_far hd (dyadicScale_ne_zero k) hS hr hf).trans (le_of_eq ?_)
  rw [hc]
  ring

end Approx

section Limit

variable {μ μ₁ μ₂ : Measure (Euc d)} {D : Set (Euc d)} {f : BrownianPath d} {t : ℝ≥0}

/-- Adding a measure whose approximations vanish along the dyadic scales does not change the PCAF. -/
theorem measurePCAF_add_of_tendsto_zero (hd : 1 ≤ d) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₂ : Tendsto (fun k => pcafApprox μ₂ (dyadicScale k) D f t) atTop (𝓝 0)) :
    measurePCAF (μ₁ + μ₂) D f t = measurePCAF μ₁ D f t := by
  unfold measurePCAF
  congr 1
  have hsplit : ∀ k, ENNReal.ofReal (pcafApprox (μ₁ + μ₂) (dyadicScale k) D f t) =
      ENNReal.ofReal (pcafApprox μ₁ (dyadicScale k) D f t) + ENNReal.ofReal (pcafApprox μ₂ (dyadicScale k) D f t) := by
    intro k
    rw [pcafApprox_add_measure hd (dyadicScale_ne_zero k), ENNReal.ofReal_add
      (pcafApprox_nonneg hd (dyadicScale_ne_zero k) f t) (pcafApprox_nonneg hd (dyadicScale_ne_zero k) f t)]
  simp only [hsplit]
  have h₂' : Tendsto (fun k => ENNReal.ofReal (pcafApprox μ₂ (dyadicScale k) D f t)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h₂
  exact ENNReal.limsup_add_of_right_tendsto_zero h₂' _

/-- **Localisation**: before the exit time of an open set `O`, the PCAF of `µ` equals the PCAF of `µ|_O`. -/
theorem measurePCAF_restrict_eq (hd : 1 ≤ d) [IsFiniteMeasure μ] {O : Set (Euc d)} (hO : IsOpen O)
    (ht : (t : ℝ≥0∞) < pathExitTime O f) : measurePCAF μ D f t = measurePCAF (μ.restrict O) D f t := by
  -- the image of `[0, t]` is a compact subset of `O`
  have hK : IsCompact (f '' Icc 0 t) := isCompact_Icc.image f.continuous
  have hKO : f '' Icc 0 t ⊆ O := by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_of_lt_pathExitTime (lt_of_le_of_lt (by exact_mod_cast hu.2) ht)
  obtain ⟨r, hr, hrO⟩ := hK.exists_cthickening_subset_open hO hKO
  have hfar : ∀ u ≤ t, ∀ z ∈ Oᶜ, r ≤ dist (f u) z := by
    intro u hu z hz
    by_contra hlt
    push Not at hlt
    have hzK : z ∈ cthickening r (f '' Icc 0 t) :=
      mem_cthickening_of_dist_le z (f u) r _ ⟨u, ⟨zero_le, hu⟩, rfl⟩ (by rw [dist_comm]; exact hlt.le)
    exact hz (hrO hzK)
  have hsplit : μ = μ.restrict O + μ.restrict Oᶜ := (Measure.restrict_add_restrict_compl hO.measurableSet).symm
  have h₂ : Tendsto (fun k => pcafApprox (μ.restrict Oᶜ) (dyadicScale k) D f t) atTop (𝓝 0) :=
    tendsto_pcafApprox_zero_of_far hd (S := Oᶜ) (by simp [Measure.restrict_apply' hO.measurableSet.compl]) hr hfar
  conv_lhs => rw [hsplit]
  exact measurePCAF_add_of_tendsto_zero hd h₂

/-- Monotonicity in the measure, where the approximations of the larger measure converge. -/
theorem measurePCAF_mono_of_tendsto (hd : 1 ≤ d) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ ≤ μ₂) {L : ℝ}
    (hL : Tendsto (fun k => pcafApprox μ₂ (dyadicScale k) D f t) atTop (𝓝 L)) :
    measurePCAF μ₁ D f t ≤ measurePCAF μ₂ D f t := by
  unfold measurePCAF
  have hL' : Tendsto (fun k => ENNReal.ofReal (pcafApprox μ₂ (dyadicScale k) D f t)) atTop
      (𝓝 (ENNReal.ofReal L)) := ENNReal.tendsto_ofReal hL
  have hle : limsup (fun k => ENNReal.ofReal (pcafApprox μ₁ (dyadicScale k) D f t)) atTop ≤
      limsup (fun k => ENNReal.ofReal (pcafApprox μ₂ (dyadicScale k) D f t)) atTop :=
    limsup_le_limsup (Eventually.of_forall fun k =>
      ENNReal.ofReal_le_ofReal (pcafApprox_mono_measure hd (dyadicScale_ne_zero k) h))
      (by isBoundedDefault) (by isBoundedDefault)
  rw [hL'.limsup_eq] at hle ⊢
  exact ENNReal.toNNReal_mono ENNReal.ofReal_ne_top hle

end Limit

end ParameterizedWalk
