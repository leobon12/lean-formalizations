import CriticalCase.Chaos.Defs
import GMCTilings.GMC.Vague

/-!
# Deterministic vague-limit lemmas for the critical chaos (packet CH-DEF; blueprint `CHAOS.md` §4.1)

Everything here is about a deterministic field path `F : ℝ → Rd d → ℝ` (no probability):

* (a) `IsVagueLimAt.unique` (and `IsCritLimit.unique`, `IsBarrierLimit.unique`);
* (e) `restrict_eq_of_integral_eq`: two locally finite measures with the same integrals of every `φ ∈ C_c` supported in an
  open `U` agree on `U`; `IsVagueLimAt.restrict_eq` (densities equal on `U` for large `t`);
* (f) `IsVagueLimAt.measure_le_liminf`: lower semicontinuity on open sets;
* (g) `IsCritLimit.weyl`, `IsVagueNull.weyl` (MK (10.7), pathwise);
* (h) `IsCritLimit.rescale`, `IsVagueNull.rescale` (scaling, CD l. 862–866);
* (d) `exists_isVagueLimAt_of_family`: convergence along GMCTilings' countable family (`cutoffBall`, `vagueFam`), real
  `t → ∞`, gives a vague limit (Riesz–Markov–Kakutani, `RealRMK.rieszMeasure`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal CompactlySupported

open HigherDimLFPP (Rd)

namespace CriticalCase.Chaos

variable {d : ℕ}

/-! ## (a) Uniqueness -/

theorem IsVagueLimAt.isLocallyFiniteMeasure {ρ : ℝ → Rd d → ℝ} {M : Measure (Rd d)} (h : IsVagueLimAt ρ M) :
    IsLocallyFiniteMeasure M := h.1

theorem IsVagueLimAt.tendsto {ρ : ℝ → Rd d → ℝ} {M : Measure (Rd d)} (h : IsVagueLimAt ρ M) {φ : Rd d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∫ x, φ x * ρ t x) atTop (𝓝 (∫ x, φ x ∂M)) := h.2 φ hφ hφc

/-- **(a)** A vague limit (real `t → ∞`) is unique. -/
theorem IsVagueLimAt.unique {ρ : ℝ → Rd d → ℝ} {M M' : Measure (Rd d)} (h1 : IsVagueLimAt ρ M)
    (h2 : IsVagueLimAt ρ M') : M = M' := by
  have := h1.1
  have := h2.1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  exact tendsto_nhds_unique (h1.2 f f.continuous f.hasCompactSupport) (h2.2 f f.continuous f.hasCompactSupport)

theorem IsCritLimit.unique {β : ℝ} {F : ℝ → Rd d → ℝ} {M M' : Measure (Rd d)} (h1 : IsCritLimit d β F M)
    (h2 : IsCritLimit d β F M') : M = M' := IsVagueLimAt.unique h1 h2

theorem IsBarrierLimit.unique {β a : ℝ} {F : ℝ → Rd d → ℝ} {ν ν' : Measure (Rd d)} (h1 : IsBarrierLimit d β a F ν)
    (h2 : IsBarrierLimit d β a F ν') : ν = ν' := IsVagueLimAt.unique h1 h2

/-- Densities that agree for all large `t` have the same vague limits. -/
theorem IsVagueLimAt.congr {ρ ρ' : ℝ → Rd d → ℝ} {M : Measure (Rd d)} (h : IsVagueLimAt ρ M)
    (he : ∀ᶠ t in atTop, ρ t = ρ' t) : IsVagueLimAt ρ' M :=
  ⟨h.1, fun φ hφ hφc => (h.2 φ hφ hφc).congr' (he.mono fun t ht => by simp only [ht])⟩

/-! ## Integrability helpers -/

theorem integrable_cc_mul {f g : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] : Integrable (fun x => f x * g x) μ :=
  (hf.mul hg).integrable_of_hasCompactSupport hfc.mul_right

theorem continuous_critDens {β : ℝ} {F : ℝ → Rd d → ℝ} {t : ℝ} (hF : Continuous (F t)) :
    Continuous (critDens d β F t) := by
  unfold critDens; fun_prop

theorem continuous_addDens {β : ℝ} {F : ℝ → Rd d → ℝ} {t : ℝ} (hF : Continuous (F t)) :
    Continuous (addDens d β F t) := by
  unfold addDens; fun_prop

/-- `∫ φ d(μ.withDensity e^{h}) = ∫ e^{h} φ dμ`. -/
theorem integral_withDensity_exp {μ : Measure (Rd d)} {h : Rd d → ℝ} (hh : Measurable h) (φ : Rd d → ℝ) :
    ∫ x, φ x ∂(μ.withDensity fun x => ENNReal.ofReal (Real.exp (h x))) = ∫ x, Real.exp (h x) * φ x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (hh.exp.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-! ## (g) Weyl covariance (MK (10.7), l. 1492–1500) -/

theorem critDens_add_fun (β : ℝ) (F : ℝ → Rd d → ℝ) (g : Rd d → ℝ) (t : ℝ) (x : Rd d) :
    critDens d β (fun t x => F t x + g x) t x =
      Real.exp (β * g x) * (critDens d β F t x - g x * addDens d β F t x) := by
  unfold critDens addDens
  rw [show β * (F t x + g x) - d * t = β * g x + (β * F t x - d * t) by ring, Real.exp_add]; ring

theorem addDens_add_fun (β : ℝ) (F : ℝ → Rd d → ℝ) (g : Rd d → ℝ) (t : ℝ) (x : Rd d) :
    addDens d β (fun t x => F t x + g x) t x = Real.exp (β * g x) * addDens d β F t x := by
  unfold addDens
  rw [show β * (F t x + g x) - d * t = β * g x + (β * F t x - d * t) by ring, Real.exp_add]

/-- **(g)** `IsVagueNull` is stable under adding a continuous function to the field. -/
theorem IsVagueNull.weyl {β : ℝ} {F : ℝ → Rd d → ℝ} (hN : IsVagueNull d β F) {g : Rd d → ℝ} (hg : Continuous g) :
    IsVagueNull d β (fun t x => F t x + g x) := by
  intro φ hφ hφc
  have := hN (fun x => φ x * Real.exp (β * g x)) (by fun_prop) hφc.mul_right
  refine this.congr fun t => integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [addDens_add_fun]; ring

/-- **(g) Weyl (MK (10.7))**: if `D_t^F → M` vaguely and `A_t^F → 0`, then for a continuous `g`,
`D_t^{F+g} → e^{βg} M` vaguely. Pathwise form of MK l. 1495–1500 (so it covers random `g`). -/
theorem IsCritLimit.weyl {β : ℝ} {F : ℝ → Rd d → ℝ} {M : Measure (Rd d)} (hF : ∀ t, Continuous (F t))
    (hM : IsCritLimit d β F M) (hN : IsVagueNull d β F) {g : Rd d → ℝ} (hg : Continuous g) :
    IsCritLimit d β (fun t x => F t x + g x) (M.withDensity fun x => ENNReal.ofReal (Real.exp (β * g x))) := by
  have := hM.1
  refine ⟨IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop), fun φ hφ hφc => ?_⟩
  have h1 := hM.2 (fun x => φ x * Real.exp (β * g x)) (by fun_prop) hφc.mul_right
  have h2 := hN (fun x => φ x * g x * Real.exp (β * g x)) (by fun_prop) (hφc.mul_right.mul_right)
  rw [integral_withDensity_exp ((hg.measurable).const_mul β)]
  have e : ∀ t, ∫ x, φ x * critDens d β (fun t x => F t x + g x) t x =
      (∫ x, φ x * Real.exp (β * g x) * critDens d β F t x) -
        ∫ x, φ x * g x * Real.exp (β * g x) * addDens d β F t x := by
    intro t
    rw [← integral_sub (integrable_cc_mul (f := fun x => φ x * Real.exp (β * g x)) (by fun_prop) hφc.mul_right
        (continuous_critDens (hF t)))
      (integrable_cc_mul (f := fun x => φ x * g x * Real.exp (β * g x)) (by fun_prop) (hφc.mul_right.mul_right)
        (continuous_addDens (hF t)))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [critDens_add_fun]; ring
  simp_rw [e]
  have := h1.sub h2
  rw [sub_zero] at this
  rwa [show ∫ x, Real.exp (β * g x) * φ x ∂M = ∫ x, φ x * Real.exp (β * g x) ∂M from
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)]

/-! ## (h) Rescaling (CD l. 862–866; MK (6.7)) -/

/-- The affine homeomorphism `u ↦ z + r • u`, `r ≠ 0`. -/
def affineHomeo (z : Rd d) {r : ℝ} (hr : r ≠ 0) : Rd d ≃ₜ Rd d :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft z)

@[simp] theorem affineHomeo_apply (z : Rd d) {r : ℝ} (hr : r ≠ 0) (u : Rd d) : affineHomeo z hr u = z + r • u := rfl

/-- Change of variables `x = z + r • u`: `∫ f dx = r^d ∫ f(z + r • u) du`. -/
theorem integral_eq_pow_mul_integral_affine (z : Rd d) {r : ℝ} (hr : 0 < r) (f : Rd d → ℝ) :
    ∫ x, f x = r ^ d * ∫ u, f (z + r • u) := by
  have h1 := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Rd d))) (fun v => f (z + v)) r
  rw [integral_add_left_eq_self f z, finrank_euclideanSpace_fin, smul_eq_mul, abs_inv,
    abs_of_pos (pow_pos hr d)] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]

theorem isLocallyFiniteMeasure_map_homeomorph (T : Rd d ≃ₜ Rd d) (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (μ.map T) := by
  have := Measure.IsFiniteMeasureOnCompacts.map μ T
  infer_instance

theorem exp_neg_pow (t₀ : ℝ) : Real.exp (-t₀) ^ d = Real.exp (-(d * t₀)) := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- **(h)** `IsVagueNull` transported by rescaling. -/
theorem IsVagueNull.rescale {β t₀ : ℝ} {F F' : ℝ → Rd d → ℝ} (z : Rd d)
    (hFF' : ∀ s, 0 ≤ s → ∀ u, F (t₀ + s) (z + Real.exp (-t₀) • u) = F t₀ (z + Real.exp (-t₀) • u) + F' s u)
    (hF0 : Continuous (F t₀)) (hN : IsVagueNull d β F') : IsVagueNull d β F := by
  intro φ hφ hφc
  set r := Real.exp (-t₀) with hr_def
  have hr : 0 < r := Real.exp_pos _
  set T := affineHomeo z hr.ne'
  have hT : ∀ u, T u = z + r • u := fun u => rfl
  set ψ : Rd d → ℝ := fun u => φ (T u) * Real.exp (β * F t₀ (T u) - d * t₀)
  have hψ : Continuous ψ := by
    have := T.continuous; simp only [ψ]; fun_prop
  have hψc : HasCompactSupport ψ := (hφc.comp_homeomorph T).mul_right
  have key : ∀ s, 0 ≤ s → ∫ x, φ x * addDens d β F (t₀ + s) x = r ^ d * ∫ u, ψ u * addDens d β F' s u := by
    intro s hs
    rw [integral_eq_pow_mul_integral_affine z hr]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ψ, addDens, ← hT]
    rw [hT, hFF' s hs u, ← hT, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hlim : Tendsto (fun s => r ^ d * ∫ u, ψ u * addDens d β F' s u) atTop (𝓝 (r ^ d * 0)) :=
    (hN ψ hψ hψc).const_mul _
  rw [mul_zero] at hlim
  have hs : Tendsto (fun t : ℝ => t - t₀) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine (hlim.comp hs).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  simp only [Function.comp]
  rw [← key (t - t₀) (by linarith), add_sub_cancel]

/-- **(h) Rescaling.** With `r = e^{−t₀}` and `T u = z + r • u`: if `F(t₀ + s, T u) = F(t₀, T u) + F'(s, u)` for `s ≥ 0`,
`F t₀` and every `F' s` are continuous, `D^{F'} → M'` and `A^{F'} → 0`, then `D^F → T_*(e^{βF_{t₀}∘T − 2dt₀} M')`. -/
theorem IsCritLimit.rescale {β t₀ : ℝ} {F F' : ℝ → Rd d → ℝ} {M' : Measure (Rd d)} (z : Rd d)
    (hFF' : ∀ s, 0 ≤ s → ∀ u, F (t₀ + s) (z + Real.exp (-t₀) • u) = F t₀ (z + Real.exp (-t₀) • u) + F' s u)
    (hF0 : Continuous (F t₀)) (hF' : ∀ s, Continuous (F' s)) (hM : IsCritLimit d β F' M')
    (hN : IsVagueNull d β F') :
    IsCritLimit d β F (Measure.map (fun u => z + Real.exp (-t₀) • u)
      (M'.withDensity fun u => ENNReal.ofReal (Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀)))) := by
  set r := Real.exp (-t₀) with hr_def
  have hr : 0 < r := Real.exp_pos _
  set T := affineHomeo z hr.ne'
  have hT : ∀ u, T u = z + r • u := fun u => rfl
  have hTf : (fun u => z + r • u) = ⇑T := rfl
  have := hM.1
  have hρc : Continuous fun u => β * F t₀ (T u) - 2 * d * t₀ := by have := T.continuous; fun_prop
  refine ⟨?_, fun φ hφ hφc => ?_⟩
  · have hρc' : Continuous fun u => Real.exp (β * F t₀ (z + r • u) - 2 * d * t₀) := Real.continuous_exp.comp hρc
    have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := M') hρc'
    rw [hTf]
    exact isLocallyFiniteMeasure_map_homeomorph T _
  set ψ₁ : Rd d → ℝ := fun u => φ (T u) * Real.exp (β * F t₀ (T u) - d * t₀)
  set ψ₂ : Rd d → ℝ := fun u => φ (T u) * Real.exp (β * F t₀ (T u) - d * t₀) * (β * t₀ - F t₀ (T u))
  have hTc := T.continuous
  have hψ₁ : Continuous ψ₁ := by simp only [ψ₁]; fun_prop
  have hψ₂ : Continuous ψ₂ := by simp only [ψ₂]; fun_prop
  have hψ₁c : HasCompactSupport ψ₁ := (hφc.comp_homeomorph T).mul_right
  have hψ₂c : HasCompactSupport ψ₂ := (hφc.comp_homeomorph T).mul_right.mul_right
  have key : ∀ s, 0 ≤ s → ∫ x, φ x * critDens d β F (t₀ + s) x =
      r ^ d * ((∫ u, ψ₁ u * critDens d β F' s u) + ∫ u, ψ₂ u * addDens d β F' s u) := by
    intro s hs
    have i1 : Integrable (fun u => ψ₁ u * critDens d β F' s u) :=
      (hψ₁.mul (continuous_critDens (hF' s))).integrable_of_hasCompactSupport hψ₁c.mul_right
    have i2 : Integrable (fun u => ψ₂ u * addDens d β F' s u) :=
      (hψ₂.mul (continuous_addDens (hF' s))).integrable_of_hasCompactSupport hψ₂c.mul_right
    rw [integral_eq_pow_mul_integral_affine z hr, ← integral_add i1 i2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ψ₁, ψ₂, critDens, addDens, hT]
    rw [hFF' s hs u]
    have e : Real.exp (β * (F t₀ (z + r • u) + F' s u) - d * (t₀ + s)) =
        Real.exp (β * F t₀ (z + r • u) - d * t₀) * Real.exp (β * F' s u - d * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; ring
  have hlim := (((hM.2 ψ₁ hψ₁ hψ₁c).add (hN ψ₂ hψ₂ hψ₂c)).const_mul (r ^ d))
  rw [add_zero] at hlim
  have hs : Tendsto (fun t : ℝ => t - t₀) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have htarget : ∫ x, φ x ∂(Measure.map (fun u => z + r • u)
      (M'.withDensity fun u => ENNReal.ofReal (Real.exp (β * F t₀ (z + r • u) - 2 * d * t₀)))) =
      r ^ d * ∫ u, ψ₁ u ∂M' := by
    rw [hTf, integral_map T.continuous.aemeasurable hφ.aestronglyMeasurable]
    simp only [← hT]
    rw [integral_withDensity_exp hρc.measurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ψ₁, hr_def, exp_neg_pow]
    rw [show Real.exp (β * F t₀ (T u) - 2 * d * t₀) = Real.exp (-(d * t₀)) * Real.exp (β * F t₀ (T u) - d * t₀) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [htarget]
  refine (hlim.comp hs).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  simp only [Function.comp]
  rw [← key (t - t₀) (by linarith), add_sub_cancel]

/-! ## (e) Agreement on an open set -/

/-- `μ K ≤ ∫ χ dμ` for a `[0,1]`-valued `χ ∈ C_c` equal to `1` on `K`. -/
theorem measure_le_ofReal_integral_cutoff {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {K : Set (Rd d)}
    (hK : IsCompact K) {χ : Rd d → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (h1 : ∀ x ∈ K, χ x = 1)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) : μ K ≤ ENNReal.ofReal (∫ x, χ x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hχ.integrable_of_hasCompactSupport hχc)
    (Eventually.of_forall fun x => (h01 x).1), ← lintegral_indicator_one₀ hK.measurableSet.nullMeasurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ K
  · simp [indicator_of_mem hx, h1 x hx]
  · simp [indicator_of_notMem hx]

/-- `∫ χ dμ ≤ μ U` for a `[0,1]`-valued `χ ∈ C_c` with `tsupport χ ⊆ U`. -/
theorem ofReal_integral_cutoff_le {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {U : Set (Rd d)}
    (hU : IsOpen U) {χ : Rd d → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ U)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) : ENNReal.ofReal (∫ x, χ x ∂μ) ≤ μ U := by
  rw [ofReal_integral_eq_lintegral_ofReal (hχ.integrable_of_hasCompactSupport hχc)
    (Eventually.of_forall fun x => (h01 x).1), ← lintegral_indicator_one₀ hU.measurableSet.nullMeasurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ U
  · simp only [indicator_of_mem hx, Pi.one_apply]
    exact ENNReal.ofReal_le_one.2 (h01 x).2
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h), ENNReal.ofReal_zero]

theorem measure_le_of_integral_eq {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {W : Set (Rd d)} (hW : IsOpen W)
    (h : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ W → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ W ≤ ν W := by
  rw [hW.measure_eq_iSup_isCompact μ]
  refine iSup₂_le fun K hKW => iSup_le fun hK => ?_
  obtain ⟨χ, hχ, hχc, hsupp, h1, h01⟩ := GMCTilings.exists_cutoff hW hK hKW
  calc μ K ≤ ENNReal.ofReal (∫ x, χ x ∂μ) := measure_le_ofReal_integral_cutoff hK hχ hχc h1 h01
    _ = ENNReal.ofReal (∫ x, χ x ∂ν) := by rw [h χ hχ hχc hsupp]
    _ ≤ ν W := ofReal_integral_cutoff_le hW hχ hχc hsupp h01

/-- **(e)** Two locally finite measures with the same integrals of every `φ ∈ C_c` supported in the open set `U` agree
on `U`. -/
theorem restrict_eq_of_integral_eq {μ ν : Measure (Rd d)} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    {U : Set (Rd d)} (hU : IsOpen U)
    (h : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ.restrict U = ν.restrict U := by
  have hle : ∀ W, IsOpen W → W ⊆ U → μ W = ν W := fun W hW hWU =>
    le_antisymm (measure_le_of_integral_eq hW fun φ a b c => h φ a b (c.trans hWU))
      (measure_le_of_integral_eq hW fun φ a b c => (h φ a b (c.trans hWU)).symm)
  refine Measure.ext_of_generateFrom_of_iUnion {s | IsOpen s} (fun n : ℕ => ball (0 : Rd d) n)
    (by rw [BorelSpace.measurable_eq (α := Rd d)]; rfl) isPiSystem_isOpen (iUnion_ball_nat 0)
    (fun n => by simp only [mem_ofPred_eq]; exact isOpen_ball) (fun n => ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne)
    (fun s hs => ?_)
  have hs' : IsOpen s := hs
  rw [Measure.restrict_apply hs'.measurableSet, Measure.restrict_apply hs'.measurableSet]
  exact hle _ (hs'.inter hU) inter_subset_right

/-- **(e)** Vague limits of densities that agree on the open set `U` for all large `t` agree on `U`. -/
theorem IsVagueLimAt.restrict_eq {ρ ρ' : ℝ → Rd d → ℝ} {μ ν : Measure (Rd d)} (hμ : IsVagueLimAt ρ μ)
    (hν : IsVagueLimAt ρ' ν) {U : Set (Rd d)} (hU : IsOpen U) (he : ∀ᶠ t in atTop, ∀ x ∈ U, ρ t x = ρ' t x) :
    μ.restrict U = ν.restrict U := by
  have := hμ.1
  have := hν.1
  refine restrict_eq_of_integral_eq hU fun φ hφ hφc hsupp => ?_
  refine tendsto_nhds_unique (hμ.2 φ hφ hφc) ((hν.2 φ hφ hφc).congr' ?_)
  filter_upwards [he] with t ht
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · simp only [ht x hx]
  · simp only [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h), zero_mul]

/-! ## (f) Lower semicontinuity on open sets -/

/-- **(f)** If `ρ_t ≥ 0` for large `t` and `ρ_t dx → ν` vaguely, then `ν U ≤ liminf_t ∫_U ρ_t` for every open `U`. -/
theorem IsVagueLimAt.measure_le_liminf {ρ : ℝ → Rd d → ℝ} {ν : Measure (Rd d)} (h : IsVagueLimAt ρ ν)
    (hρ : ∀ᶠ t in atTop, ∀ x, 0 ≤ ρ t x) {U : Set (Rd d)} (hU : IsOpen U) :
    ν U ≤ liminf (fun t => ∫⁻ x in U, ENNReal.ofReal (ρ t x)) atTop := by
  have := h.1
  rw [hU.measure_eq_iSup_isCompact ν]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  obtain ⟨χ, hχ, hχc, hsupp, h1, h01⟩ := GMCTilings.exists_cutoff hU hK hKU
  have hlim : Tendsto (fun t => ENNReal.ofReal (∫ x, χ x * ρ t x)) atTop (𝓝 (ENNReal.ofReal (∫ x, χ x ∂ν))) :=
    ENNReal.tendsto_ofReal (h.2 χ hχ hχc)
  calc ν K ≤ ENNReal.ofReal (∫ x, χ x ∂ν) := measure_le_ofReal_integral_cutoff hK hχ hχc h1 h01
    _ = liminf (fun t => ENNReal.ofReal (∫ x, χ x * ρ t x)) atTop := hlim.liminf_eq.symm
    _ ≤ liminf (fun t => ∫⁻ x in U, ENNReal.ofReal (ρ t x)) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [hρ] with t ht
      have hpt : ∀ x, ENNReal.ofReal (χ x * ρ t x) ≤ U.indicator (fun x => ENNReal.ofReal (ρ t x)) x := by
        intro x
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (ht x) (h01 x).2)
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h), zero_mul,
            ENNReal.ofReal_zero]
      by_cases hi : Integrable (fun x => χ x * ρ t x)
      · rw [ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x => mul_nonneg (h01 x).1 (ht x)), ← lintegral_indicator hU.measurableSet]
        exact lintegral_mono hpt
      · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-! ## (d) Real-`t` limits from a countable family (Riesz–Markov–Kakutani) -/

theorem abs_integral_mul_sub_le {ρ : Rd d → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : LocallyIntegrable ρ)
    {f g χ : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hχ : Continuous χ) (hχc : HasCompactSupport χ) {c : ℝ}
    (hb : ∀ x, |f x - g x| ≤ c * χ x) :
    |(∫ x, f x * ρ x) - ∫ x, g x * ρ x| ≤ c * ∫ x, χ x * ρ x := by
  have i : ∀ {k : Rd d → ℝ}, Continuous k → HasCompactSupport k → Integrable (fun x => k x * ρ x) :=
    fun hk hkc => by simpa only [smul_eq_mul] using hρi.integrable_smul_left_of_hasCompactSupport hk hkc
  rw [← integral_sub (i hf hfc) (i hg hgc), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((i hχ hχc).const_mul c) (Eventually.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hρ0 x), Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x) (hρ0 x)

/-- **(d) Real-`t` upgrade.** Let `ρ_t ≥ 0` be locally integrable for large `t`. If `∫ φ ρ_t` converges as real
`t → ∞` for every `φ` in GMCTilings' countable family (the cutoffs `cutoffBall d n` and the `vagueFam d n k`), then
`ρ_t dx` has a vague limit (real `t → ∞`). -/
theorem exists_isVagueLimAt_of_family {ρ : ℝ → Rd d → ℝ} (hρ0 : ∀ᶠ t in atTop, ∀ x, 0 ≤ ρ t x)
    (hρi : ∀ᶠ t in atTop, LocallyIntegrable (ρ t))
    (hcut : ∀ n, ∃ L, Tendsto (fun t => ∫ x, GMCTilings.cutoffBall d n x * ρ t x) atTop (𝓝 L))
    (hfam : ∀ n k, ∃ L, Tendsto (fun t => ∫ x, GMCTilings.vagueFam d n k x * ρ t x) atTop (𝓝 L)) :
    ∃ M, IsVagueLimAt ρ M := by
  have hall : ∀ f : Rd d → ℝ, Continuous f → HasCompactSupport f →
      ∃ L, Tendsto (fun t => ∫ x, f x * ρ t x) atTop (𝓝 L) := by
    intro f hf hfc
    obtain ⟨n, hn⟩ := GMCTilings.exists_vagueFam_approx hf hfc
    obtain ⟨L, hL⟩ := hcut (n + 1)
    have hbd : ∀ᶠ t in atTop, ∫ x, GMCTilings.cutoffBall d (n + 1) x * ρ t x ≤ |L| + 1 :=
      hL.eventually (ge_mem_nhds (by linarith [le_abs_self L]))
    refine GMCTilings.exists_tendsto_of_approx fun ε hε => ?_
    obtain ⟨k, hk⟩ := hn (ε / (|L| + 1)) (by positivity)
    refine ⟨_, hfam n k, ?_⟩
    filter_upwards [hbd, hρ0, hρi] with t h1 h0 hi
    refine (abs_integral_mul_sub_le h0 hi hf hfc (GMCTilings.continuous_vagueFam n k)
      (GMCTilings.hasCompactSupport_vagueFam n k) (GMCTilings.continuous_cutoffBall (n + 1))
      (GMCTilings.hasCompactSupport_cutoffBall (n + 1)) hk).trans ?_
    calc ε / (|L| + 1) * ∫ x, GMCTilings.cutoffBall d (n + 1) x * ρ t x ≤ ε / (|L| + 1) * (|L| + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := by field_simp
  have hc : ∀ f : C_c(Rd d, ℝ), ∃ L, Tendsto (fun t => ∫ x, f x * ρ t x) atTop (𝓝 L) := fun f =>
    hall f f.continuous f.hasCompactSupport
  choose L hL using hc
  have hint : ∀ f : C_c(Rd d, ℝ), ∀ᶠ t in atTop, Integrable (fun x => f x * ρ t x) := fun f =>
    hρi.mono fun t hi => by
      have := hi.integrable_smul_left_of_hasCompactSupport (g := (f : Rd d → ℝ)) f.continuous f.hasCompactSupport
      simpa only [smul_eq_mul] using this
  let Λ₀ : C_c(Rd d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr' ?_)
        filter_upwards [hint f, hint g] with t hf hg
        rw [← integral_add hf hg]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply]; ring
      map_smul' := fun c f => by
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr' (Eventually.of_forall fun t => ?_))
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
  let Λ : C_c(Rd d, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun f hf => by
    refine ge_of_tendsto (hL f) ?_
    filter_upwards [hρ0] with t h0
    exact integral_nonneg fun x => mul_nonneg (hf x) (h0 x)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hf hfc => ?_⟩
  let f' : C_c(Rd d, ℝ) := ⟨⟨f, hf⟩, hfc⟩
  have e : ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L f' := RealRMK.integral_rieszMeasure Λ f'
  rw [e]
  exact hL f'

end CriticalCase.Chaos
