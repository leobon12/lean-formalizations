import CriticalCase.Chaos.Limit
import CriticalCase.Chaos.Version
import CriticalCase.Chaos.BarrierPlug
import MinkowskiContent.Field.Filtration
import MinkowskiContent.Field.Scaling

/-!
# CH-DEC: the coarse decomposition (6.2) at criticality, scaling, independence (packet P-CD-CH-DEC)

Source: CD (`source/conformal-dimension-2026-11-23.pdf`) l. 862–877 (§6.1: "`(X − H_n)(z + e^{−n}·)` has the law of `X` and
is independent of the coarse noise through time `n`"; display (6.2) `μ_X(dx) = e^{γH_n(x) − γ²n/2} μ_{X−H_n}(dx)`; "At
criticality the extra derivative term is a bounded coarse multiplier of ordinary critical chaos, which tends to zero");
blueprint `blueprint/CHAOS.md` §4.11. Plan `planning/PACKETS-CD.md`, card CH-DEC. Graph `planning/graph/CD/DEPGRAPH.md`,
nodes `ext.chaos.coarse-decomposition` (contract `ext.chaos.coarse-decomposition@crit-1`) and `cd.eq.6.2` (contract
`cd.eq.6.2@crit-1`).

Notation: `W' = MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z` (the noise of `X − H_{t₀}` read in the window
`T u = z + e^{−t₀} u`; a white noise by `isWhiteNoise_wnScale`), `F = bandPathFun P W ω`, `F' = bandPathFun P W' ω`;
CH-VER (`ae_bandField_wnScale`) gives a.s. `F (t₀ + s) (T u) = F t₀ (T u) + F' s u` for all `s ≥ 0`, `u`.

**Early start (plan rule D-6, ruling CR16).** Of the start predecessors, CH-VER (`Version.lean`) has landed; CH-CD
(`CDFacts.lean`) is conditional on CH-EX; CH-EX has only its conditional `exists_critMeasure_of` (`Limit.lean`). `Limit.lean`
and `CDFacts.lean` cannot be imported together (both declare `CriticalCase.Chaos.ae_existsUnique_isCritLimit_of`), so this
file imports `Limit.lean` (CH-EX's pathwise lemmas) and re-proves CH-CD's 12-line `measurable_bandField_wnScale_fineSigma`
as a private lemma. Every theorem below that needs CH-EX takes CH-EX's plan headline
(`CriticalCase.Chaos.exists_critMeasure`, `planning/PACKETS-MK.md` CH-EX block) verbatim as the `Prop`-valued binder
`hCHEX`, under a distinct name `…_of`. CH-CD's headline (`ae_forall_isCritLimit_add`, Weyl multiplication) is **not** needed:
the decomposition uses only the IsVagueNull clause of CH-EX (the content of CH-CD's `ae_isVagueNull_bandPath_of`) and
CH-DEF's pathwise rescaling `IsCritLimit.rescale`. So `hCHEX` is the only extra hypothesis. No node is closed here.

As ruled in CR17 (GCR-CHCD-1), the conditional theorems are delivered at `Ω : Type` with `2 ≤ d`, because CH-EX's headline
is stated that way.

* §1 (pathwise): `integral_mul_critDens_decomp` (the decomposition before the limit, with the extra derivative term),
  `tendsto_decomp_extra`, and `isCritLimit_vagueLim_of_isCritLimit` (under a barrier on every ball, the positive parts
  `D⁺_k` have the critical limit as their vague limit).
* §2 (unconditional): `ext_chaos_coarse_decomposition` (node theorem), `measurable_integral_critPlus_of`.
* §3 (conditional on CH-EX): **headline** `ae_decomp_of`; `cd_eq_6_2_of` (node theorem); second deliverable
  `exists_critMeasure_fineSigma_of`; `exists_critMeasure_fineSigma_indep_of` (independence from `𝓕_{t₀}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open LBMHigherDim (vagueLim)
open GMCTilings (cutoffBall vagueFam)

namespace CriticalCase.Chaos

open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## 1. Pathwise statements -/

section Pathwise

variable {β : ℝ} {F : ℝ → Rd d → ℝ}

/-- **The decomposition before the limit, with the extra derivative term** (CD l. 872–876). Let `T u = z + e^{−t₀} u`
and suppose `F (t₀ + s) (T u) = F t₀ (T u) + F' s u` for `s ≥ 0`. For `φ ∈ C_c`,
`∫ φ D^F_{t₀+s} = ∫ φ∘T · e^{βF_{t₀}∘T − 2dt₀} D^{F'}_s + ∫ φ∘T · e^{βF_{t₀}∘T − 2dt₀} (βt₀ − F_{t₀}∘T) A^{F'}_s`.
The second term is the extra derivative term: the coarse multiplier `(βt₀ − F_{t₀}∘T) e^{βF_{t₀}∘T − 2dt₀}` times the
ordinary chaos `A^{F'}_s = e^{βF'_s − ds} du`. -/
theorem integral_mul_critDens_decomp {t₀ : ℝ} {F' : ℝ → Rd d → ℝ} (z : Rd d)
    (hFF' : ∀ s, 0 ≤ s → ∀ u, F (t₀ + s) (z + Real.exp (-t₀) • u) = F t₀ (z + Real.exp (-t₀) • u) + F' s u)
    (hF0 : Continuous (F t₀)) (hF' : ∀ s, Continuous (F' s)) {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, φ x * critDens d β F (t₀ + s) x =
      (∫ u, φ (z + Real.exp (-t₀) • u) * Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀) *
        critDens d β F' s u) +
      ∫ u, φ (z + Real.exp (-t₀) • u) * Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀) *
        (β * t₀ - F t₀ (z + Real.exp (-t₀) • u)) * addDens d β F' s u := by
  set r := Real.exp (-t₀) with hr_def
  have hr : 0 < r := Real.exp_pos _
  set T := affineHomeo z hr.ne'
  have hT : ∀ u, T u = z + r • u := fun u => rfl
  have hTc := T.continuous
  set ψ₁ : Rd d → ℝ := fun u => φ (T u) * Real.exp (β * F t₀ (T u) - 2 * d * t₀) with hψ₁
  set ψ₂ : Rd d → ℝ := fun u => φ (T u) * Real.exp (β * F t₀ (T u) - 2 * d * t₀) * (β * t₀ - F t₀ (T u)) with hψ₂
  have hψ₁c : Continuous ψ₁ := by simp only [ψ₁]; fun_prop
  have hψ₂c : Continuous ψ₂ := by simp only [ψ₂]; fun_prop
  have hψ₁s : HasCompactSupport ψ₁ := (hφc.comp_homeomorph T).mul_right
  have hψ₂s : HasCompactSupport ψ₂ := (hφc.comp_homeomorph T).mul_right.mul_right
  have i1 : Integrable (fun u => ψ₁ u * critDens d β F' s u) :=
    integrable_cc_mul hψ₁c hψ₁s (continuous_critDens (hF' s))
  have i2 : Integrable (fun u => ψ₂ u * addDens d β F' s u) :=
    integrable_cc_mul hψ₂c hψ₂s (continuous_addDens (hF' s))
  change _ = (∫ u, ψ₁ u * critDens d β F' s u) + ∫ u, ψ₂ u * addDens d β F' s u
  rw [integral_eq_pow_mul_integral_affine z hr, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ψ₁, ψ₂, critDens, addDens, hT]
  rw [hFF' s hs u, hr_def, exp_neg_pow]
  have e : Real.exp (-(d * t₀)) * Real.exp (β * (F t₀ (z + Real.exp (-t₀) • u) + F' s u) - d * (t₀ + s)) =
      Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀) * Real.exp (β * F' s u - d * s) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-(d * t₀)) * (φ (z + Real.exp (-t₀) • u) * ((β * (t₀ + s) - (F t₀ (z + Real.exp (-t₀) • u) + F' s u)) *
        Real.exp (β * (F t₀ (z + Real.exp (-t₀) • u) + F' s u) - d * (t₀ + s))))
      = φ (z + Real.exp (-t₀) • u) * (β * (t₀ + s) - (F t₀ (z + Real.exp (-t₀) • u) + F' s u)) *
        (Real.exp (-(d * t₀)) * Real.exp (β * (F t₀ (z + Real.exp (-t₀) • u) + F' s u) - d * (t₀ + s))) := by ring
    _ = _ := by rw [e]; ring

/-- `∫ φ d(T_*(e^{βF_{t₀}∘T − 2dt₀} M')) = ∫ φ∘T · e^{βF_{t₀}∘T − 2dt₀} dM'`. -/
theorem integral_map_withDensity_decomp {t₀ : ℝ} (z : Rd d) (hF0 : Continuous (F t₀)) (M' : Measure (Rd d))
    {φ : Rd d → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂(Measure.map (fun u => z + Real.exp (-t₀) • u)
      (M'.withDensity fun u => ENNReal.ofReal (Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀)))) =
      ∫ u, φ (z + Real.exp (-t₀) • u) * Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀) ∂M' := by
  have hr : 0 < Real.exp (-t₀) := Real.exp_pos _
  set T := affineHomeo z hr.ne'
  have hTf : (fun u => z + Real.exp (-t₀) • u) = ⇑T := rfl
  have hTc := T.continuous
  have hρc : Continuous fun u => β * F t₀ (T u) - 2 * d * t₀ := by fun_prop
  have hT : ∀ u, T u = z + Real.exp (-t₀) • u := fun u => rfl
  rw [hTf, integral_map T.continuous.aemeasurable hφ.aestronglyMeasurable]
  simp only [← hT]
  rw [integral_withDensity_exp hρc.measurable]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  exact mul_comm _ _

/-- **The extra term carries the whole discrepancy in the limit**: if `D^{F'} → M'` vaguely then
`∫ φ D^F_{t₀+s} − (extra derivative term at s) → ∫ φ d(T_*(e^{βF_{t₀}∘T − 2dt₀} M'))` as `s → ∞`. -/
theorem tendsto_decomp_extra {t₀ : ℝ} {F' : ℝ → Rd d → ℝ} {M' : Measure (Rd d)} (z : Rd d)
    (hFF' : ∀ s, 0 ≤ s → ∀ u, F (t₀ + s) (z + Real.exp (-t₀) • u) = F t₀ (z + Real.exp (-t₀) • u) + F' s u)
    (hF0 : Continuous (F t₀)) (hF' : ∀ s, Continuous (F' s)) (hM : IsCritLimit d β F' M') {φ : Rd d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun s => (∫ x, φ x * critDens d β F (t₀ + s) x) -
        ∫ u, φ (z + Real.exp (-t₀) • u) * Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀) *
          (β * t₀ - F t₀ (z + Real.exp (-t₀) • u)) * addDens d β F' s u) atTop
      (𝓝 (∫ x, φ x ∂(Measure.map (fun u => z + Real.exp (-t₀) • u)
        (M'.withDensity fun u => ENNReal.ofReal (Real.exp (β * F t₀ (z + Real.exp (-t₀) • u) - 2 * d * t₀)))))) := by
  have hr : 0 < Real.exp (-t₀) := Real.exp_pos _
  set T := affineHomeo z hr.ne'
  have hTc := T.continuous
  have hψ₁c : Continuous fun u => φ (T u) * Real.exp (β * F t₀ (T u) - 2 * d * t₀) := by fun_prop
  have hψ₁s : HasCompactSupport fun u => φ (T u) * Real.exp (β * F t₀ (T u) - 2 * d * t₀) :=
    (hφc.comp_homeomorph T).mul_right
  rw [integral_map_withDensity_decomp z hF0 M' hφ]
  refine (hM.2 _ hψ₁c hψ₁s).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [integral_mul_critDens_decomp z hFF' hF0 hF' hφ hφc hs, add_sub_cancel_right]
  rfl

/-- **The positive parts converge to the critical limit under a barrier.** If `D^F → M` vaguely, `A^F → 0`, and every
ball `closedBall 0 j` lies under an integer barrier, then the vague limit of the positive parts
`D⁺_k = (βk − F_k)⁺ e^{βF_k − dk} dx`, `k ∈ ℕ`, is a critical limit of `F` (hence equals `M`). Variant of CH-EX's
`isCritLimit_vagueLim_of_bar`, with the limits of `∫ φ D_t` taken from `M` instead of from barrier limits. -/
theorem isCritLimit_vagueLim_of_isCritLimit (hF : ∀ t, Continuous (F t)) {M : Measure (Rd d)}
    (hM : IsCritLimit d β F M) (hN : IsVagueNull d β F)
    (hbar : ∀ j : ℕ, ∃ a : ℕ, ∀ x ∈ closedBall (0 : Rd d) j, ∀ t : ℝ, 0 ≤ t → 0 < (a : ℝ) + β * t - F t x) :
    IsCritLimit d β F (vagueLim fun k : ℕ => volume.withDensity fun x => ENNReal.ofReal (max (critDens d β F k x) 0)) := by
  have hneg : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ x, φ x * max (-critDens d β F t x) 0) atTop (𝓝 0) := by
    intro φ hφ hφc
    obtain ⟨j, hj⟩ := exists_nat_forall_notMem_closedBall hφc
    obtain ⟨a, ha⟩ := hbar j
    exact tendsto_integral_mul_negPart_of_bar hF (Nat.cast_nonneg a) ha hN hφ hφc hj
  have hsplit : ∀ (φ : Rd d → ℝ), Continuous φ → HasCompactSupport φ → ∀ t,
      ∫ x, φ x * max (critDens d β F t x) 0 =
        (∫ x, φ x * critDens d β F t x) + ∫ x, φ x * max (-critDens d β F t x) 0 := by
    intro φ hφ hφc t
    rw [← integral_add (integrable_mul_critDens hF hφ hφc t)
      (integrable_cc_mul (g := fun x => max (-critDens d β F t x) 0) hφ hφc
        ((continuous_critDens (hF t)).neg.max continuous_const))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← mul_add]
    congr 1
    rcases le_total 0 (critDens d β F t x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hplus : ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∃ L, Tendsto (fun t => ∫ x, φ x * max (critDens d β F t x) 0) atTop (𝓝 L) := by
    intro φ hφ hφc
    have h := (hM.2 φ hφ hφc).add (hneg φ hφ hφc)
    rw [add_zero] at h
    exact ⟨_, h.congr fun t => (hsplit φ hφ hφc t).symm⟩
  have hV := isVagueLimAt_vagueLim (ρ := fun t x => max (critDens d β F t x) 0)
    (fun t _ x => le_max_right _ _) (fun t _ => (continuous_max_critDens hF t).measurable)
    (fun t _ => IsLocallyFiniteMeasure.withDensity_ofReal (continuous_max_critDens hF t))
    (fun n => hplus _ (GMCTilings.continuous_cutoffBall n) (GMCTilings.hasCompactSupport_cutoffBall n))
    (fun n k => hplus _ (GMCTilings.continuous_vagueFam n k) (GMCTilings.hasCompactSupport_vagueFam n k))
  refine ⟨hV.1, fun φ hφ hφc => ?_⟩
  have h := (hV.2 φ hφ hφc).sub (hneg φ hφ hφc)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  simp only
  rw [hsplit φ hφ hφc t]; ring

end Pathwise

/-! ## 2. Unconditional statements -/

section Uncond

/-- Measurability of `ω ↦ ∫ f dD⁺_t(ω)` for a field `G` that is continuous in space and measurable for an arbitrary
σ-algebra `m` at each point (CH-EX's `measurable_integral_critPlus` for a general `m`, used with `m = fineSigma`). -/
theorem measurable_integral_critPlus_of {Ω : Type*} [m : MeasurableSpace Ω] (G : ℝ → Rd d → Ω → ℝ)
    (hc : ∀ t ω, Continuous fun x => G t x ω) (hm : ∀ t x, Measurable (G t x)) (β t : ℝ) {f : Rd d → ℝ}
    (hf : Measurable f) :
    Measurable fun ω => ∫ y, f y ∂(volume.withDensity fun x =>
      ENNReal.ofReal (max (critDens d β (fun t x => G t x ω) t x) 0)) := by
  have hX : Measurable fun p : Ω × Rd d => G t p.2 p.1 := by
    have h : Measurable (Function.uncurry fun (x : Rd d) (ω : Ω) => G t x ω) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω => hc t ω) fun x => hm t x
    exact h.comp measurable_swap
  have hc' : Measurable fun p : Ω × Rd d => max (critDens d β (fun t x => G t x p.1) t p.2) 0 := by
    unfold critDens
    exact ((measurable_const.sub hX).mul (Real.measurable_exp.comp ((measurable_const.mul hX).sub
      measurable_const))).max measurable_const
  have e : ∀ ω, ∫ y, f y ∂(volume.withDensity fun x =>
      ENNReal.ofReal (max (critDens d β (fun t x => G t x ω) t x) 0)) =
        ∫ y, max (critDens d β (fun t x => G t x ω) t y) 0 * f y := by
    intro ω
    have hm' : Measurable fun x => max (critDens d β (fun t x => G t x ω) t x) 0 :=
      hc'.comp measurable_prodMk_left
    rw [integral_withDensity_eq_integral_toReal_smul hm'.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
  simp_rw [e]
  exact ((hc'.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Rd d)))).measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- Every value of the band field of `wnScale W e^{−t₀} z` is `fineSigma t₀`-measurable (= CH-CD's
`measurable_bandField_wnScale_fineSigma`, `CDFacts.lean`; re-proved because `CDFacts.lean` and `Limit.lean` clash). -/
private theorem measurable_bandField_wnScale_fineSigma' (hW : IsWhiteNoise P W) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d)
    (s : ℝ) (u : Rd d) :
    Measurable[MinkowskiContent.Field.fineSigma P W t₀]
      (bandField P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) s u) := by
  have hW' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t₀)) z
  have hf : HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) z (Real.exp_pos (-t₀))
      (ConformalDimension.Chaos.bandT s u) =
      ConformalDimension.Chaos.bandT (t₀ + max s 0) (z + Real.exp (-t₀) • u) -
        ConformalDimension.Chaos.bandT t₀ (z + Real.exp (-t₀) • u) := by
    rw [← ConformalDimension.Chaos.bandT_max_zero s u, simL2_bandT ht₀ (le_max_right s 0)]
  refine HigherDimLQGMetric.measurable_wnsSigma_of_ae_eq (MinkowskiContent.Field.measurable_bandField s u)
    (MinkowskiContent.Field.bandT_sub_mem_wnsNoiseSpace ht₀ (le_add_of_nonneg_right (le_max_right s 0))
      (z + Real.exp (-t₀) • u)) ?_
  have h := (ConformalDimension.Chaos.isBandField_bandField hW').ae_eq s u
  rw [← hf]
  exact h

/-- **Node theorem `ext.chaos.coarse-decomposition`** (contract `ext.chaos.coarse-decomposition@crit-1`; CD l. 872–876,
"the coarse decomposition (6.2) … At criticality the extra derivative term is a bounded coarse multiplier of ordinary
critical chaos"). This is the critical form of (6.2) with the extra derivative term, for fixed `t₀ ≥ 0` (the `n` of CD)
and window centre `z`. With `T u = z + e^{−t₀} u`, `X − H_{t₀}` read through the noise
`W' = wnScale W e^{−t₀} z`, and the coarse multiplier `c(u) = (γt₀ − H_{t₀}(Tu)) e^{γH_{t₀}(Tu) − 2dt₀}`:
1. a.s., for every `s ≥ 0` and `φ ∈ C_c`,
   `∫ φ D^X_{t₀+s} = ∫ φ∘T · e^{γH_{t₀}∘T − 2dt₀} D^{X−H_{t₀}}_s + ∫ φ∘T · c · A^{X−H_{t₀}}_s`
   (derivative densities `D`, ordinary densities `A`, both of the band fields);
2. the multiplier is coarse and bounded on compacts: `c(u)` is `𝓕_{t₀}`-measurable (`filt P W t₀`) for each `u`, and
   continuous in `u` for each `ω`;
3. in the limit: for every family `M'` of critical limits of `X − H_{t₀}` (`μ_{X−H_{t₀}}` in the window), a.s., for every
   `φ ∈ C_c`, `∫ φ D^X_{t₀+s} − (extra derivative term at s) → ∫ φ d(T_*(e^{γH_{t₀}∘T − 2dt₀} M'))`.
Unconditional (CH-VER + CH-DEF + MinkowskiContent); the vanishing of the extra term is CH-EX's IsVagueNull (node
`ext.chaos.ordinary-critical-vanishes`), and their combination is `cd_eq_6_2_of`. -/
theorem ext_chaos_coarse_decomposition (hW : IsWhiteNoise P W) {γ t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) :
    (∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ x * critDens d γ (bandPathFun P W ω) (t₀ + s) x =
        (∫ u, φ (z + Real.exp (-t₀) • u) *
            Real.exp (γ * bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀) *
          critDens d γ (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) s u) +
        ∫ u, φ (z + Real.exp (-t₀) • u) *
            ((γ * t₀ - bandField P W t₀ (z + Real.exp (-t₀) • u) ω) *
              Real.exp (γ * bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀)) *
          addDens d γ (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) s u) ∧
    (∀ u : Rd d, Measurable[MinkowskiContent.Field.filt P W t₀] fun ω =>
      (γ * t₀ - bandField P W t₀ (z + Real.exp (-t₀) • u) ω) *
        Real.exp (γ * bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀)) ∧
    (∀ ω, Continuous fun u => (γ * t₀ - bandField P W t₀ (z + Real.exp (-t₀) • u) ω) *
        Real.exp (γ * bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀)) ∧
    ∀ M' : Ω → Measure (Rd d), (∀ᵐ ω ∂P, IsCritLimit d γ
        (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω)) →
      ∀ᵐ ω ∂P, ∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun s => (∫ x, φ x * critDens d γ (bandPathFun P W ω) (t₀ + s) x) -
            ∫ u, φ (z + Real.exp (-t₀) • u) *
                ((γ * t₀ - bandField P W t₀ (z + Real.exp (-t₀) • u) ω) *
                  Real.exp (γ * bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀)) *
              addDens d γ (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) s u)
          atTop (𝓝 (∫ x, φ x ∂(Measure.map (fun u => z + Real.exp (-t₀) • u)
            ((M' ω).withDensity fun u => ENNReal.ofReal
              (Real.exp (γ * bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀)))))) := by
  have hT : Continuous fun u : Rd d => z + Real.exp (-t₀) • u := by fun_prop
  have hFF : ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
      bandPathFun P W ω (t₀ + s) (z + Real.exp (-t₀) • u) =
        bandPathFun P W ω t₀ (z + Real.exp (-t₀) • u) +
          bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω s u := by
    filter_upwards [ae_bandField_wnScale hW ht₀ z] with ω hω s hs u
    simp only [bandPathFun]
    rw [hω s hs u]; ring
  have reassoc : ∀ (a b c e : ℝ), a * (c * b) * e = a * b * c * e := fun a b c e => by ring
  refine ⟨?_, fun u => ?_, fun ω => ?_, fun M' hM' => ?_⟩
  · filter_upwards [hFF] with ω hω s hs φ hφ hφc
    rw [integral_mul_critDens_decomp z hω (continuous_bandPathFun ω t₀) (continuous_bandPathFun ω) hφ hφc hs]
    simp only [reassoc]
  · have h := MinkowskiContent.Field.measurable_bandField_filt hW (le_refl t₀) (z + Real.exp (-t₀) • u)
    let _ := MinkowskiContent.Field.filt P W t₀
    exact (measurable_const.sub h).mul (Real.measurable_exp.comp ((measurable_const.mul h).sub measurable_const))
  · have h := (continuous_bandPathFun (P := P) (W := W) ω t₀).comp hT
    exact (continuous_const.sub h).mul (Real.continuous_exp.comp ((continuous_const.mul h).sub continuous_const))
  · filter_upwards [hFF, hM'] with ω hω h' φ hφ hφc
    have := tendsto_decomp_extra z hω (continuous_bandPathFun ω t₀) (continuous_bandPathFun ω) h' hφ hφc
    simp only [reassoc] at this ⊢
    exact this

end Uncond

/-! ## 3. Conditional on CH-EX (plan rule D-6) -/

section Cond

set_option linter.unusedVariables false in
/-- **CH-DEC headline, conditional on CH-EX** (node theorem of `cd.eq.6.2` in window form; CD l. 862–877, CHAOS §4.11):
for `t₀ ≥ 0` and `z`, if `M` is a.s. the critical limit of `X` and `M'` a.s. that of `X − H_{t₀}` read in the window
`T u = z + e^{−t₀} u` (noise `wnScale W e^{−t₀} z`), then a.s. `M = T_*(e^{γH_{t₀}∘T − 2dt₀} M')`. Route: CH-VER
(`ae_bandField_wnScale`) + CH-DEF (`IsCritLimit.rescale`) + the IsVagueNull clause of CH-EX for the white noise
`wnScale W e^{−t₀} z` (as in CH-CD's `ae_isVagueNull_bandPath_of`) + uniqueness of vague limits. The extra hypothesis `hCHEX` is
CH-EX's plan headline verbatim; `hd` and `Ω : Type` follow CR17 (GCR-CHCD-1). Otherwise the binders and the conclusion are
the ProbeC block verbatim. -/
theorem ae_decomp_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {M : Ω → Measure (Rd d)} (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) {M' : Ω → Measure (Rd d)}
    (hM' : ∀ᵐ ω ∂P, IsCritLimit d γ
      (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω)) :
    ∀ᵐ ω ∂P, M ω = Measure.map (fun u => z + Real.exp (-t₀) • u)
      ((M' ω).withDensity fun u => ENNReal.ofReal
        (Real.exp (γ * ConformalDimension.Chaos.bandField P W t₀ (z + Real.exp (-t₀) • u) ω - 2 * d * t₀))) := by
  have hW' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t₀)) z
  obtain ⟨M₀, -, -, h₀⟩ := hCHEX d γ hd hγ hγd P _ hW'
  filter_upwards [hM, hM', ae_bandField_wnScale hW ht₀ z, h₀] with ω h1 h2 h3 h4
  refine h1.unique (IsCritLimit.rescale z (fun s hs u => ?_) (continuous_bandPathFun ω t₀)
    (continuous_bandPathFun ω) h2 h4.2)
  simp only [bandPathFun]
  rw [h3 s hs u]; ring

/-- The window form and the form of CD (6.2): `T_*(e^{γH∘T − 2dt₀} M') = e^{γH − dt₀} · (e^{−dt₀} T_* M')`. -/
theorem map_withDensity_eq_withDensity_smul_map {t₀ γ : ℝ} (z : Rd d) {H : Rd d → ℝ} (hH : Continuous H)
    (M' : Measure (Rd d)) :
    Measure.map (fun u => z + Real.exp (-t₀) • u)
        (M'.withDensity fun u => ENNReal.ofReal (Real.exp (γ * H (z + Real.exp (-t₀) • u) - 2 * d * t₀))) =
      (ENNReal.ofReal (Real.exp (-(d * t₀))) • M'.map (fun u => z + Real.exp (-t₀) • u)).withDensity
        fun x => ENNReal.ofReal (Real.exp (γ * H x - d * t₀)) := by
  have hr : 0 < Real.exp (-t₀) := Real.exp_pos _
  set T := affineHomeo z hr.ne'
  have hTf : (fun u => z + Real.exp (-t₀) • u) = ⇑T := rfl
  have hTm : Measurable T := T.continuous.measurable
  have hfm : Measurable fun x => ENNReal.ofReal (Real.exp (γ * H x - d * t₀)) :=
    (Real.continuous_exp.comp ((continuous_const.mul hH).sub continuous_const)).measurable.ennreal_ofReal
  rw [hTf]
  ext B hB
  rw [Measure.map_apply hTm hB, withDensity_apply _ (hTm hB), withDensity_apply _ hB, Measure.restrict_smul,
    lintegral_smul_measure, setLIntegral_map hB hfm hTm, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  show γ * H (z + Real.exp (-t₀) • u) - 2 * d * t₀ = -(d * t₀) + (γ * H (z + Real.exp (-t₀) • u) - d * t₀)
  ring

set_option linter.unusedVariables false in
/-- **Node theorem `cd.eq.6.2`, conditional on CH-EX** (contract `cd.eq.6.2@crit-1`; CD l. 872–877): at `γ = γ_c`,
a.s. `μ_X(dx) = e^{γ_c H_n(x) − dn} μ_{X−H_n}(dx)` exactly (the extra derivative term is zero), for each fixed
`n = t₀ ≥ 0`. Here `μ_X = M` (critical limit of `X`) and `μ_{X−H_n} = e^{−dn} T_* M'` is the critical chaos of `X − H_n`
in the coordinates of `ℝ^d`, with `M'` its critical limit read in the window `T u = z + e^{−n} u` (any `z`; the window
form is `ae_decomp_of`). The extra hypothesis `hCHEX` is CH-EX's plan headline verbatim. -/
theorem cd_eq_6_2_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {M : Ω → Measure (Rd d)} (hM : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) {M' : Ω → Measure (Rd d)}
    (hM' : ∀ᵐ ω ∂P, IsCritLimit d γ
      (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω)) :
    ∀ᵐ ω ∂P, M ω =
      (ENNReal.ofReal (Real.exp (-(d * t₀))) • (M' ω).map (fun u => z + Real.exp (-t₀) • u)).withDensity
        fun x => ENNReal.ofReal (Real.exp (γ * bandField P W t₀ x ω - d * t₀)) := by
  filter_upwards [ae_decomp_of hCHEX hd hW hγ hγd hM ht₀ z hM'] with ω h
  rw [h]
  exact map_withDensity_eq_withDensity_smul_map z (continuous_bandPathFun (P := P) (W := W) ω t₀) (M' ω)

set_option linter.unusedVariables false in
/-- **Second deliverable, conditional on CH-EX: a fine-noise measurable version of `μ_{X−H_{t₀}}`** (CHAOS §4.11,
"Independence"). There is a family `M'` of critical limits of the band field of `W' = wnScale W e^{−t₀} z` that is
measurable for the completed fine noise `fineSigma P W t₀` (scales `< e^{−t₀}`). Witness: `M' ω = vagueLim (D⁺_k(ω))`,
`D⁺_k(dx) = (γk − H'_k)⁺ e^{γH'_k − dk} dx`. It is `fineSigma`-measurable because every `H'_k(u)` is
(CH-CD's `measurable_bandField_wnScale_fineSigma`) and `LBMHigherDim.measurable_vagueLim` applies. It is a.s. a critical
limit by CH-EX for `W'` (critical limit + `IsVagueNull`) and BAR (`ae_forall_compact_barrier` for `W'`), through
`isCritLimit_vagueLim_of_isCritLimit`. ProbeC block verbatim up to `hCHEX`, `hd` and `Ω : Type` (CR17). -/
theorem exists_critMeasure_fineSigma_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) :
    ∃ M' : Ω → Measure (Rd d), Measurable[MinkowskiContent.Field.fineSigma P W t₀] M' ∧
      ∀ᵐ ω ∂P, IsCritLimit d γ
        (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω) := by
  set W' := MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z with hW'def
  have hW' : IsWhiteNoise P W' := MinkowskiContent.Field.isWhiteNoise_wnScale hW (Real.exp_pos (-t₀)) z
  obtain ⟨M₀, -, -, h₀⟩ := hCHEX d γ hd hγ hγd P W' hW'
  refine ⟨fun ω => vagueLim fun k : ℕ => volume.withDensity fun x =>
      ENNReal.ofReal (max (critDens d γ (bandPathFun P W' ω) k x) 0), ?_, ?_⟩
  · exact @LBMHigherDim.measurable_vagueLim d Ω (MinkowskiContent.Field.fineSigma P W t₀) _
      (fun k ω => IsLocallyFiniteMeasure.withDensity_ofReal
        (continuous_max_critDens (continuous_bandPathFun ω) _))
      (fun k f hf _ => measurable_integral_critPlus_of (m := MinkowskiContent.Field.fineSigma P W t₀)
        (fun t x ω => bandField P W' t x ω) (fun t ω => continuous_bandPathFun ω t)
        (fun t x => measurable_bandField_wnScale_fineSigma' hW ht₀ z t x) γ k hf.measurable)
  · filter_upwards [h₀, ae_forall_compact_barrier hγ hγd hW'] with ω h hb
    refine isCritLimit_vagueLim_of_isCritLimit (continuous_bandPathFun ω) h.1 h.2 fun j => ?_
    obtain ⟨a, ha⟩ := hb _ (isCompact_closedBall (0 : Rd d) j)
    exact ⟨a, mem_barrier_iff.1 ha⟩

set_option linter.unusedVariables false in
/-- **Independence of `μ_{X−H_{t₀}}` from the coarse field, conditional on CH-EX** (CD l. 862–864, CHAOS §4.11): the
`fineSigma`-measurable version of `exists_critMeasure_fineSigma_of` is independent of `𝓕_{t₀}` (`filt P W t₀`, the noise of
scales `≥ e^{−t₀}`), by MinkowskiContent's (F4) `Field.indep_fineSigma_filt`. -/
theorem exists_critMeasure_fineSigma_indep_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
      ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
        ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    [NeZero d] (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P] (hW : IsWhiteNoise P W) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (z : Rd d) :
    ∃ M' : Ω → Measure (Rd d), Measurable[MinkowskiContent.Field.fineSigma P W t₀] M' ∧
      (∀ᵐ ω ∂P, IsCritLimit d γ
        (bandPathFun P (MinkowskiContent.Field.wnScale W (Real.exp_pos (-t₀)) z) ω) (M' ω)) ∧
      Indep (MeasurableSpace.comap M' inferInstance) (MinkowskiContent.Field.filt P W t₀) P := by
  obtain ⟨M', hm, h⟩ := exists_critMeasure_fineSigma_of hCHEX hd hW hγ hγd ht₀ z
  exact ⟨M', hm, h, indep_of_indep_of_le_left (MinkowskiContent.Field.indep_fineSigma_filt hW t₀) hm.comap_le⟩

end Cond

end CriticalCase.Chaos
