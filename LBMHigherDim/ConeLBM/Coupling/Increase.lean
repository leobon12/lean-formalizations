import LBMHigherDim.ConeLBM.Coupling.Kato
import LBMHigherDim.ConeLBM.Positivity

/-!
# Proposition L6.8 (c): the cone clock leaves `0` at once (`ConeIncreaseInput`)

On the coupled cone `µ⋆ = e^{αφ} 1_{·≠0} µ_{h,α}` with `φ` continuous off `0`: for `y ≠ 0` the density is bounded below by a
positive constant `c` on `B̄(y, |y|/2)`, so `c µ_{h,α}|_{B̄(y,|y|/2)} ≤ µ⋆` (`cplGMC_dominates`). The clock of `µ_{h,α}` is
strictly increasing from every start (Theorem 5.12 (B3), LBM-ASM's `ae_strictMono_pcafClock`, as SPEC2's
`gmcStrictMonoInput`), so CLBM1's `pcafClock_pos_of_dominates` (replacing Lemma L6.7) gives positivity of the clock of `µ⋆` at
every positive time, from every start `y ≠ 0`, i.e. `refLaw`-a.e. start (GMCTilings `ae_refLaw_ne_zero`). The result transfers to
every version on the canonical cone through the measurable set of CLBM1's `coneGoodSet_eq` (`clockZeroSet`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **Local domination** (proof of Proposition L6.8 (c)): for `y ≠ 0` there is `0 < c < ∞` with
`c µ_{h,α}|_{B̄(y,|y|/2)} ≤ µ⋆` (every `ω`). -/
theorem cplGMC_dominates (α β : ℝ) (ω : DistRd d × C(ℝ, ℝ)) {y : Rd d} (hy : y ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ c • (canonGMC α ω.1).restrict (closedBall y (‖y‖ / 2)) ≤ cplGMC α β ω := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  set B := closedBall y (‖y‖ / 2) with hB
  have hB0 : ∀ z ∈ B, ‖y‖ / 2 ≤ ‖z‖ := fun z hz => by
    have h1 : dist z y ≤ ‖y‖ / 2 := hz
    have h2 : ‖y‖ ≤ ‖z‖ + dist z y := by
      rw [dist_eq_norm]; calc ‖y‖ = ‖z - (z - y)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hBsub : B ⊆ {0}ᶜ := fun z hz hz0 => by
    have := hB0 z hz
    rw [mem_singleton_iff.1 hz0, norm_zero] at this
    linarith
  have hc : ContinuousOn (fun z => Real.exp (α * cplPhi β ω z)) B :=
    Real.continuous_exp.comp_continuousOn (((continuousOn_cplPhi β ω).mono hBsub).const_smul α)
  obtain ⟨z₀, -, hmin⟩ := (isCompact_closedBall y (‖y‖ / 2)).exists_isMinOn
    (nonempty_closedBall.2 (by positivity)) hc
  refine ⟨ENNReal.ofReal (Real.exp (α * cplPhi β ω z₀)), (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne',
    ENNReal.ofReal_ne_top, ?_⟩
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply hs, cplGMC, withDensity_apply _ hs, smul_eq_mul]
  calc ENNReal.ofReal (Real.exp (α * cplPhi β ω z₀)) * canonGMC α ω.1 (s ∩ B)
      = ∫⁻ _z in s ∩ B, ENNReal.ofReal (Real.exp (α * cplPhi β ω z₀)) ∂(canonGMC α ω.1) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z in s ∩ B, cplDens α β ω z ∂(canonGMC α ω.1) := by
        refine setLIntegral_mono (measurable_cplDens α β ω) fun z hz => ?_
        rw [cplDens_of_ne ω (hBsub hz.2)]
        exact ENNReal.ofReal_le_ofReal (hmin hz.2)
    _ ≤ ∫⁻ z in s, cplDens α β ω z ∂(canonGMC α ω.1) :=
        lintegral_mono_set inter_subset_left

/-- **Proposition L6.8 (c) on the coupled cone**: a.s., for `refLaw`-a.e. start `y`, `P_y`-a.s. the clock of `µ⋆` is positive
at every time `1/(n+1)`. -/
theorem ae_increase_cplGMC {γ : ℝ} (hγ : Subcritical d γ) {β κ : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hκ : 0 < κ) :
    ∀ᵐ ω ∂(cplLaw d κ), ∀ᵐ y ∂(GMCTilings.refLaw d), ∀ᵐ b ∂(bm y), ∀ n : ℕ,
      pcafClock (cplGMC (GMCTilings.alpha d γ) β ω) b (1 / ((n : ℝ≥0) + 1)) ≠ 0 := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_cplLaw hd hκ
  set α := GMCTilings.alpha d γ with hαdef
  have hh := isNormalizedLGF_cplLaw hd hκ
  have hS := ae_comp_of_ae_normLGFLaw hd hh (gmcStrictMonoInput hγ (canonL1PhaseInput_alpha hγ))
  filter_upwards [ae_isKatoPB_cplGMC hγ hβ hκ, hS] with ω hK hSω
  have : IsLocallyFiniteMeasure (cplGMC α β ω) := hK.1
  have : IsLocallyFiniteMeasure (canonGMC α ω.1) := isLocallyFiniteMeasure_canonGMC hd α ω.1
  filter_upwards [ae_refLaw_ne_zero (by omega : 1 ≤ d)] with y hy
  filter_upwards [hSω y, ae_bm_eval_zero y] with b hb hb0
  obtain ⟨c, hc0, hct, hdom⟩ := cplGMC_dominates α β ω hy
  have hposμ : ∀ n : ℕ, pcafClock (canonGMC α ω.1) b (1 / ((n : ℝ≥0) + 1)) ≠ 0 := fun n => by
    have h1 : pcafClock (lbmGMC d γ ω.1) b 0 < pcafClock (lbmGMC d γ ω.1) b (1 / ((n : ℝ≥0) + 1)) :=
      hb (by positivity)
    exact (lt_of_le_of_lt zero_le h1).ne'
  exact pcafClock_pos_of_dominates (half_pos (norm_pos_iff.2 hy)) hc0 hct hdom hb0 hposμ

/-- **`ConeIncreaseInput` (Proposition L6.8 (c))**, for every subcritical `γ` and every `β < Q`. -/
theorem coneIncreaseInput {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ConeIncreaseInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) := by
  have hd := hγ.two_le
  have hκ : 0 < GMCTilings.coupling d γ - β := by linarith
  intro m hm
  have hE : MeasurableSet {ν : Measure (Euc d) |
      GMCTilings.refLaw d {y | bm y {b | (ν, b) ∈ clockZeroSet d} ≠ 0} = 0} := by
    have hf := measurable_bm_section (measurableSet_clockZeroSet (d := d))
    have hT : MeasurableSet {p : Measure (Euc d) × Euc d | bm p.2 {b | (p.1, b) ∈ clockZeroSet d} ≠ 0} :=
      (measurableSet_eq_fun hf measurable_const).compl
    exact measurableSet_eq_fun (measurable_measure_prodMk_left hT) measurable_const
  -- the event in the measurable form, for measures in `𝒦_pb`
  have hiff : ∀ ν : Measure (Euc d), IsKatoPB ν →
      ((∀ᵐ y ∂(GMCTilings.refLaw d), ∀ᵐ b ∂(bm y), ∀ n : ℕ, pcafClock ν b (1 / ((n : ℝ≥0) + 1)) ≠ 0) ↔
        GMCTilings.refLaw d {y | bm y {b | (ν, b) ∈ clockZeroSet d} ≠ 0} = 0) := by
    intro ν hK
    have e : locFinCut id ν = ν := locFinCut_of_isLocallyFinite (M := id) hK.1
    rw [← ae_iff]
    refine eventually_congr (Eventually.of_forall fun y => ?_)
    rw [ae_iff]
    refine Iff.of_eq (congrArg (fun s => bm y s = 0) ?_)
    ext b; simp [clockZeroSet, e]
  have h1 := ae_coneLaw_of_cplGMC hd hγ.alpha_pos (alpha_sq_lt_two_mul hγ) hκ hm (hE.inter (measurableSet_isKatoPB hd))
    (by
      filter_upwards [ae_increase_cplGMC hγ hβ hκ, ae_isKatoPB_cplGMC hγ hβ hκ] with ω h1 h2
      exact ⟨(hiff _ h2).1 h1, h2⟩)
  filter_upwards [h1] with g hg
  exact (hiff _ hg.2).2 hg.1

end LBMHigherDim
