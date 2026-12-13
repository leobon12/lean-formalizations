import CriticalCase.MK.Final.Chain
import CriticalCase.Chaos.Limit
import CriticalCase.Chaos.BarrierPlug
import CriticalCase.Chaos.Martingale
import CriticalCase.MK.Crit.ShrinkPlug

/-!
# FIN: the adapters and the (conditional) implementation of `CriticalCase.MK.theorem11_crit`

Packet FIN of `planning/PACKETS-MK.md`, §4.3 step 2. The five inputs of the FIN headline
`CriticalCase.MK.Crit.theorem11_crit_of_inputs` (`CriticalCase/MK/Final/Chain.lean`) are built from the predecessor
packets; each adapter rewrites `γ = √(2d)` into `0 < γ ∧ γ² = 2d` with `crit_params`.

| input | built from |
|---|---|
| `hM` | CH-EX's headline `exists_critMeasure` (`M`, local finiteness, `IsCritLimit`), CH-EX's BAR-conditional corollaries in `CriticalCase/Chaos/Limit.lean` (`ae_integral_eq_of_mem_barrier_of` = (10.5), `ae_measure_null_of`, `prob_pos_lintegral_of`, `ae_vague_of_isCritLimit`) at BAR's landed `prob_barrier_compl_le`, BAR's `ae_iUnion_barrier` ((10.4)), CH-L101's `exists_isHarmLimCrit` (`H`) |
| `hOcc` | CO0's headline `bOccAt_crit` |
| `hToll` | P92C's headline `bTollStatement_crit` |
| `hShr` | KTH-2's landed `shrinkAt_crit` (`CriticalCase/MK/Crit/ShrinkPlug.lean`) |
| `hFrac` | TT-2's headline `lintegral_cubeExcess_rpow_le_frac` at `g = 0`, `L = 0`, `p = 1/2` (`fracHalfAt_of_frac`; MK-A's I5) |

**Early start (plan rule D-6, orchestrator decision CR16).** CH-EX, CO0, P92C and TT-2 have not landed, so the
implementation is the CONDITIONAL theorem `theorem11_crit_impl_of`, whose only extra hypotheses are those four plan
headlines, copied verbatim from `planning/PACKETS-MK.md` (the section variable `d` bound where the plan block has one).
Its conclusion is the frozen anchor's statement, verbatim. The plug-in, once the four land, is
`theorem11_crit_impl := theorem11_crit_impl_of exists_critMeasure bOccAt_crit bTollStatement_crit
lintegral_cubeExcess_rpow_le_frac`, and then the provider `CriticalCase.Provider.MK.theorem11_crit` (draft text in
`planning/drafts/P-MK-FIN/Provider.lean.in`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Assembly

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube HasContent HasOpenContent IsDyadicUnion)
open MinkowskiContent.Cube (BTollStatement profR)
open MinkowskiContent.Field (fieldX)
open CriticalCase.Chaos (IsCritLimit IsVagueNull bandPathFun)
open CriticalCase.MK.Crit (CritMeasureAt BOccAt ShrinkAt FracHalfAt crit_params)

set_option linter.unusedVariables false in
/-- **Adapter `hM`** (MK Theorem 10.2 at δ = 0 with Lemma 10.1's limit): on every white-noise space, the critical
measure `M` of CH-EX's headline, with the characterized harmonic limits `H` of CH-L101, satisfies `CritMeasureAt`:
local finiteness and the vague limit (CH-EX's headline), (10.4) (BAR), (10.5), null sets and positivity (CH-EX's
corollaries, conditional on BAR, at BAR's landed headline). -/
theorem critMeasureAt_of_exists
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
    ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∃ (M : Ω → Measure (Rd d)) (H : ℝ → (Rd d → ℝ) → Ω → ℝ), CritMeasureAt P W γ M H ∧
      ∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a) := by
  obtain ⟨M, -, hloc, hlim⟩ := hCHEX d γ hd hγ hγd P W hW
  have hM' : ∀ᵐ ω ∂P, IsCritLimit d γ (bandPathFun P W ω) (M ω) := hlim.mono fun _ h => h.1
  have hex : ∀ a : ℝ, ∃ Hinf : (Rd d → ℝ) → Ω → ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf := by
    intro a
    by_cases ha : 0 < a
    · obtain ⟨Hinf, hH, -⟩ := CriticalCase.Chaos.exists_isHarmLimCrit hd hγ hγd hW ha
      exact ⟨Hinf, fun _ => hH⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h ha⟩
  choose H hH using hex
  refine ⟨M, H, ?_, hH⟩
  exact
    { locFin := hloc
      barrier_ae := fun K hK => CriticalCase.Chaos.ae_iUnion_barrier hγ hγd hW hK
      eq105 := CriticalCase.Chaos.ae_integral_eq_of_mem_barrier_of CriticalCase.Chaos.prob_barrier_compl_le hd hγ hγd
        hW hM' hH
      null := fun _ _ hN => CriticalCase.Chaos.ae_measure_null_of CriticalCase.Chaos.prob_barrier_compl_le hd hγ hγd hW
        hM' hN
      pos := fun _ _ hK hg hg1 hgK hpos => CriticalCase.Chaos.prob_pos_lintegral_of
        CriticalCase.Chaos.prob_barrier_compl_le hd hγ hγd hW hM' hK hg hg1 hgK hpos
      vague := CriticalCase.Chaos.ae_vague_of_isCritLimit hM' }

set_option linter.unusedVariables false in
/-- **Adapter `hFrac`** (MK-A's I5, (7.6) at exponent `1/2` for cubes of side `≤ 1`): TT-2's headline at `g = 0`,
`L = 0`, `p = 1/2` and one `r ∈ (Δ, min(rb, 2Δ))` (so that `1/2 < Δ/r`), with `min(ε^{−Δ/2}, ε^{−r/2}) ≤ ε^{−Δ/2}`. -/
theorem fracHalfAt_of_frac
    (hTT2 : ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D),
    ∃ rb : ℝ, γ / ξ < rb ∧ ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r →
      ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
            ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))))
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) : FracHalfAt P W D := by
  obtain ⟨rb, hrb, h⟩ := hTT2 hd hγ hγd hξ hD
  have hΔ : 0 < γ / ξ := div_pos hγ hξ
  have hm0 : 0 < min (rb - γ / ξ) (γ / ξ) := lt_min (by linarith) hΔ
  have hm1 := min_le_left (rb - γ / ξ) (γ / ξ)
  have hm2 := min_le_right (rb - γ / ξ) (γ / ξ)
  set r := γ / ξ + min (rb - γ / ξ) (γ / ξ) / 2 with hr
  have hr1 : γ / ξ < r := by linarith
  have hr2 : r < rb := by linarith
  have hr3 : r < 2 * (γ / ξ) := by linarith
  have hp : (1 / 2 : ℝ) < (γ / ξ) / r := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  refine ⟨γ / ξ / 2, by positivity, fun a s hs _ => ?_⟩
  obtain ⟨C, hC, hCb⟩ := h r (1 / 2) hr1 hr2 (by norm_num) hp a s hs
  refine ⟨C, hC, fun ε hε => ?_⟩
  have hb := hCb P W hW 0 0 le_rfl (fun x _ => by simp) ε hε
  simp only [addFun_zero, mul_zero, Real.exp_zero, mul_one] at hb
  refine hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
  rw [show -(γ / ξ / 2) = -(1 / 2 * (γ / ξ)) by ring]
  exact min_le_left _ _

set_option linter.unusedVariables false in
/-- **The implementation of `CriticalCase.MK.theorem11_crit`, conditional** (early start, plan rule D-6): the frozen
anchor's statement, verbatim, from the plan headlines of the four predecessor packets that have not landed (CH-EX, CO0,
P92C, TT-2), through the FIN headline `theorem11_crit_of_inputs` and the adapters above. Once they land, the
implementation is `theorem11_crit_impl_of exists_critMeasure bOccAt_crit bTollStatement_crit
lintegral_cubeExcess_rpow_le_frac`. -/
theorem theorem11_crit_impl_of
    (hCHEX : ∀ (d : ℕ) [NeZero d] (β : ℝ) (hd : 2 ≤ d) (hβ : 0 < β) (hβd : β ^ 2 = 2 * d)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (hW : IsWhiteNoise P W),
    ∃ M : Ω → Measure (Rd d), Measurable M ∧ (∀ ω, IsLocallyFiniteMeasure (M ω)) ∧
      ∀ᵐ ω ∂P, IsCritLimit d β (bandPathFun P W ω) (M ω) ∧ IsVagueNull d β (bandPathFun P W ω))
    (hCO0 : ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {H : ℝ → (Rd d → ℝ) → Ω → ℝ} (hH : ∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a)),
    BOccAt P W γ (profR d) H)
    (hP92C : ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D), Cube.BTollStatement d ξ γ D 2)
    (hTT2 : ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D),
    ∃ rb : ℝ, γ / ξ < rb ∧ ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r →
      ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
            ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r))))) :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ᵐ ω ∂P, ∃ M : Measure (Rd d), IsLocallyFiniteMeasure M ∧
        (∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ => ∫ x, φ x * ((γ * t - ConformalDimension.Chaos.bandField P W t x ω) *
              Real.exp (γ * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
            atTop (𝓝 (∫ x, φ x ∂M))) ∧
        ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
          M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) (frontier A) = 0 →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (coverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (openCoverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) :=
  CriticalCase.MK.Crit.theorem11_crit_of_inputs
    (fun _ _ _ hd hγ _ _ _ _ hW =>
      critMeasureAt_of_exists hCHEX hd (crit_params (by omega) hγ).1 (crit_params (by omega) hγ).2.1 hW)
    (fun _ _ _ hd hγ _ _ _ _ hW _ hH =>
      hCO0 hd (crit_params (by omega) hγ).1 (crit_params (by omega) hγ).2.1 hW hH)
    (fun _ _ _ _ hd hγ hξ _ hD =>
      hP92C hd (crit_params (by omega) hγ).1 (crit_params (by omega) hγ).2.1 hξ hD)
    (fun _ _ _ _ hd hγ hξ _ hD _ _ _ _ hW =>
      CriticalCase.MK.Crit.shrinkAt_crit hd (crit_params (by omega) hγ).1 (crit_params (by omega) hγ).2.1 hξ hD hW)
    (fun _ _ _ _ hd hγ hξ _ hD _ _ _ _ hW =>
      fracHalfAt_of_frac hTT2 hd (crit_params (by omega) hγ).1 (crit_params (by omega) hγ).2.1 hξ hD hW)

end CriticalCase.MK.Assembly
