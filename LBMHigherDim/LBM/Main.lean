import LBMHigherDim.LBM.Moll
import LBMHigherDim.LBM.CoordPath
import LBMHigherDim.LBM.Increase
import LBMHigherDim.LBM.StartCont
import LBMHigherDim.LBM.Transience
import LBMHigherDim.LBM.Diverge
import LBMHigherDim.LBM.Discharge
import LBMHigherDim.LBM.MollClock
import LBMHigherDim.TimeChange.Spectral.Main
import LBMHigherDim.GMC.Moments.FieldFacts
import LBMHigherDim.GMC.Moments.BallBoundGS
import LBMHigherDim.Coupling.StartContinuity
import LBMHigherDim.Coupling.StrongFeller
import LBMHigherDim.PCAF.Revuz2.Unique
import LBMHigherDim.TimeChange.Markov2.Symmetry

/-!
# Block LBM, assembled: the targets `lbm_a1` … `lbm_a10` for every `d ≥ 2` and every subcritical `γ`

`LBMAsmInputs` bundles the named inputs that remain open, each by its name: `MartApproxInput` (LBM-GMC3; only
`lbm_a3_mart`) and `BridgeClockInput` (LBM-ASM2; only (a10)). Each is quantified only over `d ≥ 2` / subcritical `γ`.
Discharged: `MollClockInput` (Thm L2.B, `mollClockInput`, round r2), `CanonL1PhaseInput` (GMC1 `canonL1PhaseInput`),
`GSClosureInput` (`gsClosureInput_of_sq_lt_two_mul`, from GMC1's `IsCovField.wickGMC_L1`), `HeatKernelInput` (L2A
`Spectral.lbm_a8_of'` with Hyp L2A.1 a.s.), `MomFieldFacts`, `BallBoundGS` (MOM2), `LBMStartContinuityInput`,
`LBMStrongFellerInput` (COUPLE), `StrictPCAFUniqueInput`, `LBMSymmetryInput` (TC2), (B3) `ae_strictMono_pcafClock`,
(B4) `clockDivergeInput`, (B5) `clockStartContInput`, transience `bmTransienceInput`.
The primed theorems have EXACTLY the prototype statements (checked below by `example … := @lbm_aN' hin`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

/-- The named inputs that remain open for the targets of tier (a). -/
structure LBMAsmInputs : Prop where
  martApprox : ∀ (d : ℕ) (γ : ℝ), Subcritical d γ → MartApproxInput.{u} d (GMCTilings.alpha d γ)
  bridgeClock : ∀ d : ℕ, 2 ≤ d → BridgeClockInput d

variable {d : ℕ}

/-- LBM-GMC1's `canonL1PhaseInput` on the subcritical range (the former input `l1Phase`). -/
theorem l1PhaseOf {γ : ℝ} (hγ : Subcritical d γ) :
    (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ) :=
  fun _ => canonL1PhaseInput hγ.two_le hγ.alpha_pos hγ.alpha_sq_lt_two_mul

/-- **`HeatKernelInput` discharged** (LBM-L2A's Proposition 2.5, `Spectral.hasHeatKernel_lbmLawFrom'`; the same statement).
The LBM measure satisfies Hypothesis L2A.1 a.s. by (B3), (B4) and Lemma 5.8 (`ae_isTCMeasure`). -/
theorem heatKernelInput (hd : 2 ≤ d) : HeatKernelInput d :=
  fun _ hν => Spectral.hasHeatKernel_lbmLawFrom' hd hν

/-- On `Λ*`, the inverse clock tends to `∞`. -/
theorem tendsto_invClock_toNNReal {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {b : BrownianPath d}
    (hb : b ∈ tcGoodSet ν) : Tendsto (fun t => (invClock (pcafClock ν) b t).toNNReal) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  have hfin : pcafClock ν b s ≠ ⊤ := PCAF.ClockExists.pcafClock_ne_top hb.1 s
  refine ⟨(pcafClock ν b s).toNNReal, fun t ht => ?_⟩
  have hC := invClock_ne_top_of_mem hb t
  have hle : (s : ℝ≥0∞) ≤ invClock (pcafClock ν) b t := by
    refine le_iInf₂ fun s' hs' => ?_
    by_contra hlt
    push_neg at hlt
    have h1 : pcafClock ν b s' ≤ pcafClock ν b s := PCAF.monotone_pcafClock b (by exact_mod_cast hlt.le)
    have h2 : pcafClock ν b s ≤ (t : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hfin]; exact_mod_cast ht
    exact absurd (hs'.trans_le (h1.trans h2)) (lt_irrefl _)
  simpa using ENNReal.toNNReal_mono hC hle

/-- The canonical-field transfer of an annealed event (Prop measure along the law of `h`). -/
theorem prod_preimage_le (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) (x : Euc d) (S : Set (DistRd d × BrownianPath d)) :
    (P.prod (bm x)) {q | (h q.1, q.2) ∈ S} ≤ ((normLGFLaw d).prod (bm x)) S := by
  have := isProbabilityMeasure_normLGFLaw hd
  have hm : Measurable fun q : Ω × BrownianPath d => (h q.1, q.2) :=
    (hh.1.measurable.comp measurable_fst).prodMk measurable_snd
  calc (P.prod (bm x)) {q | (h q.1, q.2) ∈ S} = (P.prod (bm x)) ((fun q => (h q.1, q.2)) ⁻¹' S) := rfl
    _ ≤ ((P.prod (bm x)).map fun q => (h q.1, q.2)) S := Measure.le_map_apply hm.aemeasurable S
    _ = ((normLGFLaw d).prod (bm x)) S := by
        rw [show (fun q : Ω × BrownianPath d => (h q.1, q.2)) = Prod.map h id from rfl,
          ← Measure.map_prod_map _ _ hh.1.measurable measurable_id, Measure.map_id, hh.map_eq_normLGFLaw hd]

theorem LBMAsmInputs.clockIncrease (hin : LBMAsmInputs.{u}) {d : ℕ} {γ : ℝ} (hγ : Subcritical d γ) :
    ClockIncreaseInput d γ :=
  clockIncreaseInput_of hγ (momFieldFacts hγ.two_le) (l1PhaseOf hγ)
    (clockDivergeInput hγ (momFieldFacts hγ.two_le) (l1PhaseOf hγ))

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {γ : ℝ}

theorem ae_isKatoPB_of_inputs (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsKatoPB (lbmGMC d γ (h ω)) :=
  ae_isKatoPB_lbmGMC hγ (momFieldFacts hγ.two_le) (l1PhaseOf hγ) hh

/-- Hypothesis L2A.1 for the LBM measure, a.s. (Lemma 5.8, Theorem 5.12 (B3), (B4)). -/
theorem ae_isTCMeasure (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, IsTCMeasure (lbmGMC d γ (h ω)) := by
  filter_upwards [ae_isKatoPB_of_inputs hin hγ hh, ae_of_normLGFLaw hγ.two_le hh (hin.clockIncrease hγ)]
    with ω hK hinc
  exact ⟨hK, hinc⟩

/-! ### The targets (primed names = prototype statements verbatim) -/

/-- **(a1)** (Lemma 5.8, Theorem 5.12 first sentence). -/
theorem lbm_a1' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      (∀ a : ℝ, a < d + GMCTilings.alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * GMCTilings.alpha d γ →
        IsLocalPowerBound (lbmGMC d γ (h ω)) a) ∧
      IsKatoPB (lbmGMC d γ (h ω)) ∧
      (∀ R : ℝ, 0 < R → (∃ C : ℝ≥0, ∀ x, greenPot R (lbmGMC d γ (h ω)) x ≤ C) ∧
        Continuous fun x => (greenPot R (lbmGMC d γ (h ω)) x).toReal) ∧
      IsStrictPCAF (pcafClock (lbmGMC d γ (h ω))) ∧
      HasGreenMartingale (pcafClock (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) ∧
      ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0∞, IsStrictPCAF A → HasGreenMartingale A (lbmGMC d γ (h ω)) →
        ∀ x, ∀ᵐ b ∂(bm x), ∀ t, A b t = pcafClock (lbmGMC d γ (h ω)) b t := by
  have hd := hγ.two_le
  filter_upwards [ae_isLocalPowerBound_lbmGMC hγ (momFieldFacts hd) (l1PhaseOf hγ) hh] with ω hb
  have hK := isKatoPB_of_powerBound hγ hb
  obtain ⟨hS, -, hGM⟩ := kato_isStrictPCAF hd hK
  refine ⟨hb, hK, fun R hR => ⟨?_, continuous_greenPot hd hK hR⟩, hS, hGM,
    fun A hA hAG x => kato_strictUniqueness hd hK hA hAG x⟩
  obtain ⟨M, hM, -⟩ := PCAF.exists_greenPot_le hd (greenBallFacts hd) hK hR
  exact ⟨M, hM⟩

/-- **(a2)** (Theorem 5.12 (B1), Lemma 5.14). -/
theorem lbm_a2' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, HasRevuzFormula (pcafClock (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) := by
  filter_upwards [ae_isKatoPB_of_inputs hin hγ hh] with ω hK
  exact (kato_isStrictPCAF hγ.two_le hK).2.1

/-- **(a3)** (Theorem 5.12 (B2)). -/
theorem lbm_a3' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ ϱs : ℕ → Euc d → ℝ, (∀ k, Continuous (ϱs k)) → (∀ k y, 0 ≤ ϱs k y) →
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) (lbmGMC d γ (h ω)) →
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (ϱs k y)) →
      (∀ R : ℝ, 0 < R → Tendsto (fun k => ⨆ x ∈ Metric.ball (0 : Euc d) R,
          ∫⁻ b, clockGap (ϱs k) (pcafClock (lbmGMC d γ (h ω))) (exitBall R b) b ^ 2 ∂(bm x)) atTop (𝓝 0)) ∧
      ∀ (x : Euc d) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun k => bm x
          {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock (lbmGMC d γ (h ω))) T b}) atTop (𝓝 0) := by
  filter_upwards [ae_isKatoPB_of_inputs hin hγ hh] with ω hK ϱs hc hpos hv hu
  exact approx_of_isKatoPB hγ.two_le hK ϱs hc hpos hv hu

/-- **(a3), Gram–Schmidt instance.** -/
theorem lbm_a3_gs' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ k, Continuous (gsDensity (GMCTilings.alpha d γ) k (h ω))) ∧
      (∀ k y, 0 ≤ gsDensity (GMCTilings.alpha d γ) k (h ω) y) ∧
      IsVagueLimitSeq (fun k => gsGMC (GMCTilings.alpha d γ) k (h ω)) (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => gsGMC (GMCTilings.alpha d γ) k (h ω)) :=
  lbm_a3_gs_of hγ (ballBoundGS_of_subcritical hγ.two_le (l1PhaseOf hγ) (fun _ => gsClosureInput_of_sq_lt_two_mul hγ.two_le hγ.alpha_sq_lt_two_mul) hγ.alpha_pos
    hγ.alpha_lt_sqrt) hh

/-- **(a3), mollifier instance (I1).** -/
theorem lbm_a3_moll' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ εs : ℕ → ℝ, (∀ k, 0 < εs k) → Tendsto εs atTop (𝓝 0) →
      (∀ k, Continuous (mollOf (lbmGMC d γ (h ω)) (εs k))) ∧ (∀ k y, 0 ≤ mollOf (lbmGMC d γ (h ω)) (εs k) y) ∧
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf (lbmGMC d γ (h ω)) (εs k) y))
        (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (mollOf (lbmGMC d γ (h ω)) (εs k) y)) :=
  lbm_a3_moll_of hγ (momFieldFacts hγ.two_le) (l1PhaseOf hγ) hh

/-- **(a3), every Gaussian martingale approximation.** -/
theorem lbm_a3_mart' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P)
    {ℱ : ℕ → MeasurableSpace Ω} {hn : ℕ → Ω → Rd d → ℝ} (happ : IsGaussMartApprox P h ℱ hn) :
    ∀ᵐ ω ∂P, (∀ k, Continuous (martDensity P (GMCTilings.alpha d γ) hn k ω)) ∧
      IsVagueLimitSeq (fun k => volume.withDensity fun y => ENNReal.ofReal (martDensity P (GMCTilings.alpha d γ) hn k ω y))
        (lbmGMC d γ (h ω)) ∧
      HasUniformKato (fun k => volume.withDensity fun y => ENNReal.ofReal (martDensity P (GMCTilings.alpha d γ) hn k ω y)) :=
  lbm_a3_mart_of hγ (hin.martApprox d γ hγ) hh happ

/-- **(a4)** (Theorem 5.12 (B3), (B4)). -/
theorem lbm_a4' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ x, ∀ᵐ b ∂(bm x), pcafClock (lbmGMC d γ (h ω)) b 0 = 0 ∧
      (∀ t, pcafClock (lbmGMC d γ (h ω)) b t ≠ ⊤) ∧ Continuous (pcafClock (lbmGMC d γ (h ω)) b) ∧
      StrictMono (pcafClock (lbmGMC d γ (h ω)) b) ∧ Tendsto (pcafClock (lbmGMC d γ (h ω)) b) atTop (𝓝 ⊤) := by
  filter_upwards [ae_isTCMeasure hin hγ hh] with ω hTC x
  obtain ⟨Λ, -, hΛ, -, hΛp⟩ := (kato_isStrictPCAF hγ.two_le hTC.1).1.defining
  filter_upwards [(ae_iff.2 (hΛ x) : ∀ᵐ b ∂(bm x), b ∈ Λ), hTC.2 x] with b hb hi
  exact ⟨(hΛp b hb).1, (hΛp b hb).2.2.2.1, (hΛp b hb).2.2.1, hi.1, hi.2⟩

/-- **(a5)** (Theorem 5.12 (B5)). -/
theorem lbm_a5' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ (T : ℝ≥0), 0 < T → ∀ Ψ : BoundedContinuousFunction C(Set.Icc (0 : ℝ≥0) T, Euc d × ℝ) ℝ,
      Continuous fun x => ∫ b, Ψ (pathClockOn (lbmGMC d γ (h ω)) T b) ∂(bm x) := by
  filter_upwards [ae_isKatoPB_of_inputs hin hγ hh] with ω hK T hT Ψ
  exact clockStartContInput hγ.two_le _ hK T hT Ψ

/-- **(a6)** (Theorem L2.B), transferred from the canonical field. -/
theorem lbm_a6' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    (∀ R η : ℝ, 0 < R → 0 < η → Tendsto (fun ε => ⨆ x ∈ Metric.ball (0 : Euc d) R, (P.prod (bm x))
        {q | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε (h q.1))
          (pcafClock (lbmGMC d γ (h q.1))) (exitBall R q.2) q.2}) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ (x : Euc d) (T : ℝ≥0) (η : ℝ), 0 < η → Tendsto (fun ε => (P.prod (bm x))
        {q | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε (h q.1))
          (pcafClock (lbmGMC d γ (h q.1))) T q.2}) (𝓝[>] 0) (𝓝 0) := by
  have hd := hγ.two_le
  obtain ⟨h1, h2⟩ := mollClockInput hγ
  refine ⟨fun R η hR hη => ?_, fun x T η hη => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 R η hR hη) (fun _ => bot_le)
      fun ε => iSup₂_mono fun x _ => ?_
    exact prod_preimage_le hd hh x {p | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε p.1)
      (pcafClock (lbmGMC d γ p.1)) (exitBall R p.2) p.2}
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 x T η hη) (fun _ => bot_le)
      fun ε => ?_
    exact prod_preimage_le hd hh x {p | ENNReal.ofReal η < clockGap (mollDensity (GMCTilings.alpha d γ) ε p.1)
      (pcafClock (lbmGMC d γ p.1)) T p.2}

/-- **(a7)** (Theorem L2.16, Proposition L2.17, Theorem L2.18; transience for `d ≥ 3`). -/
theorem lbm_a7' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      (∀ x, ∀ᵐ b ∂(bm x), (GMCTilings.lbmPath (lbmGMC d γ (h ω)) b).path 0 = x ∧
        (∀ t, invClock (pcafClock (lbmGMC d γ (h ω))) b t ≠ ⊤ ∧
          (GMCTilings.lbmPath (lbmGMC d γ (h ω)) b).path t = b (invClock (pcafClock (lbmGMC d γ (h ω))) b t).toNNReal) ∧
        (3 ≤ d → Tendsto (fun t => ‖(GMCTilings.lbmPath (lbmGMC d γ (h ω)) b).path t‖) atTop atTop)) ∧
      HasStrongMarkovTC (lbmGMC d γ (h ω)) ∧
      IsFellerFamily (lbmLawFrom (lbmGMC d γ (h ω))) ∧
      IsSymmetricFamily (lbmLawFrom (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) ∧
      HasStrongFellerResolvent (lbmLawFrom (lbmGMC d γ (h ω))) := by
  have hd := hγ.two_le
  filter_upwards [ae_isTCMeasure hin hγ hh] with ω hTC
  have := hTC.1.1
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := timeChange_partA hd (lbmStartContinuityInput hd) (lbmSymmetryInput hd)
    (lbmStrongFellerInput hd) hTC
  refine ⟨h1, fun x => ?_, h3, h5, h6, h7⟩
  have htr : ∀ᵐ b ∂(bm x), 3 ≤ d → Tendsto (fun t => ‖b t‖) atTop atTop := by
    by_cases hd3 : 3 ≤ d
    · filter_upwards [bmTransienceInput d hd3 x] with b hb using fun _ => hb
    · exact Eventually.of_forall fun b h => absurd h hd3
  filter_upwards [h2 x, ae_mem_tcGoodSet hd hTC.1 hTC.2 x, htr] with b hb hgood hbt
  refine ⟨hb.1, hb.2, fun hd3 => ?_⟩
  have e : (fun t => ‖(GMCTilings.lbmPath (lbmGMC d γ (h ω)) b).path t‖) =
      (fun u => ‖b u‖) ∘ fun t => (invClock (pcafClock (lbmGMC d γ (h ω))) b t).toNNReal :=
    funext fun t => by simp only [Function.comp_apply, (hb.2 t).2]
  rw [e]
  exact (hbt hd3).comp (tendsto_invClock_toNNReal hgood)

/-- **(a7)(ii′)** (the canonical strong Markov family). -/
theorem lbm_a7_canonical' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      IsStrongMarkovFamily (lbmLawFrom (lbmGMC d γ (h ω))) := by
  have hd := hγ.two_le
  filter_upwards [ae_isTCMeasure hin hγ hh] with ω hTC
  have := hTC.1.1
  exact ⟨aemeasurable_lbmPath hd hTC.1 hTC.2,
    isStrongMarkovFamily_of_tc' hd hTC.1 hTC.2 (hasStrongMarkovTC' hd hTC.1 hTC.2)⟩

/-- **(a8)** (Proposition 2.5). -/
theorem lbm_a8' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, (∀ x, AEMeasurable (GMCTilings.lbmPath (lbmGMC d γ (h ω))) (bm x)) ∧
      HasHeatKernel (lbmLawFrom (lbmGMC d γ (h ω))) (lbmGMC d γ (h ω)) := by
  exact Spectral.lbm_a8_of' hγ.two_le (ae_isTCMeasure hin hγ hh)

/-- **(a9)** (Propositions 3.10, 5.1′, 5.2). -/
theorem lbm_a9' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) (c : ℝ≥0) (hc : 0 < c)
    (U : Rd d ≃ₗᵢ[ℝ] Rd d) (z x : Euc d) :
    (∀ᵐ ω ∂P, ∀ A : Set (Euc d), MeasurableSet A →
      lbmGMC d γ (h ω) ((fun y => z + (c : ℝ) • U y) '' A) =
        canonGMC (GMCTilings.alpha d γ)
          (addConst (simComp c U z (h ω)) (gmcQ d (GMCTilings.alpha d γ) * Real.log c)) A ∧
      lbmGMC d γ (h ω) ((fun y => z + (c : ℝ) • U y) '' A) =
        ENNReal.ofReal ((c : ℝ) ^ ((d : ℝ) + GMCTilings.alpha d γ ^ 2 / 2) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg (h ω) c z)) *
        lbmGMC d γ (addConst (simComp c U z (h ω)) (-sphereAvg (h ω) c z)) A) ∧
    (∀ᵐ q ∂(P.prod (bm x)), ∀ t : ℝ≥0,
      pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) =
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c)))
          (simPullPath c U z q.2) t ∧
      pcafClock (lbmGMC d γ (h q.1)) q.2 (c ^ 2 * t) =
        ENNReal.ofReal ((c : ℝ) ^ (GMCTilings.alpha d γ * GMCTilings.coupling d γ) *
          Real.exp (GMCTilings.alpha d γ * sphereAvg (h q.1) c z)) *
        pcafClock (lbmGMC d γ (addConst (simComp c U z (h q.1)) (-sphereAvg (h q.1) c z))) (simPullPath c U z q.2) t) ∧
    (∀ᵐ q ∂(P.prod (bm x)), ∀ t : ℝ≥0,
      (c : ℝ)⁻¹ • U.symm ((GMCTilings.lbmPath (lbmGMC d γ (h q.1)) q.2).path t - z) =
        (GMCTilings.lbmPath (lbmGMC d γ (addConst (simComp c U z (h q.1)) (GMCTilings.coupling d γ * Real.log c)))
          (simPullPath c U z q.2)).path t) := by
  have hF : MomFieldFacts d := momFieldFacts hγ.two_le
  have hL1 : (d : ℝ) ≤ GMCTilings.alpha d γ ^ 2 → CanonL1PhaseInput.{0} d (GMCTilings.alpha d γ) :=
    l1PhaseOf hγ
  exact ⟨lbm_a9_measure hγ hL1 hc U z hh, lbm_a9_clock hγ hF hL1 hc U z x hh,
    lbm_a9_path hγ hF hL1 (hin.clockIncrease hγ) hc U z x hh⟩

/-- **(a10)** (Theorem 5.15). -/
theorem lbm_a10' (hin : LBMAsmInputs.{u}) (hγ : Subcritical d γ) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ≥0), 0 < t →
      (∀ (x y : Euc d) (ϱs : ℕ → Euc d → ℝ), (∀ k, Continuous (ϱs k)) → (∀ k z, 0 ≤ ϱs k z) →
        IsVagueLimitSeq (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)) (lbmGMC d γ (h ω)) →
        HasUniformKato (fun k => volume.withDensity fun z => ENNReal.ofReal (ϱs k z)) →
        ∀ η : ℝ, 0 < η → Tendsto (fun k => bridge x y t
          {b | ENNReal.ofReal η ≤ clockGap (ϱs k) (pcafClock (lbmGMC d γ (h ω))) t b}) atTop (𝓝 0)) ∧
      (∀ x y : Euc d, ∀ᵐ b ∂(bridge x y t),
        (∃ F : ℝ≥0 → ℝ, TendstoUniformlyOn
          (fun (k : ℕ) s => GMCTilings.clockApprox (lbmGMC d γ (h ω)) ((1 / 2) ^ k) b s) F atTop (Set.Icc 0 t)) ∧
        (∀ s ≤ t, pcafClock (lbmGMC d γ (h ω)) b s ≠ ⊤) ∧
        ContinuousOn (pcafClock (lbmGMC d γ (h ω)) b) (Set.Icc 0 t) ∧
        StrictMonoOn (pcafClock (lbmGMC d γ (h ω)) b) (Set.Icc 0 t)) ∧
      ∀ Ψ : BoundedContinuousFunction C(Set.Icc (0 : ℝ≥0) t, ℝ) ℝ,
        Continuous fun xy : Euc d × Euc d => ∫ b, Ψ (clockOn (lbmGMC d γ (h ω)) t b) ∂(bridge xy.1 xy.2 t) := by
  filter_upwards [ae_isTCMeasure hin hγ hh] with ω hTC t ht
  exact hin.bridgeClock d hγ.two_le _ hTC t ht

/-! ### Statement checks: each primed theorem has exactly the prototype's type (given the inputs) -/

-- (LBM-FROZEN2, switch to the frozen layer: an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, an `example`, `LBMHigherDim.lbm_exists_all_subcritical` moved to `LBMHigherDim/Audit/Statements.lean`; they name frozen theorem anchors, which no library module sees)

end LBMHigherDim
