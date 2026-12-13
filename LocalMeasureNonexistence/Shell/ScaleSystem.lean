import LocalMeasureNonexistence.Shell.Cocycle
import LocalMeasureNonexistence.Shell.Bands
import LocalMeasureNonexistence.Defs.Scale
import ConformalDimension.Field.Env
import HigherDimLQGMetric.LGF.Law
import HigherDimLQGMetric.Field.LGFPlusCont
import Mathlib.Probability.ProductMeasure

/-!
# SH-COC, sequence side: the recurrent Gaussian scale system (packet P-LM-SH-COC)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, Lemma 2.1(iv) l. 125–127 (the shell realization of `H` and
(5)), l. 210–211 (reindexing; `Var F_0(0) = 1`), (10) l. 260 (the shift `θ`). Blueprint `LM-A` A11; plan
`planning/PACKETS-LM.md` card SH-COC; graph nodes `LM:lem2.1iv`, `LM:lem2.1iv#shift-identity`.

Route (Doob–Dynkin transfer, LM-A §4.7): `E = C(ℝ^d, ℝ)`, `μ = μF` the shell law (SH-BAND `exists_shellLaw`), `Z = (f ↦ f 0)`,
`H = 𝓗` the transfer map of SH-TRANS. On a reference white noise `W` with shells `F` (`P.map F = μF^{⊗ℤ}`):
* `𝓗 ∘ F = H_W` a.s. (SH-TRANS) and `H_W` is a whole-space LGF (CDIM `isWholeSpaceLGF_lgfReal` + HDLM
  `IsWholeSpaceLGF.addConst`), so `(μF^{⊗ℤ}).map 𝓗 = P.map H_W` and `𝓗` is an LGF under `μF^{⊗ℤ}` (HDLM
  `IsWholeSpaceLGF.map_id`, CDIM `IsWholeSpaceLGF.comp_of_map`);
* the shells of `W' = W ∘ V` (`V` the dilation by `e^{-1}`) are the shifted shells: `V(shellVec n x) = shellVec (n+1) x`
  (`simL2_shellVec`, HDLFPP `bandVec_sim`), so `𝓗 (θ F) = H_{W'}` a.s. (SH-TRANS for `W'`);
* with `F_0(0) = W(shellVec 0 0)` a.s. and the white-noise identity `ae_fieldHW_dilate` (Cocycle.lean),
  `𝓗(F)(e^{-1}·) = 𝓗(θF) + F_0(0)` a.s.; the event is measurable (countably many pairings, HDLM
  `injective_distOn_pairings`), so it transfers to `μF^{⊗ℤ}` (`ae_map_iff`);
* a θ-invariant conull version (graph convention C5) is `⋂_{m∈ℤ} σ_m⁻¹(S)`, `σ_m` the shift by `m`, which preserves
  `μ^{⊗ℤ}` (Mathlib `Measure.infinitePi_map_piCongrLeft`).

SH-TRANS has not landed: every statement that needs it is proved in the early-start form `_of` (rule D-6 of CR28), whose
hypothesis `htrans` is exactly the probe statement of `exists_shellTransfer` (probe l. 316–322). At landing, the headline is
`exists_scaleSystem_of exists_shellTransfer hd` (checked in scratch `planning/drafts/P-LM-SH-COC/PlugCheck.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace LocalMeasureNonexistence.Shell

variable {d : ℕ}

/-! ## The shells of the dilated white noise -/

/-- **The shells of `W ∘ V` are the shifted shells**: `V(shellVec n x) = shellVec (n+1) x` for the dilation
`V = simL2 id 0 e^{-1}` (`(θω)_n = F_{n+1}`, LM l. 125–126). -/
theorem simL2_shellVec (n : ℤ) (x : Rd d) :
    HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-1)) (shellVec d n x) =
      shellVec d (n + 1) x := by
  have h := HigherDimLFPP.bandVec_sim ConformalDimension.Field.isLFPPKernel_kappa0
    (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-1)) (a := Real.exp (-((n : ℝ) + 1) - 1))
    (Real.exp_pos _) (Real.exp (-((n : ℝ) + 1))) (Real.exp (-(n : ℝ)) • x)
  have ha : Real.exp (-((n : ℝ) + 1) - 1) / Real.exp (-1) = Real.exp (-(n : ℝ) - 1) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hb : Real.exp (-((n : ℝ) + 1)) / Real.exp (-1) = Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hO : ∀ v : Rd d, (LinearIsometryEquiv.refl ℝ (Rd d)) v = v := fun v => rfl
  have hz : (0 : Rd d) + Real.exp (-1) • (LinearIsometryEquiv.refl ℝ (Rd d)) (Real.exp (-(n : ℝ)) • x) =
      Real.exp (-((n : ℝ) + 1)) • x := by
    rw [zero_add, hO, smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [ha, hb, hz] at h
  simp only [shellVec]
  push_cast
  exact h.symm

/-! ## Shift-invariant conull versions -/

/-- The shift by `m` preserves `μ^{⊗ℤ}`. -/
theorem measurePreserving_shiftBy {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (m : ℤ) :
    MeasurePreserving (fun (ω : ℤ → E) (k : ℤ) => ω (k + m)) (Measure.infinitePi fun _ : ℤ => μ)
      (Measure.infinitePi fun _ : ℤ => μ) := by
  refine ⟨measurable_pi_iff.2 fun k => measurable_pi_apply (k + m), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => E) (fun _ : ℤ => μ) (Equiv.subRight m)
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => E) (Equiv.subRight m) : (ℤ → E) → ℤ → E) =
      fun ω k => ω (k + m) := by
    funext ω k
    rw [MeasurableEquiv.coe_piCongrLeft]
    have := Equiv.piCongrLeft_apply_apply (fun _ : ℤ => E) (Equiv.subRight m) ω (k + m)
    simpa using this
  rw [hfun] at h
  exact h

/-- Every measurable conull set `S` of `μ^{⊗ℤ}` contains a measurable, exactly `θ`-invariant, conull set
(`⋂_{m ∈ ℤ} σ_m⁻¹ S`). -/
theorem exists_shiftInvariant_subset {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {S : Set (ℤ → E)} (hS : MeasurableSet S) (hSnull : (Measure.infinitePi fun _ : ℤ => μ) Sᶜ = 0) :
    ∃ Ω₀ : Set (ℤ → E), MeasurableSet Ω₀ ∧ shiftZ ⁻¹' Ω₀ = Ω₀ ∧
      (Measure.infinitePi fun _ : ℤ => μ) Ω₀ᶜ = 0 ∧ Ω₀ ⊆ S := by
  refine ⟨⋂ m : ℤ, (fun (ω : ℤ → E) (k : ℤ) => ω (k + m)) ⁻¹' S,
    MeasurableSet.iInter fun m => (measurePreserving_shiftBy μ m).measurable hS, ?_, ?_, ?_⟩
  · ext ω
    simp only [mem_preimage, mem_iInter, shiftZ]
    constructor
    · intro h m
      have := h (m - 1)
      simpa [add_assoc, sub_add_cancel] using this
    · intro h m
      have := h (m + 1)
      simpa [add_assoc] using this
  · rw [compl_iInter]
    refine measure_iUnion_null fun m => ?_
    rw [← preimage_compl, (measurePreserving_shiftBy μ m).measure_preimage (hS.compl).nullMeasurableSet]
    exact hSnull
  · intro ω hω
    have := mem_iInter.1 hω 0
    simpa using this

/-! ## The scale system -/

/-- **The scale system with a `θ`-invariant conull set** (early-start form; nodes `LM:lem2.1iv`,
`LM:lem2.1iv#shift-identity`, LM l. 125–127, 210–211, convention C5): an iid two-sided sequence space `(E^ℤ, μ^{⊗ℤ})`, a
measurable `Z` with `Z ∼ N(0,1)` (`Var F_0(0) = 1`), a whole-space LGF `H` on it, and a measurable, exactly `θ`-invariant,
conull set `Ω₀` on which `H_ω(e^{-1}·) = H_{θω} + Z(ω_0)` for every `ω`. The hypothesis `htrans` is the probe statement of
SH-TRANS's `exists_shellTransfer` (probe l. 316–322). -/
theorem exists_scaleSystem_shiftInvariant_of
    (htrans : ∀ (_hd : 2 ≤ d) [NeZero d], ∃ 𝓗 : (ℤ → C(Rd d, ℝ)) → DistRd d, Measurable 𝓗 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ F : Ω → ℤ → C(Rd d, ℝ), Measurable F →
          (∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) →
          (fun ω => 𝓗 (F ω)) =ᵐ[P] fieldHW P W)
    (hd : 2 ≤ d) :
    ∃ (E : Type) (_ : MeasurableSpace E) (μ : Measure E) (_ : IsProbabilityMeasure μ) (Z : E → ℝ)
      (H : (ℤ → E) → DistRd d) (Ω₀ : Set (ℤ → E)), Measurable Z ∧ μ.map Z = gaussianReal 0 1 ∧
      IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ) ∧ MeasurableSet Ω₀ ∧ shiftZ ⁻¹' Ω₀ = Ω₀ ∧
      (Measure.infinitePi fun _ : ℤ => μ) Ω₀ᶜ = 0 ∧
      ∀ ω ∈ Ω₀, affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨μF, hμF, hZlaw, hshell⟩ := exists_shellLaw hd
  obtain ⟨𝓗, h𝓗m, h𝓗⟩ := htrans hd
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  set P := LQGDimension.ExistAsm.stdP with hP_def
  have := hW.isProbabilityMeasure
  obtain ⟨F, hFm, hFlaw, hF⟩ := hshell P W hW
  -- the LGF property of `𝓗` under `μF^{⊗ℤ}`
  have hHW : IsWholeSpaceLGF (fieldHW P W) P :=
    (ConformalDimension.Field.isWholeSpaceLGF_lgfReal hW).addConst
      (MinkowskiContent.Field.measurable_coarsePt 1 0).neg
  have hmap : (Measure.infinitePi fun _ : ℤ => μF).map 𝓗 = P.map (fieldHW P W) := by
    rw [← hFlaw, Measure.map_map h𝓗m hFm]
    exact Measure.map_congr (h𝓗 P W hW F hFm hF)
  have hLGF : IsWholeSpaceLGF 𝓗 (Measure.infinitePi fun _ : ℤ => μF) := by
    have h1 := hHW.map_id
    rw [← hmap] at h1
    exact ConformalDimension.Field.IsWholeSpaceLGF.comp_of_map h𝓗m h1
  -- the shifted shells are the shells of the dilated white noise
  set W' := MinkowskiContent.Field.wnScale W (Real.exp_pos (-1)) (0 : Rd d) with hW'_def
  have hW' : IsWhiteNoise P W' := MinkowskiContent.Field.isWhiteNoise_wnScale hW _ 0
  have hF'm : Measurable fun ω => shiftZ (F ω) :=
    measurable_pi_iff.2 fun n => (measurable_pi_apply (n + 1)).comp hFm
  have hF' : ∀ (n : ℤ) (x : Rd d), (fun ω => shiftZ (F ω) n x) =ᵐ[P] W' (shellVec d n x) := fun n x => by
    have e : W' (shellVec d n x) = W (shellVec d (n + 1) x) := by
      show W (HigherDimLFPP.simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos (-1)) (shellVec d n x)) = _
      rw [simL2_shellVec]
    rw [e]
    exact hF (n + 1) x
  -- the cocycle event is measurable
  set S : Set (ℤ → C(Rd d, ℝ)) :=
    {ω | affineComp (Real.exp (-1)) 0 (𝓗 ω) = addConst (𝓗 (shiftZ ω)) (ω 0 0)} with hS_def
  have hG1 : Measurable fun ω : ℤ → C(Rd d, ℝ) => affineComp (Real.exp (-1)) 0 (𝓗 ω) :=
    HigherDimLQGMetric.Measurable.affineComp h𝓗m _ 0
  have hG2 : Measurable fun ω : ℤ → C(Rd d, ℝ) => addConst (𝓗 (shiftZ ω)) (ω 0 0) :=
    HigherDimLQGMetric.Measurable.addConst (h𝓗m.comp (measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)))
      ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply 0))
  have hSeq : S = ⋂ j : ℕ × ℕ, {ω | affineComp (Real.exp (-1)) 0 (𝓗 ω) (distGen ⊤ j) =
      addConst (𝓗 (shiftZ ω)) (ω 0 0) (distGen ⊤ j)} := by
    ext ω
    simp only [hS_def, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h j
      rw [h]
    · intro h
      exact injective_distOn_pairings ⊤ (funext h)
  have hS : MeasurableSet S := by
    rw [hSeq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_eq_fun ((measurable_distOn_apply _).comp hG1) ((measurable_distOn_apply _).comp hG2)
  -- the cocycle holds `μF^{⊗ℤ}`-a.s.
  have hae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μF), ω ∈ S := by
    rw [← hFlaw]
    refine (ae_map_iff hFm.aemeasurable hS).2 ?_
    filter_upwards [h𝓗 P W hW F hFm hF, h𝓗 P W' hW' (fun ω => shiftZ (F ω)) hF'm hF', hF 0 0,
      ae_fieldHW_dilate hd P W hW] with ω h1 h2 h3 h4
    show affineComp (Real.exp (-1)) 0 (𝓗 (F ω)) = addConst (𝓗 (shiftZ (F ω))) (F ω 0 0)
    have h2' : 𝓗 (shiftZ (F ω)) = fieldHW P W' ω := h2
    rw [h1, h2', h3, h4]
  obtain ⟨Ω₀, hΩ₀m, hΩ₀inv, hΩ₀null, hΩ₀S⟩ :=
    exists_shiftInvariant_subset μF hS (measure_eq_zero_iff_ae_notMem.2 (hae.mono fun ω hω h => h hω))
  exact ⟨C(Rd d, ℝ), inferInstance, μF, hμF, fun f => f 0, 𝓗, Ω₀, ContinuousMap.measurable_eval 0, hZlaw, hLGF,
    hΩ₀m, hΩ₀inv, hΩ₀null, fun ω hω => hΩ₀S hω⟩

/-- **SH-COC headline, early-start form** (A11, `LM:lem2.1iv`, `LM:lem2.1iv#shift-identity`, `LM:eq10`; conclusion
byte-identical to probe `planning/drafts/PLAN-LM/Probe.lean` l. 333–339): the recurrent Gaussian scale system, from the probe
statement `htrans` of SH-TRANS's `exists_shellTransfer` (probe l. 316–322). At landing:
`exists_scaleSystem hd := exists_scaleSystem_of exists_shellTransfer hd`. -/
theorem exists_scaleSystem_of
    (htrans : ∀ (_hd : 2 ≤ d) [NeZero d], ∃ 𝓗 : (ℤ → C(Rd d, ℝ)) → DistRd d, Measurable 𝓗 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ F : Ω → ℤ → C(Rd d, ℝ), Measurable F →
          (∀ (n : ℤ) (x : Rd d), (fun ω => F ω n x) =ᵐ[P] W (shellVec d n x)) →
          (fun ω => 𝓗 (F ω)) =ᵐ[P] fieldHW P W)
    (hd : 2 ≤ d) :
    ∃ (E : Type) (_ : MeasurableSpace E) (μ : Measure E) (_ : IsProbabilityMeasure μ) (Z : E → ℝ)
      (H : (ℤ → E) → DistRd d), Measurable Z ∧ μ.map Z = gaussianReal 0 1 ∧
      IsWholeSpaceLGF H (Measure.infinitePi fun _ : ℤ => μ) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℤ => μ),
        affineComp (Real.exp (-1)) 0 (H ω) = addConst (H (shiftZ ω)) (Z (ω 0)) := by
  obtain ⟨E, _, μ, _, Z, H, Ω₀, hZ, hZlaw, hH, -, -, hnull, hcoc⟩ :=
    exists_scaleSystem_shiftInvariant_of htrans hd
  refine ⟨E, inferInstance, μ, inferInstance, Z, H, hZ, hZlaw, hH, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  exact hcoc ω (not_notMem.1 hω)

end LocalMeasureNonexistence.Shell
