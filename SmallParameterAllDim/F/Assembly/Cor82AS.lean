import SmallParameterAllDim.F.Assembly.Thm11AS
import SmallParameterAllDim.F.Face.Expansion
import SmallParameterAllDim.F.Face.Median
import SmallParameterAllDim.F.FaceMedian
import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.F.StrongSmul
import SmallParameterAllDim.F.Param.Increment
import SmallParameterAllDim.F.MedianStability
import SmallParameterAllDim.Frozen.F.Defs.IsFaceMedianOne
import SmallParameterAllDim.Frozen.F.Defs.QFace
import SmallParameterAllDim.Frozen.F.Defs.FaceDist

/-!
# PF-C82AS: F's Corollary 8.2 almost surely (PLAN-F, packet PF-C82AS)

F = `source/first-order-every-dimension-2026-10-26.pdf`, p. 20, Corollary 8.2 (almost surely; `q_d < 0`), with
PLAN-F's repair D-5.

`corollary82_as_of_inputs` has the statement of the frozen anchor `SmallParameterAllDim.corollary82_as`
(`SmallParameterAllDim/Frozen/F/Cor82AS.lean`) byte for byte after `:`, with the inputs still open as hypotheses, each
one a named predicate of a landed module:
* `hlead : R2.Gen.LeadsInput 2` (R2, RB-LEAD2; consumed by DISP `F.exists_window_inputs`, used only at `d = 2`);
* `hInc : ∀ d, 2 ≤ d → F.RhoIncrementSupLpStmt d` and `hSup : ∀ d, 2 ≤ d → F.PairSupMomentStmt d` (the inputs of PF-71,
  `F/Param/Prop71.lean`, exactly as in PF-T11AS);
* `h510 : ∀ d, 2 ≤ d → F.Face.FirstOrderSupLpInput d` and `hHol : ∀ d, 2 ≤ d → F.Face.PairHolderMomentsInput d` (the
  inputs of PF-FACE, `F/Face/Expansion.lean`, whose conclusion is PF-FMED's input `F.FMed.FaceFirstOrderLpInput`).
`corollary82_as_of_primitive_inputs` reduces these to the four genuinely open statements (R2's `LeadsInput 2`,
PF-510's `firstOrder_sup_Lp`, PF-SP3's sup and Hölder moments), discharging `hInc` by the landed PF-INC
`F.rho_increment_sup_Lp`. PG-L43's `RemainderLqStmt` is discharged by the landed `G.remainder_Lq`; the hypothesis of
PF-MED `faceMedian_neg` and of PF-FMED's uniqueness step by the landed `F.segPairing_spec`.

## Route (F §8, pathwise)
DISP gives a window `(0, ξ₀)`, Prop 3.7 on it and the continuous version `X`; PF-CF (face-median instance,
`Φ = faceDist`) gives the common-field family `D γ = m(γ)⁻¹ • X(ξ(γ))`, `m(γ) = med faceDist(X(ξ(γ)))`. The positivity
input of PF-CF is the version clause plus `F.faceDist_pos` (disjoint compact faces). Then, through `γ ↓ 0`:
* PF-FMED: `(m(γ) − 1)/ξ(γ) → q_d` (median of `faceDist(X_ξ)` = median of `faceDist(ρ_E)` by the version clause);
  hence `m(γ) → 1`;
* PF-71: a.s. `(X_ξ(0,e₁) − 1)/ξ → H` as `ξ ↓ 0` (from the `O(ξ^{1+β})` remainder), composed with `ξ(γ) ↓ 0`;
* PF-82: `ξ(γ)/γ → 1/d`.
Pathwise `(m⁻¹ Y − 1)/γ = (ξ/γ) · ((Y − 1)/ξ − (m − 1)/ξ) / m → (1/d)(H − q_d)`. Proved on `normLGFLaw d` and transferred
to every pinned LGF by HDC `ae_of_normLGFLaw`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

namespace SmallParameterAllDim.F

/-- **The first-order quotient from a remainder bound.** If `Y ξ − 1 − ξ H = O(ξ^{1+β})` as `ξ ↓ 0` with `β > 0`,
then `(Y ξ − 1)/ξ → H`. -/
theorem tendsto_quot_of_isBigO {Y : ℝ → ℝ} {H β : ℝ} (hβ : 0 < β)
    (hO : (fun ξ : ℝ => Y ξ - 1 - ξ * H) =O[𝓝[>] 0] fun ξ : ℝ => ξ ^ (1 + β)) :
    Tendsto (fun ξ : ℝ => (Y ξ - 1) / ξ) (𝓝[>] 0) (𝓝 H) := by
  obtain ⟨c, hc0, hcb⟩ := hO.exists_nonneg
  have hb : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ‖(Y ξ - 1) / ξ - H‖ ≤ c * ξ ^ β := by
    filter_upwards [hcb.bound, self_mem_nhdsWithin] with ξ hξ hξ0
    have hξ0' : (0 : ℝ) < ξ := hξ0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ0'.le _)] at hξ
    have h1 : (Y ξ - 1) / ξ - H = (Y ξ - 1 - ξ * H) / ξ := by field_simp
    rw [h1, Real.norm_eq_abs, abs_div, abs_of_pos hξ0', div_le_iff₀ hξ0']
    calc |Y ξ - 1 - ξ * H| ≤ c * ξ ^ (1 + β) := hξ
      _ = c * ξ ^ β * ξ := by rw [Real.rpow_add hξ0', Real.rpow_one]; ring
  have hT : Tendsto (fun ξ : ℝ => c * ξ ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero_of_pos hβ).const_mul c
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' hb hT)

end SmallParameterAllDim.F

namespace SmallParameterAllDim

open HigherDimLQGContinuity

/-- **F Corollary 8.2, almost surely, given the open inputs** (PF-C82AS). The statement after `:` is that of the frozen
anchor `SmallParameterAllDim.corollary82_as` (`SmallParameterAllDim/Frozen/F/Cor82AS.lean`), byte for byte; the extra
inputs are R2's `LeadsInput 2` (used only at `d = 2`, through DISP), PF-71's inputs `F.RhoIncrementSupLpStmt` and
`F.PairSupMomentStmt` (`F/Param/Prop71.lean`) and PF-FACE's inputs `F.Face.FirstOrderSupLpInput` and
`F.Face.PairHolderMomentsInput` (`F/Face/Expansion.lean`). -/
theorem corollary82_as_of_inputs (hlead : R2.Gen.LeadsInput 2)
    (hInc : ∀ d : ℕ, 2 ≤ d → F.RhoIncrementSupLpStmt d) (hSup : ∀ d : ℕ, 2 ≤ d → F.PairSupMomentStmt d)
    (h510 : ∀ d : ℕ, 2 ≤ d → F.Face.FirstOrderSupLpInput d)
    (hHol : ∀ d : ℕ, 2 ≤ d → F.Face.PairHolderMomentsInput d) :
    ∀ d : ℕ, 2 ≤ d →
      qFace d < 0 ∧
      ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧
      ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
        IsCommonFieldFamilyS d (IsFaceMedianOne d) γ₁ D ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistRd d), IsNormalizedLGF h P →
          ∀ᵐ ω ∂P, Tendsto (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ) (𝓝[>] 0)
            (𝓝 ((segPairing (h ω) 0 (e₁ d) - qFace d) / d)) := by
  intro d hd
  refine ⟨faceMedian_neg F.segPairing_spec d hd, ?_⟩
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hs : (0 : ℝ) < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by linarith)
  have hRem : F.RemainderLqStmt d :=
    G.remainder_Lq hd (G.euclid_good_event hd) (G.maxDev_moment_uniform hd)
  -- DISP
  obtain ⟨ξ₀, h0, hc, hP, ⟨X, hX⟩, hint⟩ := F.exists_window_inputs hd hlead
  have hsq : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, Real.sqrt (2 * d) < distExp d ξ := by
    intro ξ hξ
    have hsub : ξ ∈ subcritSet d := by rw [subcritSet_eq_Ioo hd]; exact ⟨hξ.1, hξ.2.trans hc⟩
    exact hsub.2
  -- the version agrees with `ρ_E` for a strong `E` at each window parameter
  have hver : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∃ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) E ∧
      ∀ᵐ g ∂(normLGFLaw d), X ξ g = (rho E g).1 := by
    intro ξ hξ
    obtain ⟨E, hE⟩ := R2.Inputs.strongAt_window hd hc ξ ⟨hξ.1, hξ.2.le⟩
    exact ⟨E, hE, hX.2.1 ξ hξ.1 hξ.2 (hsq ξ hξ) E hE⟩
  have hpos : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ g ∂(normLGFLaw d), 0 < faceDist d (X ξ g) := by
    intro ξ hξ
    obtain ⟨E, -, hEq⟩ := hver ξ hξ
    filter_upwards [hEq] with g hg
    rw [hg]
    exact F.faceDist_pos (rho E g) (by omega)
  -- PF-CF, face-median instance
  obtain ⟨γ₁, hγ₁, hγ₁s, D, hCF, hDf⟩ := F.exists_commonField_faceMedianOne hd h0 hc hX hint hpos
  refine ⟨γ₁, hγ₁, hγ₁s, D, hCF, ?_⟩
  intro Ω _ P _ h hh
  set xi : ℝ → ℝ := fun γ => xiOfGamma d γ with hxidef
  set m : ℝ → ℝ := fun γ => LQGMetric.lowerMedian (normLGFLaw d) (fun g' => faceDist d (X (xi γ) g')) with hmdef
  -- `ξ(γ) ↓ 0`
  have hxipos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < xi γ := by
    filter_upwards [Ioo_mem_nhdsGT hs] with γ hγ
    exact xiOfGamma_pos hd hγ
  have hxiT : Tendsto xi (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_xiOfGamma_zero hd, hxipos⟩
  -- PF-82: `ξ(γ)/γ → 1/d`
  have hratio : Tendsto (fun γ => xi γ / γ) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (d : ℝ))) := by
    have hb : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ‖xi γ / γ - 1 / d‖ ≤ 3 / d * γ := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hs)] with γ hγ
      have hγd : γ < Real.sqrt (2 * d) := hγ.2.trans_le (min_le_right _ _)
      have hγb : γ ≤ 1 / 2 := (hγ.2.trans_le (min_le_left _ _)).le
      obtain ⟨hsub, hQ⟩ := xiOfGamma_spec hd ⟨hγ.1, hγd⟩
      have hPar : IsParam d γ (xi γ) := ⟨hsub.1, hQ⟩
      rw [Real.norm_eq_abs]
      calc |xi γ / γ - 1 / d| ≤ 3 * γ / d := F.xi_div_gamma_rate_explicit hd hγ.1 hγb hPar
        _ = 3 / d * γ := by ring
    have hT : Tendsto (fun γ : ℝ => 3 / (d : ℝ) * γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun γ : ℝ => 3 / (d : ℝ) * γ) (𝓝 (0 : ℝ)) (𝓝 (3 / d * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' hb hT)
  -- PF-FMED: `(m(γ) − 1)/ξ(γ) → q_d`
  have hface : F.FMed.FaceFirstOrderLpInput d := F.faceDist_firstOrder_Lp hd (h510 d hd) (hHol d hd)
  have hFM := F.faceMedian_expansion hd hface
  have hmT : Tendsto (fun γ => (m γ - 1) / xi γ) (𝓝[>] (0 : ℝ)) (𝓝 (qFace d)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ξ₃, hξ₃, hb⟩ := hFM (ε / 2) (half_pos hε)
    have hsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), xi γ < min ξ₀ ξ₃ :=
      (tendsto_xiOfGamma_zero hd).eventually (gt_mem_nhds (lt_min h0 hξ₃))
    filter_upwards [hsmall, hxipos] with γ hγ hξ0
    obtain ⟨E, hE, hEq⟩ := hver (xi γ) ⟨hξ0, hγ.trans_le (min_le_left _ _)⟩
    have hmed : m γ = LQGMetric.lowerMedian (normLGFLaw d) (fun g => faceDist d (rho E g).1) := by
      refine F.lowerMedian_congr_ae ?_
      filter_upwards [hEq] with g hg
      rw [hg]
    rw [Real.dist_eq, hmed]
    exact (hb (xi γ) ⟨hξ0, (hγ.trans_le (min_le_right _ _)).le⟩ E hE).trans_lt (half_lt_self hε)
  -- hence `m(γ) → 1`
  have hm1 : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun γ => xi γ * ((m γ - 1) / xi γ) + 1) (𝓝[>] (0 : ℝ)) (𝓝 (0 * qFace d + 1)) :=
      ((tendsto_nhdsWithin_iff.1 hxiT).1.mul hmT).add_const 1
    rw [zero_mul, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hxipos] with γ hξ0
    field_simp
    ring
  have hmpos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < m γ := hm1.eventually (lt_mem_nhds zero_lt_one)
  have hγ₁mem : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioo (0 : ℝ) γ₁ := Ioo_mem_nhdsGT hγ₁
  -- PF-71, on `normLGFLaw d`
  have hae := F.prop71_pathwise hd (hInc d hd) (hSup d hd) hRem h0 hc hP hX
  have key : ∀ᵐ g ∂(normLGFLaw d), Tendsto (fun γ : ℝ => (D γ g (0, e₁ d) - 1) / γ) (𝓝[>] 0)
      (𝓝 ((segPairing g 0 (e₁ d) - qFace d) / d)) := by
    filter_upwards [hae] with g hg
    set H : ℝ := segPairing g 0 (e₁ d) with hHdef
    have hY : Tendsto (fun ξ : ℝ => (X ξ g (0, e₁ d) - 1) / ξ) (𝓝[>] 0) (𝓝 H) :=
      F.tendsto_quot_of_isBigO (Y := fun ξ => X ξ g (0, e₁ d)) (by norm_num : (0 : ℝ) < 1 / 48)
        (hg (1 / 48) (by norm_num) (by norm_num))
    have hYγ : Tendsto (fun γ => (X (xi γ) g (0, e₁ d) - 1) / xi γ) (𝓝[>] (0 : ℝ)) (𝓝 H) := hY.comp hxiT
    have hlim : Tendsto (fun γ => xi γ / γ * (((X (xi γ) g (0, e₁ d) - 1) / xi γ - (m γ - 1) / xi γ) / m γ))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / (d : ℝ) * ((H - qFace d) / 1))) :=
      hratio.mul ((hYγ.sub hmT).div hm1 one_ne_zero)
    have hval : 1 / (d : ℝ) * ((H - qFace d) / 1) = (H - qFace d) / d := by ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [hxipos, hmpos, hγ₁mem] with γ hξ0 hm0 hγ
    have hDv : D γ g (0, e₁ d) = (m γ)⁻¹ * X (xi γ) g (0, e₁ d) := by
      rw [hDf γ hγ g]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, hmdef, hxidef]
    rw [hDv]
    have hγ0 : γ ≠ 0 := hγ.1.ne'
    have hξ0' : xi γ ≠ 0 := hξ0.ne'
    have hm0' : m γ ≠ 0 := hm0.ne'
    field_simp
    ring
  exact ae_of_normLGFLaw hd (A := {g | _}) key hh

/-- **F Corollary 8.2, almost surely, from the primitive open inputs** (PF-C82AS). Same statement as
`corollary82_as_of_inputs`, with PF-71's increment input discharged by the landed PF-INC `F.rho_increment_sup_Lp`.
The remaining hypotheses are exactly the statements still open upstream: R2's `LeadsInput 2`, PF-510's
`firstOrder_sup_Lp` (`F.FirstOrderSupLpInput`, `F/Param/Increment.lean`), PF-SP3's sup moments
(`F.PairSupMomentsInput`, same module) and PF-SP3's Hölder moments (`F.Face.PairHolderMomentsInput`). PF-INC's and
PF-FACE's copies of the PF-510 statement, and PF-INC's and PF-71's copies of the sup-moment statement, are the same
text and agree definitionally. -/
theorem corollary82_as_of_primitive_inputs (hlead : R2.Gen.LeadsInput 2)
    (hFO : ∀ d : ℕ, 2 ≤ d → F.FirstOrderSupLpInput d) (hPS : ∀ d : ℕ, 2 ≤ d → F.PairSupMomentsInput d)
    (hHol : ∀ d : ℕ, 2 ≤ d → F.Face.PairHolderMomentsInput d) :
    ∀ d : ℕ, 2 ≤ d →
      qFace d < 0 ∧
      ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧
      ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
        IsCommonFieldFamilyS d (IsFaceMedianOne d) γ₁ D ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistRd d), IsNormalizedLGF h P →
          ∀ᵐ ω ∂P, Tendsto (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ) (𝓝[>] 0)
            (𝓝 ((segPairing (h ω) 0 (e₁ d) - qFace d) / d)) :=
  corollary82_as_of_inputs hlead (fun d hd => F.rho_increment_sup_Lp hd (hFO d hd) (hPS d hd))
    (fun d hd => hPS d hd) (fun d hd => hFO d hd) hHol

end SmallParameterAllDim
