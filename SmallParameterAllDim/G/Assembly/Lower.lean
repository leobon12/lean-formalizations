import SmallParameterAllDim.G.Lower.SmallBall
import SmallParameterAllDim.Discharge.Batch1
import SmallParameterAllDim.Conformal.Planar
import SmallParameterAllDim.Bridge.DistExpTwo
import SmallParameterAllDim.G.Assembly.Scalar
import SmallParameterAllDim.G.Assembly.Gamma
import SmallParameterAllDim.G.Assembly.GeodesicAeUnique
import SmallParameterAllDim.G.Assembly.UpperTail
import SmallParameterAllDim.G.Assembly.TheoremC
import SmallParameterAllDim.G.Height.TheoremB
import SmallParameterAllDim.Frozen.G.Defs.IsSubseqLawLimit
import SmallParameterAllDim.Frozen.G.Defs.RescaledPath
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGContinuity.Param.Interval

/-!
# G: the targets that need the conformal identity (1.3) (packet PG-A5 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`: Theorem A (1.7) (p. 4, txt l. 152–154), the lower half of
(1.8), the lower bound of (1.9) (l. 162–168), the lower clauses of (1.10) (l. 170–176), negative moments and the selection
`s > 2/3` (remark after (1.10)), Theorem C (1.14) (l. 196–205); proofs §9 (Props 9.1, 9.2) and §10 (p. 31).

One theorem per frozen anchor, each with the anchor's statement word for word (same `open`s; text from `∀ (d : ℕ)` to
`:=`), preceded by ONE hypothesis for the only input still open:
* `hMob : MobCovHighStmt` — the conformal identity `Mob.MobCovRd d ξ (distExp d ξ) D` for every `d ≥ 3`, every subcritical
  `ξ` and every strong `D` (C-track C13–C15, `mobCov_holds`). At `d = 2` it is PROVED (`Mob.mobCovRd_two`,
  `Conformal/Planar.lean`, via `exists_xiGamma_eq`); the dispatcher is `Lower.mobCov_all`.

None of these targets uses Prop 7.2, Lemma 7.4, Prop 7.5, Lemma 8.1 or path tightness: (9.1) and (9.8) carry the factor
`Q^{2/3}` resp. `Q²`, and `ξ Q_ξ → 1` (`HigherDimLQGContinuity.tendsto_mul_distExp`) gives `ξ Q_ξ ≤ 2` on a window, so
not even Lemma 7.3 is needed.

| here (`SmallParameterAllDim.G.Assembly.`) | frozen anchor (`SmallParameterAllDim.STG.`) | route |
|---|---|---|
| `small_height` | `small_height` | (9.1) `G.smallBall_of_mobCov'` at `r = a ξ^{2/3}` (`Lower.smallBall_rescaled`) |
| `tight_separation_lower` | `tight_separation_lower` | (1.7) + `Scalar.exists_small_a`, `Scalar.measure_div_lt_le` |
| `neg_moments` | `neg_moments` | (1.7) + layer cake `Scalar.lintegral_div_rpow_neg_le`; AEMeasurable from `geodesic_ae_unique` |
| `upper_tail_liminf` | `upper_tail_liminf` | (9.8) `Discharge.upperTailLower` at `r = A ξ^{2/3}` (`Lower.tailLower_eventually`) |
| `limit_laws_lower` | `limit_laws_lower` | Portmanteau `Scalar.limitLaw_Iic_le`, `Scalar.le_limitLaw_Ioi` |
| `small_height_gamma`, `tight_separation_gamma_lower`, `neg_moments_gamma`, `upper_tail_gamma_liminf` | same | γ-transfers `G.Gamma.*_of_xi` (G2-P10d) |
| `limit_laws_gamma_lower` | `limit_laws_gamma_lower` | Portmanteau on the γ forms; window `exists_gamma_window_aemeasurable` |
| `exponent_selection_gt` | `exponent_selection_gt` | `small_height_gamma` + `Scalar.tendsto_measure_div_rpow_le` |
| `path_limit_laws_lower` | `path_limit_laws_lower` | Portmanteau on `C([0,1], ℝ^d)` with `F = ‖·‖`, and `maxDev ≤ s ‖rescaledPath s η‖` |
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G.Assembly

open HigherDimLFPP (Rd e₁)
open HigherDimLQGMetric
open SmallParameterAllDim.STG (maxDev IsSubseqLawLimit rescaledPath)
open HigherDimLQGContinuity (subcritSet xiCrit)

/-- **The conformal identity (1.3) in every dimension `d ≥ 3`** — the one open input of this file (C-track C13–C15,
planned `Mob.mobCov_holds`): for every subcritical `ξ` and every strong assignment `D` at `(ξ, Q_ξ)`,
`Mob.MobCovRd d ξ (distExp d ξ) D`. (At `d = 2` it is proved: `Mob.mobCovRd_two`.) -/
def MobCovHighStmt : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ ξ ∈ subcritSet d, ∀ D : DistRd d → ContMetric d,
    IsStrongExpMetric d ξ (distExp d ξ) D → Mob.MobCovRd d ξ (distExp d ξ) D

namespace Lower

variable {d : ℕ}

/-- **The dispatcher `mobCov_all`** (PLAN-G R3 item 4): the conformal identity for every `d ≥ 2`; `d = 2` by C17
(`Mob.mobCovRd_two` with PR-DX2's `exists_xiGamma_eq`), `d ≥ 3` by the hypothesis. -/
theorem mobCov_all (hMob : MobCovHighStmt) (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D) :
    Mob.MobCovRd d ξ (distExp d ξ) D := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    rw [HigherDimLQGContinuity.subcritSet_eq_Ioo le_rfl] at hξ
    obtain ⟨γ, h0, h2, rfl⟩ := exists_xiGamma_eq hξ
    exact Mob.mobCovRd_two h0 h2 hD
  · exact hMob d h ξ hξ D hD

theorem two_le_cast (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

theorem kappa_pos (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by linarith [two_le_cast hd]

/-- A parameter window on which `ξ` is subcritical, `Q_ξ ≥ 1` and `ξ Q_ξ ≤ 2` (from `ξ Q_ξ → 1`). -/
theorem exists_param_window (hd : 2 ≤ d) : ∃ ξs : ℝ, 0 < ξs ∧ ∀ ξ ∈ Ioo (0 : ℝ) ξs,
    ξ ∈ subcritSet d ∧ 1 ≤ distExp d ξ ∧ ξ * distExp d ξ ≤ 2 := by
  have h1 : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ * distExp d ξ < 2 :=
    (HigherDimLQGContinuity.tendsto_mul_distExp hd).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨min u (xiCrit d), lt_min hu (HigherDimLQGContinuity.xiCrit_pos hd), fun ξ hξ => ?_⟩
  have hsub : ξ ∈ subcritSet d := by
    rw [HigherDimLQGContinuity.subcritSet_eq_Ioo hd]
    exact ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
  have hlt : ξ * distExp d ξ < 2 := hus ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  refine ⟨hsub, ?_, hlt.le⟩
  have hs : (1 : ℝ) ≤ Real.sqrt (2 * d) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [two_le_cast hd])
  exact hs.trans hsub.2.le

/-- **(9.1) rescaled** (G Prop 9.1 at `r = b ξ^{2/3}`, every `b > 0`): on a parameter window,
`P{M ≤ b ξ^{2/3}} ≤ C b^{d−1}` for every strong `D`, every pinned field and every a.s. geodesic. -/
theorem smallBall_rescaled (hMob : MobCovHighStmt) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ξs : ℝ, 0 < ξs ∧ ∀ ξ ∈ Ioo (0 : ℝ) ξs, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P →
      ∀ η : Ω → C(unitInterval, Rd d), (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
      ∀ b : ℝ, 0 < b →
        P {ω | maxDev d (η ω) ≤ b * ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * b ^ ((d : ℝ) - 1)) := by
  obtain ⟨C₀, H⟩ := smallBall_of_mobCov' hd
  obtain ⟨ξs, hξs, hw⟩ := exists_param_window hd
  refine ⟨max C₀ 0 * 2 ^ ((d : ℝ) - 1), mul_nonneg (le_max_right _ _) (by positivity), ξs, hξs, ?_⟩
  intro ξ hξ D hD Ω _ P _ h hh η hη b hb
  obtain ⟨hsub, hQ1, hξQ⟩ := hw ξ hξ
  have hξ0 : 0 < ξ := hξ.1
  have hr : 0 < b * ξ ^ (2 / 3 : ℝ) := mul_pos hb (Real.rpow_pos_of_pos hξ0 _)
  refine (H ξ hsub hQ1 D hD (mobCov_all hMob hd hsub hD) P h hh η hη _ hr).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hQ0 : 0 ≤ distExp d ξ := by linarith
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := (kappa_pos hd).le
  have heq : distExp d ξ ^ (2 / 3 : ℝ) * (b * ξ ^ (2 / 3 : ℝ)) = (ξ * distExp d ξ) ^ (2 / 3 : ℝ) * b := by
    rw [Real.mul_rpow hξ0.le hQ0]; ring
  have hp0 : 0 ≤ (ξ * distExp d ξ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (mul_nonneg hξ0.le hQ0) _
  have hle : (ξ * distExp d ξ) ^ (2 / 3 : ℝ) * b ≤ 2 * b := by
    refine mul_le_mul_of_nonneg_right ?_ hb.le
    calc (ξ * distExp d ξ) ^ (2 / 3 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg hξ0.le hQ0) hξQ (by norm_num)
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hx0 : 0 ≤ (ξ * distExp d ξ) ^ (2 / 3 : ℝ) * b := mul_nonneg hp0 hb.le
  rw [heq]
  calc C₀ * ((ξ * distExp d ξ) ^ (2 / 3 : ℝ) * b) ^ ((d : ℝ) - 1)
      ≤ max C₀ 0 * ((ξ * distExp d ξ) ^ (2 / 3 : ℝ) * b) ^ ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0 _)
    _ ≤ max C₀ 0 * (2 * b) ^ ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hle hd1) (le_max_right _ _)
    _ = max C₀ 0 * 2 ^ ((d : ℝ) - 1) * b ^ ((d : ℝ) - 1) := by
        rw [Real.mul_rpow (by norm_num) hb.le]; ring

/-- `(A ξ^{2/3})³ = A³ ξ²`. -/
theorem mul_rpow_two_thirds_cube {A ξ : ℝ} (hξ : 0 ≤ ξ) : (A * ξ ^ (2 / 3 : ℝ)) ^ 3 = A ^ 3 * ξ ^ 2 := by
  rw [mul_pow, ← Real.rpow_mul_natCast hξ]
  norm_num

/-- `A ξ^{2/3} → 0` as `ξ ↓ 0`. -/
theorem tendsto_mul_rpow_two_thirds (A : ℝ) :
    Tendsto (fun ξ : ℝ => A * ξ ^ (2 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const (0 : ℝ) (2 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.const_mul A
  rw [Real.zero_rpow (by norm_num), mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **(9.8) rescaled** (G Prop 9.2 at `r = A ξ^{2/3}`): for every `A > 0`, eventually as `ξ ↓ 0`,
`P{A ξ^{2/3} < M_ξ} ≥ ¼ exp(−C A³)` (using `C₀ Q² ξ² ≤ 4 C₀` on the window). -/
theorem tailLower_eventually (hMob : MobCovHighStmt) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 0 < A → ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 / 4 * Real.exp (-(4 * C) * A ^ 3)) ≤
        P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)} := by
  obtain ⟨c, C₀, hc, hC₀, H⟩ := Discharge.upperTailLower hd
  obtain ⟨ξs, hξs, hw⟩ := exists_param_window hd
  refine ⟨C₀, hC₀, ?_⟩
  intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη A hA
  filter_upwards [Ioo_mem_nhdsGT (lt_min hξ₀ hξs), (tendsto_mul_rpow_two_thirds A).eventually (gt_mem_nhds hc)]
    with ξ hξ hrc
  have hξ0' : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hsub, hQ1, hξQ⟩ := hw ξ ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
  have hr0 : 0 < A * ξ ^ (2 / 3 : ℝ) := mul_pos hA (Real.rpow_pos_of_pos hξ.1 _)
  refine le_trans ?_ (H ξ hsub hQ1 (D ξ) (hD ξ hξ0') (mobCov_all hMob hd hsub (hD ξ hξ0')) P h hh (η ξ)
    (hη ξ hξ0') _ hr0 hrc)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  rw [mul_rpow_two_thirds_cube hξ.1.le]
  have hQξ : distExp d ξ ^ 2 * ξ ^ 2 ≤ 4 := by
    have h0 : 0 ≤ ξ * distExp d ξ := mul_nonneg hξ.1.le (by linarith)
    have : (ξ * distExp d ξ) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 hξQ 2
    nlinarith [mul_pow ξ (distExp d ξ) 2]
  have hA3 : 0 ≤ A ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hQξ (mul_nonneg hC₀.le hA3)]

/-- `M(η) ≤ s ‖X‖_∞` for the rescaled path `X = rescaledPath d s η`, `s > 0` (since `t e₁ ∈ [0, e₁]`). -/
theorem maxDev_le_mul_norm {s : ℝ} (hs : 0 < s) (η : C(unitInterval, Rd d)) :
    maxDev d η ≤ s * ‖rescaledPath d s η‖ := by
  refine ciSup_le fun t => ?_
  have hmem : (t : ℝ) • e₁ d ∈ segment ℝ (0 : Rd d) (e₁ d) :=
    ⟨1 - (t : ℝ), t, by linarith [t.2.2], t.2.1, by ring, by simp⟩
  calc Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) ≤ dist (η t) ((t : ℝ) • e₁ d) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = s * ‖rescaledPath d s η t‖ := by
        rw [dist_eq_norm]
        show _ = s * ‖s⁻¹ • (η t - (t : ℝ) • e₁ d)‖
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    _ ≤ s * ‖rescaledPath d s η‖ := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ t) hs.le

end Lower

/-! ## The frozen anchors' statements (ξ-parameterization) -/

/-- **(1.7)** (small-height bound, exponent `κ_d = d − 1`), from (9.1) and the conformal identity.
Statement of the frozen anchor `SmallParameterAllDim.STG.small_height` after the hypothesis. -/
theorem small_height (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
      P {ω | maxDev d (η ξ ω) ≤ a * ξ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1)) := by
  intro d hd
  obtain ⟨C, -, ξs, hξs, H⟩ := Lower.smallBall_rescaled hMob hd
  refine ⟨C, fun ξ₀ hξ₀ D hD => ⟨min ξ₀ ξs, lt_min hξ₀ hξs, ?_⟩⟩
  intro Ω _ P _ h hh η hη ξ hξ a ha
  have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  exact H ξ ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩ (D ξ) (hD ξ hξ0) P h hh (η ξ) (hη ξ hξ0) a ha.1

/-- **(1.8), lower half** (separation from zero in probability), from (1.7).
Statement of the frozen anchor `SmallParameterAllDim.STG.tight_separation_lower` after the hypothesis. -/
theorem tight_separation_lower (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      P {ω | maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ) < a} ≤ ENNReal.ofReal ε := by
  intro d hd ε hε
  obtain ⟨C, -, ξs, hξs, H⟩ := Lower.smallBall_rescaled hMob hd
  obtain ⟨a, ha0, ha1, haC⟩ := Scalar.exists_small_a C (Lower.kappa_pos hd) hε
  refine ⟨a, ha0, fun ξ₀ hξ₀ D hD => ⟨min ξ₀ ξs, lt_min hξ₀ hξs, ?_⟩⟩
  intro Ω _ P _ h hh η hη ξ hξ
  have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  have hξs' : ξ ∈ Ioo (0 : ℝ) ξs := ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩
  exact (Scalar.measure_div_lt_le (M := fun ω => maxDev d (η ξ ω)) (Real.rpow_pos_of_pos hξ.1 _)
    (fun b hb => H ξ hξs' (D ξ) (hD ξ hξ0) P h hh (η ξ) (hη ξ hξ0) b hb.1) ⟨ha0, ha1⟩).trans
    (ENNReal.ofReal_le_ofReal haC)

/-- **Negative moments** of the rescaled height, `0 < q < d − 1`, from (1.7) by the layer cake formula.
Statement of the frozen anchor `SmallParameterAllDim.STG.neg_moments` after the hypothesis. -/
theorem neg_moments (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∀ q : ℝ, 0 < q → q < (d : ℝ) - 1 → ∃ K : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ξ ∈ Ioo (0 : ℝ) ξ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ^ (-q) ∂P ≤ ENNReal.ofReal K := by
  intro d hd q hq hqd
  obtain ⟨C, -, ξs, hξs, H⟩ := Lower.smallBall_rescaled hMob hd
  refine ⟨1 + max C 0 * (q / ((d : ℝ) - 1 - q)), fun ξ₀ hξ₀ D hD => ?_⟩
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  refine ⟨min ξ₀ (min ξs ξ₂), lt_min hξ₀ (lt_min hξs hξ₂), ?_⟩
  intro Ω _ P _ h hh η hη ξ hξ
  have hξ0 : ξ ∈ Ioo (0 : ℝ) ξ₀ := ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩
  have hξs' : ξ ∈ Ioo (0 : ℝ) ξs :=
    ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hξ2 : ξ ∈ Ioo (0 : ℝ) ξ₂ :=
    ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hmeas : AEMeasurable (fun ω => maxDev d (η ξ ω)) P :=
    (SmallParameterAllDim.G.continuous_maxDevTB (d := d)).measurable.comp_aemeasurable
      ((HU P h hh).2.2 η ξ hξ2 (hη ξ hξ0))
  exact Scalar.lintegral_div_rpow_neg_le hmeas (fun ω => Real.iSup_nonneg fun _ => Metric.infDist_nonneg)
    (Real.rpow_pos_of_pos hξ.1 _) hq hqd
    (fun a ha => H ξ hξs' (D ξ) (hD ξ hξ0) P h hh (η ξ) (hη ξ hξ0) a ha.1)

/-- **(1.9), lower bound** (cubic-exponential lower bound for the upper tail), from (9.8).
Statement of the frozen anchor `SmallParameterAllDim.STG.upper_tail_liminf` after the hypothesis. -/
theorem upper_tail_liminf (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
        liminf (fun ξ : ℝ => P {ω | A * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) := by
  intro d hd
  obtain ⟨C, hC, H⟩ := Lower.tailLower_eventually hMob hd
  refine ⟨4 * C, by positivity, ?_⟩
  intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη A hA
  exact Scalar.le_liminf_measure_of_eventually (H ξ₀ hξ₀ D hD P h hh η hη A (by linarith))

/-- **(1.10), small-ball bound and tail lower bound** for every weak subsequential limit of `M_ξ/ξ^{2/3}`: Portmanteau
(G2-P10a) applied to (1.7) and (1.9) lower; measurability from a.s. uniqueness of the geodesic (PG-A2).
Statement of the frozen anchor `SmallParameterAllDim.STG.limit_laws_lower` after the hypothesis. -/
theorem limit_laws_lower (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      IsSubseqLawLimit P (fun ξ ω => maxDev d (η ξ ω) / ξ ^ (2 / 3 : ℝ)) ν →
      (∀ a ∈ Ioc (0 : ℝ) 1, ν (Iic a) ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ ν (Ioi A) := by
  intro d hd
  obtain ⟨C₁, -, ξs, hξs, H1⟩ := Lower.smallBall_rescaled hMob hd
  obtain ⟨C₂, hC₂, H2⟩ := upper_tail_liminf hMob d hd
  refine ⟨max (max C₁ 1) C₂, lt_of_lt_of_le hC₂ (le_max_right _ _), ?_⟩
  intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη ν hν hlim
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  have hξ₃ : 0 < min ξ₀ (min ξs ξ₂) := lt_min hξ₀ (lt_min hξs hξ₂)
  have hw : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ (min ξs ξ₂)),
      ξ ∈ Ioo (0 : ℝ) ξ₀ ∧ ξ ∈ Ioo (0 : ℝ) ξs ∧ ξ ∈ Ioo (0 : ℝ) ξ₂ := fun ξ hξ =>
    ⟨⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩,
      ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
      ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  have hmeas : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ (min ξs ξ₂)), AEMeasurable (fun ω => maxDev d (η ξ ω)) P :=
    fun ξ hξ => (SmallParameterAllDim.G.continuous_maxDevTB (d := d)).measurable.comp_aemeasurable
      ((HU P h hh).2.2 η ξ (hw ξ hξ).2.2 (hη ξ (hw ξ hξ).1))
  have hσ : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ (min ξs ξ₂)), 0 < (fun ξ : ℝ => ξ ^ (2 / 3 : ℝ)) ξ :=
    fun ξ hξ => Real.rpow_pos_of_pos hξ.1 _
  refine ⟨fun a ha => ?_, fun A hA => ?_⟩
  · refine (Scalar.limitLaw_Iic_le (M := fun ξ ω => maxDev d (η ξ ω)) (σ := fun ξ => ξ ^ (2 / 3 : ℝ))
      hlim hξ₃ hmeas hσ (C := C₁) (κ := (d : ℝ) - 1)
      (fun ξ hξ b hb => H1 ξ (hw ξ hξ).2.1 (D ξ) (hD ξ (hw ξ hξ).1) P h hh (η ξ) (hη ξ (hw ξ hξ).1) b hb.1)
      a ha).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha.1.le _)
  · have hg : ContinuousWithinAt (fun A : ℝ => 1 / 4 * Real.exp (-C₂ * A ^ 3)) (Ioi A) A :=
      (by fun_prop : Continuous fun A : ℝ => 1 / 4 * Real.exp (-C₂ * A ^ 3)).continuousWithinAt
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (Scalar.le_limitLaw_Ioi (M := fun ξ ω => maxDev d (η ξ ω)) (σ := fun ξ => ξ ^ (2 / 3 : ℝ))
        hlim hξ₃ hmeas hσ hg (fun A' hA' => H2 ξ₀ hξ₀ D hD P h hh η hη A' (by linarith)))
    have hA3 : 0 ≤ A ^ 3 := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right (max C₁ 1) C₂) hA3]

/-! ## γ-parameterization -/

/-- **(1.7), γ-parameterization** (G2-P10d's transfer of `small_height`).
Statement of the frozen anchor `SmallParameterAllDim.STG.small_height_gamma` after the hypothesis. -/
theorem small_height_gamma (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁, ∀ a ∈ Ioc (0 : ℝ) 1,
      P {ω | maxDev d (η (ξγ γ) ω) ≤ a * γ ^ (2 / 3 : ℝ)} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1)) :=
  SmallParameterAllDim.G.Gamma.small_height_gamma_of_xi (small_height hMob)

/-- **(1.8), lower half, γ-parameterization.**
Statement of the frozen anchor `SmallParameterAllDim.STG.tight_separation_gamma_lower` after the hypothesis. -/
theorem tight_separation_gamma_lower (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      P {ω | maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ) < a} ≤ ENNReal.ofReal ε :=
  SmallParameterAllDim.G.Gamma.tight_separation_gamma_lower_of_xi (tight_separation_lower hMob)

/-- **Negative moments, γ-parameterization.**
Statement of the frozen anchor `SmallParameterAllDim.STG.neg_moments_gamma` after the hypothesis. -/
theorem neg_moments_gamma (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∀ q : ℝ, 0 < q → q < (d : ℝ) - 1 → ∃ K : ℝ,
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ γ ∈ Ioo (0 : ℝ) γ₁,
      ∫⁻ ω, ENNReal.ofReal (maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ^ (-q) ∂P ≤ ENNReal.ofReal K :=
  SmallParameterAllDim.G.Gamma.neg_moments_gamma_of_xi (neg_moments hMob)

/-- **(1.9), lower bound, γ-parameterization.**
Statement of the frozen anchor `SmallParameterAllDim.STG.upper_tail_gamma_liminf` after the hypothesis. -/
theorem upper_tail_gamma_liminf (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ A : ℝ, 1 ≤ A →
      ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤
        liminf (fun γ : ℝ => P {ω | A * γ ^ (2 / 3 : ℝ) < maxDev d (η (ξγ γ) ω)}) (𝓝[>] (0 : ℝ)) :=
  SmallParameterAllDim.G.Gamma.upper_tail_gamma_liminf_of_xi (upper_tail_liminf hMob)

/-- **(1.10), small-ball bound and tail lower bound, γ-parameterization**: Portmanteau on the γ forms of (1.7) and
(1.9) lower.
Statement of the frozen anchor `SmallParameterAllDim.STG.limit_laws_gamma_lower` after the hypothesis. -/
theorem limit_laws_gamma_lower (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      IsSubseqLawLimit P (fun γ ω => maxDev d (η (ξγ γ) ω) / γ ^ (2 / 3 : ℝ)) ν →
      (∀ a ∈ Ioc (0 : ℝ) 1, ν (Iic a) ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ ν (Ioi A) := by
  intro d hd
  obtain ⟨C₁, H1⟩ := small_height_gamma hMob d hd
  obtain ⟨C₂, hC₂, H2⟩ := upper_tail_gamma_liminf hMob d hd
  refine ⟨max (max C₁ 1) C₂, lt_of_lt_of_le hC₂ (le_max_right _ _), ?_⟩
  intro ξ₀ hξ₀ D hD ξγ hξγ Ω _ P _ h hh η hη ν hν hlim
  obtain ⟨γ₁, hγ₁, H1'⟩ := H1 ξ₀ hξ₀ D hD ξγ hξγ
  obtain ⟨γ₂, hγ₂, hmeas₂⟩ := exists_gamma_window_aemeasurable hd hξ₀ hD hξγ P h hh η hη
  have hγ₃ : 0 < min γ₁ γ₂ := lt_min hγ₁ hγ₂
  have hmeas : ∀ γ ∈ Ioo (0 : ℝ) (min γ₁ γ₂), AEMeasurable (fun ω => maxDev d (η (ξγ γ) ω)) P :=
    fun γ hγ => hmeas₂ γ ⟨hγ.1, hγ.2.trans_le (min_le_right _ _)⟩
  have hσ : ∀ γ ∈ Ioo (0 : ℝ) (min γ₁ γ₂), 0 < (fun γ : ℝ => γ ^ (2 / 3 : ℝ)) γ :=
    fun γ hγ => Real.rpow_pos_of_pos hγ.1 _
  refine ⟨fun a ha => ?_, fun A hA => ?_⟩
  · refine (Scalar.limitLaw_Iic_le (M := fun γ ω => maxDev d (η (ξγ γ) ω)) (σ := fun γ => γ ^ (2 / 3 : ℝ))
      hlim hγ₃ hmeas hσ (C := C₁) (κ := (d : ℝ) - 1)
      (fun γ hγ b hb => H1' P h hh η hη γ ⟨hγ.1, hγ.2.trans_le (min_le_left _ _)⟩ b hb)
      a ha).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha.1.le _)
  · have hg : ContinuousWithinAt (fun A : ℝ => 1 / 4 * Real.exp (-C₂ * A ^ 3)) (Ioi A) A :=
      (by fun_prop : Continuous fun A : ℝ => 1 / 4 * Real.exp (-C₂ * A ^ 3)).continuousWithinAt
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (Scalar.le_limitLaw_Ioi (M := fun γ ω => maxDev d (η (ξγ γ) ω)) (σ := fun γ => γ ^ (2 / 3 : ℝ))
        hlim hγ₃ hmeas hσ hg (fun A' hA' => H2 ξ₀ hξ₀ D hD ξγ hξγ P h hh η hη A' (by linarith)))
    have hA3 : 0 ≤ A ^ 3 := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right (max C₁ 1) C₂) hA3]

/-- **Selection of the exponent 2/3, `s > 2/3`** (γ-parameterization), from the γ form of (1.7).
Statement of the frozen anchor `SmallParameterAllDim.STG.exponent_selection_gt` after the hypothesis. -/
theorem exponent_selection_gt (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d →
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ ξγ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < ξγ γ ∧ distExp d (ξγ γ) = (d : ℝ) / γ + γ / 2) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
      ∀ s : ℝ, 2 / 3 < s → ∀ K : ℝ,
        Tendsto (fun γ : ℝ => P {ω | maxDev d (η (ξγ γ) ω) / γ ^ s ≤ K}) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro d hd ξ₀ hξ₀ D hD ξγ hξγ Ω _ P _ h hh η hη s hs K
  obtain ⟨C, H⟩ := small_height_gamma hMob d hd
  obtain ⟨γ₁, hγ₁, H1⟩ := H ξ₀ hξ₀ D hD ξγ hξγ
  refine Scalar.tendsto_measure_div_rpow_le (M := fun γ ω => maxDev d (η (ξγ γ) ω)) (C := C)
    (κ := (d : ℝ) - 1) (t := 2 / 3) (Lower.kappa_pos hd) ?_ hs K
  filter_upwards [Ioo_mem_nhdsGT hγ₁] with γ hγ a ha
  exact H1 P h hh η hη γ hγ a ha

/-! ## Theorem C: (1.14) -/

/-- **(1.14)** and the tail lower bound of every subsequential path limit: Portmanteau on `C([0,1], ℝ^d)` with the sup
norm, using `M ≤ ξ^{2/3} ‖X_ξ‖_∞` (so `{‖X_ξ‖ ≤ b} ⊆ {M ≤ b ξ^{2/3}}` and `{A ξ^{2/3} < M} ⊆ {A < ‖X_ξ‖}`), (9.1) for
every `b > 0` and (1.9) lower.
Statement of the frozen anchor `SmallParameterAllDim.STG.path_limit_laws_lower` after the hypothesis. -/
theorem path_limit_laws_lower (hMob : MobCovHighStmt) :
    ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (ξ₀ : ℝ), 0 < ξ₀ → ∀ D : ℝ → DistRd d → ContMetric d,
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, IsStrongExpMetric d ξ (distExp d ξ) (D ξ)) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P →
    ∀ η : ℝ → Ω → C(unitInterval, Rd d),
      (∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ ω ∂P, IsConstSpeedGeod (D ξ (h ω)) 0 (e₁ d) (η ξ ω)) →
    ∀ μ : Measure C(unitInterval, Rd d), IsProbabilityMeasure μ →
      IsSubseqLawLimit P (fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)) μ →
      (∀ a ∈ Ioc (0 : ℝ) 1, μ {x | ‖x‖ ≤ a} ≤ ENNReal.ofReal (C * a ^ ((d : ℝ) - 1))) ∧
      ∀ A : ℝ, 1 ≤ A → ENNReal.ofReal (1 / 4 * Real.exp (-C * A ^ 3)) ≤ μ {x | A < ‖x‖} := by
  intro d hd
  obtain ⟨C₁, -, ξs, hξs, H1⟩ := Lower.smallBall_rescaled hMob hd
  obtain ⟨C₂, hC₂, H2⟩ := upper_tail_liminf hMob d hd
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₂ (le_max_right _ _), ?_⟩
  intro ξ₀ hξ₀ D hD Ω _ P _ h hh η hη μ hμ hlim
  obtain ⟨ξ₂, hξ₂, HU⟩ := geodesic_ae_unique d hd ξ₀ hξ₀ D hD
  have hξ₃ : 0 < min ξ₀ (min ξs ξ₂) := lt_min hξ₀ (lt_min hξs hξ₂)
  have hw : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ (min ξs ξ₂)),
      ξ ∈ Ioo (0 : ℝ) ξ₀ ∧ ξ ∈ Ioo (0 : ℝ) ξs ∧ ξ ∈ Ioo (0 : ℝ) ξ₂ := fun ξ hξ =>
    ⟨⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩,
      ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
      ⟨hξ.1, hξ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  set Y : ℝ → Ω → C(unitInterval, Rd d) := fun ξ ω => rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω) with hYdef
  have hmeas : ∀ ξ ∈ Ioo (0 : ℝ) (min ξ₀ (min ξs ξ₂)), AEMeasurable (Y ξ) P := fun ξ hξ =>
    (TheoremC.continuous_rescaledPath _).measurable.comp_aemeasurable
      ((HU P h hh).2.2 η ξ (hw ξ hξ).2.2 (hη ξ (hw ξ hξ).1))
  refine ⟨fun a ha => ?_, fun A hA => ?_⟩
  · have hφ : ContinuousWithinAt (fun b : ℝ => max C₁ C₂ * b ^ ((d : ℝ) - 1)) (Ioi a) a :=
      ((Real.continuousAt_rpow_const a _ (Or.inl ha.1.ne')).const_mul _).continuousWithinAt
    refine Scalar.measure_le_le_of_limsup (Y := Y) (F := fun x => ‖x‖) hlim hξ₃ hmeas continuous_norm hφ ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
    have hb0 : 0 < b := ha.1.trans hb
    refine limsup_le_of_le (h := ?_)
    filter_upwards [Ioo_mem_nhdsGT hξ₃] with ξ hξ
    have hs : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ.1 _
    refine (measure_mono fun ω hω => ?_).trans
      ((H1 ξ (hw ξ hξ).2.1 (D ξ) (hD ξ (hw ξ hξ).1) P h hh (η ξ) (hη ξ (hw ξ hξ).1) b hb0).trans
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb0.le _))))
    have hω' : ‖rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)‖ ≤ b := hω
    show maxDev d (η ξ ω) ≤ b * ξ ^ (2 / 3 : ℝ)
    calc maxDev d (η ξ ω) ≤ ξ ^ (2 / 3 : ℝ) * ‖rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)‖ :=
          Lower.maxDev_le_mul_norm hs _
      _ ≤ ξ ^ (2 / 3 : ℝ) * b := mul_le_mul_of_nonneg_left hω' hs.le
      _ = b * ξ ^ (2 / 3 : ℝ) := mul_comm _ _
  · have hg : ContinuousWithinAt (fun A : ℝ => 1 / 4 * Real.exp (-max C₁ C₂ * A ^ 3)) (Ioi A) A :=
      (by fun_prop : Continuous fun A : ℝ => 1 / 4 * Real.exp (-max C₁ C₂ * A ^ 3)).continuousWithinAt
    refine Scalar.le_measure_lt_of_liminf (Y := Y) (F := fun x => ‖x‖) hlim hξ₃ hmeas continuous_norm hg ?_
    filter_upwards [self_mem_nhdsWithin] with A' (hA' : A < A')
    have hA3 : 0 ≤ A' ^ 3 := pow_nonneg (by linarith) 3
    calc ENNReal.ofReal (1 / 4 * Real.exp (-max C₁ C₂ * A' ^ 3))
        ≤ ENNReal.ofReal (1 / 4 * Real.exp (-C₂ * A' ^ 3)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
          nlinarith [mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hA3]
      _ ≤ liminf (fun ξ : ℝ => P {ω | A' * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω)}) (𝓝[>] (0 : ℝ)) :=
          H2 ξ₀ hξ₀ D hD P h hh η hη A' (by linarith)
      _ ≤ liminf (fun ξ : ℝ => P {ω | A' < ‖Y ξ ω‖}) (𝓝[>] (0 : ℝ)) := by
          refine liminf_le_liminf ?_
          filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
          refine measure_mono fun ω hω => ?_
          have hs : 0 < ξ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hξ _
          have hω' : A' * ξ ^ (2 / 3 : ℝ) < maxDev d (η ξ ω) := hω
          have hle := Lower.maxDev_le_mul_norm hs (η ξ ω)
          show A' < ‖rescaledPath d (ξ ^ (2 / 3 : ℝ)) (η ξ ω)‖
          by_contra hcon
          replace hcon := not_lt.1 hcon
          nlinarith [mul_le_mul_of_nonneg_left hcon hs.le]

end SmallParameterAllDim.G.Assembly
