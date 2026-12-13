import SmallParameterAllDim.G.Unif.Input
import SmallParameterAllDim.R2.Continuum.Fatou
import SmallParameterAllDim.R2.Continuum.InvCross
import HigherDimLQGMetric.Frozen.SubcriticalNonempty
import HigherDimLQGMetric.Metric.Internal

/-!
# The unit-scale input of G §3 in `d = 2` (packet PG-IN2 of `planning/PLAN-G.md`)

`unitScaleInput_two : ∃ ξ₁ β, UnitScaleInput 2 ξ₁ β`, with `β = 1/2`. Sources (all proved, route R2's RB-FAT2,
namespace `SmallParameterAllDim.R2.Continuum`):

* `sub`, from `HigherDimLQGMetric.subcritical_nonempty` (as in PG-IN3);
* `logInt`, first conjunct of `fatou_two (1/2) 1` (`R2/Continuum/Fatou.lean`);
* `holder`, from the envelope of `fatou_two (1/2) p` at radius `R = 4`, through the deterministic
  `holderConstRd_le_of_internalDiam` below (a chain of 16 equal steps along the segment `[x, y] ⊆ B̄₄`, each step of
  length `|x − y|/16` inside a ball of radius `|x − y|/8 ≤ 1`); the window is `fatou_two`'s `ξ₀(1/2, p)`;
* `cross`, `invCross_two q` (`R2/Continuum/InvCross.lean`), whose window `ξ_q` depends only on the order.

Both RB-FAT2 outputs already quantify over every strong `D` at `ξ`, so no uniqueness step
(`R2.Inputs.rho_ae_eq_of_strong_all`) is needed here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

/-- Deterministic: an internal-diameter envelope `diam(B(z,s); B(z,2s)) ≤ H s^σ` for `z ∈ B̄₄`, `s ∈ (0, 1]` bounds the
`σ`-Hölder constant of `ρ` on `B̄₄` by `16 H`. -/
theorem holderConstRd_le_of_internalDiam {d : ℕ} (ρ : ContMetric d) {H σ : ℝ} (hH : 0 ≤ H) (hσ : 0 ≤ σ)
    (h : ∀ z ∈ closedBall (0 : Rd d) 4, ∀ s ∈ Ioc (0 : ℝ) 1,
      internalDiamRd ρ (ball z s) (ball z (2 * s)) ≤ ENNReal.ofReal (H * s ^ σ)) :
    holderConstRd ρ.1 (closedBall 0 4) σ ≤ ENNReal.ofReal (16 * H) := by
  unfold holderConstRd
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
  set t : ℝ := ‖x - y‖ with ht_def
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ht8 : t ≤ 8 := by
    have h1 : ‖x‖ ≤ 4 := by simpa using hx
    have h2 : ‖y‖ ≤ 4 := by simpa using hy
    calc t ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ 8 := by linarith
  have htσ : 0 < t ^ σ := Real.rpow_pos_of_pos ht σ
  -- the chain points
  set p : ℕ → Rd d := fun k => x + ((k : ℝ) / 16) • (y - x) with hp_def
  have hpmem : ∀ k : ℕ, k ≤ 16 → p k ∈ closedBall (0 : Rd d) 4 := by
    intro k hk
    refine (convex_closedBall (0 : Rd d) 4).add_smul_sub_mem hx hy ⟨by positivity, ?_⟩
    rw [div_le_one (by norm_num)]
    exact_mod_cast hk
  have hstep : ∀ k : ℕ, p (k + 1) - p k = (1 / 16 : ℝ) • (y - x) := by
    intro k
    simp only [hp_def]
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    push_cast
    ring
  have hpiece : ∀ k : ℕ, k ≤ 16 → ρ.1 (p k, p (k + 1)) ≤ H * t ^ σ := by
    intro k hk
    have hs : t / 8 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    have hdist : ‖p (k + 1) - p k‖ = t / 16 := by
      rw [hstep, norm_smul, norm_sub_rev]
      simp [ht_def]
      ring
    have hin1 : p k ∈ ball (p k) (t / 8) := mem_ball_self (by positivity)
    have hin2 : p (k + 1) ∈ ball (p k) (t / 8) := by
      rw [mem_ball, dist_eq_norm, hdist]
      linarith
    have hle : ENNReal.ofReal (ρ.1 (p k, p (k + 1))) ≤ ENNReal.ofReal (H * (t / 8) ^ σ) := by
      calc ENNReal.ofReal (ρ.1 (p k, p (k + 1)))
          ≤ ρ.internal (ball (p k) (2 * (t / 8))) (p k) (p (k + 1)) := ρ.ofReal_le_internal _ _ _
        _ ≤ internalDiamRd ρ (ball (p k) (t / 8)) (ball (p k) (2 * (t / 8))) :=
            le_iSup₂_of_le (p k) hin1 (le_iSup₂_of_le (p (k + 1)) hin2 le_rfl)
        _ ≤ _ := h (p k) (hpmem k hk) (t / 8) hs
    have hle' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
    calc ρ.1 (p k, p (k + 1)) ≤ H * (t / 8) ^ σ := hle'
      _ ≤ H * t ^ σ := by
        apply mul_le_mul_of_nonneg_left _ hH
        exact Real.rpow_le_rpow (by positivity) (by linarith) hσ
  have hchain : ∀ n : ℕ, n ≤ 16 → ρ.1 (x, p n) ≤ n * (H * t ^ σ) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [hp_def, ρ.2.self_eq_zero]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hpiece n (by omega)
      calc ρ.1 (x, p (n + 1)) ≤ ρ.1 (x, p n) + ρ.1 (p n, p (n + 1)) := ρ.2.triangle _ _ _
        _ ≤ n * (H * t ^ σ) + H * t ^ σ := add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℝ) * (H * t ^ σ) := by push_cast; ring
  have hp16 : p 16 = y := by simp [hp_def]
  have hxy' : ρ.1 (x, y) ≤ 16 * H * t ^ σ := by
    have := hchain 16 le_rfl
    rw [hp16] at this
    calc ρ.1 (x, y) ≤ ((16 : ℕ) : ℝ) * (H * t ^ σ) := this
      _ = 16 * H * t ^ σ := by push_cast; ring
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ htσ]
  exact hxy'

/-- **PG-IN2**: the unit-scale input of G §3 holds in dimension `d = 2`, with Hölder exponent `β = 1/2`. -/
theorem unitScaleInput_two : ∃ ξ₁ β : ℝ, UnitScaleInput 2 ξ₁ β := by
  obtain ⟨ξ₀, hξ₀, hsub⟩ := subcritical_nonempty 2 le_rfl
  obtain ⟨ξF, hξF, CF, AF, hF⟩ := R2.Continuum.fatou_two (1 / 2) 1 (by norm_num) (by norm_num) one_pos
  set ξ₁ : ℝ := min (ξ₀ / 2) ξF with hξ₁_def
  have hξ₁ : 0 < ξ₁ := lt_min (half_pos hξ₀) hξF
  refine ⟨ξ₁, 1 / 2, ⟨hξ₁, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩⟩
  · -- subcriticality
    intro ξ hξ
    exact ⟨hξ.1, hsub ξ ⟨hξ.1, (hξ.2.trans (min_le_left _ _)).trans_lt (half_lt_self hξ₀)⟩⟩
  · -- log-integrability
    intro ξ hξ D hD
    exact (hF ξ ⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩ D hD).1
  · -- Hölder moments on `B̄₄`, exponent `1/2`
    intro p hp
    have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
    obtain ⟨ξp, hξp, C, A, hC⟩ := R2.Continuum.fatou_two (1 / 2) p (by norm_num) (by norm_num) hp0
    refine ⟨ξp, 16 ^ p * (C * (1 + 4) ^ A), hξp, fun ξ hξ D hD => ?_⟩
    obtain ⟨H, -, hH1, hmom, hae⟩ :=
      (hC ξ ⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩ D hD).2 4 (by norm_num)
    have hbound : ∀ᵐ g ∂(normLGFLaw 2),
        holderConstRd (rho D g).1 (closedBall 0 4) (1 / 2) ^ p ≤
          ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) := by
      filter_upwards [hae] with g hg
      have hH0 : 0 ≤ H g := zero_le_one.trans (hH1 g)
      have hhol := holderConstRd_le_of_internalDiam (rho D g) hH0 (by norm_num : (0 : ℝ) ≤ 1 / 2) hg
      calc holderConstRd (rho D g).1 (closedBall 0 4) (1 / 2) ^ p
          ≤ ENNReal.ofReal (16 * H g) ^ p := ENNReal.rpow_le_rpow hhol hp0.le
        _ = ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
            Real.mul_rpow (by norm_num) hH0, ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ g, holderConstRd (rho D g).1 (closedBall 0 4) (1 / 2) ^ p ∂(normLGFLaw 2)
        ≤ ∫⁻ g, ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (H g ^ p) ∂(normLGFLaw 2) :=
          lintegral_mono_ae hbound
      _ = ENNReal.ofReal (16 ^ p) * ∫⁻ g, ENNReal.ofReal (H g ^ p) ∂(normLGFLaw 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (16 ^ p) * ENNReal.ofReal (C * (1 + 4) ^ A) := by gcongr
      _ = ENNReal.ofReal (16 ^ p * (C * (1 + 4) ^ A)) := (ENNReal.ofReal_mul (by positivity)).symm
  · -- inverse crossing moments
    intro z r₁ r₂ q hr₁ hr₁₂ hq
    obtain ⟨ξq, hξq, hc⟩ := R2.Continuum.invCross_two q hq
    obtain ⟨K, hK⟩ := hc z r₁ r₂ hr₁ hr₁₂
    exact ⟨ξq, K, hξq, fun ξ hξ D hD => hK ξ ⟨hξ.1, hξ.2.trans (min_le_right _ _)⟩ D hD⟩

end SmallParameterAllDim.G
