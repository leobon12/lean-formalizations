import HigherDimLFPP.Frozen.Rd
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UnitInterval

/-!
# G: compact modulus sets of paths in `ℝ^d` (packet G2-P8d of PLAN-G)

Port of `SmallGammaGeodesics.modulusSet` / `SmallGammaGeodesics.isCompact_modulusSet`
(`small_gamma_geodesics/SmallGammaGeodesics/Tight/Modulus.lean:45,49`) from `C(unitInterval, ℂ)` to
`C(unitInterval, Rd d)`, used by the Arzelà–Ascoli step of Theorem C's tightness (G §8.2, p. 26).

The planar proof uses only that the target is a proper normed space (closed balls are compact), so we prove it once
for any proper real normed space `E` (`isCompact_modulusSetE`) and specialize to `Rd d = EuclideanSpace ℝ (Fin d)`
(`isCompact_modulusSetRd`). Deterministic; Mathlib only (`ArzelaAscoli.isCompact_of_equicontinuous`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Set

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd)

/-- Paths `f ∈ C([0,1], E)` vanishing at `0` with modulus of continuity `w`: `‖f s - f t‖ ≤ w |s - t|`. -/
def modulusSetE (E : Type*) [NormedAddCommGroup E] (w : ℝ → ℝ) : Set C(unitInterval, E) :=
  {f | f 0 = 0 ∧ ∀ s t : unitInterval, ‖f s - f t‖ ≤ w |(s : ℝ) - t|}

/-- **Arzelà–Ascoli for a fixed modulus, any proper normed target**: if `w(r) → 0` as `r → 0⁺`, the modulus set is
compact in `C([0,1], E)` (compact-open = uniform topology). Verbatim port of
`SmallGammaGeodesics.isCompact_modulusSet` with `ℂ` replaced by `E`. -/
theorem isCompact_modulusSetE (E : Type*) [NormedAddCommGroup E] [ProperSpace E] (w : ℝ → ℝ)
    (hw : Tendsto w (𝓝[≥] 0) (𝓝 0)) : IsCompact (modulusSetE E w) := by
  set T : Set (unitInterval → E) :=
    {f | f 0 = 0 ∧ ∀ s t : unitInterval, ‖f s - f t‖ ≤ w |(s : ℝ) - t|} with hT
  -- a uniform `δ` for each `ε`
  have hδ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 ≤ r → r < δ → w r < ε := by
    intro ε hε
    have h1 : ∀ᶠ r in 𝓝[≥] (0 : ℝ), w r < ε := hw.eventually (gt_mem_nhds hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ0, hδ⟩ := h1
    refine ⟨δ, hδ0, fun r hr0 hrδ => hδ ?_ hr0⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
  -- every element of `T` is continuous
  have hcont : ∀ f ∈ T, Continuous f := by
    intro f hf
    rw [Metric.continuous_iff]
    intro b ε hε
    obtain ⟨δ, hδ0, hδw⟩ := hδ ε hε
    refine ⟨δ, hδ0, fun a ha => ?_⟩
    rw [dist_eq_norm]
    refine (hf.2 a b).trans_lt (hδw _ (abs_nonneg _) ?_)
    rwa [Subtype.dist_eq, Real.dist_eq] at ha
  have himg : ContinuousMap.toFun '' modulusSetE E w = T := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hcont f hf⟩, hf, rfl⟩
  -- `T` is closed and contained in a product of closed balls
  have hTc : IsClosed T := by
    have h1 : IsClosed {f : unitInterval → E | f 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h2 : IsClosed {f : unitInterval → E |
        ∀ s t : unitInterval, ‖f s - f t‖ ≤ w |(s : ℝ) - t|} := by
      have e : {f : unitInterval → E | ∀ s t : unitInterval, ‖f s - f t‖ ≤ w |(s : ℝ) - t|} =
          ⋂ s : unitInterval, ⋂ t : unitInterval, {f | ‖f s - f t‖ ≤ w |(s : ℝ) - t|} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [e]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((continuous_apply s).sub (continuous_apply t)).norm continuous_const
    exact h1.inter h2
  have hsub : T ⊆ Set.pi univ fun t : unitInterval => Metric.closedBall (0 : E) (w |(t : ℝ) - 0|) := by
    intro f hf t _
    have h := hf.2 t 0
    rw [hf.1, sub_zero] at h
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  have hTk : IsCompact T :=
    (isCompact_univ_pi fun t => isCompact_closedBall (0 : E) _).of_isClosed_subset hTc hsub
  refine ArzelaAscoli.isCompact_of_equicontinuous (modulusSetE E w) (himg ▸ hTk) ?_
  intro p
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨δ, hδ0, hδw⟩ := hδ ε hε
  filter_upwards [Metric.ball_mem_nhds p hδ0] with q hq
  intro f
  rw [dist_eq_norm]
  refine (f.2.2 p q).trans_lt (hδw _ (abs_nonneg _) ?_)
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hq
  rwa [abs_sub_comm]

/-- Paths `f ∈ C([0,1], ℝ^d)` with `f 0 = 0` and modulus of continuity `w`. -/
abbrev modulusSetRd (d : ℕ) (w : ℝ → ℝ) : Set C(unitInterval, Rd d) := modulusSetE (Rd d) w

/-- Membership in `modulusSetRd`, unfolded. -/
theorem mem_modulusSetRd {d : ℕ} {w : ℝ → ℝ} {f : C(unitInterval, Rd d)} :
    f ∈ modulusSetRd d w ↔ f 0 = 0 ∧ ∀ s t : unitInterval, ‖f s - f t‖ ≤ w |(s : ℝ) - t| :=
  Iff.rfl

/-- **G2-P8d. Arzelà–Ascoli for a fixed modulus in `C([0,1], ℝ^d)`**: if `w(r) → 0` as `r → 0⁺`, then the set of
paths vanishing at `0` with modulus `w` is compact (the `Rd d` port of `SmallGammaGeodesics.isCompact_modulusSet`). -/
theorem isCompact_modulusSetRd (d : ℕ) (w : ℝ → ℝ) (hw : Tendsto w (𝓝[≥] 0) (𝓝 0)) :
    IsCompact (modulusSetRd d w) :=
  isCompact_modulusSetE (Rd d) w hw

end SmallParameterAllDim.G
