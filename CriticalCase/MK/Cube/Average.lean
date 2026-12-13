import CriticalCase.MK.Cube.Interfaces

/-! # CUBE0 (δ = 0): shrinking descendants for a.e. root position ((13.1), translated roots)

`ae_ae_tendsto_diam_desc_crit`: from the critical shrinking interface `ShrinkAt` (KTH-2's headline form), a.s., for
a.e. root corner `z`, the level-`n` `m`-adic descendants of `cube z L` have internal diameters `→ 0`. This is
`MinkowskiContent.Cube.ae_ae_tendsto_diam_desc` with its subcritical input (`Boundary.ae_tendsto_iSup_diamIn_desc`,
which needs `IsParam`, i.e. `δ > 0`) replaced by `hShr`; the measurable version
`Coarse.exists_measurable_diamIn_addFun` and the `Measure.ae_ae_comm` swap are reused unchanged.

Combined with the deterministic `MinkowskiContent.Cube.hasSum_chiBar_desc` this is the a.e. telescope (13.1)
(graph nodes `eq13.1`, `eq13.1#ae-translated-roots`), consumed in `Limit.lean` through
`MinkowskiContent.Cube.integral_vbar_eq_tsum`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ} [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(13.1), translated roots at δ = 0**: a.s., for a.e. `z`, the level-`n` descendants of `cube z L` have internal
diameters `→ 0` (from `ShrinkAt` plus Tonelli). -/
theorem ae_ae_tendsto_diam_desc_crit (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (hShr : ShrinkAt P W D) {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Rd d)), Tendsto (fun n => ⨆ κ : descIdx d m n,
      diamIn (D (fieldX P W ω)) (tripleCube (descCorner (fun i => z i) L m n κ) (L / m ^ n))
        (cube (descCorner (fun i => z i) L m n κ) (L / m ^ n))) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  obtain ⟨F, hF, hFae⟩ := Coarse.exists_measurable_diamIn_addFun hD P (Field.isLGFPlusCont_fieldX hW)
    (Scale.isOpen_tripleCube (0 : Fin d → ℝ) 1) (Scale.cube_subset_tripleCube one_pos)
    (Scale.cube_nonempty zero_le_one)
  have hdiam : ∀ᵐ ω ∂P, ∀ (a : Fin d → ℝ) (s : ℝ), 0 < s →
      diamIn (D (fieldX P W ω)) (tripleCube a s) (cube a s) = F ((ω, 0), WithLp.toLp 2 a, s) := by
    filter_upwards [hFae] with ω hω a s hs
    have h := hω 0 (WithLp.toLp 2 a) s hs.ne'
    rwa [addFun_zero, Cube.image_affine_unit_tripleCube hs, Cube.image_affine_unit_cube hs] at h
  let Mn : ℕ → Ω × Rd d → ℝ≥0∞ := fun n p => ⨆ κ : descIdx d m n,
    F ((p.1, 0), WithLp.toLp 2 (descCorner (fun i => p.2 i) L m n κ), L / m ^ n)
  have hc : Measurable fun z : Rd d => (fun i => z i : Fin d → ℝ) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  have hMn : ∀ n, Measurable (Mn n) := fun n => Measurable.iSup fun κ => by
    have h1 : Measurable fun p : Ω × Rd d => (WithLp.toLp 2 (descCorner (fun i => p.2 i) L m n (κ : Fin d → ℕ)) :
        Rd d) := (WithLp.measurable_toLp 2 _).comp ((Cube.measurable_descCorner L m n (κ : Fin d → ℕ)).comp
          (hc.comp measurable_snd))
    exact hF.comp ((measurable_fst.prodMk measurable_const).prodMk (h1.prodMk measurable_const))
  have hS : MeasurableSet {p : Ω × Rd d | Tendsto (fun n => Mn n p) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) hMn
  have hz : ∀ z : Rd d, ∀ᵐ ω ∂P, Tendsto (fun n => Mn n (ω, z)) atTop (𝓝 0) := fun z => by
    filter_upwards [hdiam, hShr (fun i => z i) L hL hL1 m hm] with ω hω ht
    refine ht.congr fun n => ?_
    simp only [Mn]
    exact iSup_congr fun κ => hω _ _ (by positivity)
  have h2 := (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure (Rd d)))
    (p := fun ω z => Tendsto (fun n => Mn n (ω, z)) atTop (𝓝 0)) hS).2
    (Eventually.of_forall hz)
  filter_upwards [h2, hdiam] with ω hω hω'
  filter_upwards [hω] with z hz
  refine hz.congr fun n => ?_
  simp only [Mn]
  exact iSup_congr fun κ => (hω' _ _ (by positivity)).symm

/-- **(13.1) at δ = 0, one fixed cube** (`eq13.1`): for a fixed corner `a` and side `0 < s ≤ 1`, a.s., for every
`ε > 0`, the telescope `Σ_n Σ_{κ ∈ D_n} χ̄_ε(C_κ) = V̄_ε(cube a s)` holds with finitely many nonzero terms
(`ShrinkAt` + the deterministic `Cube.hasSum_chiBar_desc`). -/
theorem ae_hasSum_chiBar_desc_crit (hShr : ShrinkAt P W D) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : Cube.IsRadDensity ρ vl vu)
    {m : ℕ} (hm : 2 ≤ m) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → HasSum (fun n => ∑ κ ∈ descIdx d m n,
      Cube.chiBar ρ m (D (fieldX P W ω)) (descCorner a s m n κ) (s / m ^ n) ε) (Cube.vbar ρ (D (fieldX P W ω)) a s ε) := by
  filter_upwards [hShr a s hs hs1 m hm] with ω h ε hε
  exact Cube.hasSum_chiBar_desc hρ (by omega) _ a hs hε h

/-- **(13.1) at δ = 0, a.e. translated root** (`eq13.1#ae-translated-roots`): a.s., for a.e. `z`, for every `ε > 0`,
`Σ_n Σ_{κ ∈ D_n} χ̄_ε(C_κ) = V̄_ε(cube z L)` (finitely many nonzero terms). -/
theorem ae_ae_hasSum_chiBar_desc_crit (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (hShr : ShrinkAt P W D) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : Cube.IsRadDensity ρ vl vu) {m : ℕ} (hm : 2 ≤ m)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Rd d)), ∀ ε : ℝ, 0 < ε → HasSum (fun n => ∑ κ ∈ descIdx d m n,
      Cube.chiBar ρ m (D (fieldX P W ω)) (descCorner (fun i => z i) L m n κ) (L / m ^ n) ε)
        (Cube.vbar ρ (D (fieldX P W ω)) (fun i => z i) L ε) := by
  filter_upwards [ae_ae_tendsto_diam_desc_crit hD hW hShr hm hL hL1] with ω hω
  filter_upwards [hω] with z hz ε hε
  exact Cube.hasSum_chiBar_desc hρ (by omega) _ _ hL hε hz

end CriticalCase.MK.Crit
