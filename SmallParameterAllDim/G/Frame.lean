import HigherDimLQGContinuity.Frame.Exists

/-!
# G: the Cameron–Martin pairing frame for every `d ≥ 2` (packet PG-FR of PLAN-G)

`HigherDimLQGContinuity.exists_pairingFrame` is stated for `3 ≤ d`, but its proof uses that hypothesis only through
`omega` (to get `NeZero d`, `2 ≤ d`, `1 ≤ d`); every ingredient (`normLGFLaw_spec`, `exists_frameInv`,
`map_frameCoord_normLGFLaw`, `ae_mem_frameGood`, `normLGFLaw_frameGood`, `addFun_frameE_mem_frameGood`, `frame_bessel`)
is proved for `2 ≤ d` (or `1 ≤ d`). This file repeats that proof verbatim with `2 ≤ d`, reusing the public helper
`HigherDimLQGContinuity.frame_isNormalizedLGF_of_map_eq`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd)

/-- **A pairing frame exists in every dimension `d ≥ 2`** (G (2.5)–(2.6) setting; the `2 ≤ d` version of
`HigherDimLQGContinuity.exists_pairingFrame`): a coordinate realization of the normalized LGF on `(ℝ^ℕ, stdP)` whose
finitely supported coordinate shifts are shifts by the bounded continuous frame vectors `e_j`, with Bessel's inequality
for compactly supported Hölder-regular probability measures. -/
theorem exists_pairingFrame_two_le {d : ℕ} (hd : 2 ≤ d) : Nonempty (PairingFrame d) := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hspec := normLGFLaw_spec d hd
  have := hspec.1
  obtain ⟨hGm, T₀, hT₀m, hT₀⟩ := exists_frameInv (d := d) hd1
  set good : Set GaussianLQG.Coord := frameProj d ⁻¹' (frameCoord d '' frameGood d) with hgood_def
  set T : GaussianLQG.Coord → DistRd d := fun ω => T₀ (frameProj d ω) with hT_def
  have hTm : Measurable T := hT₀m.comp measurable_frameProj
  -- the law of `T`
  have hlaw : GaussianLQG.stdP.map T = (normLGFLaw d).map id := by
    rw [show T = T₀ ∘ frameProj d from rfl, ← Measure.map_map hT₀m measurable_frameProj,
      ← map_frameCoord_normLGFLaw hd, Measure.map_map hT₀m measurable_frameCoord]
    refine Measure.map_congr ?_
    filter_upwards [ae_mem_frameGood hd] with g hg
    exact hT₀ g hg
  -- the good set
  have hgood_meas : MeasurableSet good := measurable_frameProj hGm
  have hgood : GaussianLQG.stdP good = 1 := by
    have e1 : GaussianLQG.stdP good =
        (GaussianLQG.stdP.map (frameProj d)) (frameCoord d '' frameGood d) :=
      (Measure.map_apply measurable_frameProj hGm).symm
    rw [e1, ← map_frameCoord_normLGFLaw hd, Measure.map_apply measurable_frameCoord hGm]
    refine le_antisymm prob_le_one ?_
    rw [← normLGFLaw_frameGood hd]
    exact measure_mono (subset_preimage_image _ _)
  -- frame shifts
  have hshift : ∀ ω ∈ good, ∀ v : ℕ →₀ ℝ, GaussianLQG.shiftBy ω v ∈ good ∧
      T (GaussianLQG.shiftBy ω v) = addFun (T ω) (frameFunRd (frameE d) v) := by
    intro ω hω v
    obtain ⟨g, hg, hgω⟩ := hω
    have hTω : T ω = g := by
      show T₀ (frameProj d ω) = g
      rw [← hgω, hT₀ g hg]
    have hg' := addFun_frameE_mem_frameGood hg v
    have hc : frameCoord d (addFun g (frameFunRd (frameE d) v)) =
        frameProj d (GaussianLQG.shiftBy ω v) := by
      rw [frameCoord_addFun_frameE, hgω, GaussianLQG.shiftBy, frameProj_add]
    refine ⟨⟨_, hg', hc⟩, ?_⟩
    show T₀ (frameProj d (GaussianLQG.shiftBy ω v)) = _
    rw [← hc, hT₀ _ hg', hTω]
  exact ⟨{ e := frameE d
           bdd := fun j => exists_abs_framePot_le (frameGS d j) (integral_frameGS j)
           T := T
           measurable_T := hTm
           normalized := frame_isNormalizedLGF_of_map_eq hTm hspec.2.1 hlaw
           good := good
           measurableSet_good := hgood_meas
           ae_good := (prob_compl_eq_zero_iff hgood_meas).2 hgood
           shift_mem := fun ω hω v => (hshift ω hω v).1
           shift := fun ω hω v => (hshift ω hω v).2
           Cb := frameCb d
           one_le_Cb := one_le_frameCb d
           bessel := fun ν _ S B σ hS hB hσ _ hsupp hball n =>
             frame_bessel hd ν hS hB hσ hsupp hball n }⟩

end SmallParameterAllDim.G
