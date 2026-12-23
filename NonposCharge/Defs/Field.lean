import PositiveQMetric.S01.SourceField
import PositiveQMetric.Field.CoarseSmooth
import HigherDimLQGMetric.Frozen.AddFun

/-!
# The field and its sharp cutoffs (Definition 1.1, `def:field`)

Everything here is taken from `PositiveQMetric`; only the record `Setup`, which puts the pieces of Definition 1.1 on one
probability space, is new. Dictionary:

| text | Lean |
|---|---|
| `ℝ^d`, `\|·\|` | `Space d` (`EuclideanSpace ℝ (Fin d)`), `‖·‖` |
| kernel `K` | `NoiseKernel d`: smooth, nonnegative, radial, compactly supported, `∫ K² = 1` |
| `C_r(z)`, `C°_r(z)`, `∂C_r(z)` | `cbox z r`, `obox z r`, `lsph z r = cbox z r \ obox z r` |
| white noise `W` on `ℝ^d × (0,∞)` | `W : WhiteNoiseIndex d → Ω → ℝ`, `IsWhiteNoise P W` (isonormal process on `L²(ℝ × ℝ^d)`, the scale is the first coordinate; all integrands below vanish for scales `u ≤ 0`) |
| `H_{s,t}(x)`, (1.1) | `S.H s t x ω`, a continuous version of `W(1_{(2^{-t},2^{-s})}(u) u^{-(d+1)/2} K((x-y)/u))` |
| `H_{0,∞}` | `S.Hfine`, a random distribution with `⟨H_{0,∞}, φ⟩ = W(1_{(0,1)}(u) u^{-(d+1)/2} ∫ φ(x) K((x-y)/u) dx)` |
| `g` | `S.g`, a continuous version, almost surely smooth (`Setup.ae_contDiff_g`) |
| `σ`, `f(σ)` | `sphereAvg f 1 0`; it is a limit of mollified averages, which exists almost surely (`Setup.ae_sphereLimit`) |
| `G`, `h`, `h_t`, (1.2) | `S.G`, `S.h`, `S.ht t` |
| `h_r(z)` | `sphereAvg (S.h ω) r z` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open scoped NNReal

namespace NonposCharge

/-- **Definition 1.1** (`def:field`): white noise on a probability space `(Ω, P)`, continuous versions of all sharp cutoff
fields `H_{s,t}`, the random distribution `H_{0,∞}` and the large-scale correction `g`.

`PositiveQMetric` has a separate predicate for each piece, all of them reused here, but no name for the whole collection;
its sharp fields `IsSharpVersion` are those with `s = 0` only, so `H_{s,t}` uses the predicate `IsBandVersion`
from which they are defined. The record contains no assertion that has to be proved in the text: `Setup.exists_setup`
shows that every white noise has one, and all fields are determined by `W` up to null sets. The text calls `g` smooth; only a
continuous version is required here, and it is almost surely the smooth one. -/
structure Setup {d : ℕ} [NeZero d] (K : NoiseKernel d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  /-- the white noise -/
  W : WhiteNoiseIndex d → Ω → ℝ
  /-- `H s t x ω = H_{s,t}(x)`; it is only used for `s ≤ t` -/
  H : ℝ → ℝ → Space d → Ω → ℝ
  /-- the random distribution `H_{0,∞}` -/
  Hfine : Ω → Distribution d
  /-- the large-scale correction -/
  g : Ω → C(Space d, ℝ)
  whiteNoise : IsWhiteNoise P W
  /-- (1.1), for `-∞ < s < t < ∞` -/
  band : ∀ s t : ℝ, s < t →
    HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) (H s t)
  /-- `H_{s,s} = 0` -/
  band_self : ∀ (s : ℝ) (x : Space d) (ω : Ω), H s s x ω = 0
  fine : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine
  coarse : IsCoarseVersion P W K (fun x ω => g ω x)

namespace Setup

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem isProbabilityMeasure (S : Setup K P) : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure

theorem measurable_g (S : Setup K P) : Measurable S.g :=
  ContinuousMap.measurable_iff_eval.2 S.coarse.measurable

theorem continuous_H (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (ω : Ω) : Continuous fun x => S.H s t x ω := by
  rcases hst.eq_or_lt with rfl | h
  · simpa only [S.band_self] using continuous_const
  · exact (S.band s t h).continuous ω

theorem measurable_H (S : Setup K P) {s t : ℝ} (hst : s ≤ t) (x : Space d) : Measurable (S.H s t x) := by
  rcases hst.eq_or_lt with rfl | h
  · have : S.H s s x = fun _ => 0 := funext (S.band_self s x)
    rw [this]; exact measurable_const
  · exact (S.band s t h).measurable x

/-- `H_t = H_{0,t}`, `t ≥ 0`, as a random continuous function. -/
def sharp (S : Setup K P) (t : ℝ≥0) (ω : Ω) : C(Space d, ℝ) :=
  ⟨fun x => S.H 0 t x ω, S.continuous_H t.2 ω⟩

theorem measurable_sharp (S : Setup K P) (t : ℝ≥0) : Measurable (S.sharp t) :=
  ContinuousMap.measurable_iff_eval.2 fun x => S.measurable_H t.2 x

/-- The number `(H_{0,∞} + g)(σ)` in (1.2). `sphereAvg` is defined with `limUnder`; this is harmless because the limit
exists almost surely, see `ae_sphereLimit`. -/
def sphereConst (S : Setup K P) (ω : Ω) : ℝ := sphereAvg (fineCoarseSum S.Hfine S.g ω) 1 0

/-- `G = g - (H_{0,∞} + g)(σ)` in (1.2). -/
def G (S : Setup K P) (ω : Ω) : C(Space d, ℝ) := S.g ω - ContinuousMap.const (Space d) (S.sphereConst ω)

/-- `h = H_{0,∞} + G` in (1.2), the whole-space log-correlated field with zero average over the unit sphere. -/
def h (S : Setup K P) (ω : Ω) : Distribution d := addFun (S.Hfine ω) (S.G ω)

/-- `h_t = H_t + G` in (1.2), a random continuous function. -/
def ht (S : Setup K P) (t : ℝ≥0) (ω : Ω) : C(Space d, ℝ) := S.sharp t ω + S.G ω

@[simp] theorem sharp_apply (S : Setup K P) (t : ℝ≥0) (ω : Ω) (x : Space d) : S.sharp t ω x = S.H 0 t x ω := rfl

@[simp] theorem G_apply (S : Setup K P) (ω : Ω) (x : Space d) : S.G ω x = S.g ω x - S.sphereConst ω := rfl

@[simp] theorem ht_apply (S : Setup K P) (t : ℝ≥0) (ω : Ω) (x : Space d) :
    S.ht t ω x = S.H 0 t x ω + (S.g ω x - S.sphereConst ω) := rfl

/-- `h` is the sphere-pinned field of `PositiveQMetric`. -/
theorem h_eq_spherePinnedField (S : Setup K P) : S.h = spherePinnedField S.Hfine S.g := by
  funext ω
  change S.Hfine ω + ofCont (S.g ω - ContinuousMap.const (Space d) (S.sphereConst ω)) =
    S.Hfine ω + ofCont (S.g ω) + ofCont (ContinuousMap.const (Space d) (-S.sphereConst ω))
  rw [add_assoc, ← ofCont_add]
  congr 2

/-- The pieces of a setup fit together: `H_{0,∞} + g` has the pairings of the unpinned field of `PositiveQMetric`. -/
theorem isPrePinned (S : Setup K P) : IsPrePinnedVersion P S.W K (fineCoarseSum S.Hfine S.g) := by
  obtain ⟨F, g, hF, _, hg, hp, _⟩ := exists_joint_fine_coarse S.whiteNoise K
  refine ⟨S.fine.measurable.add (Measurable.ofCont S.measurable_g), fun φ => ?_⟩
  filter_upwards [fineVersion_ae_eq S.fine hF, S.coarse.ae_eq_forall hg, hp.ae_pairing φ] with ω h1 h2 h3
  have h2' : S.g ω = g ω := ContinuousMap.ext h2
  simpa only [fineCoarseSum, h1, h2'] using h3

/-- `h` has the law of the whole-space field normalized on the unit sphere. -/
theorem isNormalizedLGF_h (S : Setup K P) (hd : 3 ≤ d) : IsNormalizedLGF S.h P := by
  rw [S.h_eq_spherePinnedField]
  exact (sv01_9_spherePinning ⟨d, hd⟩ S.whiteNoise S.isPrePinned).2.2.2.2.2

/-- The limit which defines `(H_{0,∞} + g)(σ)` exists almost surely, so `sphereConst` is not a default value. -/
theorem ae_sphereLimit (S : Setup K P) (hd : 3 ≤ d) :
    ∀ᵐ ω ∂P, Tendsto (sphereAvgSeq (fineCoarseSum S.Hfine S.g ω) 1 0) atTop (𝓝 (S.sphereConst ω)) :=
  (sv01_9_spherePinning ⟨d, hd⟩ S.whiteNoise S.isPrePinned).1

/-- `g` is almost surely smooth, as Definition 1.1 says; the record itself only asks for a continuous version. -/
theorem ae_contDiff_g (S : Setup K P) : ∀ᵐ ω ∂P, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.g ω) := by
  obtain ⟨g', hg', hs⟩ := exists_smooth_coarseVersion S.whiteNoise K
  filter_upwards [S.coarse.ae_eq_forall hg'] with ω hω
  have : (S.g ω : Space d → ℝ) = fun x => g' x ω := funext hω
  rw [this]; exact hs ω

/-- Every white noise carries a setup, for every kernel. -/
theorem exists_setup {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ S : Setup K P, S.W = W := by
  classical
  obtain ⟨F, g, hF, _, hg, _, _⟩ := exists_joint_fine_coarse hW K
  choose H₀ hH₀ using fun p : ℝ × ℝ => HigherDimLFPP.exists_isBandVersion K.2 hW
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-p.2)) ((2 : ℝ) ^ (-p.1))
  refine ⟨{ W := W
            H := fun s t x ω => if s = t then 0 else H₀ (s, t) x ω
            Hfine := F
            g := g
            whiteNoise := hW
            band := fun s t hst => ?_
            band_self := fun s x ω => ite_eq_left rfl
            fine := hF
            coarse := hg }, rfl⟩
  simpa only [ite_eq_right hst.ne] using hH₀ (s, t)

/-- There is a probability space with a setup, so statements about all setups are not empty. -/
theorem exists_probabilitySpace (hd : 1 ≤ d) (K : NoiseKernel d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), Nonempty (Setup K P) := by
  obtain ⟨Ω, hΩ, P, W, -, -, hW, -⟩ := (HigherDimLFPP.field_exists_impl d hd).2 K.1 K.2
  obtain ⟨S, -⟩ := exists_setup hW K
  exact ⟨Ω, hΩ, P, ⟨S⟩⟩

end Setup
end NonposCharge
