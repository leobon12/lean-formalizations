import MinkowskiContent.Field.Defs

/-!
# Pairings of the fine fields (F1) and the coarse field as a difference of coarse point fields (F2)

Source: [MC] §3, (3.2)–(3.3); blueprint `blueprint/A.md` §A3.2, (F1)–(F2).

* `wnsPt_sub_wnsPt`: `wnsPt r x − wnsPt 1 x = bandVec κ₀ r 1 x` for `0 < r ≤ 1` (the `θ`-terms cancel; the scale bands
  `[r, 1)` and `(r, 1)` differ by the null set `{t = r}`); `wnsPt_exp_sub_wnsPt`: the same with `bandT`.
* `ae_bandField_eq`: **indistinguishability** — a.s., for every `x`, `X_t(x) = c_{e^{-t}}(x) − c₁(x)` (both sides are
  continuous versions of `x ↦ W(bandT t x)`).
* **(F1)** `fieldX_ae`: `⟨X, φ⟩ = W(wnsFine 1 φ)` a.s.; `fineX_ae`: `⟨X^{<e^{-t}}, φ⟩ = W(wnsFine e^{-t} φ)` a.s.
  (`t ≥ 0`); `ae_fineX_eq`: a.s. `X^{<e^{-t}} = h − c_{e^{-t}}` as distributions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec bandKernel)
open HigherDimLQGMetric (DistRd TestRd ofCont addFun addConst affineComp wnsPt wnsPtRep wnsFine wnsFn kappa0)
open ConformalDimension.Chaos (bandField bandT)

namespace MinkowskiContent.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## `wnsPt r x − wnsPt 1 x = k_{r,1,x}` -/

/-- The hyperplane `{t = r}` of `ℝ × ℝ^d` is Lebesgue-null. -/
theorem ae_fst_ne (r : ℝ) : ∀ᵐ p : ℝ × Rd d, p.1 ≠ r := by
  have h : (volume : Measure (ℝ × Rd d)) ({r} ×ˢ univ) = 0 := by
    rw [show (volume : Measure (ℝ × Rd d)) = volume.prod volume from rfl, Measure.prod_prod,
      measure_singleton, zero_mul]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) h
  exact ⟨by simpa using hp, mem_univ _⟩

/-- Pointwise identity of representatives: off `{t = r}`, `wnsPtRep r x − wnsPtRep 1 x = k_{r,1,x}`. -/
theorem wnsPtRep_sub_wnsPtRep {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : Rd d) {p : ℝ × Rd d}
    (hp : p.1 ≠ r) :
    wnsPtRep r x p - wnsPtRep 1 x p = bandKernel (kappa0 d) r 1 x p := by
  obtain ⟨t, y⟩ := p
  simp only at hp
  simp only [wnsPtRep, wnsFn, bandKernel]
  rcases le_or_gt t 0 with ht0 | ht0
  · have h1 : t ∉ Ici r := fun h => absurd (lt_of_lt_of_le hr h) (not_lt.2 ht0)
    have h2 : t ∉ Ici (1 : ℝ) := fun h => absurd (lt_of_lt_of_le one_pos h) (not_lt.2 ht0)
    have h3 : t ∉ Ioo 0 r := fun h => absurd h.1 (not_lt.2 ht0)
    have h4 : t ∉ Ioo (0 : ℝ) 1 := fun h => absurd h.1 (not_lt.2 ht0)
    have h5 : t ∉ Ioo r 1 := fun h => absurd (lt_trans hr h.1) (not_lt.2 ht0)
    simp only [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3,
      indicator_of_notMem h4, indicator_of_notMem h5]
    ring
  rcases lt_or_gt_of_ne hp with htr | htr
  · -- `0 < t < r ≤ 1`
    have h1 : t ∉ Ici r := fun h => absurd (mem_Ici.1 h) (not_le.2 htr)
    have h2 : t ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (not_le.2 (lt_of_lt_of_le htr hr1))
    have h3 : t ∈ Ioo 0 r := ⟨ht0, htr⟩
    have h4 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, lt_of_lt_of_le htr hr1⟩
    have h5 : t ∉ Ioo r 1 := fun h => absurd h.1 (not_lt.2 htr.le)
    simp only [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_mem h3,
      indicator_of_mem h4, indicator_of_notMem h5]
    ring
  rcases lt_or_ge t 1 with ht1 | ht1
  · -- `r < t < 1`
    have h1 : t ∈ Ici r := mem_Ici.2 htr.le
    have h2 : t ∉ Ici (1 : ℝ) := fun h => absurd (mem_Ici.1 h) (not_le.2 ht1)
    have h3 : t ∉ Ioo 0 r := fun h => absurd h.2 (not_lt.2 htr.le)
    have h4 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have h5 : t ∈ Ioo r 1 := ⟨htr, ht1⟩
    have h6 : t ∈ Ici r := h1
    simp only [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_notMem h3,
      indicator_of_mem h4, indicator_of_mem h5]
    ring
  · -- `t ≥ 1`, `t > r`
    have h1 : t ∈ Ici r := mem_Ici.2 htr.le
    have h2 : t ∈ Ici (1 : ℝ) := mem_Ici.2 ht1
    have h3 : t ∉ Ioo 0 r := fun h => absurd h.2 (not_lt.2 htr.le)
    have h4 : t ∉ Ioo (0 : ℝ) 1 := fun h => absurd h.2 (not_lt.2 ht1)
    have h5 : t ∉ Ioo r 1 := fun h => absurd h.2 (not_lt.2 ht1)
    simp only [indicator_of_mem h1, indicator_of_mem h2, indicator_of_notMem h3,
      indicator_of_notMem h4, indicator_of_notMem h5]
    ring

/-- **`wnsPt r x − wnsPt 1 x = k_{r,1,x}`** for `0 < r ≤ 1`: the difference of the coarse point vectors at cutoffs
`r` and `1` is the band vector of scales `(r, 1)` at `x`. -/
theorem wnsPt_sub_wnsPt [NeZero d] {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : Rd d) :
    wnsPt r x - wnsPt 1 x = bandVec (kappa0 d) r 1 x := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (wnsPt r x) (wnsPt 1 x), HigherDimLQGMetric.coeFn_wnsPt hr x,
    HigherDimLQGMetric.coeFn_wnsPt one_pos x,
    HigherDimLFPP.coeFn_bandVec ConformalDimension.Field.isLFPPKernel_kappa0 hr 1 x,
    ae_fst_ne (d := d) r] with p h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  exact wnsPtRep_sub_wnsPtRep hr hr1 x h5

/-- `wnsPt e^{-t} x − wnsPt 1 x = bandT t x` for `t ≥ 0`. -/
theorem wnsPt_exp_sub_wnsPt [NeZero d] {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    wnsPt (Real.exp (-t)) x - wnsPt 1 x = bandT t x :=
  wnsPt_sub_wnsPt (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) x

/-! ## Indistinguishability of the two coarse-field versions -/

/-- **`X_t = c_{e^{-t}} − c₁`**: a.s., for every `x`, `X_t(x) = c_{e^{-t}}(x) − c₁(x)` (`t ≥ 0`). Both sides are
continuous in `x` and equal a.s. at each point of a countable dense set. -/
theorem ae_bandField_eq [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ x : Rd d, bandField P W t x ω =
      coarsePt P W (Real.exp (-t)) x ω - coarsePt P W 1 x ω := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Rd d)
  have hpt : ∀ x : Rd d, ∀ᵐ ω ∂P, bandField P W t x ω =
      coarsePt P W (Real.exp (-t)) x ω - coarsePt P W 1 x ω := fun x => by
    filter_upwards [(ConformalDimension.Chaos.isBandField_bandField hW).ae_eq t x,
      coarsePt_ae hW (Real.exp_pos (-t)) x, coarsePt_ae hW one_pos x,
      hW.sub_ae (wnsPt (Real.exp (-t)) x) (wnsPt 1 x)] with ω h1 h2 h3 h4
    rw [h1, h2, h3, ← h4, wnsPt_exp_sub_wnsPt ht]
  have hs : ∀ᵐ ω ∂P, ∀ x ∈ s, bandField P W t x ω =
      coarsePt P W (Real.exp (-t)) x ω - coarsePt P W 1 x ω :=
    (ae_ball_iff hsc).2 fun x _ => hpt x
  filter_upwards [hs] with ω hω
  have hf : Continuous fun x => bandField P W t x ω :=
    (continuous_bandField ω).comp (continuous_const.prodMk continuous_id)
  have hg : Continuous fun x => coarsePt P W (Real.exp (-t)) x ω - coarsePt P W 1 x ω :=
    (continuous_coarsePt _ ω).sub (continuous_coarsePt _ ω)
  exact fun x => congr_fun (Continuous.ext_on hsd hf hg hω) x

/-- The same as random continuous functions: a.s. `X_t = c_{e^{-t}} − c₁`. -/
theorem ae_coarseC_eq [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, coarseC P W t ω = coarsePtC P W (Real.exp (-t)) ω - coarsePtC P W 1 ω := by
  filter_upwards [ae_bandField_eq hW ht] with ω hω
  ext x
  simp only [coarseC_apply, ContinuousMap.sub_apply, coarsePtC_apply, hω x]

/-! ## (F1): pairings of the fine fields -/

/-- **(F1) for `X`**: `⟨X, φ⟩ = W(wnsFine 1 φ)` a.s. (the noise of Euclidean scales `(0, 1)`). -/
theorem fieldX_ae [NeZero d] (hW : IsWhiteNoise P W) (φ : TestRd d) :
    (fun ω => fieldX P W ω φ) =ᵐ[P] W (wnsFine 1 φ) :=
  HigherDimLQGMetric.ae_wnsFine_apply hW (ConformalDimension.Field.lgfReal_ae hW) one_pos
    (continuous_coarsePt 1) (measurable_coarsePt 1) (coarsePt_ae hW one_pos) φ

/-- A.s., `X^{<e^{-t}} = h − c_{e^{-t}}` as distributions (`t ≥ 0`). -/
theorem ae_fineX_eq [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, fineX P W t ω =
      ConformalDimension.Field.lgfReal P W ω - ofCont (coarsePtC P W (Real.exp (-t)) ω) := by
  filter_upwards [ae_coarseC_eq hW ht] with ω hω
  rw [fineX, fieldX, hω, HigherDimLQGMetric.ofCont_sub]
  abel

/-- **(F1) for `X^{<e^{-t}}`**: `⟨X^{<e^{-t}}, φ⟩ = W(wnsFine e^{-t} φ)` a.s. (`t ≥ 0`): the noise of Euclidean scales
`(0, e^{-t})`. -/
theorem fineX_ae [NeZero d] (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (φ : TestRd d) :
    (fun ω => fineX P W t ω φ) =ᵐ[P] W (wnsFine (Real.exp (-t)) φ) := by
  have h := HigherDimLQGMetric.ae_wnsFine_apply hW (ConformalDimension.Field.lgfReal_ae hW)
    (Real.exp_pos (-t)) (continuous_coarsePt _) (measurable_coarsePt _)
    (coarsePt_ae hW (Real.exp_pos (-t))) φ
  filter_upwards [ae_fineX_eq hW ht, h] with ω h1 h2
  rw [h1]
  exact h2

end MinkowskiContent.Field
