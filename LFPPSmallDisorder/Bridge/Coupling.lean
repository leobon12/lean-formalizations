import LFPPSmallDisorder.Defs.Bridge
import HigherDimLQGMetric.LGF.Normalized
import HigherDimLQGMetric.Sphere.Conv
import HigherDimLQGMetric.Frozen.NormLGFLawSpec

/-!
# B2 — The white-noise coupling of the normalized field (packet P-LS-B2)

SD (1.1) l. 27–38; LS-L1 N4 (`L1:N4`, `L1:N4#normalization`). Plan `planning/PACKETS-LS.md` §8 B2.

**Construction.** On `(ℕ → ℝ, stdP)` take the host white-noise realization of the whole-space LGF
(`HigherDimLQGMetric.exists_wn_realization`): a white noise `W` and an LGF `h` with
`⟨h, φ⟩ = W(gramVec (φ − (∫ φ) θ))` a.s. (`sdWN`, `sdLGF`, chosen once and for all). The normalized
field is `hn = h − h_1(0)` (`sdHn`, `L1:N4#normalization`):

* `h_1(0)` exists a.s. (`IsWholeSpaceLGF.ae_exists_tendsto_sphereAvgSeq`, `d ≥ 2`), so `hn` is a
  normalized LGF (`IsWholeSpaceLGF.isNormalizedLGF_normalize`);
* its law is a probability law of a normalized LGF, hence equals `normLGFLaw d` by the uniqueness
  clause of the frozen `normLGFLaw_spec`;
* additive constants are invisible to mean-zero test functions (`addConst_apply_of_integral_eq_zero`)
  and `subTheta φ = φ` for those (`subTheta_of_integral_eq_zero`), so `⟨hn, φ⟩ = W(gramVec φ)` a.s.
  (`L1:N4`).

Headline: `P_B2_exists_coupling` (probe text verbatim); the explicit construction is
`sdWN`, `sdLGF`, `sdHn` with `isSDCoupling_sdHn`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open HigherDimLQGMetric (TestRd DistRd normLGFLaw)

open Classical in
/-- The host white-noise realization of the whole-space LGF on `(ℕ → ℝ, stdP)`, chosen once
(`HigherDimLQGMetric.exists_wn_realization`; junk `(0, 0)` when `d = 0`). -/
def sdPair (d : ℕ) : (HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ) × ((ℕ → ℝ) → DistRd d) :=
  if hd : 1 ≤ d then
    ((HigherDimLQGMetric.exists_wn_realization hd).choose,
      (HigherDimLQGMetric.exists_wn_realization hd).choose_spec.choose)
  else (0, 0)

/-- The white noise of the coupling. -/
def sdWN (d : ℕ) : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ := (sdPair d).1

/-- The (unnormalized) whole-space LGF realized from `sdWN d`. -/
def sdLGF (d : ℕ) : (ℕ → ℝ) → DistRd d := (sdPair d).2

/-- SD's normalized field `hn = h − h_1(0)` (`L1:N4#normalization`). -/
def sdHn (d : ℕ) (ω : ℕ → ℝ) : DistRd d :=
  HigherDimLQGMetric.addConst (sdLGF d ω) (-HigherDimLQGMetric.sphereAvg (sdLGF d ω) 1 0)

/-- The defining properties of the chosen realization. -/
theorem sdPair_spec {d : ℕ} (hd : 1 ≤ d) :
    HigherDimLFPP.IsWhiteNoise LQGDimension.ExistAsm.stdP (sdWN d) ∧
      HigherDimLQGMetric.IsWholeSpaceLGF (sdLGF d) LQGDimension.ExistAsm.stdP ∧
      ∀ φ : TestRd d, (fun ω => sdLGF d ω φ) =ᵐ[LQGDimension.ExistAsm.stdP]
        sdWN d (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ)) := by
  have hW : sdWN d = (HigherDimLQGMetric.exists_wn_realization hd).choose := by
    simp only [sdWN, sdPair, hd, dite_true]
  have hh : sdLGF d = (HigherDimLQGMetric.exists_wn_realization hd).choose_spec.choose := by
    simp only [sdLGF, sdPair, hd, dite_true]
  rw [hW, hh]
  exact (HigherDimLQGMetric.exists_wn_realization hd).choose_spec.choose_spec

/-- `sdHn d` is a normalized LGF on `(ℕ → ℝ, stdP)` (`d ≥ 2`). -/
theorem isNormalizedLGF_sdHn {d : ℕ} (hd : 2 ≤ d) :
    HigherDimLQGMetric.IsNormalizedLGF (sdHn d) LQGDimension.ExistAsm.stdP := by
  have hh := (sdPair_spec (d := d) (by omega)).2.1
  exact hh.isNormalizedLGF_normalize (by omega)
    (hh.ae_exists_tendsto_sphereAvgSeq hd one_pos 0)

/-- `sdHn` is measurable. -/
theorem measurable_sdHn {d : ℕ} (hd : 2 ≤ d) : Measurable (sdHn d) :=
  (isNormalizedLGF_sdHn hd).1.measurable

/-- The law of `sdHn d` is `normLGFLaw d` (uniqueness clause of `normLGFLaw_spec`). -/
theorem map_sdHn {d : ℕ} (hd : 2 ≤ d) :
    Measure.map (sdHn d) LQGDimension.ExistAsm.stdP = normLGFLaw d := by
  have := (sdPair_spec (d := d) (by omega)).1.isProbabilityMeasure
  have hn := isNormalizedLGF_sdHn hd
  have : IsProbabilityMeasure (Measure.map (sdHn d) LQGDimension.ExistAsm.stdP) :=
    inferInstance
  exact (HigherDimLQGMetric.normLGFLaw_spec d hd).2.2 _ this hn.map_id

/-- On mean-zero test functions, `⟨sdHn, φ⟩ = W(gramVec φ)` a.s. (`L1:N4`). -/
theorem sdHn_ae_eq_wn {d : ℕ} (hd : 1 ≤ d) (φ : TestRd d) (hφ : ∫ x : Rd d, φ x = 0) :
    (fun ω => sdHn d ω φ) =ᵐ[LQGDimension.ExistAsm.stdP]
      sdWN d (HigherDimLQGMetric.gramVec (HigherDimLQGMetric.subTheta φ)) := by
  refine EventuallyEq.trans (Eventually.of_forall fun ω => ?_) ((sdPair_spec hd).2.2 φ)
  exact HigherDimLQGMetric.addConst_apply_of_integral_eq_zero _ _ hφ

/-- **The explicit coupling** (`L1:N4`, `L1:N4#normalization`): `(sdWN d, sdHn d)` is a white-noise
coupling of SD's normalized field. -/
theorem isSDCoupling_sdHn {d : ℕ} (hd : 2 ≤ d) : IsSDCoupling d (sdWN d) (sdHn d) :=
  ⟨(sdPair_spec (d := d) (by omega)).1, measurable_sdHn hd, map_sdHn hd,
    fun φ hφ => sdHn_ae_eq_wn (by omega) φ hφ⟩

/-- **B2** (L1:N4, #normalization; ext:lgf-wn-realization, ext:lgf-normalized-law reused). -/
theorem P_B2_exists_coupling (d : ℕ) (hd : 2 ≤ d) :
    ∃ (W : HigherDimLFPP.WN d → (ℕ → ℝ) → ℝ) (hn : (ℕ → ℝ) → DistRd d), IsSDCoupling d W hn :=
  ⟨sdWN d, sdHn d, isSDCoupling_sdHn hd⟩

end LFPPSmallDisorder
