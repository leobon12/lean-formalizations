import LBMHigherDim.Field.SphereUnif

/-!
# The jointly continuous version of `(ε, x) ↦ h_ε(x)` (blueprint L1, Lemma L1.3b; L0, Definition L0.4(b))

* **`IsWholeSpaceLGF.exists_sphereAvg_version`** (Lemma L1.3b, continuity part): for a whole-space LGF `h` and `d ≥ 2` there is
  `Y : Ω → ℝ × ℝ^d → ℝ`, jointly measurable in `(ω, ε, x)`, with `Y ω` continuous on `(0,∞) × ℝ^d` for EVERY `ω`, and a.s.
  `Y ω (ε, x) = sphereAvg (h ω) ε x` for ALL `ε > 0` and `x` (so it is a version at each `(ε, x)`, and HD's `sphereAvg` itself is
  a.s. jointly continuous; `ae_sphereAvg_continuous_lgf'`).
* `SphereAvgHolderInput d` (named input): the local `η`-Hölder property for every `η < 1/2`, the remaining part of Lemma L1.3b.
  Reason: it needs the Kolmogorov–Chentsov theorem with moments of every order (BouRabeeGwynne's
  `exists_modification_holder_iSup` needs a global Kolmogorov condition on the index space; the bound
  `E|h_ε(x) − h_δ(y)|^{2m} ≤ C_{m,R}(|x − y| + |ε − δ|)^m` is local, so a clamped reparametrization per box and a patching
  argument are needed). No consumer in the current plan uses the Hölder exponent (L2's GMC-1 and L3's F5 use continuity only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- **Lemma L1.3b** (continuity part): a jointly measurable version of `(ε, x) ↦ h_ε(x)`, continuous on `(0,∞) × ℝ^d` for
every `ω`, equal a.s. to HD's `sphereAvg` at all `(ε, x)` simultaneously. -/
theorem _root_.HigherDimLQGMetric.IsWholeSpaceLGF.exists_sphereAvg_version (hd : 2 ≤ d) (hh : IsWholeSpaceLGF h P) :
    ∃ Y : Ω → ℝ × Rd d → ℝ, Measurable (Function.uncurry Y) ∧
      (∀ ω, ContinuousOn (Y ω) (Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d)))) ∧
      ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ x : Rd d, Y ω (ε, x) = sphereAvg (h ω) ε x := by
  obtain ⟨Z, hZc, hZm, hZ⟩ := exists_kolm_version hd hh
  refine ⟨fun ω p => Z (qPar 0 (Real.log p.1) p.2) ω, ?_, fun ω => ?_, ?_⟩
  · have hq : Measurable fun p : ℝ × Rd d => qPar (d := d) 0 (Real.log p.1) p.2 :=
      (continuous_qPar (d := d)).measurable.comp
        (measurable_const.prodMk ((Real.measurable_log.comp measurable_fst).prodMk measurable_snd))
    have hjoint : Measurable (Function.uncurry fun (q : Fin (d + 2) → ℝ) (ω : Ω) => Z q ω) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω => hZc ω) hZm
    have e : (Function.uncurry fun (ω : Ω) (p : ℝ × Rd d) => Z (qPar 0 (Real.log p.1) p.2) ω) =
        (Function.uncurry fun (q : Fin (d + 2) → ℝ) (ω : Ω) => Z q ω) ∘
          fun a : Ω × (ℝ × Rd d) => (qPar 0 (Real.log a.2.1) a.2.2, a.1) := by
      funext a; rfl
    rw [e]
    exact hjoint.comp ((hq.comp measurable_snd).prodMk measurable_fst)
  · have hq : ContinuousOn (fun p : ℝ × Rd d => qPar (d := d) 0 (Real.log p.1) p.2) (Ioi 0 ×ˢ univ) := by
      have hlog : ContinuousOn (fun p : ℝ × Rd d => ((0 : ℝ), Real.log p.1, p.2)) (Ioi 0 ×ˢ univ) :=
        continuousOn_const.prodMk ((Real.continuousOn_log.comp continuous_fst.continuousOn
          fun p hp => ne_of_gt hp.1).prodMk continuous_snd.continuousOn)
      exact (continuous_qPar (d := d)).comp_continuousOn hlog
    exact (hZc ω).comp_continuousOn hq
  · filter_upwards [hZ] with ω hω ε hε x
    exact ((hω ε hε x).2).symm

/-- **Named input** (Lemma L1.3b, Hölder part): a.s. `(ε, x) ↦ h_ε(x)` is `η`-Hölder on every compact subset of
`(0,∞) × ℝ^d`, for every `η < 1/2`. -/
def SphereAvgHolderInput (d : ℕ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
    IsWholeSpaceLGF h P → ∀ᵐ ω ∂P, ∀ η : ℝ≥0, η < 1 / 2 → ∀ K : Set (ℝ × Rd d), IsCompact K →
      K ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Rd d)) → ∃ C : ℝ≥0, HolderOnWith C η (fun p : ℝ × Rd d => sphereAvg (h ω) p.1 p.2) K

end LBMHigherDim
