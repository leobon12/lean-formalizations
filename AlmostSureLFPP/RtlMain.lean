import AlmostSureLFPP.RtlCore
import AlmostSureLFPP.ExqSup

/-!
# Step D5 (ratio limits): the worlds and the heat kernel, tools

The two theorems are `SkelCh.d5_of`, `SkelCh.d5h_of` in `SkelChFit.lean`.
* The worlds: `ratio_core` with the zoomed world of B0 at `z = 0`, `r = λ`.
* The heat kernel. `X_ε = F_ε(h)` almost surely, `F_ε` the heat mollification of the library (`heat_eq`); `X_{λε}(λ·) - h_λ(0) = F_ε(h')` with `h' = h(λ·) - h_λ(0)`, which has the law of `h`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addConst affineComp sphereAvg)
open LQGMetric (heatMollify)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Rtl

variable {d : ℕ}

/-! ### The worlds -/

theorem aemeasurable_cut [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (W : World (d := d) P) (o : Option (Mollifier d)) (ε : Scale) : AEMeasurable (W.cut o ε) P := by
  cases W with
  | field h hh =>
    cases o with
    | none => exact aemeasurable_const
    | some κ => exact ((measurable_mollifiedField κ ε).comp hh.1.measurable).aemeasurable
  | noise hd3 K S hS =>
    cases o with
    | none => exact (S.measurable_hcut .sphere ε.1).aemeasurable
    | some κ => exact (((measurable_mollifiedField κ ε).comp (HigherDimLQGMetric.Measurable.ofCont measurable_id)).comp (S.measurable_hcut .sphere ε.1)).aemeasurable

theorem eventually_le_one (l : Scale) : ∀ᶠ ε : Scale in Assembly.smallScales, ε.1 ≤ 1 ∧ l.1 * ε.1 ≤ 1 := by
  have h0 : Tendsto (Subtype.val : Scale → ℝ) Assembly.smallScales (𝓝 0) := tendsto_comap
  have h1 : Tendsto (fun ε : Scale => l.1 * ε.1) Assembly.smallScales (𝓝 0) := by simpa only [mul_zero] using h0.const_mul l.1
  exact (h0.eventually (Iic_mem_nhds one_pos)).and (h1.eventually (Iic_mem_nhds one_pos))

/-! ### The heat kernel -/

theorem toC_eq (g : Distribution 2) : Exq.toC g = toPlane g := rfl

/-- **A heat version is the heat mollification of the library**, at all points, almost surely for each cutoff. -/
theorem heat_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) {X : Scale → Ω → C(Space 2, ℝ)} (hX : IsHeatConvolution P h X) (ε : Scale) :
    ∀ᵐ ω ∂P, ∀ x, X ε ω x = heatMollify ε.1 (Exq.toC (h ω)) (planeIso.symm x) := by
  have hg := Exq.isWholePlaneGFF_toC hh.1
  have hp : ∀ᵐ ω ∂P, ∀ n : ℕ, X ε ω (planeIso (TopologicalSpace.denseSeq ℂ n)) = heatMollify ε.1 (Exq.toC (h ω)) (TopologicalSpace.denseSeq ℂ n) := ae_all_iff.2 fun n => by
    filter_upwards [hX.version ε (TopologicalSpace.denseSeq ℂ n), hg.ae_tendsto_heatMollify ε.1 ε.2.ne' (TopologicalSpace.denseSeq ℂ n)] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  filter_upwards [hp, hg.ae_tendstoLocallyUniformly_heatMollify ε.1 ε.2.ne'] with ω h1 h2 x
  have h3 : (fun z => X ε ω (planeIso z)) = heatMollify ε.1 (Exq.toC (h ω)) :=
    Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℂ) ((X ε ω).continuous.comp planeIso.continuous) h2.2 (by rintro _ ⟨n, rfl⟩; exact h1 n)
  have h4 := congrFun h3 (planeIso.symm x)
  simpa using h4

/-- the shell cost of the heat mollification, as a function of the field -/
noncomputable def hcost (ψ a : ℝ) (ε : Scale) (g : Distribution 2) : ℝ≥0∞ := crossT (lfppDist ψ fun x => heatMollify ε.1 (Exq.toC g) (planeIso.symm x)) a (2 * a)

theorem aemeasurable_hcost (ψ a : ℝ) (ε : Scale) : AEMeasurable (hcost ψ a ε) (normLGFLaw 2) := by
  obtain ⟨Y, hY⟩ := Nzr.exists_isHeatConvolution (normLGFLaw 2) id Exq.isNormalizedLGF_id
  have hF : Measurable fun f : C(Space 2, ℝ) => crossT (lfppDist ψ f) a (2 * a) := ST.measurable_setDist_lfppDist ψ _ _
  refine (hF.comp_aemeasurable (Nzr.heat_aemeasurable Exq.isNormalizedLGF_id hY ε)).congr ?_
  filter_upwards [heat_eq Exq.isNormalizedLGF_id hY ε] with g hg
  exact congrArg (fun f => crossT (lfppDist ψ f) a (2 * a)) (funext hg)

theorem isNormalizedLGF_resc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) (l : Scale) : IsNormalizedLGF (fun ω => Exq.resc l.1 0 (h ω)) P := by
  have ha := hh.1.affineComp l.2 0
  have hn := ha.isNormalizedLGF_normalize (by omega) (ha.ae_exists_tendsto_sphereAvgSeq le_rfl one_pos 0)
  refine ⟨ha.addConst ((HigherDimLQGMetric.measurable_sphereAvg_left l.1 0).comp hh.1.measurable).neg, ?_⟩
  filter_upwards [hn.2, hh.1.ae_sphereAvg_affineComp le_rfl l.2 0 one_pos 0] with ω h1 h2
  rw [mul_one, smul_zero, zero_add] at h2
  rw [h2] at h1
  exact h1

end AlmostSureLFPP.Rtl
