import AlmostSureLFPP.SkelD2
import AlmostSureLFPP.NzrHeat
import SupercriticalLFPPAS.Assembly.AllXi
import SupercriticalLQGUniqueness.B2.Median.HeatShift
import SupercriticalLQGUniqueness.Uniqueness.Toolkit.AnnulusIteration.Bridge
import SupercriticalLQGUniqueness.Uniqueness.EndSaving.Scaling.CircleAverageConst

/-!
# The heat kernel in the plane: convergence to the LQG metric for one normalizer

`heat_start`: for the planar normalizer `m` and the planar LQG metric `D₀`, both carried to `ℝ²`, `m_ε^{-1} D^{X ε} → D₀(h)` in probability and almost surely through all real `ε ↓ 0`, for every pinned `h` and every jointly continuous family `X` of heat convolutions. It comes from `exists_strongLQGMetric_lfppLimit` and
`SupercriticalLFPPAS.Assembly.lfpp_ae_lscTendsto_allXi`. The last theorem is for fields whose circle average is `0` in the sense of the planar library; the pinned `h` has sphere average `0` in the sense of the library for `ℝ^d`. The two limits are defined with different bumps, so we do not compare them:
we subtract from `h` its circle average `c(ω)` and use that both sides are multiplied by `e^{-ψ c(ω)}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open SupercriticalLQGUniqueness (IsLFPPNormalizer IsLFPPExponent LSCTendsto LSCTendstoInProbability rescaledLFPP lfppDistance IsHeatSmoothing)
open scoped ENNReal

namespace AlmostSureLFPP.Skel

/-- `φ ∘ A`, `A = planeIso` -/
def onC (φ : C(Space 2, ℝ)) : C(ℂ, ℝ) := φ.comp ⟨planeIso, planeIso.continuous⟩

/-! ### Paths in `ℂ` and in `ℝ²` -/

theorem lfppLen_symm (ψ : ℝ) (φ : C(Space 2, ℝ)) (P : ℝ → Space 2) : LQGMetric.lfppLen ψ (onC φ) (fun u => planeIso.symm (P u)) = weightedLength ψ φ P := by
  have hd : ∀ t, ‖deriv (fun u => planeIso.symm (P u)) t‖ = ‖deriv P t‖ := fun t => by
    have h2 : deriv (fun u => planeIso.symm (P u)) t = planeIso.symm (deriv P t) := by
      by_cases h : DifferentiableAt ℝ P t
      · exact (planeIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
      · rw [deriv_zero_of_not_differentiableAt h, map_zero]
        refine deriv_zero_of_not_differentiableAt fun h' => h ?_
        refine (planeIso.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t h').congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        simp
    rw [h2, planeIso.symm.norm_map]
  change ∫⁻ t in Icc (0 : ℝ) 1, _ = ∫⁻ t in Icc (0 : ℝ) 1, _
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  simp only [hd, onC, ContinuousMap.comp_apply, ContinuousMap.coe_mk, LinearIsometryEquiv.apply_symm_apply]

theorem lfppDistance_onC (ψ : ℝ) (φ : C(Space 2, ℝ)) (x y : Space 2) : lfppDistance ψ (onC φ) (planeIso.symm x, planeIso.symm y) = lfppDist ψ φ (x, y) := by
  refine le_antisymm (le_iInf fun ⟨P, hP, _⟩ => ?_) (le_iInf₂ fun P hP => ?_)
  · obtain ⟨k, t, ht, h0, h1, h⟩ := hP.piecewise_contDiff
    exact iInf₂_le_of_le (fun u => planeIso.symm (P u)) ⟨congrArg planeIso.symm hP.source, congrArg planeIso.symm hP.target, planeIso.symm.continuous.comp_continuousOn hP.continuousOn, k, t, ht, h0, h1, fun i => planeIso.symm.contDiff.comp_contDiffOn (h i)⟩ (lfppLen_symm ψ φ P).le
  · obtain ⟨k, t, ht, h0, h1, h⟩ := hP.piecewise
    have hQ : HigherDimLQGMetric.IsPiecewiseC1Path (fun u => planeIso (P u)) x y :=
      ⟨by simp only [hP.source, LinearIsometryEquiv.apply_symm_apply], by simp only [hP.target, LinearIsometryEquiv.apply_symm_apply], planeIso.continuous.comp_continuousOn hP.continuousOn, k, t, ht, h0, h1, fun i => planeIso.contDiff.comp_contDiffOn (h i)⟩
    have e := lfppLen_symm ψ φ fun u => planeIso (P u)
    simp only [LinearIsometryEquiv.symm_apply_apply] at e
    exact (iInf_le_of_le ⟨_, hQ, mapsTo_univ _ _⟩ le_rfl).trans e.symm.le

/-- The lsc convergence on `ℂ` and on `ℝ²`. -/
theorem epi_of_lsc {ψ : ℝ} {a : ℕ → Ioi (0 : ℝ)} {φ : ℕ → C(Space 2, ℝ)} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} {g : Distribution 2}
    (h : LSCTendsto (fun n => rescaledLFPP ψ (a n) (onC (φ n))) (D (toPlane g)).toLSCFun.1) : Assembly.EpiConverges (fun n p => ENNReal.ofReal (a n : ℝ)⁻¹ * lfppDist ψ (φ n) p) (ofPlane D g) := by
  have e : ∀ n (p : Space 2 × Space 2), rescaledLFPP ψ (a n) (onC (φ n)) (planeIso.symm p.1, planeIso.symm p.2) = ((ENNReal.ofReal (a n : ℝ)⁻¹ * lfppDist ψ (φ n) p : ℝ≥0∞) : EReal) := fun n p => by
    rw [rescaledLFPP, lfppDistance_onC]
  constructor
  · intro p x hp
    have h1 := h.1 (fun n => (planeIso.symm (p n).1, planeIso.symm (p n).2)) (planeIso.symm x.1, planeIso.symm x.2) (((planeIso.symm.continuous.tendsto _).comp hp.fst_nhds).prodMk_nhds ((planeIso.symm.continuous.tendsto _).comp hp.snd_nhds))
    simp only [e, ← ennreal_liminf_coe] at h1
    exact EReal.coe_ennreal_le_coe_ennreal_iff.1 h1
  · intro x
    obtain ⟨p, hp, h1⟩ := h.2 (planeIso.symm x.1, planeIso.symm x.2)
    refine ⟨fun n => (planeIso (p n).1, planeIso (p n).2), ?_, ?_⟩
    · have h2 := ((planeIso.continuous.tendsto _).comp hp.fst_nhds).prodMk_nhds ((planeIso.continuous.tendsto _).comp hp.snd_nhds)
      simpa using h2
    · refine EReal.tendsto_coe_ennreal.1 (h1.congr fun n => ?_)
      rw [← e]; simp

/-! ### Subtracting the circle average -/

theorem lfppDist_add_const (ψ c : ℝ) (φ : C(Space 2, ℝ)) (p : Space 2 × Space 2) : lfppDist ψ (φ + ContinuousMap.const (Space 2) c : C(Space 2, ℝ)) p = ENNReal.ofReal (Real.exp (ψ * c)) * lfppDist ψ φ p :=
  PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ φ.continuous c univ p.1 p.2

theorem lsc_const {k : ℝ} (hk : 0 < k) {d : ℕ} {F : Scale → Space d × Space d → ℝ≥0∞} {D D' : Space d × Space d → ℝ≥0∞} (hD : ∀ p, D' p = ENNReal.ofReal k * D p) (H : LscConverges F D) : LscConverges (fun ε p => ENNReal.ofReal k * F ε p) D' := by
  have h := lsc_change (m := fun _ => 1) (m' := fun _ => k⁻¹) (M := k⁻¹) (fun _ => one_pos) (fun _ => inv_pos.2 hk) (inv_pos.2 hk) (by simp) (F := F) (by simpa using hD) (by simpa using H)
  simpa using h

/-- The heat versions of `h - c(ω)`. -/
theorem heat_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → LQGMetric.DistC} {ε : Ioi (0 : ℝ)} {X : Ω → C(ℂ, ℝ)} (hX : IsHeatSmoothing P g ε X) (c : Ω → ℝ) :
    IsHeatSmoothing P (fun ω => LQGMetric.addConst (g ω) (c ω)) ε fun ω => X ω + ContinuousMap.const ℂ (c ω) := fun z => by
  filter_upwards [hX z] with ω hω
  have hf := LQGMetric.LFPP.tendsto_heatMollify_ofCont (ContinuousMap.const ℂ (c ω)) |c ω| (fun _ => le_rfl) ε.property.ne' z
  have hsum := hω.add hf
  have hs : 0 < (ε : ℝ) ^ 2 / 2 := div_pos (pow_pos ε.2 2) two_pos
  rw [LQGMetric.heatMollify_ofCont _ |c ω| (fun _ => le_rfl) _ ε.property.ne' z] at hsum
  have e : ∫ w : ℂ, (ContinuousMap.const ℂ (c ω)) w * LQGMetric.heatKernel ((ε : ℝ) ^ 2 / 2) z w = c ω := by
    simp only [ContinuousMap.const_apply]
    rw [integral_const_mul, LQGMetric.integral_heatKernel _ hs, mul_one]
  rw [e] at hsum
  exact hsum

theorem isGFFPlusBddCont {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → LQGMetric.DistC} (hg : LQGMetric.IsWholePlaneGFF g P) : LQGMetric.IsGFFPlusBddCont g P := by
  refine ⟨hg.measurable, 0, measurable_const, fun ω => ⟨0, fun z => by simp⟩, ?_⟩
  have e : (fun ω => g ω - LQGMetric.ofCont (((0 : Ω → C(ℂ, ℝ)) ω : C(ℂ, ℝ)))) = g := funext fun ω => by
    change g ω - Distribution.ofFun ⊤ (0 : ℂ → ℝ) volume ⊤ = g ω
    rw [Distribution.ofFun_zero, sub_zero]
  exact (congrArg (fun k => LQGMetric.IsWholePlaneGFF k P) e).mpr hg

/-- **The start of A5.** -/
theorem heat_start {ψ : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) {q : ℝ} (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) : ∃ m : Scale → ℝ, (∀ ε, 0 < m ε) ∧ ∃ D₀ : Distribution 2 → LSCMetric (Space 2), IsLQGMetric ψ q D₀ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution 2), IsNormalizedLGF h P → ∀ X : Scale → Ω → C(Space 2, ℝ), IsHeatConvolution P h X →
      ConvP P ψ m X (fun ω => D₀ (h ω)) ∧ ∀ᵐ ω ∂P, LscConverges (fun ε p => ENNReal.ofReal (m ε)⁻¹ * lfppDist ψ (X ε ω) p) (D₀ (h ω)) := by
  choose mP hmP _ using fun ε : Ioi (0 : ℝ) => SupercriticalLQGUniqueness.existsUnique_isLFPPNormalizer ⟨ψ, hψ⟩ ε
  obtain ⟨D, hD, hlim⟩ := SupercriticalLQGUniqueness.exists_strongLQGMetric_lfppLimit ⟨ψ, hψ⟩ q hq
  refine ⟨fun ε => mP ⟨ε.1, ε.2⟩, fun ε => (mP _).2, _, .plane hψ hD, fun {Ω} _ P _ h hh X hX => ?_⟩
  have hg := ST.isWholePlaneGFF_toPlane hh.1
  have hX' : ∀ ε : Ioi (0 : ℝ), IsHeatSmoothing P (fun ω => toPlane (h ω)) ε fun ω => onC (X ⟨ε.1, ε.2⟩ ω) := fun ε => hX.version ⟨ε.1, ε.2⟩
  constructor
  · intro ε hε
    obtain ⟨s, hs, H⟩ := hlim mP hmP P _ (isGFFPlusBddCont hg) _ hX' (fun n => ⟨(ε n).1, (ε n).2⟩) (ST.tendsto_smallScales.1 hε)
    exact ⟨s, hs, H.mono fun ω hω => epi_of_lsc hω⟩
  · let c : Ω → ℝ := fun ω => -LQGMetric.circleAvg (toPlane (h ω)) 1 0
    have hc : Measurable c := ((LQGMetric.measurable_circleAvg_left 1 0).comp hg.measurable).neg
    have hg' := hg.addConst hc
    have hn : SupercriticalLQGUniqueness.IsNormalizedWholePlaneGFF (fun ω => LQGMetric.addConst (toPlane (h ω)) (c ω)) P := by
      refine ⟨hg', ?_⟩
      filter_upwards [SupercriticalLQGUniqueness.Uniqueness.Toolkit.AnnulusIteration.ae_isCircleAverage_circleAvg hg ⟨1, Set.mem_Ioi.mpr one_pos⟩ 0] with ω hω
      have h1 := SupercriticalLQGUniqueness.Uniqueness.EndSaving.Scaling.isCircleAverage_addConst _ _ _ _ (c ω) hω
      rwa [show LQGMetric.circleAvg (toPlane (h ω)) ((⟨1, Set.mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ)) : ℝ) 0 + c ω = 0 from add_neg_cancel _] at h1
    have hX2 : ∀ ε : Ioi (0 : ℝ), IsHeatSmoothing P (fun ω => LQGMetric.addConst (toPlane (h ω)) (c ω)) ε fun ω => onC (X ⟨ε.1, ε.2⟩ ω + ContinuousMap.const _ (c ω)) := fun ε => heat_sub_const (hX' ε) c
    have hcont : ∀ᵐ ω ∂P, Continuous fun p : Ioi (0 : ℝ) × ℂ => onC (X ⟨p.1.1, p.1.2⟩ ω + ContinuousMap.const _ (c ω)) p.2 := by
      filter_upwards [hX.joint] with ω hω
      have h1 : Continuous fun p : Ioi (0 : ℝ) × ℂ => ((⟨p.1.1, p.1.2⟩ : Scale), planeIso p.2) := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk (planeIso.continuous.comp continuous_snd)
      exact (hω.comp h1).add continuous_const
    have H := SupercriticalLFPPAS.Assembly.lfpp_ae_lscTendsto_allXi ⟨ψ, hψ⟩ mP hmP P _ hn _ hX2 hcont (fun ω => D (LQGMetric.addConst (toPlane (h ω)) (c ω))) (hlim mP hmP P _ (isGFFPlusBddCont hg') _ hX2)
    have hgc := ST.isGFFPlusCont_toPlane hh
    filter_upwards [H, hD.2.1 P _ hgc, hD.2.2.2.1 P _ hgc] with ω h1 h2 h3
    -- the metric of `h + c` is `e^{ψc} D_h`
    have h4 : ∀ p : ℂ × ℂ, D (LQGMetric.addConst (toPlane (h ω)) (c ω)) p = ENNReal.ofReal (Real.exp (ψ * c ω)) * D (toPlane (h ω)) p := fun p => by
      have := congrFun (h3 (ContinuousMap.const ℂ (c ω))) p
      rw [SupercriticalLQGUniqueness.weylScale_const _ _ _ h2] at this
      exact this.symm
    obtain ⟨g', hg'⟩ := ST.toPlane_bijective.2 (LQGMetric.addConst (toPlane (h ω)) (c ω))
    have h5 : LscConverges (fun ε p => ENNReal.ofReal (mP ⟨ε.1, ε.2⟩ : ℝ)⁻¹ * lfppDist ψ (X ε ω + ContinuousMap.const (Space 2) (c ω) : C(Space 2, ℝ)) p) (ofPlane D g') := by
      have key : ∀ ε : ℕ → Scale, Tendsto (fun i => (ε i).1) atTop (𝓝 0) → Assembly.EpiConverges (fun n p => ENNReal.ofReal (mP ⟨(ε n).1, (ε n).2⟩ : ℝ)⁻¹ * lfppDist ψ (X (ε n) ω + ContinuousMap.const (Space 2) (c ω) : C(Space 2, ℝ)) p) (ofPlane D g') := fun ε hε => by
        have h6 := h1 (fun n => ⟨(ε n).1, (ε n).2⟩) hε
        rw [← hg'] at h6
        exact epi_of_lsc h6
      refine ⟨fun ε hε x y xs ys hx hy => (key ε hε).1 (fun n => (xs n, ys n)) (x, y) (hx.prodMk_nhds hy), fun ε hε x y => ?_⟩
      obtain ⟨p, hp, h7⟩ := (key ε hε).2 (x, y)
      exact ⟨fun n => (p n).1, fun n => (p n).2, hp.fst_nhds, hp.snd_nhds, h7⟩
    have h8 := lsc_const (k := Real.exp (-(ψ * c ω))) (Real.exp_pos _) (D' := ofPlane D (h ω)) (fun p => ?_) h5
    · convert h8 using 3 with ε p
      rw [lfppDist_add_const, mul_left_comm (ENNReal.ofReal _) (ENNReal.ofReal _), ← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal (Real.exp (-(ψ * c ω)))), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    · change D (toPlane (h ω)) _ = _ * D (toPlane g') _
      rw [hg', h4, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp

end AlmostSureLFPP.Skel
