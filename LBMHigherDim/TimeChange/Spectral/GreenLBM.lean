import LBMHigherDim.TimeChange.Spectral.ChangeVar
import LBMHigherDim.TimeChange.Spectral.Locality
import LBMHigherDim.TimeChange.Spectral.Inputs
import LBMHigherDim.Brownian.PCAFFacts

/-!
# The Green kernel of the killed LBM (blueprint L2A, Lemma L2A.4)

For `ν` with Hypothesis L2A.1 and `X = tcPath ν`: `E_x ∫_0^{e_D(X)} h(X_t) dt = ∫ G_R(x,y) h(y) ν(dy)`
(`hasGreenIdentity_tcKernel`), which discharges the named input `L2AGreenInput` (`l2aGreenInput`).

Route (replacing the blueprint's mollifier and uniform-integrability argument): the occupation measure
`m₁(A) = E_x ∫_0^{e_D(X)} 1_A(X_t) dt` and `m₂(A) = ∫_A G_R(x,y) ν(dy)` satisfy
* `m₂(ℝ^d) ≤ m₁(ℝ^d)`: on `Λ*`, `∫_0^{e_D(X)} dt ≥ F^ν_{τ_R}` (`totalMass_killedF_le_occ`), and `E_x F^ν_{τ_R} = g_R[ν](x)`;
* `m₁(U) ≤ m₂(U)` for open `U`: on `Λ*`, `∫_0^{e_D(X)} 1_U(X_t) dt = dF^ν({s < τ_R : B_s ∈ U})` (change of variables
  `t = F_s`), `= dF^{ν|_U}({…})` (locality with margin `0`), `≤ F^{ν|_U}_{τ_R}`, whose mean is `g_R[ν|_U](x) = m₂(U)`;
* outer regularity of the finite measure `m₂` then gives `m₁ ≤ m₂`, and equal total masses give `m₁ = m₂`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν]

/-- The occupation integral of `A` before the exit of `B(0,R)`, along the LBM path of `ω`. -/
noncomputable def occ (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (R : ℝ) (A : Set (Euc d)) (ω : BrownianPath d) :
    ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), killVal R (A.indicator 1) t.toNNReal (tcPath ν ω)

/-- On `Λ*`: `t < e_D(X) ⟺ C_t < τ_R`. -/
theorem lt_pexit_tcPath_iff {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) (R : ℝ) (t : ℝ≥0) :
    (t : ℝ≥0∞) < pexit R (tcPath ν ω) ↔
      (((isFullClock_clock_of_mem h).inv.symm t : ℝ≥0) : ℝ≥0∞) < exitBall R ω := by
  set e := (isFullClock_clock_of_mem h).inv
  have hX : ∀ u, (tcPath ν ω).path u = ω (e.symm u) := fun u => by
    rw [tcPath_path_apply_of_mem h, invClock_eq_of_mem h, ENNReal.toNNReal_coe]
  rw [lt_pexit_iff, lt_exitBall_iff]
  constructor
  · intro H s hs
    have := H (e s) ((e.le_symm_apply).1 hs)
    rwa [hX, OrderIso.symm_apply_apply] at this
  · intro H u hu
    rw [hX]
    exact H _ (e.symm.monotone hu)

/-- `{s : s < τ_R, B_s ∈ A}` on the time line. -/
def occSet (R : ℝ) (A : Set (Euc d)) (ω : BrownianPath d) : Set ℝ :=
  {s : ℝ | ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < exitBall R ω ∧ ω s.toNNReal ∈ A}

omit [IsLocallyFiniteMeasure ν] in
theorem measurableSet_occSet (R : ℝ) {A : Set (Euc d)} (hA : MeasurableSet A) (ω : BrownianPath d) :
    MeasurableSet (occSet R A ω) :=
  (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const).inter
    (hA.preimage (ω.continuous.comp continuous_real_toNNReal).measurable)

/-- **Lemma L2A.4, first identity, along a path of `Λ*`** (`t = F_s`):
`∫_0^{e_D(X)} 1_A(X_t) dt = dF({s < τ_R : B_s ∈ A})`. -/
theorem occ_eq_clockMeasure {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) (R : ℝ) {A : Set (Euc d)}
    (hA : MeasurableSet A) : occ ν R A ω = clockMeasure (pcafClock ν ω) (occSet R A ω) := by
  set e := (isFullClock_clock_of_mem h).inv
  have hX : ∀ u, (tcPath ν ω).path u = ω (e.symm u) := fun u => by
    rw [tcPath_path_apply_of_mem h, invClock_eq_of_mem h, ENNReal.toNNReal_coe]
  have hcont : Continuous fun t : ℝ => ((e.symm t.toNNReal : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (e.symm.continuous.comp continuous_real_toNNReal)
  have hS := measurableSet_occSet R hA ω
  have hpt : ∀ t : ℝ, killVal R (A.indicator 1) t.toNNReal (tcPath ν ω) =
      (occSet R A ω).indicator 1 (((e.symm t.toNNReal : ℝ≥0) : ℝ)) := by
    intro t
    unfold killVal
    by_cases h1 : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R (tcPath ν ω)
    · have h1' := (lt_pexit_tcPath_iff h R t.toNNReal).1 h1
      rw [indicator_of_mem (show tcPath ν ω ∈ {p : PathSpace d | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p} from h1),
        hX]
      by_cases h2 : ω (e.symm t.toNNReal) ∈ A
      · rw [indicator_of_mem h2, indicator_of_mem (show ((e.symm t.toNNReal : ℝ≥0) : ℝ) ∈ occSet R A ω from
          ⟨by rw [Real.toNNReal_coe]; exact h1', by rw [Real.toNNReal_coe]; exact h2⟩)]
        rfl
      · rw [indicator_of_notMem h2, indicator_of_notMem (show ((e.symm t.toNNReal : ℝ≥0) : ℝ) ∉ occSet R A ω from
          fun hm => h2 (by have := hm.2; rwa [Real.toNNReal_coe] at this))]
    · rw [indicator_of_notMem (show tcPath ν ω ∉ {p : PathSpace d | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p} from h1),
        indicator_of_notMem (show ((e.symm t.toNNReal : ℝ≥0) : ℝ) ∉ occSet R A ω from fun hm => h1
          ((lt_pexit_tcPath_iff h R t.toNNReal).2 (by have := hm.1; rwa [Real.toNNReal_coe] at this)))]
  rw [occ]
  simp_rw [hpt]
  rw [← map_volume_invClock_eq_clockMeasure h, ← lintegral_indicator_one hS,
    lintegral_map (measurable_one.indicator hS) hcont.measurable]

theorem coe_stopTimeAt_le (R : ℝ) (n : ℝ≥0) (ω : BrownianPath d) :
    ((stopTimeAt R n ω : ℝ≥0) : ℝ≥0∞) ≤ exitBall R ω :=
  ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _)

/-- `F^ν_{τ_R} ≤ ∫_0^{e_D(X)} dt` on `Λ*`. -/
theorem totalMass_killedF_le_occ {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) (R : ℝ) :
    PCAF.totalMass (PCAF.killedF ν R ω) ≤ occ ν R univ ω := by
  set e := (isFullClock_clock_of_mem h).inv
  refine iSup_le fun n => ?_
  set m := stopTimeAt R n ω
  have hk : PCAF.killedF ν R ω n = ((e m : ℝ≥0) : ℝ≥0∞) := by
    rw [PCAF.killedF, pcafClock_eq_coe_clock h.1]; rfl
  rw [hk, occ]
  calc ((e m : ℝ≥0) : ℝ≥0∞) = ∫⁻ _t in Ioo (0 : ℝ) (e m), 1 := by
        rw [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) (e m), killVal R (univ.indicator 1) t.toNNReal (tcPath ν ω) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => le_of_eq ?_
        unfold killVal
        have h1 : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R (tcPath ν ω) := by
          rw [lt_pexit_tcPath_iff h R]
          refine lt_of_lt_of_le ?_ (coe_stopTimeAt_le R n ω)
          rw [ENNReal.coe_lt_coe, ← e.lt_iff_lt, OrderIso.apply_symm_apply, ← NNReal.coe_lt_coe,
            Real.coe_toNNReal _ ht.1.le]
          exact ht.2
        rw [indicator_of_mem (show tcPath ν ω ∈ {p : PathSpace d | ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < pexit R p} from h1)]
        simp
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), killVal R (univ.indicator 1) t.toNNReal (tcPath ν ω) :=
        lintegral_mono_set Ioo_subset_Ioi_self

omit [IsLocallyFiniteMeasure ν] in
theorem monotone_coe_stopTimeAt (R : ℝ) (ω : BrownianPath d) :
    Monotone fun n : ℕ => ((stopTimeAt R n ω : ℝ≥0) : ℝ) := by
  intro n n' hnn'
  refine NNReal.coe_le_coe.2 (ENNReal.toNNReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
    (min_le_min (by exact_mod_cast hnn') le_rfl))

omit [IsLocallyFiniteMeasure ν] in
/-- `dF'({s < τ_R}) ≤ F'_{τ_R}`. -/
theorem clockMeasure_occSet_le {ν' : Measure (Euc d)} [IsLocallyFiniteMeasure ν'] {ω : BrownianPath d}
    (h' : ClockExists ν' ω) (R : ℝ) :
    clockMeasure (pcafClock ν' ω) (occSet R univ ω) ≤ PCAF.totalMass (PCAF.killedF ν' R ω) := by
  have hsub : occSet R univ ω ⊆ Iic 0 ∪ ⋃ n : ℕ, Ioc 0 ((stopTimeAt R n ω : ℝ≥0) : ℝ) := by
    intro s hs
    rcases le_or_gt s 0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr (mem_iUnion.2 ⟨⌈s⌉₊, h0, ?_⟩)
      have h1 : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ min ((⌈s⌉₊ : ℝ≥0) : ℝ≥0∞) (exitBall R ω) := by
        refine le_min ?_ hs.1.le
        rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ h0.le]
        push_cast; exact Nat.le_ceil s
      have h2 := ENNReal.toNNReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)) h1
      rw [ENNReal.toNNReal_coe] at h2
      have h3 : s ≤ ((stopTimeAt R ⌈s⌉₊ ω : ℝ≥0) : ℝ) :=
        calc s = ((s.toNNReal : ℝ≥0) : ℝ) := (Real.coe_toNNReal _ h0.le).symm
          _ ≤ _ := NNReal.coe_le_coe.2 h2
      exact h3
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [PCAF.clockMeasure_Iic_zero h', zero_add,
    Monotone.measure_iUnion (fun n n' hnn' => Ioc_subset_Ioc le_rfl (monotone_coe_stopTimeAt R ω hnn'))]
  refine iSup_mono fun n => le_of_eq ?_
  rw [PCAF.clockMeasure_Ioc (PCAF.monotone_pcafClock ω) (PCAF.ClockExists.continuous_pcafClock h')
    (PCAF.ClockExists.pcafClock_ne_top h')]
  simp only [PCAF.pathReal, Real.toNNReal_coe, Real.toNNReal_zero, PCAF.pcafClock_zero, ENNReal.toReal_zero,
    sub_zero, PCAF.killedF]
  exact ENNReal.ofReal_toReal (PCAF.ClockExists.pcafClock_ne_top h' _)

/-- **Lemma L2A.4, the upper bound on open sets, along a path**: `∫_0^{e_D(X)} 1_U(X_t) dt ≤ F^{ν|_U}_{τ_R}`. -/
theorem occ_le_totalMass_restrict {U : Set (Euc d)} (hU : IsOpen U) {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν)
    (h' : ClockExists (ν.restrict U) ω) (R : ℝ) :
    occ ν R U ω ≤ PCAF.totalMass (PCAF.killedF (ν.restrict U) R ω) := by
  rw [occ_eq_clockMeasure h R hU.measurableSet]
  have hS := measurableSet_occSet (d := d) R MeasurableSet.univ ω
  have hev : Measurable fun u : ℝ => ω u.toNNReal := (ω.continuous.comp continuous_real_toNNReal).measurable
  have hP : MeasurableSet ((fun u : ℝ => ω u.toNNReal) ⁻¹' U) := hev hU.measurableSet
  have hset : occSet R U ω = (fun u : ℝ => ω u.toNNReal) ⁻¹' U ∩ occSet R univ ω := by
    ext s; simp [occSet, and_comm]
  have hrr : ν.restrict U = (ν.restrict U).restrict U := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_self]
  have hloc := clockMeasure_withDensity_locality_open hU hrr h.1 h'
  have hdens : ∀ (m : Measure ℝ), (m.withDensity fun u => U.indicator 1 (ω u.toNNReal)) (occSet R univ ω) =
      m ((fun u : ℝ => ω u.toNNReal) ⁻¹' U ∩ occSet R univ ω) := by
    intro m
    rw [withDensity_apply _ hS, ← Measure.restrict_apply hP, ← lintegral_indicator_one hP]
    rfl
  calc clockMeasure (pcafClock ν ω) (occSet R U ω)
      = ((clockMeasure (pcafClock ν ω)).withDensity fun u => U.indicator 1 (ω u.toNNReal)) (occSet R univ ω) := by
        rw [hdens, hset]
    _ = ((clockMeasure (pcafClock (ν.restrict U) ω)).withDensity fun u => U.indicator 1 (ω u.toNNReal))
          (occSet R univ ω) := by rw [hloc]
    _ ≤ clockMeasure (pcafClock (ν.restrict U) ω) (occSet R univ ω) := by
        rw [hdens]; exact measure_mono inter_subset_right
    _ ≤ PCAF.totalMass (PCAF.killedF (ν.restrict U) R ω) := clockMeasure_occSet_le h' R

omit [IsLocallyFiniteMeasure ν] in
theorem isKatoPB_restrict (hν : IsKatoPB ν) (U : Set (Euc d)) : IsKatoPB (ν.restrict U) := by
  obtain ⟨hlf, a, hda, ha⟩ := hν
  refine ⟨inferInstance, a, hda, fun R hR => ?_⟩
  obtain ⟨C, hC⟩ := ha R hR
  exact ⟨C, fun x hx r hr => (Measure.restrict_apply_le _ _).trans (hC x hx r hr)⟩

/-- `m₁(A) = E_x ∫_0^{e_D(X)} 1_A(X_t) dt` as an expectation over the Brownian path. -/
theorem tint_indicator_eq_lintegral_occ (R : ℝ) {A : Set (Euc d)} (hA : MeasurableSet A) (x : Euc d) :
    tint (tcKernel ν) R 1 (A.indicator 1) x = ∫⁻ ω, occ ν R A ω ∂(bm x) := by
  have hk : Measurable fun q : ℝ × BrownianPath d => killVal R (A.indicator 1) q.1.toNNReal (tcPath ν q.2) :=
    (measurable_killVal_uncurry R (measurable_one.indicator hA)).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk (measurable_tcPath.comp measurable_snd))
  have e1 : ∀ t : ℝ, ksg (tcKernel ν) R t.toNNReal (A.indicator 1) x =
      ∫⁻ ω, killVal R (A.indicator 1) t.toNNReal (tcPath ν ω) ∂(bm x) := by
    intro t
    rw [ksg, tcKernel_apply, lintegral_map (measurable_killVal R (measurable_one.indicator hA) _) measurable_tcPath]
  unfold tint
  simp_rw [Pi.one_apply, one_mul, e1]
  rw [lintegral_lintegral_swap hk.aemeasurable]
  rfl

section Hyp

variable (hd : 2 ≤ d) (hν : IsTCMeasure ν) {R : ℝ} (hR : 0 < R)
include hd hν hR

theorem greenKernel_apply_eq (x : Euc d) {A : Set (Euc d)} (hA : MeasurableSet A) :
    greenKernel ν R x A = greenPot R (ν.restrict A) x := by
  rw [← lintegral_indicator_one hA, lintegral_greenKernel ν R (measurable_one.indicator hA),
    ← lintegral_greenBall_restrict, greenPot, ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A <;> simp [hy]

/-- `m₂(ℝ^d) ≤ m₁(ℝ^d)` for `x ∈ B(0,R)`. -/
theorem greenKernel_univ_le (x : Euc d) (hx : x ∈ ball (0 : Euc d) R) :
    greenKernel ν R x univ ≤ tintKernel (tcKernel ν) R 1 x univ := by
  rw [greenKernel_apply_eq hd hν hR x MeasurableSet.univ, Measure.restrict_univ,
    tintKernel_apply R measurable_one MeasurableSet.univ, tint_indicator_eq_lintegral_occ R MeasurableSet.univ,
    ← PCAF.lintegral_totalMass_killedF hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν.1 hR hx]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x] with ω hω using totalMass_killedF_le_occ hω R

/-- `m₁(U) ≤ m₂(U)` for open `U` and `x ∈ B(0,R)`. -/
theorem tintKernel_open_le (x : Euc d) (hx : x ∈ ball (0 : Euc d) R) {U : Set (Euc d)} (hU : IsOpen U) :
    tintKernel (tcKernel ν) R 1 x U ≤ greenKernel ν R x U := by
  rw [greenKernel_apply_eq hd hν hR x hU.measurableSet, tintKernel_apply R measurable_one hU.measurableSet,
    tint_indicator_eq_lintegral_occ R hU.measurableSet,
    ← PCAF.lintegral_totalMass_killedF hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd)
      (isKatoPB_restrict hν.1 U) hR hx]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x, PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd)
    (greenBallFacts hd) (isKatoPB_restrict hν.1 U) x] with ω hω hω'
  exact occ_le_totalMass_restrict hU hω hω' R

/-- **Lemma L2A.4 as an identity of measures**: `m₁ = m₂` for `x ∈ B(0,R)`. -/
theorem tintKernel_eq_greenKernel (x : Euc d) (hx : x ∈ ball (0 : Euc d) R) :
    tintKernel (tcKernel ν) R 1 x = greenKernel ν R x := by
  have := hν.1.1
  have hS := isSchur_greenKernel hd hν.1 hR
  have := hS.isFiniteKernel
  set m₁ := tintKernel (tcKernel ν) R 1 x
  set m₂ := greenKernel ν R x
  have hle : m₁ ≤ m₂ := by
    refine Measure.le_intro fun A hA _ => ?_
    rw [Set.measure_eq_iInf_isOpen A m₂]
    refine le_iInf fun U => le_iInf fun hAU => le_iInf fun hU => ?_
    exact (measure_mono hAU).trans (tintKernel_open_le hd hν hR x hx hU)
  have h2fin : m₂ univ ≠ ⊤ := measure_ne_top _ _
  ext A hA
  refine le_antisymm (hle A) ?_
  have h1c : m₁ Aᶜ ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top m₂ _) (hle Aᶜ)
  refine ENNReal.le_of_add_le_add_right h1c ?_
  calc m₂ A + m₁ Aᶜ ≤ m₂ A + m₂ Aᶜ := add_le_add le_rfl (hle Aᶜ)
    _ = m₂ univ := measure_add_measure_compl hA
    _ ≤ m₁ univ := greenKernel_univ_le hd hν hR x hx
    _ = m₁ A + m₁ Aᶜ := (measure_add_measure_compl hA).symm

end Hyp

/-- **Lemma L2A.4** (the Green kernel of the killed LBM): `HasGreenIdentity (tcKernel ν) ν` under Hypothesis L2A.1. -/
theorem hasGreenIdentity_tcKernel (hd : 2 ≤ d) (hν : IsTCMeasure ν) : HasGreenIdentity (tcKernel ν) ν := by
  intro R hR x h hh
  by_cases hx : x ∈ ball (0 : Euc d) R
  · rw [← lintegral_tintKernel R measurable_one hh, tintKernel_eq_greenKernel hd hν hR x hx,
      lintegral_greenKernel ν R hh]
    exact (lintegral_greenBall_restrict ν R x h).symm
  · have hG0 : ∀ y, greenBall d R x y * h y = 0 := fun y => by
      rw [greenBall_of_not_mem (fun hxy => hx hxy.1), zero_mul]
    simp_rw [hG0, lintegral_zero]
    have hk0 : ∀ t : ℝ≥0, ksg (tcKernel ν) R t h x = 0 := by
      intro t
      rw [ksg, tcKernel_apply, lintegral_map (measurable_killVal R hh t) measurable_tcPath]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_bm_eval_zero x] with ω hω
      unfold killVal
      refine indicator_of_notMem (fun hlt => hx ?_) _
      have := lt_pexit_iff.1 hlt 0 zero_le
      rwa [tcPath_path_zero, hω] at this
    unfold tint
    simp [hk0]

end LBMHigherDim.Spectral
