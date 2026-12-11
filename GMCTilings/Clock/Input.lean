import GMCTilings.Clock.Cone

/-!
# `ClockInput` (block E, bridge 3 of ruling G9)

The measurable functional `clockLoc` of the field and the path; the kernel measurability of `f ↦ lbmLaw ν_f` (T1 Lemma 1.S(a)); and `clockInput : ClockInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-- The clock as a jointly measurable function of the field and the path. -/
noncomputable def clockLoc (β : ℝ) (f : DistRd d) (w : BrownianPath d) (t : ℝ≥0) : ℝ≥0 :=
  (limsup (fun k : ℕ => localClock β f ((1 / 2) ^ k) w t) atTop).toNNReal

theorem measurable_clockLoc (β : ℝ) (t : ℝ≥0) : Measurable fun p : DistRd d × BrownianPath d => clockLoc β p.1 p.2 t :=
  ENNReal.measurable_toNNReal.comp (Measurable.limsup fun k => measurable_localClock β (dyadic_pos k) t)

theorem clockLoc_eq {β : ℝ} {f : DistRd d} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (hf : IsGMCLimit β f ν) {w : BrownianPath d} (hw : ClockExists ν w)
    (t : ℝ≥0) : clockLoc β f w t = clock ν w t := by
  have ht : Tendsto (fun k : ℕ => localClock β f ((1 / 2) ^ k) w t) atTop (𝓝 (ENNReal.ofReal (clock ν w t))) := by
    refine (ENNReal.tendsto_ofReal (hw.tendsto t)).congr fun k => ?_
    exact (localClock_of_isGMCLimit hf (dyadic_pos k) w t).symm
  unfold clockLoc
  rw [ht.limsup_eq]
  simp

/-- The pairs along which `clockLoc` is a full clock, read at rational times. -/
def GoodPair (β : ℝ) : Set (DistRd d × BrownianPath d) :=
  {p | (∀ q q' : ℚ, 0 ≤ q → q < q' → clockLoc β p.1 p.2 (q : ℝ).toNNReal < clockLoc β p.1 p.2 (q' : ℝ).toNNReal) ∧
    ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)}

theorem measurableSet_goodPair (β : ℝ) : MeasurableSet (GoodPair β : Set (DistRd d × BrownianPath d)) := by
  have h1 : MeasurableSet {p : DistRd d × BrownianPath d |
      ∀ q q' : ℚ, 0 ≤ q → q < q' → clockLoc β p.1 p.2 (q : ℝ).toNNReal < clockLoc β p.1 p.2 (q' : ℝ).toNNReal} := by
    have e : {p : DistRd d × BrownianPath d | ∀ q q' : ℚ, 0 ≤ q → q < q' → clockLoc β p.1 p.2 (q : ℝ).toNNReal < clockLoc β p.1 p.2 (q' : ℝ).toNNReal} =
        ⋂ q : ℚ, ⋂ q' : ℚ, {p | 0 ≤ q → q < q' → clockLoc β p.1 p.2 (q : ℝ).toNNReal < clockLoc β p.1 p.2 (q' : ℝ).toNNReal} := by
      ext p
      simp
    rw [e]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
    by_cases hq : 0 ≤ q ∧ q < q'
    · simpa [hq.1, hq.2] using measurableSet_lt (measurable_clockLoc β _) (measurable_clockLoc β _)
    · have : {p : DistRd d × BrownianPath d | 0 ≤ q → q < q' → clockLoc β p.1 p.2 (q : ℝ).toNNReal < clockLoc β p.1 p.2 (q' : ℝ).toNNReal} = univ := by
        ext p
        simp only [mem_setOf_eq, mem_univ, iff_true]
        intro h1 h2
        exact absurd ⟨h1, h2⟩ hq
      rw [this]
      exact MeasurableSet.univ
  have h2 : MeasurableSet {p : DistRd d × BrownianPath d | ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)} := by
    have e : {p : DistRd d × BrownianPath d | ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)} =
        ⋂ n : ℕ, ⋃ m : ℕ, {p | (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)} := by
      ext p
      simp
    rw [e]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => measurableSet_le measurable_const (measurable_clockLoc β _)
  exact h1.inter h2

/-- Along a good pair, the clock is full. -/
theorem isFullClock_of_mem_goodPair {β : ℝ} {f : DistRd d} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (hf : IsGMCLimit β f ν) {w : BrownianPath d} (hw : ClockExists ν w)
    (hp : (f, w) ∈ (GoodPair β : Set (DistRd d × BrownianPath d))) : IsFullClock (clock ν w) := by
  obtain ⟨h1, h2⟩ := hp
  simp only [clockLoc_eq hf hw] at h1 h2
  refine ⟨hw.clock_zero, hw.continuous, fun a b hab => ?_, tendsto_atTop_atTop.2 fun b => ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hab'
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hs2
    have hs0 : (0 : ℝ) ≤ s := a.coe_nonneg.trans hs1.le
    have hs0' : 0 ≤ s := by exact_mod_cast hs0
    have hst : s < t := by exact_mod_cast ht1
    have h3 := h1 s t hs0' hst
    have h4 := hw.monotone ((Real.le_toNNReal_iff_coe_le hs0).2 hs1.le)
    have h5 := hw.monotone (Real.toNNReal_le_iff_le_coe.2 ht2.le)
    exact h4.trans_lt (h3.trans_le h5)
  · obtain ⟨n, hn⟩ := exists_nat_ge b
    obtain ⟨m, hm⟩ := h2 n
    exact ⟨(m : ℝ≥0), fun a ha => hn.trans (hm.trans (hw.monotone ha))⟩

/-- Along a full clock, the pair is good. -/
theorem mem_goodPair_of_isFullClock {β : ℝ} {f : DistRd d} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] (hf : IsGMCLimit β f ν) {w : BrownianPath d} (hw : ClockExists ν w)
    (hF : IsFullClock (clock ν w)) : (f, w) ∈ (GoodPair β : Set (DistRd d × BrownianPath d)) := by
  refine ⟨fun q q' hq hqq => ?_, fun n => ?_⟩
  · simp only [clockLoc_eq hf hw]
    refine hF.strict ?_
    rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (by exact_mod_cast hq)]
    exact_mod_cast hqq
  · obtain ⟨T, hT⟩ := (tendsto_atTop.1 hF.tendsto (n : ℝ≥0)).exists
    obtain ⟨m, hm⟩ := exists_nat_ge T
    refine ⟨m, ?_⟩
    simp only [clockLoc_eq hf hw]
    exact hT.trans (hF.strict.monotone hm)

/-! ### The law of the LBM as a kernel of the field -/

/-- The dense times. -/
noncomputable def denseT (i : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 i

/-- The inverse of the clock, read along the dense times. -/
noncomputable def invLoc (β : ℝ) (p : DistRd d × BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  open Classical in
  ⨅ i, if t < clockLoc β p.1 p.2 (denseT i) then ((denseT i : ℝ≥0) : ℝ≥0∞) else ⊤

theorem measurable_invLoc (β : ℝ) (t : ℝ≥0) : Measurable fun p : DistRd d × BrownianPath d => invLoc β p t := by
  classical
  refine Measurable.iInf fun i => ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_clockLoc β _)) measurable_const measurable_const

/-- The time-changed path at the dense times. -/
noncomputable def evalLoc (β : ℝ) (p : DistRd d × BrownianPath d) (i : ℕ) : Euc d := p.2 (invLoc β p (denseT i)).toNNReal

theorem measurable_evalLoc (β : ℝ) : Measurable (evalLoc (d := d) β) := by
  refine measurable_pi_iff.2 fun i => ?_
  have hc : Continuous fun q : BrownianPath d × ℝ≥0 => q.1 q.2 := continuous_eval
  exact hc.measurable.comp (measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp (measurable_invLoc β _)))

/-- `ι(γ) = (γ(u_i))_i`. -/
noncomputable def denseEval (γ : PathSpace d) (i : ℕ) : Euc d := γ.path (denseT i)

/-- A map into `PathSpace` is measurable as soon as its values at the dense times are. -/
theorem measurable_of_denseT {α : Type*} [MeasurableSpace α] {g : α → PathSpace d} (h : ∀ i, Measurable fun a => (g a).path (denseT i)) : Measurable g := by
  refine PathSpace.measurable_iff_eval.2 fun t => ?_
  obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 (TopologicalSpace.denseRange_denseSeq ℝ≥0 t)
  choose v hv using hw
  have hv' : Tendsto (fun k => denseT (v k)) atTop (𝓝 t) := by
    have : (fun k => denseT (v k)) = w := funext hv
    rwa [this]
  refine measurable_of_tendsto_metrizable (f := fun k a => (g a).path (denseT (v k))) (fun k => h (v k)) ?_
  refine tendsto_pi_nhds.2 fun a => ?_
  exact (g a).path.continuous.continuousAt.tendsto.comp hv'

/-- The σ-algebra of `PathSpace` is generated by the evaluations at the dense times. -/
theorem exists_preimage_denseEval {E : Set (PathSpace d)} (hE : MeasurableSet E) :
    ∃ E' : Set (ℕ → Euc d), MeasurableSet E' ∧ denseEval ⁻¹' E' = E := by
  have hid := @measurable_of_denseT d (PathSpace d) (MeasurableSpace.comap denseEval MeasurableSpace.pi) id fun i =>
    (measurable_pi_apply i).comp (comap_measurable denseEval)
  exact hid hE

theorem measurable_denseEval : Measurable (denseEval (d := d)) :=
  measurable_pi_iff.2 fun i => (PathSpace.measurable_eval (denseT i))

section Kernel

variable {β : ℝ} {f : DistRd d} {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {w : BrownianPath d}

/-- Along a good pair, `evalLoc` is the time-changed path. -/
theorem denseEval_lbmPath (hf : IsGMCLimit β f ν) (hw : ClockExists ν w) (hF : IsFullClock (clock ν w)) :
    denseEval (lbmPath ν w) = evalLoc β (f, w) := by
  classical
  funext i
  have hA : clockLoc β f w = clock ν w := funext fun t => clockLoc_eq hf hw t
  have hF' : IsFullClock (clockLoc β f w) := by rwa [hA]
  have hinv : invLoc β (f, w) (denseT i) = denseInverse (clockLoc β f) univ w (denseT i) := by
    rw [denseInverse, pathExitTime_univ, min_top_right]
    rfl
  have h2 := denseInverse_eq_inverseTime (A := clockLoc β f) (D := univ) (f := w) hF'.cont (denseT i)
  unfold denseEval evalLoc
  rw [lbmPath_path_apply hF]
  simp only
  rw [hinv, h2, inverseTime, pathExitTime_univ, min_top_right, hF'.iInf_lt_eq, ENNReal.toNNReal_coe]
  congr 1
  apply hF'.strict.injective
  rw [hF'.apply_symm, hA, hF.apply_symm]

end Kernel

section Cone

variable {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
  (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P)

/-- The measurable set of fields where the clock is full from `0`, almost surely. -/
def goodFields (d : ℕ) (β : ℝ) : Set (DistRd d) :=
  {f | f ∈ gmcGood (d := d) β ((d : ℝ) - 3 / 4) (2 * d + 1) ∧
    euclideanWienerLaw d (Prod.mk f ⁻¹' (GoodPair β : Set (DistRd d × BrownianPath d))ᶜ) = 0}

theorem measurableSet_goodFields (hd : 3 ≤ d) (β : ℝ) : MeasurableSet (goodFields d β) := by
  have hR : (0 : ℝ) ≤ (d : ℝ) - 3 / 4 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (measurableSet_gmcGood β hR _).inter ?_
  have hm := measurable_measure_prodMk_left (ν := euclideanWienerLaw d) (measurableSet_goodPair (d := d) β).compl
  exact hm (measurableSet_singleton 0)

include hγ H in
theorem ae_mem_goodFields : ∀ᵐ f ∂(P.map h), f ∈ goodFields d (alpha d γ) := by
  refine (ae_map_iff (p := fun f => f ∈ goodFields d (alpha d γ)) H.measurable.aemeasurable (measurableSet_goodFields hγ.three_le _)).2 ?_
  filter_upwards [ae_isFullClock_cone hγ H, ae_mem_gmcGood_alpha hγ H] with ω h1 h2
  refine ⟨h2, ?_⟩
  have hg := gmc_isGMCLimit h2.1
  have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := hg.1
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1 0] with w hw
  rw [pathFrom_zero] at hw
  simp only [mem_preimage, mem_compl_iff, not_not]
  exact mem_goodPair_of_isFullClock hg hw.1 hw.2

/-- Along a good field, the clock from `0` is full, almost surely. -/
theorem ae_of_mem_goodFields (hd : 3 ≤ d) {β : ℝ} {f : DistRd d} (hf : f ∈ goodFields d β) :
    ∀ᵐ w ∂euclideanWienerLaw d, ClockExists (gmc β f) w ∧ IsFullClock (clock (gmc β f) w) := by
  have hg := gmc_isGMCLimit hf.1.1
  have hlf : IsLocallyFiniteMeasure (gmc β f : Measure (Euc d)) := hg.1
  have hdec := isLocallyDecaying_of_mem_gmcGood hf.1
  have hex := ae_clockExists (ν := gmc β f) (by omega) (by norm_num) hdec (0 : Euc d)
  have hp := measure_eq_zero_iff_ae_notMem.1 hf.2
  filter_upwards [hex, hp] with w h1 h2
  rw [pathFrom_zero] at h1
  simp only [mem_preimage, mem_compl_iff, not_not] at h2
  exact ⟨h1, isFullClock_of_mem_goodPair hg h1 h2⟩

include hγ H in
/-- **The kernel measurability of `f ↦ lbmLaw ν_f`** (T1 Lemma 1.S(a)). -/
theorem aemeasurable_lbmLaw_cone : AEMeasurable (fun f => lbmLaw (gmc (alpha d γ) f)) (P.map h) := by
  classical
  have hd := hγ.three_le
  set S := goodFields d (alpha d γ) with hS
  have hSm : MeasurableSet S := measurableSet_goodFields hd _
  let κ : DistRd d → Measure (PathSpace d) := fun f => if f ∈ S then lbmLaw (gmc (alpha d γ) f) else 0
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    obtain ⟨E', hE'm, hE'⟩ := exists_preimage_denseEval hE
    have hpre : MeasurableSet (evalLoc (d := d) (alpha d γ) ⁻¹' E') := measurable_evalLoc _ hE'm
    have hg : Measurable fun f => euclideanWienerLaw d (Prod.mk f ⁻¹' (evalLoc (d := d) (alpha d γ) ⁻¹' E')) :=
      measurable_measure_prodMk_left hpre
    have hk : (fun f => κ f E) = S.indicator fun f => euclideanWienerLaw d (Prod.mk f ⁻¹' (evalLoc (d := d) (alpha d γ) ⁻¹' E')) := by
      funext f
      by_cases hf : f ∈ S
      · simp only [κ, hf, if_true, indicator_of_mem]
        have hae := ae_of_mem_goodFields hd hf
        have hg1 := gmc_isGMCLimit hf.1.1
        have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) f : Measure (Euc d)) := hg1.1
        have hmeas := aemeasurable_lbmPath_of_ae hae
        unfold lbmLaw
        rw [Measure.map_apply_of_aemeasurable hmeas hE]
        refine measure_congr ?_
        filter_upwards [hae] with w hw
        refine propext ?_
        change lbmPath _ w ∈ E ↔ evalLoc (alpha d γ) (f, w) ∈ E'
        rw [← hE', ← denseEval_lbmPath hg1 hw.1 hw.2]
        rfl
      · simp [κ, hf]
    rw [hk]
    exact hg.indicator hSm
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [ae_mem_goodFields hγ H] with f hf
  simp [κ, hS, hf]

end Cone

/-- **`ClockInput`** (block E, bridge 3 of ruling G9). -/
theorem clockInput : ClockInput where
  clock_spec := by
    intro d γ hγ Ω _ P _ h H
    filter_upwards [ae_isFullClock_cone hγ H] with ω hω x
    filter_upwards [hω x] with w hw
    exact ⟨hw.2.zero, hw.2.cont, hw.2.strict, hw.2.tendsto⟩
  aemeasurable_lbmPath := by
    intro d γ hγ Ω _ P _ h H
    filter_upwards [ae_isFullClock_cone hγ H, ae_mem_gmcGood_alpha hγ H] with ω hω hg
    have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := (gmc_isGMCLimit hg.1).1
    refine aemeasurable_lbmPath_of_ae ?_
    filter_upwards [hω 0] with w hw
    rwa [pathFrom_zero] at hw
  aemeasurable_lbmLaw := by
    intro d γ hγ Ω _ P _ h H
    exact aemeasurable_lbmLaw_cone hγ H
  pcaf_eq := by
    intro d γ hγ Ω _ P _ h H
    filter_upwards [ae_mem_gmcGood_alpha hγ H] with ω hg D hD hDb x hx
    have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := (gmc_isGMCLimit hg.1).1
    exact ae_measurePCAF_eq_pwClock' (by have := hγ.three_le; omega) (by norm_num) (isLocallyDecaying_of_mem_gmcGood hg) hD hDb hx
  full_support := by
    intro d γ hγ Ω _ P _ h H
    filter_upwards [ae_mem_gmcGood_alpha hγ H, ae_isFullClock_cone hγ H] with ω hg hfull D hD hDb x hx
    have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := (gmc_isGMCLimit hg.1).1
    filter_upwards [ae_measurePCAF_eq_pwClock' (by have := hγ.three_le; omega) (by norm_num) (isLocallyDecaying_of_mem_gmcGood hg) hD hDb hx,
      hfull x, ae_startAt_zero x] with w hpw hF h0 t ht
    rw [hpw t]
    unfold pwClock
    rw [halfSpeed_startAt]
    obtain ⟨t₀, ht₀, hle⟩ := exists_pos_le_pathExitTime hD (f := startAt x w) (by rw [h0]; exact hx)
    have hmin : (0 : ℝ≥0) < min t t₀ := lt_min ht ht₀
    have hle2 : min t t₀ ≤ (min (t : ℝ≥0∞) (pathExitTime D (startAt x w))).toNNReal := by
      have hcoe : ((min t t₀ : ℝ≥0) : ℝ≥0∞) ≤ min (t : ℝ≥0∞) (pathExitTime D (startAt x w)) := by
        rw [ENNReal.coe_min]
        exact min_le_min le_rfl hle
      have hne : min (t : ℝ≥0∞) (pathExitTime D (startAt x w)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      have := ENNReal.toNNReal_mono hne hcoe
      rwa [ENNReal.toNNReal_coe] at this
    have hpos : 0 < 2 * (min (t : ℝ≥0∞) (pathExitTime D (startAt x w))).toNNReal := by
      exact mul_pos (by norm_num) (hmin.trans_le hle2)
    have := hF.2.strict hpos
    rwa [hF.2.zero] at this
  target_eq := by
    intro d γ hγ Ω _ P _ h H
    filter_upwards [ae_mem_gmcGood_alpha hγ H, ae_isFullClock_cone hγ H] with ω hg hfull U D hS h0
    have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := (gmc_isGMCLimit hg.1).1
    have hd := hγ.three_le
    filter_upwards [ae_measurePCAF_eq_pwClock' (by omega) (by norm_num) (isLocallyDecaying_of_mem_gmcGood hg) hS.isOpen_D hS.bounded_D h0,
      hfull 0, ae_pathExitTime_ne_top (by omega) hS.bounded_D 0] with w hpw hF hτ
    have hUo : IsOpen U := hS.lipschitz.1.1
    have hUD : U ⊆ D := subset_closure.trans hS.closure_subset
    have := targetPath_eq_stoppedPath (A := measurePCAF ((2 : ℝ≥0∞) • (gmc (alpha d γ) (h ω)).restrict D) D) hUo hS.isOpen_D hUD hF.2 hτ hpw
    rw [pathFrom_zero] at this
    exact this

end GMCTilings
