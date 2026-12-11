import ParameterizedWalk.Prototype.Revuz
import BouRabeeGwynne.BrownianStoppingHistory
import BouRabeeGwynne.BrownianFiniteExit
import BouRabeeGwynne.BrownianExitStoppingTime
import BouRabeeGwynne.BrownianHarmonicExit
import BouRabeeGwynne.ContinuousExitProperties

/-!
# The speed-2 Brownian motion: filtration, exit times, strong Markov property

Paper §9, blueprint W5 Convention 9.0(a), ruling W8: `B_t = W_{2t}`, realised as `startAt x ω = x + ω(2·)` under BRG's
`euclideanWienerLaw d`. This file holds thin wrappers over BRG:

* `speedTwoFiltration d`: `F_t = σ(ω_r : r ≤ 2t)`, which is the natural filtration of `B` from any `x`
  (`speedTwoFiltration_eq_iSup_comap`);
* `isStoppingTime_two_mul`, `measurableSpace_two_mul`: stopping times of `B` are half the stopping times of `W`;
* `pathExitTime_startAt`: `τ_U(B) = τ_U(W)/2`; `isStoppingTime_pathExitTime`, `ae_pathExitTime_ne_top`;
* the Markov property in the "history and future" form (`lintegral_history_future`, `integral_history_future`);
* `lintegral_mul_shift_startAt`, `integral_mul_shift_startAt`: **the strong Markov property of `B`**,
  `E_x[g F(θ_τ B)] = E_x[g E_{B_τ}[F]]` for `g` measurable at `τ`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

@[simp] lemma startAt_apply (x : Euc d) (ω : BrownianPath d) (t : ℝ≥0) :
    startAt x ω t = x + ω (2 * t) := rfl

@[simp] lemma shiftPath_apply (s : ℝ≥0) (f : BrownianPath d) (t : ℝ≥0) :
    shiftPath s f t = f (s + t) := rfl

/-- `B_0 = x` almost surely. -/
lemma ae_startAt_zero (x : Euc d) : ∀ᵐ ω ∂euclideanWienerLaw d, startAt x ω 0 = x := by
  filter_upwards [standardBrownianLaw_eval_zero_ae (isStandardBrownianLaw_euclideanWienerLaw d)]
    with ω hω
  simp [hω]

lemma measurable_startAt_uncurry :
    Measurable fun p : Euc d × BrownianPath d => startAt p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  change Measurable fun p : Euc d × BrownianPath d => p.1 + p.2 (2 * t)
  exact measurable_fst.add ((continuous_eval_const (2 * t)).measurable.comp measurable_snd)

lemma measurable_startAt (x : Euc d) : Measurable (startAt (d := d) x) :=
  measurable_startAt_uncurry.comp (measurable_const.prodMk measurable_id)

/-! ### The filtration of `B` -/

/-- The filtration `F_t = σ(ω_r : r ≤ 2t)` of `B_t = x + ω(2t)`. -/
noncomputable def speedTwoFiltration (d : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (BrownianPath d)) where
  seq t := brownianNaturalFiltration d (2 * t)
  mono' := fun _ _ h => (brownianNaturalFiltration d).mono (mul_le_mul_right h 2)
  le' := fun _ => (brownianNaturalFiltration d).le _

lemma speedTwoFiltration_apply (t : ℝ≥0) :
    speedTwoFiltration d t = brownianNaturalFiltration d (2 * t) := rfl

lemma measurable_eval_natural {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[brownianNaturalFiltration d t] fun ω : BrownianPath d => ω s :=
  (comap_measurable fun ω : BrownianPath d => ω s).mono (le_iSup₂_of_le s hst le_rfl) le_rfl

/-- `B_s` is `F_t`-measurable for `s ≤ t`. -/
lemma measurable_startAt_apply (x : Euc d) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[speedTwoFiltration d t] fun ω : BrownianPath d => startAt x ω s :=
  measurable_const.add (measurable_eval_natural (mul_le_mul_right hst 2))

/-- `F_t` is the natural filtration of `B` started from any point `x`. -/
theorem speedTwoFiltration_eq_iSup_comap (x : Euc d) (t : ℝ≥0) :
    speedTwoFiltration d t =
      ⨆ s ≤ t, MeasurableSpace.comap (fun ω : BrownianPath d => startAt x ω s) inferInstance := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [← measurable_iff_comap_le]
    have h2 : r / 2 ≤ t := by
      have hr' : r ≤ 2 * t := hr
      rw [div_le_iff₀ (by norm_num : (0 : ℝ≥0) < 2), mul_comm]
      exact hr'
    have hB : Measurable[⨆ s ≤ t, MeasurableSpace.comap
        (fun ω : BrownianPath d => startAt x ω s) inferInstance]
        (fun ω : BrownianPath d => startAt x ω (r / 2)) :=
      (comap_measurable fun ω : BrownianPath d => startAt x ω (r / 2)).mono
        (le_iSup₂_of_le (r / 2) h2 le_rfl) le_rfl
    have heq : (fun ω : BrownianPath d => ω r) = fun ω => startAt x ω (r / 2) - x := by
      funext ω
      have : 2 * (r / 2) = r := by field_simp
      simp [this]
    have hgoal : Measurable[⨆ s ≤ t, MeasurableSpace.comap
        (fun ω : BrownianPath d => startAt x ω s) inferInstance]
        (fun ω : BrownianPath d => ω r) := by
      rw [heq]
      exact hB.sub measurable_const
    exact hgoal
  · refine iSup₂_le fun s hs => ?_
    rw [← measurable_iff_comap_le]
    exact measurable_startAt_apply x hs

/-! ### Stopping times of `B` and of `W` -/

lemma two_mul_le_iff_le_div (a : ℝ≥0∞) (r : ℝ≥0) : 2 * a ≤ (r : ℝ≥0∞) ↔ a ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hco : ((r / 2 : ℝ≥0) : ℝ≥0∞) * 2 = r := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
    congr 1
    field_simp
  constructor
  · intro h
    have h' : a * 2 ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞) * 2 := by rw [hco, mul_comm]; exact h
    exact (ENNReal.mul_le_mul_iff_left (by norm_num) (by norm_num)).mp h'
  · intro h
    rw [← hco, mul_comm]
    gcongr

/-- A stopping time `τ` of `B` gives the stopping time `2τ` of `W`. -/
lemma isStoppingTime_two_mul {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (speedTwoFiltration d) τ) :
    IsStoppingTime (brownianNaturalFiltration d) (fun ω => (2 * τ ω : ℝ≥0∞)) := by
  intro r
  have h := hτ (r / 2)
  have h2 : 2 * (r / 2) = r := by field_simp
  rw [speedTwoFiltration_apply, h2] at h
  convert h using 1
  ext ω
  exact two_mul_le_iff_le_div (τ ω) r

/-- The stopping σ-algebra of `τ` for `B` is that of `2τ` for `W`. -/
theorem measurableSpace_two_mul {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (speedTwoFiltration d) τ) :
    hτ.measurableSpace = (isStoppingTime_two_mul hτ).measurableSpace := by
  refine MeasurableSpace.ext fun A => ?_
  have hsup : (⨆ t, speedTwoFiltration d t) = ⨆ t, brownianNaturalFiltration d t := by
    refine le_antisymm (iSup_le fun t => le_iSup_of_le (2 * t) le_rfl)
      (iSup_le fun r => le_iSup_of_le (r / 2) ?_)
    have h2 : 2 * (r / 2) = r := by field_simp
    rw [speedTwoFiltration_apply, h2]
  rw [hτ.measurableSet, (isStoppingTime_two_mul hτ).measurableSet, hsup]
  refine and_congr_right fun _ => ⟨fun h r => ?_, fun h r => ?_⟩
  · have h0 := h (r / 2)
    have h2 : 2 * (r / 2) = r := by field_simp
    rw [speedTwoFiltration_apply, h2] at h0
    convert h0 using 2
    ext ω
    exact two_mul_le_iff_le_div (τ ω) r
  · have h0 := h (2 * r)
    rw [speedTwoFiltration_apply]
    convert h0 using 2
    ext ω
    have h2 : (2 * r) / 2 = r := by field_simp
    have := two_mul_le_iff_le_div (τ ω) (2 * r)
    rw [h2] at this
    exact this.symm

lemma toNNReal_two_mul (a : ℝ≥0∞) : (2 * a).toNNReal = 2 * a.toNNReal := by
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [ENNReal.toNNReal_mul, h2, ENNReal.toNNReal_coe]

/-- `B_τ` is measurable at the stopping time `τ`. -/
theorem measurable_startAt_stopping {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (speedTwoFiltration d) τ) (x : Euc d) :
    Measurable[hτ.measurableSpace] fun ω => startAt x ω (τ ω).toNNReal := by
  have h := measurable_brownianPosition_stopping (isStoppingTime_two_mul hτ) x
  rw [← measurableSpace_two_mul hτ] at h
  simpa only [startAt_apply, toNNReal_two_mul] using h

/-! ### Exit times -/

theorem pathExitTime_startAt (U : Set (Euc d)) (x : Euc d) (ω : BrownianPath d) :
    2 * pathExitTime U (startAt x ω) = continuousExitTime U x ω := by
  have h2 : (2 : ℝ≥0∞) * (continuousExitTime U x ω / 2) = continuousExitTime U x ω :=
    ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  apply le_antisymm
  · refine le_iInf fun t => ?_
    have hout : (0 : Euc d) + startAt x ω ((t : ℝ≥0) / 2) ∉ U := by
      have : 2 * ((t : ℝ≥0) / 2) = t := by field_simp
      simpa [this] using t.2
    have hle : pathExitTime U (startAt x ω) ≤ (((t : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) :=
      continuousExitTime_le_of_not_mem hout
    exact (two_mul_le_iff_le_div _ _).mpr hle
  · rw [← h2]
    gcongr
    refine le_iInf fun t => ?_
    have hout : x + ω (2 * (t : ℝ≥0)) ∉ U := by
      have := t.2
      simpa using this
    have hle : continuousExitTime U x ω ≤ ((2 * (t : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
      continuousExitTime_le_of_not_mem hout
    rw [ENNReal.coe_mul] at hle
    refine ENNReal.div_le_of_le_mul ?_
    simpa [mul_comm] using hle

/-- The exit time of `B` from an open set is a stopping time. -/
theorem isStoppingTime_pathExitTime {U : Set (Euc d)} (hU : IsOpen U) (x : Euc d) :
    IsStoppingTime (speedTwoFiltration d) fun ω => pathExitTime U (startAt x ω) := by
  intro t
  have h := isStoppingTime_continuousExitTime hU x (2 * t)
  rw [speedTwoFiltration_apply]
  convert h using 1
  ext ω
  have hkey := two_mul_le_iff_le_div (pathExitTime U (startAt x ω)) (2 * t)
  have h2 : (2 * t) / 2 = t := by field_simp
  rw [h2, pathExitTime_startAt] at hkey
  exact hkey.symm

/-- The exit time of `B` from a bounded set is finite almost surely. -/
theorem ae_pathExitTime_ne_top (hd : 1 ≤ d) {U : Set (Euc d)} (hU : Bornology.IsBounded U) (x : Euc d) :
    ∀ᵐ ω ∂euclideanWienerLaw d, pathExitTime U (startAt x ω) ≠ ⊤ := by
  filter_upwards [standardBrownianLaw_ae_finiteExit hd
    (isStandardBrownianLaw_euclideanWienerLaw d) hU x] with ω hω
  intro htop
  rw [← pathExitTime_startAt, htop] at hω
  simp at hω

lemma mem_of_lt_pathExitTime {U : Set (Euc d)} {f : BrownianPath d} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < pathExitTime U f) : f t ∈ U := by
  have := mem_of_lt_continuousExitTime ht
  simpa using this

/-- Up to its exit time, a path started in the open set `U` stays in the closure of `U`. -/
lemma mem_closure_of_le_pathExitTime {U : Set (Euc d)} (hU : IsOpen U) {f : BrownianPath d}
    (h0 : f 0 ∈ U) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ pathExitTime U f) : f t ∈ closure U := by
  rcases ht.lt_or_eq with hlt | heq
  · exact subset_closure (mem_of_lt_pathExitTime hlt)
  · have hfin : continuousExitTime U 0 f ≠ ⊤ := by
      change pathExitTime U f ≠ ⊤
      rw [← heq]
      exact ENNReal.coe_ne_top
    have hfr := continuousExitTime_mem_frontier (z := 0) hU (by simpa using h0) hfin
    have htval : (continuousExitTime U 0 f).toNNReal = t := by
      change (pathExitTime U f).toNNReal = t
      rw [← heq]
      simp
    rw [htval] at hfr
    have := frontier_subset_closure hfr
    simpa using this

/-- The exit time after a time shift: `s + τ_U(θ_s f) = τ_U(f)` for `s < τ_U(f)`. -/
theorem add_pathExitTime_shiftPath {U : Set (Euc d)} {f : BrownianPath d} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < pathExitTime U f) :
    (s : ℝ≥0∞) + pathExitTime U (shiftPath s f) = pathExitTime U f := by
  apply le_antisymm
  · refine le_iInf fun t => ?_
    have hout : f (t : ℝ≥0) ∉ U := by simpa using t.2
    have hst : s ≤ (t : ℝ≥0) := by
      by_contra hlt
      exact hout (mem_of_lt_pathExitTime
        ((ENNReal.coe_lt_coe.mpr (lt_of_not_ge hlt)).trans hs))
    have hle : pathExitTime U (shiftPath s f) ≤ (((t : ℝ≥0) - s : ℝ≥0) : ℝ≥0∞) := by
      refine continuousExitTime_le_of_not_mem ?_
      simpa [shiftPath_apply, add_tsub_cancel_of_le hst] using hout
    calc (s : ℝ≥0∞) + pathExitTime U (shiftPath s f)
        ≤ (s : ℝ≥0∞) + (((t : ℝ≥0) - s : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = ((t : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add, add_tsub_cancel_of_le hst]
  · rw [← tsub_le_iff_left]
    refine le_iInf fun r => ?_
    rw [tsub_le_iff_left]
    have hout : f (s + (r : ℝ≥0)) ∉ U := by simpa [shiftPath_apply] using r.2
    have hle : pathExitTime U f ≤ ((s + (r : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
      continuousExitTime_le_of_not_mem (by simpa using hout)
    simpa using hle

/-! ### The Markov property -/

/-- The Markov property of `W` at an a.s. finite stopping time, in the form "history and future", for nonnegative
functionals. (Fubini for BRG's joint law `standardBrownianLaw_stopping_history_joint`.) -/
theorem lintegral_history_future {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (brownianNaturalFiltration d) τ)
    (hfin : ∀ᵐ ω ∂euclideanWienerLaw d, τ ω ≠ ⊤)
    {H : Type*} [MeasurableSpace H] {history : BrownianPath d → H}
    (hhist : Measurable[hτ.measurableSpace] history)
    {G : H × BrownianPath d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (history ω, shiftedBrownianPath (τ ω).toNNReal ω) ∂euclideanWienerLaw d =
      ∫⁻ ω, ∫⁻ ω', G (history ω, ω') ∂euclideanWienerLaw d ∂euclideanWienerLaw d := by
  have hjoint := standardBrownianLaw_stopping_history_joint
    (isStandardBrownianLaw_euclideanWienerLaw d) hτ hfin hhist
  have hmH : Measurable history := hhist.mono hτ.measurableSpace_le le_rfl
  have hmF : Measurable fun ω => shiftedBrownianPath (τ ω).toNNReal ω :=
    measurable_variable_shiftedBrownianPath (ENNReal.measurable_toNNReal.comp hτ.measurable')
  have h1 := lintegral_map (μ := euclideanWienerLaw d) hG (hmH.prodMk hmF)
  rw [hjoint, lintegral_prod _ hG.aemeasurable,
    lintegral_map (Measurable.lintegral_prod_right' hG) hmH] at h1
  exact h1.symm

/-- The Markov property of `W` at an a.s. finite stopping time for bounded measurable functionals. -/
theorem integral_history_future {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (brownianNaturalFiltration d) τ)
    (hfin : ∀ᵐ ω ∂euclideanWienerLaw d, τ ω ≠ ⊤)
    {H : Type*} [MeasurableSpace H] {history : BrownianPath d → H}
    (hhist : Measurable[hτ.measurableSpace] history)
    {G : H × BrownianPath d → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ p, |G p| ≤ C) :
    ∫ ω, G (history ω, shiftedBrownianPath (τ ω).toNNReal ω) ∂euclideanWienerLaw d =
      ∫ ω, ∫ ω', G (history ω, ω') ∂euclideanWienerLaw d ∂euclideanWienerLaw d := by
  have hjoint := standardBrownianLaw_stopping_history_joint
    (isStandardBrownianLaw_euclideanWienerLaw d) hτ hfin hhist
  have hmH : Measurable history := hhist.mono hτ.measurableSpace_le le_rfl
  have hmF : Measurable fun ω => shiftedBrownianPath (τ ω).toNNReal ω :=
    measurable_variable_shiftedBrownianPath (ENNReal.measurable_toNNReal.comp hτ.measurable')
  have hsm : StronglyMeasurable G := hG.stronglyMeasurable
  have hprob : IsProbabilityMeasure ((euclideanWienerLaw d).map history) :=
    (Measure.isProbabilityMeasure_map_iff hmH.aemeasurable).mpr inferInstance
  have hint : Integrable G (((euclideanWienerLaw d).map history).prod (euclideanWienerLaw d)) :=
    Integrable.of_bound hsm.aestronglyMeasurable C (Eventually.of_forall hC)
  have h1 : ∫ ω, G (history ω, shiftedBrownianPath (τ ω).toNNReal ω) ∂euclideanWienerLaw d =
      ∫ p, G p ∂((euclideanWienerLaw d).map fun ω =>
        (history ω, shiftedBrownianPath (τ ω).toNNReal ω)) :=
    (integral_map (hmH.prodMk hmF).aemeasurable hsm.aestronglyMeasurable).symm
  rw [h1, hjoint, integral_prod _ hint, integral_map hmH.aemeasurable
    hsm.integral_prod_right'.aestronglyMeasurable]

/-- The pathwise identity behind the Markov property of `B`: the path of `B` after time `s` is `B` started from `B_s`,
driven by the Brownian increments after time `2s`. -/
lemma shiftPath_startAt (s : ℝ≥0) (x : Euc d) (ω : BrownianPath d) :
    shiftPath s (startAt x ω) = startAt (startAt x ω s) (shiftedBrownianPath (2 * s) ω) := by
  refine ContinuousMap.ext fun t => ?_
  change x + ω (2 * (s + t)) = (x + ω (2 * s)) + (ω (2 * s + 2 * t) - ω (2 * s))
  rw [mul_add]
  abel

/-- **The strong Markov property of `B`**, for nonnegative functionals of the future path and nonnegative `g` measurable
at the a.s. finite stopping time `τ`: `E_x[g F(θ_τ B)] = E_x[g E_{B_τ}[F]]`. -/
theorem lintegral_mul_shift_startAt {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (speedTwoFiltration d) τ)
    (hfin : ∀ᵐ ω ∂euclideanWienerLaw d, τ ω ≠ ⊤) (x : Euc d)
    {g : BrownianPath d → ℝ≥0∞} (hg : Measurable[hτ.measurableSpace] g)
    {F : BrownianPath d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, g ω * F (shiftPath (τ ω).toNNReal (startAt x ω)) ∂euclideanWienerLaw d =
      ∫⁻ ω, g ω * brownianLIntegral (startAt x ω (τ ω).toNNReal) F ∂euclideanWienerLaw d := by
  have hτ2 := isStoppingTime_two_mul hτ
  have hms := measurableSpace_two_mul hτ
  have hfin2 : ∀ᵐ ω ∂euclideanWienerLaw d, 2 * τ ω ≠ ⊤ := by
    filter_upwards [hfin] with ω hω
    exact ENNReal.mul_ne_top (by norm_num) hω
  have hhist : Measurable[hτ2.measurableSpace]
      fun ω => (g ω, startAt x ω (τ ω).toNNReal) := by
    rw [← hms]
    exact hg.prodMk (measurable_startAt_stopping hτ x)
  have hG : Measurable fun p : (ℝ≥0∞ × Euc d) × BrownianPath d =>
      p.1.1 * F (startAt p.1.2 p.2) :=
    (measurable_fst.comp measurable_fst).mul
      (hF.comp (measurable_startAt_uncurry.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h := lintegral_history_future hτ2 hfin2 hhist hG
  simp only [toNNReal_two_mul] at h
  simp only [shiftPath_startAt]
  rw [h]
  refine lintegral_congr fun ω => ?_
  have hm : Measurable fun ω' => F (startAt (startAt x ω (τ ω).toNNReal) ω') :=
    hF.comp (measurable_startAt _)
  rw [lintegral_const_mul _ hm, brownianLIntegral]

/-- **The strong Markov property of `B`** for bounded real functionals: `E_x[g F(θ_τ B)] = E_x[g E_{B_τ}[F]]`, for a
bounded `g` measurable at the a.s. finite stopping time `τ`. -/
theorem integral_mul_shift_startAt {τ : BrownianPath d → ℝ≥0∞}
    (hτ : IsStoppingTime (speedTwoFiltration d) τ)
    (hfin : ∀ᵐ ω ∂euclideanWienerLaw d, τ ω ≠ ⊤) (x : Euc d)
    {g : BrownianPath d → ℝ} (hg : Measurable[hτ.measurableSpace] g) {Cg : ℝ} (hCg : ∀ ω, |g ω| ≤ Cg)
    {F : BrownianPath d → ℝ} (hF : Measurable F) {CF : ℝ} (hCF : ∀ f, |F f| ≤ CF) :
    ∫ ω, g ω * F (shiftPath (τ ω).toNNReal (startAt x ω)) ∂euclideanWienerLaw d =
      ∫ ω, g ω * ∫ ω', F (startAt (startAt x ω (τ ω).toNNReal) ω') ∂euclideanWienerLaw d
        ∂euclideanWienerLaw d := by
  have hτ2 := isStoppingTime_two_mul hτ
  have hms := measurableSpace_two_mul hτ
  have hfin2 : ∀ᵐ ω ∂euclideanWienerLaw d, 2 * τ ω ≠ ⊤ := by
    filter_upwards [hfin] with ω hω
    exact ENNReal.mul_ne_top (by norm_num) hω
  have hhist : Measurable[hτ2.measurableSpace]
      fun ω => (g ω, startAt x ω (τ ω).toNNReal) := by
    rw [← hms]
    exact hg.prodMk (measurable_startAt_stopping hτ x)
  have hG : Measurable fun p : (ℝ × Euc d) × BrownianPath d =>
      (max (-Cg) (min p.1.1 Cg)) * F (startAt p.1.2 p.2) :=
    (((measurable_const.max ((measurable_fst.comp measurable_fst).min measurable_const))).mul
      (hF.comp (measurable_startAt_uncurry.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg 0)
  have hbdG : ∀ p : (ℝ × Euc d) × BrownianPath d,
      |(max (-Cg) (min p.1.1 Cg)) * F (startAt p.1.2 p.2)| ≤ Cg * CF := fun p => by
    rw [abs_mul]
    refine mul_le_mul ?_ (hCF _) (abs_nonneg _) hCg0
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have h := integral_history_future hτ2 hfin2 hhist hG hbdG
  have hclip : ∀ ω, max (-Cg) (min (g ω) Cg) = g ω := fun ω => by
    have := abs_le.mp (hCg ω)
    rw [min_eq_left this.2, max_eq_right this.1]
  simp only [toNNReal_two_mul, hclip] at h
  simp only [shiftPath_startAt]
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact integral_const_mul _ _

end ParameterizedWalk
