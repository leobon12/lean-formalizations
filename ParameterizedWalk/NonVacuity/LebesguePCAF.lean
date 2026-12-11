import ParameterizedWalk.Frozen.IsAdmissible
import ParameterizedWalk.Frozen.LebesguePCAF
import BouRabeeGwynne.BrownianExitStoppingTime
import BouRabeeGwynne.BrownianHarmonicExit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Non-vacuity: Lebesgue measure is admissible, with PCAF `t ∧ τ_D`

Blueprint W1 §1.3, last sentence of "The time change": for `μ = λ`, `A_t = t ∧ τ_D`, and `λ` is admissible
(ruling W17). This is the witness showing that the hypotheses `IsRevuzPCAF D (volume.restrict D) A`,
`HasFullSupport D A` of the frozen Theorems 1.8–1.10 can be met.

Everything except `ω 0 = 0` is deterministic: the path properties of `lebesguePCAF` hold for every path, and the
Revuz identity follows from the definition of `IsGreenFunction` with `g ≡ 1`, since the occupation integral of `1`
up to the exit time from `W` is that exit time.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The exit time of a continuous path is below any time at which the path is outside the set. -/
lemma pathExitTime_le_of_notMem {D : Set (Euc d)} {f : BrownianPath d} {t : ℝ≥0} (ht : f t ∉ D) :
    pathExitTime D f ≤ t :=
  continuousExitTime_le_of_not_mem (by simpa using ht)

/-- The exit time from `D` is at least `t` iff the path stays in `D` before time `t`. -/
lemma le_pathExitTime_iff {D : Set (Euc d)} {f : BrownianPath d} {t : ℝ≥0} :
    (t : ℝ≥0∞) ≤ pathExitTime D f ↔ ∀ r < t, f r ∈ D := by
  constructor
  · intro h r hr
    by_contra hout
    have h1 := h.trans (pathExitTime_le_of_notMem hout)
    exact absurd (ENNReal.coe_le_coe.mp h1) (not_le_of_gt hr)
  · intro h
    refine le_iInf fun r => ENNReal.coe_le_coe.mpr ?_
    by_contra hlt
    exact r.property (by simpa using h r.1 (not_le.mp hlt))

/-- The exit time from a smaller set comes first. -/
lemma pathExitTime_mono {W D : Set (Euc d)} (hWD : W ⊆ D) (f : BrownianPath d) :
    pathExitTime W f ≤ pathExitTime D f :=
  le_iInf fun r => pathExitTime_le_of_notMem fun hr => r.property (by simpa using hWD hr)

/-- The exit time from an open set is a measurable function of the path. -/
lemma measurable_pathExitTime {D : Set (Euc d)} (hD : IsOpen D) :
    Measurable (pathExitTime (d := d) D) := by
  refine measurable_of_Iic fun x => ?_
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    exact (brownianNaturalFiltration d).le t _ (isStoppingTime_continuousExitTime hD (0 : Euc d) t)

/-- `A_t = t ∧ τ_D`, in `ℝ≥0∞`. -/
lemma coe_lebesguePCAF (D : Set (Euc d)) (f : BrownianPath d) (t : ℝ≥0) :
    (lebesguePCAF D f t : ℝ≥0∞) = min (t : ℝ≥0∞) (pathExitTime D f) := by
  unfold lebesguePCAF
  split_ifs with h
  · rw [min_eq_left h]
  · have hlt := not_le.mp h
    rw [min_eq_right hlt.le, ENNReal.coe_toNNReal hlt.ne_top]

/-- `a(σ) = σ` for `a = lebesguePCAF D f` and `σ ≤ τ_D`. -/
lemma valueUpTo_lebesguePCAF {D : Set (Euc d)} {f : BrownianPath d} {σ : ℝ≥0∞}
    (hσ : σ ≤ pathExitTime D f) : valueUpTo (lebesguePCAF D f) σ = σ := by
  unfold valueUpTo
  apply le_antisymm
  · refine iSup_le fun r => ?_
    split_ifs with h
    · rw [coe_lebesguePCAF]
      exact (min_le_left _ _).trans h
    · exact bot_le
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    refine le_iSup_of_le r ?_
    have hrσ : (r : ℝ≥0∞) ≤ σ := hr.le
    simp only [hrσ, ↓reduceIte]
    rw [coe_lebesguePCAF, min_eq_left (hr.le.trans hσ)]

/-- Below the exit time, the exit time of the shifted path is the remaining time. -/
lemma pathExitTime_shiftPath_add {D : Set (Euc d)} {f : BrownianPath d} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < pathExitTime D f) :
    pathExitTime D (shiftPath s f) + s = pathExitTime D f := by
  apply le_antisymm
  · refine le_iInf fun r => ?_
    have hr : f r.1 ∉ D := by simpa using r.property
    have hsr : s ≤ r.1 := ENNReal.coe_le_coe.mp (hs.le.trans (pathExitTime_le_of_notMem hr))
    have hshift : shiftPath s f (r.1 - s) ∉ D := by
      simpa [shiftPath, add_tsub_cancel_of_le hsr] using hr
    calc pathExitTime D (shiftPath s f) + s ≤ ((r.1 - s : ℝ≥0) : ℝ≥0∞) + s := by
          gcongr
          exact pathExitTime_le_of_notMem hshift
      _ = r.1 := by rw [← ENNReal.coe_add, tsub_add_cancel_of_le hsr]
  · rw [add_comm, ← tsub_le_iff_left]
    refine le_iInf fun r => ?_
    rw [tsub_le_iff_left, ← ENNReal.coe_add]
    refine pathExitTime_le_of_notMem ?_
    simpa [shiftPath] using r.property

/-- The occupation integral of `1` up to the exit time is the exit time. -/
lemma occupationIntegral_one (W : Set (Euc d)) (f : BrownianPath d) :
    occupationIntegral W (fun _ => 1) f = pathExitTime W f := by
  unfold occupationIntegral
  set τ := pathExitTime W f with hτ
  have hm : MeasurableSet {t : ℝ | (t.toNNReal : ℝ≥0∞) < τ} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [lintegral_indicator hm, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Measure.restrict_apply hm]
  by_cases htop : τ = ⊤
  · have hset : {t : ℝ | (t.toNNReal : ℝ≥0∞) < τ} ∩ Ioi 0 = Ioi 0 := by
      ext t
      simp [htop]
    rw [hset, Real.volume_Ioi, htop]
  · have hset : {t : ℝ | (t.toNNReal : ℝ≥0∞) < τ} ∩ Ioi 0 = Ioo 0 τ.toReal := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        have h3 := (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.coe_ne_top (r := t.toNNReal))).mp
          (by rw [ENNReal.ofReal_toReal htop]; exact h1)
        simpa [Real.coe_toNNReal t h2.le] using h3
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        have h3 : ENNReal.ofReal t < ENNReal.ofReal τ.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (h1.trans h2)).mpr h2
        rwa [ENNReal.ofReal_toReal htop] at h3
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal htop]

/-- The path properties of `lebesguePCAF` that hold for every path (the `pathwise` field of `IsRevuzPCAF`). -/
lemma lebesguePCAF_pathwise (D : Set (Euc d)) (f : BrownianPath d) :
    lebesguePCAF D f 0 = 0 ∧ Monotone (lebesguePCAF D f) ∧ Continuous (lebesguePCAF D f) ∧
    (∀ t : ℝ≥0, pathExitTime D f ≤ t →
      (lebesguePCAF D f t : ℝ≥0∞) = valueUpTo (lebesguePCAF D f) (pathExitTime D f)) ∧
    ∀ s t : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D f →
      lebesguePCAF D f (s + t) = lebesguePCAF D f s + lebesguePCAF D (shiftPath s f) t := by
  refine ⟨by simp [lebesguePCAF], ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [← ENNReal.coe_le_coe, coe_lebesguePCAF, coe_lebesguePCAF]
    exact min_le_min_right _ (ENNReal.coe_le_coe.mpr hab)
  · by_cases htop : pathExitTime D f = ⊤
    · have : lebesguePCAF D f = id := by
        funext t
        simp [lebesguePCAF, htop]
      rw [this]
      exact continuous_id
    · have : lebesguePCAF D f = fun t => min t (pathExitTime D f).toNNReal := by
        funext t
        rw [← ENNReal.coe_inj, coe_lebesguePCAF, ENNReal.coe_min, ENNReal.coe_toNNReal htop]
      rw [this]
      exact continuous_id.min continuous_const
  · intro t ht
    rw [coe_lebesguePCAF, min_eq_right ht, valueUpTo_lebesguePCAF le_rfl]
  · intro s t hs
    rw [← ENNReal.coe_inj, ENNReal.coe_add, coe_lebesguePCAF, coe_lebesguePCAF, coe_lebesguePCAF,
      min_eq_left hs.le, ENNReal.coe_add, ← pathExitTime_shiftPath_add hs, add_comm (s : ℝ≥0∞),
      add_comm (s : ℝ≥0∞), min_add_add_right]

/-- `lebesguePCAF` only depends on the path up to the current time. -/
lemma lebesguePCAF_adapted (D : Set (Euc d)) (t : ℝ≥0) (f g : BrownianPath d)
    (hfg : ∀ s ≤ t, f s = g s) : lebesguePCAF D f t = lebesguePCAF D g t := by
  have hiff : (t : ℝ≥0∞) ≤ pathExitTime D f ↔ (t : ℝ≥0∞) ≤ pathExitTime D g := by
    rw [le_pathExitTime_iff, le_pathExitTime_iff]
    exact forall₂_congr fun r hr => by rw [hfg r hr.le]
  have hle : ∀ {f g : BrownianPath d}, (∀ s ≤ t, f s = g s) → pathExitTime D g < t →
      pathExitTime D g ≤ pathExitTime D f := by
    intro f g hfg hg
    refine le_iInf fun r => ?_
    have hr : f r.1 ∉ D := by simpa using r.property
    rcases le_total r.1 t with hrt | htr
    · exact pathExitTime_le_of_notMem (by rwa [← hfg r.1 hrt])
    · exact hg.le.trans (ENNReal.coe_le_coe.mpr htr)
  unfold lebesguePCAF
  by_cases h : (t : ℝ≥0∞) ≤ pathExitTime D f
  · simp only [h, hiff.mp h, ↓reduceIte]
  · have h' : ¬ (t : ℝ≥0∞) ≤ pathExitTime D g := fun h' => h (hiff.mpr h')
    simp only [h, h', ↓reduceIte]
    congr 1
    exact le_antisymm (hle (fun s hs => (hfg s hs).symm) (not_le.mp h))
      (hle hfg (not_le.mp h'))

/-- **Non-vacuity of `IsRevuzPCAF`** (blueprint W1 §1.3; ruling W17): `t ∧ τ_D` is a PCAF of `B` on `D` with Revuz
measure `λ|_D`. -/
theorem isRevuzPCAF_lebesguePCAF {D : Set (Euc d)} (hD : IsOpen D) :
    IsRevuzPCAF D (volume.restrict D) (lebesguePCAF D) where
  measurable t := by
    have hτ := measurable_pathExitTime (d := d) hD
    unfold lebesguePCAF
    exact Measurable.ite (measurableSet_le measurable_const hτ) measurable_const hτ.ennreal_toNNReal
  adapted t f g hfg := lebesguePCAF_adapted D t f g hfg
  pathwise x _ := Filter.Eventually.of_forall fun ω => lebesguePCAF_pathwise D (startAt x ω)
  revuz W hW hWD G hG x hx := by
    have h1 : (fun f => valueUpTo (lebesguePCAF D f) (pathExitTime W f)) =
        occupationIntegral W (fun _ => 1) := by
      funext f
      rw [occupationIntegral_one, valueUpTo_lebesguePCAF (pathExitTime_mono hWD f)]
    rw [h1, (hG x hx).2 _ measurable_const, Measure.restrict_restrict hW.measurableSet,
      inter_eq_left.mpr hWD]
    simp

/-- **Non-vacuity of `HasFullSupport`** (blueprint W1 Def 1.3(b)): `A_t = t ∧ τ_D > 0` for `t > 0`, since `B` starts
in the open set `D`. -/
theorem hasFullSupport_lebesguePCAF {D : Set (Euc d)} (hD : IsOpen D) :
    HasFullSupport D (lebesguePCAF D) := by
  intro x hx
  filter_upwards [standardBrownianLaw_eval_zero_ae (isStandardBrownianLaw_euclideanWienerLaw d)]
    with ω hω t ht
  have hstart : startAt x ω 0 = x := by
    simp [startAt, speedTwo, hω]
  have hpos : 0 < pathExitTime D (startAt x ω) := by
    by_contra hzero
    have h0 : pathExitTime D (startAt x ω) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hzero)
    have hfin : pathExitTime D (startAt x ω) ≠ ⊤ := by simp [h0]
    have := continuousExitTime_not_mem (z := (0 : Euc d)) (ω := startAt x ω) hD hfin
    have h0' : continuousExitTime D (0 : Euc d) (startAt x ω) = 0 := h0
    rw [h0'] at this
    simp [hstart, hx] at this
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_zero, coe_lebesguePCAF]
  exact lt_min (ENNReal.coe_pos.mpr ht) hpos

/-- Lebesgue measure on `D` satisfies the decay condition (1.14) with `δ = 0`. -/
theorem decayCondition_volume_restrict (D : Set (Euc d)) :
    DecayCondition D (volume.restrict D) 0 (volume (Metric.ball (0 : Euc d) 1)).toReal := by
  have hfin : volume (Metric.ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < volume (Metric.ball (0 : Euc d) 1) := Metric.measure_ball_pos _ _ one_pos
  refine ⟨le_rfl, one_pos, ENNReal.toReal_pos hpos.ne' hfin, fun z _ r hr _ => ?_⟩
  refine (Measure.restrict_apply_le _ _).trans ?_
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  rw [Measure.addHaar_ball_of_pos volume z hr0, finrank_euclideanSpace_fin, sub_zero, Real.rpow_natCast,
    mul_comm (ENNReal.ofReal _) _, mul_comm (volume (Metric.ball (0 : Euc d) 1)).toReal,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin, mul_comm]

/-- **Lebesgue measure is admissible** (blueprint W1 §1.3). -/
theorem isAdmissible_volume_restrict {D : Set (Euc d)} (hD : IsOpen D) :
    IsAdmissible D (volume.restrict D) := by
  refine ⟨?_, ⟨_, _, decayCondition_volume_restrict D⟩, lebesguePCAF D,
    isRevuzPCAF_lebesguePCAF hD, hasFullSupport_lebesguePCAF hD⟩
  rw [Measure.restrict_apply hD.measurableSet.compl]
  simp

end ParameterizedWalk
