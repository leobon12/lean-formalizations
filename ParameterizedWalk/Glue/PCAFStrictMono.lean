import ParameterizedWalk.Brownian.PCAFConstruction
import ParameterizedWalk.Frozen.HasFullSupport

/-!
# Glue: the path properties of a PCAF of full support (PW-L15)

Paper Lemma 1.5(v) (blueprint W1): for a strict PCAF `A` of full support and `x ∈ D`, `P_x`-a.s., `t ↦ A_t` is continuous and
strictly increasing on `[0, τ_D]`, `τ_D < ∞` and `A_{τ_D} < ∞`.

* `ae_pos_shiftPath_of_hasFullSupport`: the Markov property at a fixed time `q` and full support: on `{B_q ∈ D}`, the
  functional of the shifted path is positive at the times `1/(n+1)`;
* `IsRevuzPCAF.ae_strictMonoOn_exit`: strict monotonicity on `[0, τ_D]`, from the Markov property at rational times;
* **`IsRevuzPCAF.ae_path_properties`**: all of Lemma 1.5(v).

`A_{τ_D} < ∞` is immediate here, as the frozen `A` is `ℝ≥0`-valued and monotone (`valueUpTo_of_monotone`). The blueprint's
stronger `E_x[A_{τ_D}] < ∞` is not needed for this and is not proved here.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} {D : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0}

/-- The shift by a fixed time is measurable on path space. -/
lemma measurable_shiftPath (s : ℝ≥0) : Measurable (shiftPath (d := d) s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (continuous_eval_const (s + t)).measurable

/-- **The Markov step of Paper Lemma 1.5(v).** At a fixed time `q`, `P_x`-a.s. on `{B_q ∈ D}`, the functional of the shifted
path is positive at each time `1/(n+1)`: by the Markov property at `q`, this is the full support of `A` from `B_q`. -/
theorem ae_pos_shiftPath_of_hasFullSupport (hD : IsOpen D) (hAm : ∀ t, Measurable fun f => A f t)
    (hF : HasFullSupport D A) (x : Euc d) (q : ℝ≥0) :
    ∀ᵐ ω ∂euclideanWienerLaw d, startAt x ω q ∈ D →
      ∀ n : ℕ, 0 < A (shiftPath q (startAt x ω)) (1 / (n + 1 : ℝ≥0)) := by
  classical
  have hτ : IsStoppingTime (speedTwoFiltration d) (fun _ => ((q : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const (speedTwoFiltration d) q
  -- the bad event, for a path
  let E : Set (BrownianPath d) := ⋃ n : ℕ, {f | A f (1 / (n + 1 : ℝ≥0)) = 0}
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun n => (hAm _) (measurableSet_singleton (0 : ℝ≥0))
  let F : BrownianPath d → ℝ≥0∞ := E.indicator 1
  have hFm : Measurable F := measurable_one.indicator hE
  let g : BrownianPath d → ℝ≥0∞ := fun ω => D.indicator 1 (startAt x ω q)
  have hgm : Measurable[hτ.measurableSpace] g :=
    (measurable_one.indicator hD.measurableSet).comp (measurable_startAt_stopping hτ x)
  have hmarkov := lintegral_mul_shift_startAt hτ (Eventually.of_forall fun _ => ENNReal.coe_ne_top) x hgm hFm
  simp only [ENNReal.toNNReal_coe] at hmarkov
  -- the right side vanishes: full support from the points of `D`
  have hRHS : ∀ ω, g ω * brownianLIntegral (startAt x ω q) F = 0 := fun ω => by
    by_cases hy : startAt x ω q ∈ D
    · have hzero : brownianLIntegral (startAt x ω q) F = 0 := by
        rw [brownianLIntegral]
        refine (lintegral_eq_zero_iff (hFm.comp (measurable_startAt _))).2 ?_
        filter_upwards [hF _ hy] with ω' hω'
        refine indicator_of_notMem ?_ _
        simp only [E, mem_iUnion, mem_ofPred_eq, not_exists]
        exact fun n => (hω' _ (by positivity)).ne'
      rw [hzero, mul_zero]
    · rw [show g ω = 0 from indicator_of_notMem hy _, zero_mul]
  simp only [hRHS, lintegral_zero] at hmarkov
  have hgm' : Measurable g :=
    (measurable_one.indicator hD.measurableSet).comp ((continuous_eval_const q).measurable.comp (measurable_startAt x))
  have hLm : Measurable fun ω => g ω * F (shiftPath q (startAt x ω)) :=
    hgm'.mul (hFm.comp ((measurable_shiftPath q).comp (measurable_startAt x)))
  filter_upwards [(lintegral_eq_zero_iff hLm).1 hmarkov] with ω hω hy n
  have hg1 : g ω = 1 := indicator_of_mem hy _
  have hF0 : F (shiftPath q (startAt x ω)) = 0 := by simpa [hg1] using hω
  have hnotin : shiftPath q (startAt x ω) ∉ E := by
    intro hin
    simp [F, hin] at hF0
  simp only [E, mem_iUnion, mem_ofPred_eq, not_exists] at hnotin
  exact pos_iff_ne_zero.2 (hnotin n)

/-- **Strict monotonicity in Paper Lemma 1.5(v)**: for `x ∈ D`, `P_x`-a.s., `A` is strictly increasing on `[0, τ_D]`. -/
theorem IsRevuzPCAF.ae_strictMonoOn_exit (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) (hD : IsOpen D) {x : Euc d}
    (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ pathExitTime D (startAt x ω) →
      A (startAt x ω) s < A (startAt x ω) t := by
  have hall : ∀ᵐ ω ∂euclideanWienerLaw d, ∀ r : ℚ, startAt x ω (Real.toNNReal r) ∈ D →
      ∀ n : ℕ, 0 < A (shiftPath (Real.toNNReal r) (startAt x ω)) (1 / (n + 1 : ℝ≥0)) :=
    ae_all_iff.2 fun r => ae_pos_shiftPath_of_hasFullSupport hD hA.measurable hF x _
  filter_upwards [hall, hA.pathwise x hx] with ω hω hpath s t hst ht
  obtain ⟨-, hmono, -, -, hadd⟩ := hpath
  obtain ⟨r, -, hsr, hrt⟩ := NNReal.lt_iff_exists_rat_btwn s t |>.1 hst
  have hqτ : ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) < pathExitTime D (startAt x ω) :=
    (ENNReal.coe_lt_coe.2 hrt).trans_le ht
  obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).eventually
    (gt_mem_nhds (tsub_pos_of_lt hrt))).exists
  calc A (startAt x ω) s ≤ A (startAt x ω) (Real.toNNReal r) := hmono hsr.le
    _ < A (startAt x ω) (Real.toNNReal r) + A (shiftPath (Real.toNNReal r) (startAt x ω)) (1 / (n + 1 : ℝ≥0)) :=
      lt_add_of_pos_right _ (hω r (mem_of_lt_pathExitTime hqτ) n)
    _ = A (startAt x ω) (Real.toNNReal r + 1 / (n + 1 : ℝ≥0)) := (hadd _ _ hqτ).symm
    _ ≤ A (startAt x ω) t := hmono (lt_tsub_iff_left.1 hn).le

/-- **Paper Lemma 1.5(v)**: for a strict PCAF `A` of full support on the bounded open set `D` and `x ∈ D`, `P_x`-a.s.: `τ_D < ∞`,
`A` starts at `0`, is continuous, strictly increasing on `[0, τ_D]`, finite at `τ_D` (`A_{τ_D} = valueUpTo A τ_D` is the value of
`A` at the time `τ_D`) and frozen after `τ_D`. -/
theorem IsRevuzPCAF.ae_path_properties (hd : 1 ≤ d) (hA : IsRevuzPCAF D μ A) (hF : HasFullSupport D A) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      pathExitTime D (startAt x ω) ≠ ⊤ ∧ A (startAt x ω) 0 = 0 ∧ Continuous (A (startAt x ω)) ∧
      (∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ pathExitTime D (startAt x ω) → A (startAt x ω) s < A (startAt x ω) t) ∧
      valueUpTo (A (startAt x ω)) (pathExitTime D (startAt x ω)) =
        A (startAt x ω) (pathExitTime D (startAt x ω)).toNNReal ∧
      valueUpTo (A (startAt x ω)) (pathExitTime D (startAt x ω)) < ⊤ ∧
      ∀ t : ℝ≥0, pathExitTime D (startAt x ω) ≤ t →
        A (startAt x ω) t = A (startAt x ω) (pathExitTime D (startAt x ω)).toNNReal := by
  filter_upwards [ae_pathExitTime_ne_top hd hDb x, hA.ae_strictMonoOn_exit hF hD hx, hA.pathwise x hx]
    with ω hτ hstrict hpath
  obtain ⟨h0, hmono, hcont, hfrozen, -⟩ := hpath
  have hval := valueUpTo_of_monotone hmono hτ
  refine ⟨hτ, h0, hcont, hstrict, hval, ?_, fun t ht => ?_⟩
  · rw [hval]
    exact ENNReal.coe_lt_top
  · exact ENNReal.coe_inj.1 ((hfrozen t ht).trans hval)

end ParameterizedWalk
