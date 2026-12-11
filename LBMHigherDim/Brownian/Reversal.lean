import LBMHigherDim.Brownian.Basic
import BouRabeeGwynne.BrownianLawUniqueness

/-!
# Time reversal of Brownian motion under Lebesgue measure (blueprint L2, Lemma L2.11)

The proof here differs from the blueprint's finite-dimensional computation. For `T ≥ 0` let
`W*_s = W_{(T−s)₊} + W_{s∨T} − 2 W_T`: on `[0, T]` it is the reversed path `W_{T−s} − W_T`, and after `T` it continues with the
increments of `W`. Each coordinate is a centred Gaussian process with covariance `s ∧ u` (`isPreBrownianReal_revCoord`), so
`W*` has the Wiener law (`wiener_map_revExt`). Under `P_x`, the reversed path is `(x + W_T) + W*` frozen at `T`
(`revPath_pathFrom`), and Lebesgue measure absorbs the shift `x ↦ x + W_T`.

* `revPath T ω = ω((T − ·)₊)` (`ω̂^T` of L3), `stopPath T ω = ω(· ∧ T)`;
* `wiener_map_revExt`: `W*` has the Wiener law;
* `lintegral_bm_revPath`: **Lemma L2.11**, `∫ E_x[Ψ(ω̂^T)] dx = ∫ E_x[Ψ(ω(· ∧ T))] dx` for Borel `Ψ ≥ 0`;
* `bind_bm_map_revPath`: the same as an equality of `σ`-finite measures `P_Leb ∘ (ω̂^T)⁻¹ = P_Leb ∘ (ω(·∧T))⁻¹`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- `ω̂^T(s) = ω((T − s)₊)`: the path reversed at time `T` (constant `ω(0)` after `T`). -/
noncomputable def revPath (T : ℝ≥0) (ω : BrownianPath d) : BrownianPath d :=
  ω.comp ⟨fun s => T - s, continuous_const.sub continuous_id⟩

/-- `ω(· ∧ T)`: the path frozen at time `T`. -/
noncomputable def stopPath (T : ℝ≥0) (ω : BrownianPath d) : BrownianPath d :=
  ω.comp ⟨fun s => min s T, continuous_id.min continuous_const⟩

@[simp] theorem revPath_apply (T : ℝ≥0) (ω : BrownianPath d) (s : ℝ≥0) : revPath T ω s = ω (T - s) := rfl

@[simp] theorem stopPath_apply (T : ℝ≥0) (ω : BrownianPath d) (s : ℝ≥0) : stopPath T ω s = ω (min s T) := rfl

/-- `W*_s = W_{(T−s)₊} + W_{s∨T} − 2 W_T`. -/
noncomputable def revExt (T : ℝ≥0) (w : BrownianPath d) : BrownianPath d where
  toFun s := w (T - s) + w (max s T) - (2 : ℝ) • w T
  continuous_toFun := by
    have h1 : Continuous fun s : ℝ≥0 => w (T - s) := w.continuous.comp (continuous_const.sub continuous_id)
    have h2 : Continuous fun s : ℝ≥0 => w (max s T) := w.continuous.comp (continuous_id.max continuous_const)
    exact (h1.add h2).sub continuous_const

@[simp] theorem revExt_apply (T : ℝ≥0) (w : BrownianPath d) (s : ℝ≥0) :
    revExt T w s = w (T - s) + w (max s T) - (2 : ℝ) • w T := rfl

theorem measurable_revPath (T : ℝ≥0) : Measurable (revPath (d := d) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_eval_path _

theorem measurable_stopPath (T : ℝ≥0) : Measurable (stopPath (d := d) T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_eval_path _

theorem measurable_revExt (T : ℝ≥0) : Measurable (revExt (d := d) T) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun s => ?_
  change Measurable fun w : BrownianPath d => w (T - s) + w (max s T) - (2 : ℝ) • w T
  exact ((measurable_eval_path _).add (measurable_eval_path _)).sub
    ((continuous_const_smul (2 : ℝ)).measurable.comp (measurable_eval_path _))

/-! ### `W*` is a Brownian motion -/

private lemma revCov_arith (T s t : ℝ≥0) (hst : s ≤ t) :
    ((min (T - s) (T - t) : ℝ≥0) : ℝ) + ((min (T - s) (max t T) : ℝ≥0) : ℝ) - 2 * ((min (T - s) T : ℝ≥0) : ℝ)
      + ((min (max s T) (T - t) : ℝ≥0) : ℝ) + ((min (max s T) (max t T) : ℝ≥0) : ℝ)
      - 2 * ((min (max s T) T : ℝ≥0) : ℝ) - 2 * ((min T (T - t) : ℝ≥0) : ℝ)
      - 2 * ((min T (max t T) : ℝ≥0) : ℝ) + 4 * ((min T T : ℝ≥0) : ℝ) = s := by
  rcases le_total t T with htT | hTt
  · have hsT : s ≤ T := hst.trans htT
    have h1 : T - t ≤ T - s := tsub_le_tsub_left hst T
    simp only [min_eq_right h1, max_eq_right htT, max_eq_right hsT, min_eq_left (tsub_le_self : T - s ≤ T),
      min_eq_right (tsub_le_self : T - t ≤ T), min_self]
    push_cast [NNReal.coe_sub hsT, NNReal.coe_sub htT]
    ring
  · have h0 : T - t = 0 := tsub_eq_zero_of_le hTt
    rw [h0, max_eq_left hTt]
    rcases le_total s T with hsT | hTs
    · simp only [max_eq_right hsT, min_eq_left ((tsub_le_self : T - s ≤ T).trans hTt),
        min_eq_left (tsub_le_self : T - s ≤ T), min_eq_left hTt, min_self,
        min_eq_right (zero_le : (0 : ℝ≥0) ≤ T - s), min_eq_right (zero_le : (0 : ℝ≥0) ≤ T)]
      push_cast [NNReal.coe_sub hsT]
      ring
    · simp only [max_eq_left hTs, tsub_eq_zero_of_le hTs, min_eq_left hst, min_eq_right hTs, min_eq_left hTt,
        min_self, min_eq_right (zero_le : (0 : ℝ≥0) ≤ s), min_eq_left (zero_le : (0 : ℝ≥0) ≤ t),
        min_eq_right (zero_le : (0 : ℝ≥0) ≤ T), min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)]
      push_cast
      ring

/-- One coordinate of `W*` is a pre-Brownian motion. -/
theorem isPreBrownianReal_revCoord {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal X P) (T : ℝ≥0) :
    IsPreBrownianReal (fun s ω => X (T - s) ω + X (max s T) ω - 2 * X T ω) P := by
  have hG := hB.isGaussianProcess
  have := hG.isProbabilityMeasure
  have hL2 : ∀ u, MemLp (X u) 2 P := fun u => (hG.hasGaussianLaw_eval u).memLp_two
  have hint : ∀ u, Integrable (X u) P := fun u => (hG.hasGaussianLaw_eval u).integrable
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun s => ?_) (fun s t hst => ?_)
  · refine hG.of_isGaussianProcess fun s => ⟨{T - s, max s T, T},
      { toFun x := x ⟨T - s, by simp⟩ + x ⟨max s T, by simp⟩ - 2 * x ⟨T, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun ω => by simp⟩
  · have h1 : Integrable (fun x => X (T - s) x + X (max s T) x) P := (hint _).add (hint _)
    have h2 : Integrable (fun x => 2 * X T x) P := (hint _).const_mul 2
    rw [integral_sub h1 h2, integral_add (hint _) (hint _), integral_const_mul, hB.integral_eval,
      hB.integral_eval, hB.integral_eval]
    ring
  · let c : Fin 3 → ℝ := ![1, 1, -2]
    let τ : ℝ≥0 → Fin 3 → ℝ≥0 := fun u => ![T - u, max u T, T]
    have hrep : ∀ u, (fun ω => X (T - u) ω + X (max u T) ω - 2 * X T ω) =
        fun ω => ∑ k : Fin 3, c k * X (τ u k) ω := by
      intro u; funext ω
      simp [c, τ, Fin.sum_univ_three]
      ring
    rw [hrep s, hrep t, covariance_fun_sum_fun_sum (fun k => (hL2 _).const_mul _)
      (fun k => (hL2 _).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval]
    simp only [Fin.sum_univ_three, c, τ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have := revCov_arith T s t hst
    push_cast at this ⊢
    linarith

/-- `W*` has the Wiener law. -/
theorem standardBrownianLaw_revExt (T : ℝ≥0) :
    IsStandardBrownianLaw ((euclideanWienerLaw d).map (revExt T)) := by
  have hμ := isStandardBrownianLaw_euclideanWienerLaw d
  have hm := measurable_revExt (d := d) T
  have hprob : IsProbabilityMeasure ((euclideanWienerLaw d).map (revExt T)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hprob, fun i => ?_, ?_⟩
  · have hcoord := isPreBrownianReal_revCoord (hμ.2.1 i).toIsPreBrownianReal T
    refine { toIsPreBrownianReal := ?_, cont := ?_ }
    · constructor
      intro I
      have hmI : Measurable (fun ω : BrownianPath d => I.restrict (fun t => ω t i)) :=
        I.measurable_restrict.comp (measurable_brownianCoordinatePath i)
      refine ⟨hmI.aemeasurable, ?_⟩
      rw [Measure.map_map hmI hm]
      convert (hcoord.hasLaw I).map_eq using 2
      funext ω
      ext u
      simp
    · exact Filter.Eventually.of_forall (fun ω => by fun_prop)
  · have hind := hμ.2.2.comp
      (fun (_ : Fin d) (b : ℝ≥0 → ℝ) => fun s : ℝ≥0 => b (T - s) + b (max s T) - 2 * b T)
      (by intro i; fun_prop)
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_brownianCoordinatePath i).aemeasurable)]
    rw [Measure.map_map measurable_brownianCoordinates hm]
    simp_rw [Measure.map_map (measurable_brownianCoordinatePath _) hm]
    convert hind.map_fun_eq_pi_map (fun i =>
      ((measurable_brownianCoordinatePath i).comp hm).aemeasurable) using 2
    funext ω
    ext i u
    simp

/-- `W*` has the Wiener law. -/
theorem wiener_map_revExt (T : ℝ≥0) : (euclideanWienerLaw d).map (revExt T) = euclideanWienerLaw d :=
  standardBrownianLaw_unique (standardBrownianLaw_revExt T) (isStandardBrownianLaw_euclideanWienerLaw d)

/-! ### Lemma L2.11 -/

theorem tsub_min_self (T s : ℝ≥0) : T - min s T = T - s := by
  rcases le_total s T with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, tsub_self, tsub_eq_zero_of_le h]

/-- Under `P_x = Law(x + W)`, the reversed path is `(x + W_T) + W*` frozen at `T`. -/
theorem revPath_pathFrom (T : ℝ≥0) (x : Euc d) (w : BrownianPath d) :
    revPath T (GMCTilings.pathFrom x w) = GMCTilings.pathFrom (x + w T) (stopPath T (revExt T w)) := by
  refine ContinuousMap.ext fun s => ?_
  simp only [revPath_apply, GMCTilings.pathFrom_apply, stopPath_apply, revExt_apply, tsub_min_self,
    max_eq_right (min_le_right s T), two_smul]
  abel

theorem stopPath_pathFrom (T : ℝ≥0) (y : Euc d) (w : BrownianPath d) :
    stopPath T (GMCTilings.pathFrom y w) = GMCTilings.pathFrom y (stopPath T w) := by
  refine ContinuousMap.ext fun s => ?_
  simp

/-- **Lemma L2.11** (time reversal of Brownian motion under Lebesgue measure): for `T ≥ 0` and Borel `Ψ ≥ 0`,
`∫ E_x[Ψ((B_{(T−s)₊})_s)] dx = ∫ E_x[Ψ((B_{s∧T})_s)] dx`. (Paths are frozen after `T`; this is the blueprint's
statement for functionals of `(B_s)_{s ≤ T}`.) -/
theorem lintegral_bm_revPath (T : ℝ≥0) {Ψ : BrownianPath d → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ x, ∫⁻ ω, Ψ (revPath T ω) ∂(bm x) = ∫⁻ x, ∫⁻ ω, Ψ (stopPath T ω) ∂(bm x) := by
  set W := euclideanWienerLaw d
  have hstar : Measurable fun w : BrownianPath d => stopPath T (revExt T w) :=
    (measurable_stopPath T).comp (measurable_revExt T)
  have hF1 : Measurable fun p : Euc d × BrownianPath d =>
      Ψ (GMCTilings.pathFrom (p.1 + p.2 T) (stopPath T (revExt T p.2))) :=
    hΨ.comp (GMCTilings.measurable_pathFrom_uncurry.comp
      ((measurable_fst.add ((measurable_eval_path T).comp measurable_snd)).prodMk (hstar.comp measurable_snd)))
  have hF2 : Measurable fun p : BrownianPath d × Euc d =>
      Ψ (GMCTilings.pathFrom p.2 (stopPath T (revExt T p.1))) :=
    hΨ.comp (GMCTilings.measurable_pathFrom_uncurry.comp (measurable_snd.prodMk (hstar.comp measurable_fst)))
  calc ∫⁻ x, ∫⁻ ω, Ψ (revPath T ω) ∂(bm x)
      = ∫⁻ x, ∫⁻ w, Ψ (GMCTilings.pathFrom (x + w T) (stopPath T (revExt T w))) ∂W := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_bm (F := fun ω => Ψ (revPath T ω)) x (hΨ.comp (measurable_revPath T))]
        simp only [revPath_pathFrom]
        rfl
    _ = ∫⁻ w, ∫⁻ x, Ψ (GMCTilings.pathFrom (x + w T) (stopPath T (revExt T w))) ∂(volume : Measure (Euc d)) ∂W :=
        lintegral_lintegral_swap hF1.aemeasurable
    _ = ∫⁻ w, ∫⁻ y, Ψ (GMCTilings.pathFrom y (stopPath T (revExt T w))) ∂(volume : Measure (Euc d)) ∂W := by
        refine lintegral_congr fun w => ?_
        exact lintegral_add_right_eq_self (fun y => Ψ (GMCTilings.pathFrom y (stopPath T (revExt T w)))) (w T)
    _ = ∫⁻ y, ∫⁻ w, Ψ (GMCTilings.pathFrom y (stopPath T (revExt T w))) ∂W :=
        lintegral_lintegral_swap (μ := W) (ν := (volume : Measure (Euc d))) hF2.aemeasurable
    _ = ∫⁻ y, ∫⁻ w, Ψ (GMCTilings.pathFrom y (stopPath T w)) ∂W := by
        refine lintegral_congr fun y => ?_
        have hm : Measurable fun w : BrownianPath d => Ψ (GMCTilings.pathFrom y (stopPath T w)) :=
          hΨ.comp ((GMCTilings.measurable_pathFrom y).comp (measurable_stopPath T))
        rw [← lintegral_map hm (measurable_revExt T), wiener_map_revExt]
    _ = ∫⁻ y, ∫⁻ ω, Ψ (stopPath T ω) ∂(bm y) := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_bm (F := fun ω => Ψ (stopPath T ω)) y (hΨ.comp (measurable_stopPath T))]
        simp only [stopPath_pathFrom]
        rfl

/-- **Lemma L2.11**, measure form: `P_Leb := ∫ P_x dx` is invariant under `ω ↦ ω̂^T` modulo freezing at `T`. -/
theorem bind_bm_map_revPath (T : ℝ≥0) :
    ((volume : Measure (Euc d)).bind fun x => bm x).map (revPath T) =
      ((volume : Measure (Euc d)).bind fun x => bm x).map (stopPath T) := by
  ext S hS
  rw [Measure.map_apply (measurable_revPath T) hS, Measure.map_apply (measurable_stopPath T) hS,
    Measure.bind_apply (measurable_revPath T hS) measurable_bm.aemeasurable,
    Measure.bind_apply (measurable_stopPath T hS) measurable_bm.aemeasurable]
  have h := lintegral_bm_revPath (d := d) T (Ψ := S.indicator 1) (measurable_one.indicator hS)
  have e : ∀ (g : BrownianPath d → BrownianPath d), Measurable g → ∀ x : Euc d,
      ∫⁻ ω, S.indicator 1 (g ω) ∂(bm x) = bm x (g ⁻¹' S) := by
    intro g hg x
    rw [← lintegral_map (measurable_one.indicator hS) hg, lintegral_indicator_one hS, Measure.map_apply hg hS]
  simp only [e _ (measurable_revPath T), e _ (measurable_stopPath T)] at h
  exact h

end LBMHigherDim
