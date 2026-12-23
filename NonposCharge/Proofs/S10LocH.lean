import NonposCharge.Proofs.S10LocF
import NonposCharge.Proofs.S02CM
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Theorem 10.1 (`thm:local`), eighth part: the theorem of Cameron and Martin for `(W, (d_t^F)_F)`

`cm_sharp`: the law of `(W + v, h_t^♯ + Tv)` has the density `exp(W(v) - ½‖v‖²)` with respect to the law of `(W, h_t^♯)`, if `v` vanishes on `{u ≤ 2^{-t}}`. `cm_fam`: the same for the metrics (Step 9).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.S10Loc

theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {f : α → β} (hf : Measurable f)
    {g : β → ℝ≥0∞} (hg : Measurable g) : (μ.withDensity fun a => g (f a)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs, Measure.restrict_map hf hs, lintegral_map hg hf]

/-- The computation with images of measures in `cm_sharp`. -/
theorem density_abstract {Ω N A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace N] [MeasurableSpace A] [MeasurableSpace Z] {P : Measure Ω}
    {U U' : Ω → N} {X X' : Ω → A} {f : A → Z} {r : N → Z} {D : Z → ℝ≥0∞} (hU : Measurable U) (hU' : Measurable U') (hX : Measurable X)
    (hX' : Measurable X') (hf : Measurable f) (hr : Measurable r) (hD : Measurable D) (h1 : P.map (fun ω => f (X' ω)) = P.map fun ω => r (U' ω))
    (h2 : P.map (fun ω => f (X ω)) = P.map fun ω => r (U ω)) (h : P.map U' = (P.map U).withDensity fun w => D (r w)) :
    (P.map X').map f = ((P.map X).withDensity fun p => D (f p)).map f := by
  rw [map_withDensity_comp _ hf hD, Measure.map_map hf hX', Measure.map_map hf hX]
  change P.map (fun ω => f (X' ω)) = (P.map fun ω => f (X ω)).withDensity D
  rw [h1, h2]
  change P.map (r ∘ U') = (P.map (r ∘ U)).withDensity D
  rw [← Measure.map_map hr hU', ← Measure.map_map hr hU, h, map_withDensity_comp _ hr hD]

variable {d : ℕ}

theorem measurable_cmDensity (v : WhiteNoiseIndex d) : Measurable (cmDensity v) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_pi_apply v).sub_const _))

theorem measurable_shiftNoise (v : WhiteNoiseIndex d) : Measurable (shiftNoise v) :=
  measurable_pi_iff.2 fun u => (measurable_pi_apply u).add_const _

/-- All values of `(w, c)`. -/
def vals {k : ℕ} (p : Noise d × (Fin k → C(Space d, ℝ))) : WhiteNoiseIndex d ⊕ (Fin k × Space d) → ℝ :=
  Sum.elim p.1 fun q => p.2 q.1 q.2

theorem measurable_vals {k : ℕ} : Measurable (vals : Noise d × (Fin k → C(Space d, ℝ)) → _) :=
  measurable_pi_iff.2 fun j => by
    rcases j with u | q
    · exact (measurable_pi_apply u).comp measurable_fst
    · exact (ContinuousMap.measurable_iff_eval.1 ((measurable_pi_apply q.1).comp measurable_snd)) q.2

theorem measurable_of_vals {k : ℕ} {Y : Type*} [MeasurableSpace Y] {h : Y → Noise d × (Fin k → C(Space d, ℝ))} (hh : Measurable fun y => vals (h y)) :
    Measurable h :=
  Measurable.prodMk (f := fun y => (h y).1) (g := fun y => (h y).2) (measurable_pi_iff.2 fun u => (measurable_pi_apply (Sum.inl u)).comp hh)
    (measurable_pi_iff.2 fun i => ContinuousMap.measurable_iff_eval.2 fun x => (measurable_pi_apply (Sum.inr (i, x))).comp hh)

theorem ext_of_vals {k : ℕ} {μ ν : Measure (Noise d × (Fin k → C(Space d, ℝ)))} (h : μ.map vals = ν.map vals) : μ = ν := by
  have key := @measurable_of_vals d k _ (MeasurableSpace.comap vals inferInstance) id (comap_measurable vals)
  ext s hs
  obtain ⟨A, hA, hAs⟩ := key hs
  rw [preimage_id] at hAs
  rw [← hAs, ← Measure.map_apply measurable_vals hA, h, Measure.map_apply measurable_vals hA]

/-- `Tv` as a continuous function. -/
def TC (v : TestNoise d) (K : NoiseKernel d) : C(Space d, ℝ) := ⟨v.T K, v.continuous_T K⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The values computed from the noise. -/
def noiseVals (K : NoiseKernel d) {k : ℕ} (t : Fin k → ℝ≥0) (w : Noise d) : WhiteNoiseIndex d ⊕ (Fin k × Space d) → ℝ :=
  Sum.elim w fun q => w (bandKer K 0 (t q.1) q.2)

omit [NeZero d] in
theorem measurable_noiseVals {k : ℕ} (t : Fin k → ℝ≥0) : Measurable (noiseVals K t) := measurable_pi_iff.2 fun j => by
  rcases j with u | q
  · exact measurable_pi_apply u
  · exact measurable_pi_apply (bandKer K 0 (t q.1) q.2)

/-- The density as a function of the values. -/
def densVals (v : WhiteNoiseIndex d) {k : ℕ} (z : WhiteNoiseIndex d ⊕ (Fin k × Space d) → ℝ) : ℝ≥0∞ := cmDensity v fun u => z (Sum.inl u)

omit [NeZero d] in
theorem measurable_densVals (v : WhiteNoiseIndex d) {k : ℕ} : Measurable (densVals v (k := k)) :=
  (measurable_cmDensity v).comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem measurable_pair (S : Setup K P) {k : ℕ} (t : Fin k → ℝ≥0) :
    Measurable fun ω => ((fun u => S.W u ω : Noise d), fun i => S.sharp (t i) ω) :=
  (S10Lim.measurable_noise S).prodMk (measurable_pi_iff.2 fun i => S.measurable_sharp (t i))

theorem measurable_pair_shift (S : Setup K P) (v : TestNoise d) {k : ℕ} (t : Fin k → ℝ≥0) :
    Measurable fun ω => (shiftNoise v.toL2 fun u => S.W u ω, fun i => S.sharp (t i) ω + TC v K) :=
  ((measurable_shiftNoise _).comp (S10Lim.measurable_noise S)).prodMk (measurable_pi_iff.2 fun i => (S.measurable_sharp (t i)).add_const _)

theorem vals_shift (S : Setup K P) (v : TestNoise d) {k : ℕ} {t : Fin k → ℝ≥0} (ht0 : ∀ i, 0 < t i)
    (ht : ∀ i, ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t i : ℝ)) → v.toFun p = 0) :
    P.map (fun ω => vals (shiftNoise v.toL2 fun u => S.W u ω, fun i => S.sharp (t i) ω + TC v K)) =
      P.map fun ω => noiseVals K t (shiftNoise v.toL2 fun u => S.W u ω) := by
  have := S.isProbabilityMeasure
  refine ProbabilityTheory.map_eq_of_forall_ae_eq
    (X := fun j ω => vals (shiftNoise v.toL2 fun u => S.W u ω, fun i => S.sharp (t i) ω + TC v K) j)
    (Y := fun j ω => noiseVals K t (shiftNoise v.toL2 fun u => S.W u ω) j)
    (measurable_vals.comp (measurable_pair_shift S v t)).aemeasurable
    ((measurable_noiseVals t).comp ((measurable_shiftNoise _).comp (S10Lim.measurable_noise S))).aemeasurable fun j => ?_
  rcases j with u | q
  · exact ae_eq_rfl
  · filter_upwards [(S.band 0 (t q.1) (ht0 q.1)).ae_eq q.2] with ω hω
    change S.H 0 (t q.1) q.2 ω + v.T K q.2 = S.W (bandKer K 0 (t q.1) q.2) ω + ⟪v.toL2, bandKer K 0 (t q.1) q.2⟫
    rw [hω, v.T_eq_inner K (ht q.1) q.2]

theorem vals_noise (S : Setup K P) {k : ℕ} {t : Fin k → ℝ≥0} (ht0 : ∀ i, 0 < t i) :
    P.map (fun ω => vals ((fun u => S.W u ω : Noise d), fun i => S.sharp (t i) ω)) = P.map fun ω => noiseVals K t fun u => S.W u ω := by
  have := S.isProbabilityMeasure
  refine ProbabilityTheory.map_eq_of_forall_ae_eq
    (X := fun j ω => vals ((fun u => S.W u ω : Noise d), fun i => S.sharp (t i) ω) j) (Y := fun j ω => noiseVals K t (fun u => S.W u ω) j)
    (measurable_vals.comp (measurable_pair S t)).aemeasurable
    ((measurable_noiseVals t).comp (S10Lim.measurable_noise S)).aemeasurable fun j => ?_
  rcases j with u | q
  · exact ae_eq_rfl
  · exact (S.band 0 (t q.1) (ht0 q.1)).ae_eq q.2

theorem cm_sharp (S : Setup K P) (v : TestNoise d) {k : ℕ} {t : Fin k → ℝ≥0} (ht0 : ∀ i, 0 < t i)
    (ht : ∀ i, ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t i : ℝ)) → v.toFun p = 0) :
    P.map (fun ω => (shiftNoise v.toL2 fun u => S.W u ω, fun i => S.sharp (t i) ω + TC v K)) =
      (P.map fun ω => ((fun u => S.W u ω : Noise d), fun i => S.sharp (t i) ω)).withDensity fun p => cmDensity v.toL2 p.1 := by
  have hcm : P.map (fun ω => shiftNoise v.toL2 fun u => S.W u ω) =
      (P.map fun ω u => S.W u ω).withDensity fun w => densVals v.toL2 (noiseVals K t w) :=
    whiteNoise_cameronMartin S.whiteNoise v.toL2
  have h := density_abstract (P := P) (U := fun ω u => S.W u ω) (U' := fun ω => shiftNoise v.toL2 fun u => S.W u ω)
    (X := fun ω => ((fun u => S.W u ω : Noise d), fun i => S.sharp (t i) ω))
    (X' := fun ω => (shiftNoise v.toL2 fun u => S.W u ω, fun i => S.sharp (t i) ω + TC v K)) (f := vals) (r := noiseVals K t) (D := densVals v.toL2)
    (S10Lim.measurable_noise S) ((measurable_shiftNoise _).comp (S10Lim.measurable_noise S)) (measurable_pair S t)
    (measurable_pair_shift S v t) measurable_vals (measurable_noiseVals t) (measurable_densVals v.toL2) (vals_shift S v ht0 ht) (vals_noise S ht0) hcm
  have hd : (fun p : Noise d × (Fin k → C(Space d, ℝ)) => cmDensity v.toL2 p.1) = fun p => densVals v.toL2 (vals p) := rfl
  rw [hd]
  exact ext_of_vals h

/-- The metrics `(d_t^F)_F` for `k` times. -/
theorem cm_fam (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) (v : TestNoise d) {k : ℕ} {t : Fin k → ℝ≥0} (ht0 : ∀ i, 0 < t i)
    (ht : ∀ i, ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t i : ℝ)) → v.toFun p = 0) :
    P.map (fun ω => (shiftNoise v.toL2 fun u => S.W u ω, fun i => (weylMet (S.dMet ξ (t i) ω) fun x => Real.exp (ξ * v.T K x)).fam)) =
      (P.map fun ω => ((fun u => S.W u ω : Noise d), fun i => (S.dMet ξ (t i) ω).fam)).withDensity fun p => cmDensity v.toL2 p.1 := by
  let A : Noise d × (Fin k → C(Space d, ℝ)) → Noise d × (Fin k → FamLSC d) := fun p =>
    (p.1, fun i => (smulMet (toPos (S.a ξ (t i)))⁻¹ (pathMet ξ (p.2 i))).fam)
  have hA : Measurable A := measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    (continuous_dMet_fam _ hξ).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  have e := map_withDensity_comp (P.map fun ω => ((fun u => S.W u ω : Noise d), fun i => S.sharp (t i) ω)) hA
    (g := fun p => cmDensity v.toL2 p.1) ((measurable_cmDensity _).comp measurable_fst)
  have e1 : ∀ ω, (shiftNoise v.toL2 fun u => S.W u ω, fun i => (weylMet (S.dMet ξ (t i) ω) fun x => Real.exp (ξ * v.T K x)).fam) =
      A (shiftNoise v.toL2 fun u => S.W u ω, fun i => S.sharp (t i) ω + TC v K) := fun ω =>
    Prod.ext rfl (funext fun i => congrArg ExtMetric.fam (weyl_dMet S ξ (t i) ω (TC v K)))
  simp only [e1]
  change P.map (A ∘ _) = (P.map (A ∘ fun ω => ((fun u => S.W u ω : Noise d), fun i => S.sharp (t i) ω))).withDensity _
  rw [← Measure.map_map hA (measurable_pair_shift S v t), ← Measure.map_map hA (measurable_pair S t), cm_sharp S v ht0 ht]
  exact e

end NonposCharge.Proofs.S10Loc
