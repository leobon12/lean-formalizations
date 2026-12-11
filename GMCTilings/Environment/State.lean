import GMCTilings.Environment.Similarity
import GMCTilings.Environment.ErgodicMarks
import GMCTilings.Voronoi.WalkKernel

/-!
# The environment seen from the walk: states, classes, the jump kernel (T5 Definitions 6.B–6.D, (6.9))

**Position form.** A state is `s = (ν, N, v)`: the speed measure `ν = ν_h`, the configuration `N` and the current nucleus `v`
(`WState`). The paper's rooted environment `θ_v ω` is the class of `s` under the similarities `S_{z,r}`, which act by
`simState z r s = (S_{z,r} ν, r⁻¹(N - z), r⁻¹(v - z))` (Definition 6.B, (6.Q), (6.C)). The field enters only through `ν_h`: the walk, the
cells, `π` and `g` depend on `(ν_h, 𝒫)` only, and by (6.Q) the action on fields and on `(ν, 𝒫)` agree.

**Classes without a quotient** (Definition 6.C). `classSigma` is the σ-algebra of measurable sets of states that are invariant under every
similarity between good states (`goodState`: W5's measurable `goodSet` of configurations, a nucleus, a locally finite `ν`). The good set
is not similarity-invariant (it is anchored at `0`), so invariance is required only between good states; this is still a σ-algebra.

**The kernel** `K(s, ·) = ∑_{w ∼ v} (a(v,w)/π(v)) δ_{(ν, N, w)}` of (6.9) on good states (`walkKernel`), `δ_s` elsewhere. It is a Markov kernel
on classes: measurable through W5's enumeration of the nuclei (`jumpF`), and exactly covariant (`jumpProb_image_simPt`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne

variable {d : ℕ}

/-- A state of the environment seen from the walk, in position form: speed measure, configuration, current nucleus. -/
abbrev WState (d : ℕ) := Measure (Euc d) × Config (Euc d) × Euc d

/-- The similarity `S_{z,r}` on states. -/
noncomputable def simState (z : Euc d) (r : ℝ) (s : WState d) : WState d :=
  (simMeasure z r s.1, s.2.1.map (simPt z r), simPt z r s.2.2)

/-- Good states: the configuration is in W5's `goodSet`, the position is a nucleus, `ν` is finite on balls. -/
def goodState (d : ℕ) : Set (WState d) :=
  {s | s.2.1 ∈ goodSet d ∧ s.2.2 ∈ nuclei s.2.1 ∧ ∀ R : ℕ, s.1 (Metric.closedBall 0 (R : ℝ)) ≠ ⊤}

lemma measurableSet_goodNucleus :
    MeasurableSet {p : Config (Euc d) × Euc d | p.1 ∈ goodSet d ∧ p.2 ∈ nuclei p.1} := by
  have hA : MeasurableSet {q : (Config (Euc d) × Euc d) × Euc d | q.2 = q.1.2} :=
    measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
  have hm : Measurable fun p : Config (Euc d) × Euc d => locPart p.1 (Prod.mk p ⁻¹' {q | q.2 = q.1.2}) :=
    measurable_locPart_section measurable_fst hA
  have hsec : ∀ p : Config (Euc d) × Euc d, Prod.mk p ⁻¹' {q : (Config (Euc d) × Euc d) × Euc d | q.2 = q.1.2} = {p.2} := by
    intro p; ext y; simp
  have heq : {p : Config (Euc d) × Euc d | p.1 ∈ goodSet d ∧ p.2 ∈ nuclei p.1} =
      (Prod.fst ⁻¹' goodSet d) ∩ {p | locPart p.1 (Prod.mk p ⁻¹' {q : (Config (Euc d) × Euc d) × Euc d | q.2 = q.1.2}) ≠ 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, hsec]
    constructor
    · rintro ⟨hg, hv⟩
      exact ⟨hg, by rwa [locPart_of_mem_goodSet hg]⟩
    · rintro ⟨hg, hv⟩
      exact ⟨hg, by rwa [locPart_of_mem_goodSet hg] at hv⟩
  rw [heq]
  exact (measurable_fst measurableSet_goodSet).inter (hm (measurableSet_singleton 0).compl)

lemma measurableSet_goodState : MeasurableSet (goodState d) := by
  have h1 : MeasurableSet {s : WState d | s.2.1 ∈ goodSet d ∧ s.2.2 ∈ nuclei s.2.1} :=
    measurable_snd measurableSet_goodNucleus
  have h2 : MeasurableSet {s : WState d | ∀ R : ℕ, s.1 (Metric.closedBall 0 (R : ℝ)) ≠ ⊤} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun R =>
      (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp measurable_fst
        (measurableSet_singleton ⊤).compl
  have : goodState d = {s : WState d | s.2.1 ∈ goodSet d ∧ s.2.2 ∈ nuclei s.2.1} ∩
      {s : WState d | ∀ R : ℕ, s.1 (Metric.closedBall 0 (R : ℝ)) ≠ ⊤} := by
    ext s; simp [goodState, and_assoc]
  rw [this]
  exact h1.inter h2

/-- **Functions of the class** (T5 Definition 6.C): measurable sets invariant under every similarity between good states. -/
@[instance_reducible] def classSigma (d : ℕ) : MeasurableSpace (WState d) where
  MeasurableSet' A := MeasurableSet A ∧ ∀ s ∈ goodState d, ∀ (z : Euc d) (r : ℝ), 0 < r →
    simState z r s ∈ goodState d → (simState z r s ∈ A ↔ s ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty, fun s _ z r _ _ => by simp⟩
  measurableSet_compl A hA := ⟨hA.1.compl, fun s hs z r hr hs' => by
    simp only [mem_compl_iff]; exact not_congr (hA.2 s hs z r hr hs')⟩
  measurableSet_iUnion A hA := ⟨MeasurableSet.iUnion fun i => (hA i).1, fun s hs z r hr hs' => by
    simp only [mem_iUnion]; exact exists_congr fun i => (hA i).2 s hs z r hr hs'⟩

/-- The states with the σ-algebra of classes. -/
def WClass (d : ℕ) : Type := WState d

instance : MeasurableSpace (WClass d) := classSigma d

/-- The identity from states to classes. -/
def toClass (s : WState d) : WClass d := s

lemma classSigma_le : classSigma d ≤ (inferInstance : MeasurableSpace (WState d)) := fun _ hA => hA.1

lemma measurable_toClass : Measurable (toClass : WState d → WClass d) := fun _ hA => hA.1

/-- A function of states that is measurable and invariant under similarities between good states is a function of the class. -/
lemma measurable_ofClass {β : Type*} [MeasurableSpace β] {f : WState d → β} (hf : Measurable f)
    (hinv : ∀ s ∈ goodState d, ∀ (z : Euc d) (r : ℝ), 0 < r → simState z r s ∈ goodState d → f (simState z r s) = f s) :
    Measurable (fun c : WClass d => f c) := by
  intro B hB
  refine ⟨hf hB, fun s hs z r hr hs' => ?_⟩
  show f (simState z r s) ∈ B ↔ f s ∈ B
  rw [hinv s hs z r hr hs']

/-! ### The one-step law of the walk -/

/-- The one-step law of the walk from `v` on the nuclei `S`: `∑_{w ∈ S} (a(v,w)/π(v)) δ_w`. -/
noncomputable def stepLaw (S : Set (Euc d)) (v : Euc d) : Measure (Euc d) :=
  Measure.sum fun w : S => jumpProb S v w • Measure.dirac (w : Euc d)

lemma lintegral_stepLaw (S : Set (Euc d)) (v : Euc d) (F : Euc d → ℝ≥0∞) :
    ∫⁻ w, F w ∂(stepLaw S v) = ∑' w : S, jumpProb S v w * F w := by
  rw [stepLaw, lintegral_sum_measure]
  refine tsum_congr fun w => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma stepLaw_apply (S : Set (Euc d)) (v : Euc d) {A : Set (Euc d)} (hA : MeasurableSet A) :
    stepLaw S v A = ∑' w : S, jumpProb S v w * A.indicator 1 w := by
  rw [← lintegral_indicator_one hA, lintegral_stepLaw]

lemma stepLaw_compl (S : Set (Euc d)) (v : Euc d) (hS : MeasurableSet S) : stepLaw S v Sᶜ = 0 := by
  rw [stepLaw_apply S v hS.compl]
  refine ENNReal.tsum_eq_zero.2 fun w => ?_
  simp [w.2]

lemma ae_stepLaw_mem (S : Set (Euc d)) (v : Euc d) (hS : MeasurableSet S) : ∀ᵐ w ∂(stepLaw S v), w ∈ S :=
  measure_mono_null (fun _ hw => hw) (stepLaw_compl S v hS)

lemma isProbabilityMeasure_stepLaw {S : Set (Euc d)} {v : Euc d} (hv : v ∈ S) (h0 : voronoiPi S v ≠ 0)
    (htop : voronoiPi S v ≠ ⊤) : IsProbabilityMeasure (stepLaw S v) := by
  constructor
  rw [stepLaw_apply S v MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  exact tsum_jumpProb hv h0 htop

/-- The step law is covariant under similarities. -/
lemma map_stepLaw (hd : 1 ≤ d) {z : Euc d} {r : ℝ} (hr : 0 < r) (S : Set (Euc d)) (v : Euc d) :
    (stepLaw S v).map (simPt z r) = stepLaw (simPt z r '' S) (simPt z r v) := by
  ext A hA
  rw [Measure.map_apply (measurable_simPt z r) hA, stepLaw_apply _ _ (measurable_simPt z r hA), stepLaw_apply _ _ hA,
    tsum_image (fun w => jumpProb (simPt z r '' S) (simPt z r v) w * A.indicator 1 w) (simPt_injective hr.ne').injOn]
  refine tsum_congr fun w => ?_
  rw [jumpProb_image_simPt hd hr]
  congr 1

/-! ### The jump kernel on classes -/

lemma measurable_mkState (ν : Measure (Euc d)) (N : Config (Euc d)) :
    Measurable fun w : Euc d => toClass ((ν, N, w) : WState d) :=
  measurable_toClass.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

open Classical in
/-- `K(s, ·)` of (6.9), in position form: one step of the walk on good states, `δ_s` elsewhere. -/
noncomputable def walkKernelFun (s : WState d) : Measure (WClass d) :=
  if s ∈ goodState d then (stepLaw (nuclei s.2.1) s.2.2).map (fun w => toClass ((s.1, s.2.1, w) : WState d))
  else Measure.dirac (toClass s)

lemma walkKernelFun_apply_of_good {s : WState d} (hs : s ∈ goodState d) {A : Set (WClass d)} (hA : MeasurableSet A) :
    walkKernelFun s A = stepLaw (nuclei s.2.1) s.2.2 {w | toClass ((s.1, s.2.1, w) : WState d) ∈ A} := by
  simp only [walkKernelFun, hs, ↓reduceIte]
  rw [Measure.map_apply (measurable_mkState _ _) hA]
  rfl

lemma walkKernelFun_apply_of_not_good {s : WState d} (hs : s ∉ goodState d) {A : Set (WClass d)} (hA : MeasurableSet A) :
    walkKernelFun s A = A.indicator 1 (toClass s) := by
  simp only [walkKernelFun, hs, ↓reduceIte]
  rw [Measure.dirac_apply' _ hA]

/-- On good states, the kernel along W5's enumeration of the nuclei: a jointly measurable formula. -/
noncomputable def walkKernelEnum (A : Set (WState d)) (s : WState d) : ℝ≥0∞ :=
  ∑' l, (∑' k, if s.2.2 = enum d k s.2.1 then jumpF s.2.1 k l else 0) *
    A.indicator 1 ((s.1, s.2.1, enum d l s.2.1) : WState d)

lemma measurable_walkKernelEnum {A : Set (WState d)} (hA : MeasurableSet A) : Measurable (walkKernelEnum A) := by
  classical
  refine Measurable.ennreal_tsum fun l => Measurable.mul ?_ ?_
  · refine Measurable.ennreal_tsum fun k => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_eq_fun (measurable_snd.comp measurable_snd) ((measurable_enum k).comp (measurable_fst.comp measurable_snd))
    · exact (measurable_jumpF k l).comp (measurable_fst.comp measurable_snd)
  · refine (measurable_one.indicator hA).comp ?_
    exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_enum l).comp (measurable_fst.comp measurable_snd)))

lemma walkKernelFun_eq_enum (hd : 1 ≤ d) {s : WState d} (hs : s ∈ goodState d) {A : Set (WClass d)} (hA : MeasurableSet A) :
    walkKernelFun s A = walkKernelEnum A s := by
  classical
  obtain ⟨hg, hv, hfin⟩ := hs
  rw [walkKernelFun_apply_of_good ⟨hg, hv, hfin⟩ hA]
  have hAs : MeasurableSet {w : Euc d | toClass ((s.1, s.2.1, w) : WState d) ∈ A} := measurable_mkState s.1 s.2.1 hA
  rw [stepLaw_apply _ _ hAs, ← (enumEquiv hd hg).tsum_eq]
  refine tsum_congr fun l => ?_
  obtain ⟨k, hk⟩ := enum_surjective hd hg hv
  have hsum : (∑' k', if s.2.2 = enum d k' s.2.1 then jumpF s.2.1 k' l else 0) = jumpF s.2.1 k l := by
    rw [tsum_eq_single k]
    · simp [hk]
    · intro k' hk'
      have : s.2.2 ≠ enum d k' s.2.1 := by
        rw [← hk]; exact fun h => hk' (enum_injective hd hg h.symm)
      simp [this]
  rw [hsum, coe_enumEquiv, ← hk, jumpProb_enum hd hg]
  congr 1

lemma walkKernelFun_simState (hd : 1 ≤ d) {s : WState d} (hs : s ∈ goodState d) {z : Euc d} {r : ℝ} (hr : 0 < r)
    (hs' : simState z r s ∈ goodState d) {A : Set (WClass d)} (hA : MeasurableSet A) :
    walkKernelFun (simState z r s) A = walkKernelFun s A := by
  rw [walkKernelFun_apply_of_good hs' hA, walkKernelFun_apply_of_good hs hA]
  have hN : nuclei (simState z r s).2.1 = simPt z r '' nuclei s.2.1 := nuclei_map_simPt hr.ne' s.2.1
  have hv : (simState z r s).2.2 = simPt z r s.2.2 := rfl
  have hm : MeasurableSet {w | toClass (((simState z r s).1, (simState z r s).2.1, w) : WState d) ∈ A} :=
    measurable_mkState _ _ hA
  rw [hN, hv, ← map_stepLaw hd hr, Measure.map_apply (measurable_simPt z r) hm]
  change stepLaw (nuclei s.2.1) s.2.2 {w | toClass (simState z r ((s.1, s.2.1, w) : WState d)) ∈ A} =
    stepLaw (nuclei s.2.1) s.2.2 {w | toClass ((s.1, s.2.1, w) : WState d) ∈ A}
  have hmeasS : MeasurableSet (nuclei s.2.1) := by
    obtain ⟨hg, -, -⟩ := hs
    exact (LocFin.countable (locFin_of_mem_goodSet hg)).measurableSet
  refine measure_congr ?_
  filter_upwards [ae_stepLaw_mem (nuclei s.2.1) s.2.2 hmeasS] with w hw
  have hgw : ((s.1, s.2.1, w) : WState d) ∈ goodState d := ⟨hs.1, hw, hs.2.2⟩
  have hgw' : simState z r ((s.1, s.2.1, w) : WState d) ∈ goodState d := by
    refine ⟨hs'.1, ?_, hs'.2.2⟩
    change simPt z r w ∈ nuclei (s.2.1.map (simPt z r))
    rw [nuclei_map_simPt hr.ne']
    exact mem_image_of_mem _ hw
  exact propext (hA.2 _ hgw z r hr hgw')

/-- **The jump kernel** `K` of (6.9) on classes. -/
noncomputable def walkKernel (hd : 1 ≤ d) : Kernel (WClass d) (WClass d) where
  toFun c := walkKernelFun (c : WState d)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hprod : Measurable fun s : WState d => walkKernelFun s A := by
      have heq : (fun s : WState d => walkKernelFun s A) =
          (goodState d).piecewise (walkKernelEnum A) (fun s => A.indicator 1 (toClass s)) := by
        funext s
        by_cases hs : s ∈ goodState d
        · rw [piecewise_eq_of_mem _ _ _ hs, walkKernelFun_eq_enum hd hs hA]
        · rw [piecewise_eq_of_notMem _ _ _ hs, walkKernelFun_apply_of_not_good hs hA]
      rw [heq]
      exact Measurable.piecewise measurableSet_goodState (measurable_walkKernelEnum hA.1)
        ((measurable_one.indicator hA).comp measurable_toClass)
    exact measurable_ofClass hprod fun s hs z r hr hs' => walkKernelFun_simState hd hs hr hs' hA

lemma walkKernel_apply (hd : 1 ≤ d) (c : WClass d) : walkKernel hd c = walkKernelFun (c : WState d) := rfl

lemma isProbabilityMeasure_walkKernelFun (hd : 1 ≤ d) (s : WState d) : IsProbabilityMeasure (walkKernelFun s) := by
  unfold walkKernelFun
  split_ifs with hs
  · obtain ⟨hg, hv, -⟩ := hs
    have := isProbabilityMeasure_stepLaw hv (hpi_of_mem_goodSet hd hg _ hv).1 (hpi_of_mem_goodSet hd hg _ hv).2
    exact (Measure.isProbabilityMeasure_map_iff (measurable_mkState _ _).aemeasurable).2 inferInstance
  · infer_instance

instance isMarkovKernel_walkKernel (hd : 1 ≤ d) : IsMarkovKernel (walkKernel hd) :=
  ⟨fun c => isProbabilityMeasure_walkKernelFun hd (c : WState d)⟩

end GMCTilings.Environment
