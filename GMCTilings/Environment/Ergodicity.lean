import GMCTilings.Environment.MassTransport

/-!
# Ergodicity of the jump environment (T5 Proposition 6.6(a)) from translation triviality (Theorem 6.5)

* `ae_const_on_nuclei`: a bounded `K`-harmonic function of the class is, off a `Q_jump`-null set, the same at every nucleus of the
  configuration. The variance of `f(η₁)` given `η₀` vanishes (`ae_ae_eq_of_fixed`); the null sets `B_{i+1} = {K(·, B_i) > 0}` stay
  null by stationarity (T5 round-1 finding T5#14); the facet graph is connected (W5's `reflTransGen_voronoiAdj`, T1 Lemma 3.C(e)).
* `TranslationTriviality`: Theorem 6.5, a bounded invariant function of the environment is a.s. constant.
* `harmonicConst_of_translationTriviality`: **Proposition 6.6(a)**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-- The step law charges every neighbour. -/
lemma stepLaw_ge_of_adj {S : Set (Euc d)} {w w' : Euc d} (hadj : VoronoiAdj S w w') (hπ : voronoiPi S w ≠ ⊤)
    {X : Set (Euc d)} (hX : MeasurableSet X) (hw' : w' ∈ X) : stepLaw S w X ≠ 0 := by
  classical
  rw [stepLaw_apply S w hX]
  intro h0
  have hterm := ENNReal.tsum_eq_zero.1 h0 ⟨w', hadj.2.1⟩
  simp only [indicator_of_mem hw', Pi.one_apply, mul_one] at hterm
  have hne : w' ≠ w := Ne.symm hadj.2.2.1
  simp only [jumpProb, hadj.1, hadj.2.1, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hterm
  exact (ENNReal.div_eq_zero_iff.1 hterm).elim hadj.2.2.2 hπ

/-- **Harmonic functions are constant over the nuclei, off a null set** (first step of T5 Proposition 6.6(a)). -/
lemma ae_const_on_nuclei (hd : 1 ≤ d) {μ : Measure (WClass d)} [IsProbabilityMeasure μ] (hinv : (walkKernel hd).Invariant μ)
    {f : WClass d → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ c, |f c| ≤ C)
    (hfix : ∀ᵐ c ∂μ, markovOp (walkKernel hd) f c = f c) :
    ∀ᵐ c ∂μ, (c : WState d) ∈ goodState d →
      ∀ w ∈ nuclei (c : WState d).2.1, f (toClass (((c : WState d).1, (c : WState d).2.1, w) : WState d)) = f c := by
  classical
  set K := walkKernel hd
  have hmem : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun c => by
    rw [Real.norm_eq_abs]; exact hfb c)
  have h1 := ae_ae_eq_of_fixed hinv hf.stronglyMeasurable hmem hfix
  -- the null sets
  have hD : MeasurableSet {q : WClass d × WClass d | f q.2 ≠ f q.1} :=
    (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst)).compl
  let B : ℕ → Set (WClass d) := fun i => Nat.rec {c | K c {c' | f c' ≠ f c} ≠ 0} (fun _ Bi => {c | K c Bi ≠ 0}) i
  have hB0 : B 0 = {c | K c {c' | f c' ≠ f c} ≠ 0} := rfl
  have hBs : ∀ i, B (i + 1) = {c | K c (B i) ≠ 0} := fun i => rfl
  have hBm : ∀ i, MeasurableSet (B i) := by
    intro i
    induction i with
    | zero =>
      rw [hB0]
      have hm : Measurable fun c => ∫⁻ c', {q : WClass d × WClass d | f q.2 ≠ f q.1}.indicator 1 (c, c') ∂(K c) :=
        Measurable.lintegral_kernel_prod_right' (κ := K) (measurable_one.indicator hD)
      have e : (fun c => ∫⁻ c', {q : WClass d × WClass d | f q.2 ≠ f q.1}.indicator 1 (c, c') ∂(K c)) =
          fun c => K c {c' | f c' ≠ f c} := by
        funext c
        have e2 : (fun c' => {q : WClass d × WClass d | f q.2 ≠ f q.1}.indicator (1 : WClass d × WClass d → ℝ≥0∞) (c, c')) =
            {c' : WClass d | f c' ≠ f c}.indicator 1 := by
          funext c'; simp only [indicator, mem_ofPred_eq, Pi.one_apply]
        have hms : MeasurableSet {c' : WClass d | f c' ≠ f c} := (measurableSet_eq_fun hf measurable_const).compl
        rw [e2]
        exact lintegral_indicator_one hms
      rw [e] at hm
      exact hm (measurableSet_singleton 0).compl
    | succ i ih =>
      rw [hBs]
      exact (K.measurable_coe ih) (measurableSet_singleton 0).compl
  have hBnull : ∀ i, μ (B i) = 0 := by
    intro i
    induction i with
    | zero =>
      rw [hB0, measure_eq_zero_iff_ae_notMem]
      filter_upwards [h1] with c hc
      simp only [mem_ofPred_eq, not_not]
      rw [ae_iff] at hc
      simpa [ne_comm] using hc
    | succ i ih =>
      have hint : ∫⁻ c, K c (B i) ∂μ = 0 := by
        rw [← Measure.bind_apply (hBm i) K.aemeasurable, hinv.def, ih]
      rw [hBs, measure_eq_zero_iff_ae_notMem]
      have := (lintegral_eq_zero_iff (K.measurable_coe (hBm i))).1 hint
      filter_upwards [this] with c hc
      simpa using hc
  have hall : ∀ᵐ c ∂μ, ∀ i, c ∉ B i := ae_all_iff.2 fun i => measure_eq_zero_iff_ae_notMem.1 (hBnull i)
  filter_upwards [hall] with c hc hgood w hw
  -- propagate along the facet graph
  set s : WState d := (c : WState d) with hsdef
  have hS := locFin_of_mem_goodSet hgood.1
  have hpi : ∀ u ∈ nuclei s.2.1, voronoiPi (nuclei s.2.1) u ≠ ⊤ := fun u hu => (hpi_of_mem_goodSet hd hgood.1 u hu).2
  have key : ∀ u, Relation.ReflTransGen (VoronoiAdj (nuclei s.2.1)) s.2.2 u →
      (∀ i, toClass ((s.1, s.2.1, u) : WState d) ∉ B i) ∧ f (toClass ((s.1, s.2.1, u) : WState d)) = f c := by
    intro u hu
    induction hu with
    | refl => exact ⟨hc, rfl⟩
    | @tail w w' _ hadj ih =>
      obtain ⟨ihB, ihf⟩ := ih
      have hgw : ((s.1, s.2.1, w) : WState d) ∈ goodState d := ⟨hgood.1, hadj.1, hgood.2.2⟩
      have hKw : ∀ X : Set (WClass d), MeasurableSet X → toClass ((s.1, s.2.1, w') : WState d) ∈ X →
          K (toClass ((s.1, s.2.1, w) : WState d)) X ≠ 0 := by
        intro X hX hx
        rw [walkKernel_apply]
        show walkKernelFun ((s.1, s.2.1, w) : WState d) X ≠ 0
        rw [walkKernelFun_apply_of_good hgw hX]
        exact stepLaw_ge_of_adj hadj (hpi w hadj.1) (measurable_mkState _ _ hX) hx
      refine ⟨fun i => ?_, ?_⟩
      · intro hBi
        have := ihB (i + 1)
        rw [hBs] at this
        exact this (hKw _ (hBm i) hBi)
      · by_contra hne
        have hx : toClass ((s.1, s.2.1, w') : WState d) ∈
            {c' | f c' ≠ f (toClass ((s.1, s.2.1, w) : WState d))} := by
          simp only [mem_ofPred_eq, ihf]; exact hne
        have hmx : MeasurableSet {c' : WClass d | f c' ≠ f (toClass ((s.1, s.2.1, w) : WState d))} :=
          (measurableSet_eq_fun hf measurable_const).compl
        have := ihB 0
        rw [hB0] at this
        exact this (hKw _ hmx hx)
  exact (key w (reflTransGen_voronoiAdj hS hgood.2.1 hw)).2

/-- A function of the class takes the same value at similar good states. -/
lemma class_invariant {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] {f : WClass d → β} (hf : Measurable f)
    {s : WState d} (hs : s ∈ goodState d) {z : Euc d} {r : ℝ} (hr : 0 < r) (hs' : simState z r s ∈ goodState d) :
    f (toClass (simState z r s)) = f (toClass s) := by
  have hm : MeasurableSet {c : WClass d | f c = f (toClass s)} := hf (measurableSet_singleton _)
  exact (hm.2 s hs z r hr hs').2 rfl

/-- Invariance under similarities between good environments. -/
def IsInvariantEnv (F : EnvPair d → ℝ) : Prop :=
  ∀ p ∈ goodPair d, ∀ (z : Euc d) (r : ℝ), 0 < r → simPair z r p ∈ goodPair d → F (simPair z r p) = F p

section Cone

variable {Ω : Type} [MeasurableSpace Ω]

/-- **T5 Theorem 6.5, translation triviality**, for the cone and its process: a bounded measurable invariant function of the
environment is almost surely constant. -/
def TranslationTriviality (γ : ℝ) (P : Measure Ω) (h : Ω → DistRd d) (N : Ω → Config (Euc d)) : Prop :=
  ∀ F : EnvPair d → ℝ, Measurable F → (∃ C : ℝ, ∀ p, |F p| ≤ C) → IsInvariantEnv F →
    ∃ c : ℝ, ∀ᵐ ω ∂P, F (gmc (alpha d γ) (h ω), N ω) = c

end Cone

open Classical in
/-- The value of `f` at the root, on environments where `f` is the same at every nucleus. -/
noncomputable def rootValue (f : WClass d → ℝ) (p : EnvPair d) : ℝ :=
  if p ∈ goodPair d ∧ ∀ k, f (toClass ((p.1, p.2, enum d k p.2) : WState d)) = f (toClass ((p.1, p.2, enum d 0 p.2) : WState d))
  then f (toClass ((p.1, p.2, enum d 0 p.2) : WState d)) else 0

lemma measurable_rootValue {f : WClass d → ℝ} (hf : Measurable f) : Measurable (rootValue f) := by
  classical
  have hk : ∀ k, Measurable fun p : EnvPair d => f (toClass ((p.1, p.2, enum d k p.2) : WState d)) := fun k =>
    hf.comp (measurable_toClass.comp (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_enum k).comp measurable_snd))))
  have hE : MeasurableSet {p : EnvPair d | p ∈ goodPair d ∧
      ∀ k, f (toClass ((p.1, p.2, enum d k p.2) : WState d)) = f (toClass ((p.1, p.2, enum d 0 p.2) : WState d))} := by
    have e : {p : EnvPair d | p ∈ goodPair d ∧
        ∀ k, f (toClass ((p.1, p.2, enum d k p.2) : WState d)) = f (toClass ((p.1, p.2, enum d 0 p.2) : WState d))} =
        goodPair d ∩ ⋂ k, {p | f (toClass ((p.1, p.2, enum d k p.2) : WState d)) =
          f (toClass ((p.1, p.2, enum d 0 p.2) : WState d))} := by
      ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact measurableSet_goodPair.inter (MeasurableSet.iInter fun k => measurableSet_eq_fun (hk k) (hk 0))
  exact Measurable.ite hE (hk 0) measurable_const

lemma rootValue_cond_iff (hd : 1 ≤ d) (f : WClass d → ℝ) {q : EnvPair d} (hq : q ∈ goodPair d) :
    (∀ k, f (toClass ((q.1, q.2, enum d k q.2) : WState d)) = f (toClass ((q.1, q.2, enum d 0 q.2) : WState d))) ↔
      ∀ w ∈ nuclei q.2, f (toClass ((q.1, q.2, w) : WState d)) = f (toClass ((q.1, q.2, enum d 0 q.2) : WState d)) := by
  constructor
  · intro h w hw
    obtain ⟨k, hk⟩ := enum_surjective hd hq.1 hw
    rw [← hk]; exact h k
  · intro h k
    exact h _ (enum_spec hd hq.1 k).1

/-- The root value is invariant under similarities between good environments. -/
lemma isInvariantEnv_rootValue (hd : 1 ≤ d) {f : WClass d → ℝ} (hf : Measurable f) : IsInvariantEnv (rootValue f) := by
  classical
  intro p hp z r hr hp'
  have hN' : nuclei (simPair z r p).2 = simPt z r '' nuclei p.2 := nuclei_map_simPt hr.ne' p.2
  have hf_sim : ∀ w ∈ nuclei p.2, f (toClass (((simPair z r p).1, (simPair z r p).2, simPt z r w) : WState d)) =
      f (toClass ((p.1, p.2, w) : WState d)) := by
    intro w hw
    have hs : ((p.1, p.2, w) : WState d) ∈ goodState d := ⟨hp.1, hw, hp.2⟩
    have hs' : simState z r ((p.1, p.2, w) : WState d) ∈ goodState d :=
      ⟨hp'.1, by change simPt z r w ∈ nuclei (simPair z r p).2; rw [hN']; exact mem_image_of_mem _ hw, hp'.2⟩
    exact class_invariant hf hs hr hs'
  obtain ⟨w₀, hw₀, he₀⟩ : ∃ w₀ ∈ nuclei p.2, simPt z r w₀ = enum d 0 (simPair z r p).2 := by
    have := (enum_spec hd hp'.1 0).1
    rw [hN'] at this
    exact this
  have hroot' : f (toClass (((simPair z r p).1, (simPair z r p).2, enum d 0 (simPair z r p).2) : WState d)) =
      f (toClass ((p.1, p.2, w₀) : WState d)) := by
    rw [← he₀]; exact hf_sim w₀ hw₀
  have hc := rootValue_cond_iff hd f hp
  have hc' := rootValue_cond_iff hd f hp'
  -- the conditions agree
  have hiff : (∀ w ∈ nuclei (simPair z r p).2, f (toClass (((simPair z r p).1, (simPair z r p).2, w) : WState d)) =
        f (toClass (((simPair z r p).1, (simPair z r p).2, enum d 0 (simPair z r p).2) : WState d))) ↔
      (∀ w ∈ nuclei p.2, f (toClass ((p.1, p.2, w) : WState d)) = f (toClass ((p.1, p.2, enum d 0 p.2) : WState d))) := by
    constructor
    · intro h w hw
      have h1 := h (simPt z r w) (by rw [hN']; exact mem_image_of_mem _ hw)
      have h2 := h (simPt z r (enum d 0 p.2)) (by rw [hN']; exact mem_image_of_mem _ (enum_spec hd hp.1 0).1)
      rw [hf_sim w hw] at h1
      rw [hf_sim _ (enum_spec hd hp.1 0).1] at h2
      rw [h1, h2]
    · intro h w hw
      rw [hN'] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      rw [hf_sim w' hw', hroot', h w' hw', h w₀ hw₀]
  unfold rootValue
  by_cases hP : ∀ w ∈ nuclei p.2, f (toClass ((p.1, p.2, w) : WState d)) = f (toClass ((p.1, p.2, enum d 0 p.2) : WState d))
  · have h1 : (simPair z r p) ∈ goodPair d ∧ ∀ k, f (toClass (((simPair z r p).1, (simPair z r p).2,
        enum d k (simPair z r p).2) : WState d)) = f (toClass (((simPair z r p).1, (simPair z r p).2,
        enum d 0 (simPair z r p).2) : WState d)) := ⟨hp', hc'.2 (hiff.2 hP)⟩
    have h2 : p ∈ goodPair d ∧ ∀ k, f (toClass ((p.1, p.2, enum d k p.2) : WState d)) =
        f (toClass ((p.1, p.2, enum d 0 p.2) : WState d)) := ⟨hp, hc.2 hP⟩
    rw [if_pos h1, if_pos h2, hroot', hP w₀ hw₀]
  · have h1 : ¬ ((simPair z r p) ∈ goodPair d ∧ ∀ k, f (toClass (((simPair z r p).1, (simPair z r p).2,
        enum d k (simPair z r p).2) : WState d)) = f (toClass (((simPair z r p).1, (simPair z r p).2,
        enum d 0 (simPair z r p).2) : WState d))) := fun h => hP (hiff.1 (hc'.1 h.2))
    have h2 : ¬ (p ∈ goodPair d ∧ ∀ k, f (toClass ((p.1, p.2, enum d k p.2) : WState d)) =
        f (toClass ((p.1, p.2, enum d 0 p.2) : WState d))) := fun h => hP (hc.1 h.2)
    rw [if_neg h1, if_neg h2]

/-- **T5 Proposition 6.6(a)**: bounded harmonic functions of the jump environment are `Q_jump`-a.s. constant, from the stationarity
(Proposition 6.3) and the translation triviality (Theorem 6.5). -/
theorem harmonicConst_of_translationTriviality (hd : 1 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} {h : Ω → DistRd d} {N : Ω → Config (Euc d)} (hh : Measurable h)
    (hgmc : Measurable (gmc (alpha d γ) : DistRd d → Measure (Euc d))) (hN : Measurable N)
    (hgood : ∀ᵐ ω ∂P, N ω ∈ goodSet d)
    (hZ : ∫⁻ ω, jumpWeight (rootState γ h N ω) ∂P = normalizer d γ (P.map h))
    (hZ0 : normalizer d γ (P.map h) ≠ 0) (hZt : normalizer d γ (P.map h) ≠ ⊤)
    (hinv : (walkKernel hd).Invariant (jumpLaw γ P h N)) (hTT : TranslationTriviality γ P h N) :
    HarmonicConst (walkKernel hd) (jumpLaw γ P h N) := by
  classical
  intro f hf ⟨C, hfb⟩ hfix
  have hQj := isProbabilityMeasure_jumpLaw hd hh hgmc hN hgood hZ hZ0 hZt
  set Z := normalizer d γ (P.map h)
  have hrc : Measurable fun ω => toClass (rootState γ h N ω) := measurable_toClass.comp (measurable_rootState hh hgmc hN)
  have hroot : ∀ ω, N ω ∈ goodSet d → rootState γ h N ω ∈ goodState d := fun ω hω =>
    ⟨hω, (enum_spec hd hω 0).1, fun R => gmc_closedBall_ne_top _ (h ω) R⟩
  have hdens : Measurable fun c : WClass d => jumpWeight (c : WState d) / Z := (measurable_jumpWeight_class hd).div_const _
  -- `Q_cell ≪ Q_jump`
  have hne : ∀ᵐ c : WClass d ∂(cellLaw γ P h N), jumpWeight (c : WState d) / Z ≠ 0 := by
    have hms : MeasurableSet {c : WClass d | jumpWeight (c : WState d) / Z ≠ 0} :=
      (hdens (measurableSet_singleton 0)).compl
    rw [cellLaw]
    refine (ae_map_iff hrc.aemeasurable (p := fun c : WClass d => jumpWeight (c : WState d) / Z ≠ 0) hms).2 ?_
    filter_upwards [hgood] with ω hω
    have hg := hroot ω hω
    have hs : speedObs (rootState γ h N ω) ≠ ⊤ := speedObs_ne_top hd hg
    rw [ne_eq, ENNReal.div_eq_zero_iff, not_or]
    refine ⟨?_, hZt⟩
    have hjw : jumpWeight (rootState γ h N ω) = (speedObs (rootState γ h N ω))⁻¹ := by
      simp only [jumpWeight, speedObs, hg, ↓reduceIte]
    change jumpWeight (rootState γ h N ω) ≠ 0
    rw [hjw]
    exact ENNReal.inv_ne_zero.2 hs
  have hac : cellLaw γ P h N ≪ jumpLaw γ P h N := withDensity_absolutelyContinuous' hdens.aemeasurable hne
  -- constancy over the nuclei, almost surely
  have hconst := ae_const_on_nuclei hd hinv hf hfb hfix
  have hP : ∀ᵐ ω ∂P, ∀ w ∈ nuclei (N ω),
      f (toClass ((gmc (alpha d γ) (h ω), N ω, w) : WState d)) = f (toClass (rootState γ h N ω)) := by
    have h1 := ae_of_ae_map hrc.aemeasurable (hac.ae_le hconst)
    filter_upwards [h1, hgood] with ω h1ω hω
    exact h1ω (hroot ω hω)
  -- the root value is a.s. constant
  obtain ⟨c, hc⟩ := hTT (rootValue f) (measurable_rootValue hf) ⟨max C 0, fun p => by
    unfold rootValue
    split_ifs
    · exact (hfb _).trans (le_max_left _ _)
    · simp⟩ (isInvariantEnv_rootValue hd hf)
  refine ⟨c, ?_⟩
  have hcell : ∀ᵐ x ∂(cellLaw γ P h N), f x = c := by
    rw [cellLaw]
    refine (ae_map_iff hrc.aemeasurable (p := fun x : WClass d => f x = c) (hf (measurableSet_singleton c))).2 ?_
    filter_upwards [hc, hP, hgood] with ω hcω hPω hω
    have hgp : ((gmc (alpha d γ) (h ω), N ω) : EnvPair d) ∈ goodPair d := ⟨hω, fun R => gmc_closedBall_ne_top _ (h ω) R⟩
    have hcond : ∀ k, f (toClass ((gmc (alpha d γ) (h ω), N ω, enum d k (N ω)) : WState d)) =
        f (toClass ((gmc (alpha d γ) (h ω), N ω, enum d 0 (N ω)) : WState d)) := fun k =>
      hPω _ (enum_spec hd hω k).1
    unfold rootValue at hcω
    rw [if_pos ⟨hgp, hcond⟩] at hcω
    exact hcω
  exact (withDensity_absolutelyContinuous _ _).ae_le hcell

end GMCTilings.Environment
