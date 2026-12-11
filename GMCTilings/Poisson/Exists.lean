import GMCTilings.Poisson.Mecke

/-!
# Existence of the Poisson law for a σ-finite intensity

`isPoissonLaw_sum`: the countable superposition of independent finite Poisson processes is a Poisson process with the sum intensity.
On a set of finite mass, almost surely only finitely many summands contribute (first moment, `lintegral_apply_finiteLaw`), so the counts
of the partial superpositions are eventually constant, and the Poisson probabilities pass to the limit.

`pppLaw_spec`: for σ-finite `M`, `pppLaw M` is the unique Poisson law.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

lemma finiteLaw_zero : finiteLaw (0 : Measure X) = Measure.dirac 0 := by
  have hz : ∀ n, janossy (0 : Measure X) (n + 1) = 0 := fun n => by
    simp [janossy]
  ext G hG
  rw [finiteLaw, Measure.smul_apply, Measure.sum_apply _ hG, tsum_eq_single 0 fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [hz]]
  simp [janossy]

lemma measurableSet_range_natCast : MeasurableSet (range fun k : ℕ => (k : ℝ≥0∞)) :=
  (countable_range _).measurableSet

/-- Counts are almost surely natural numbers. -/
lemma ae_finiteLaw_natCast (M : Measure X) [IsFiniteMeasure M] {B : Set X} (hB : MeasurableSet B) :
    ∀ᵐ N ∂finiteLaw M, ∃ k : ℕ, N B = (k : ℝ≥0∞) := by
  refine ae_finiteLaw_of_forall M fun n => ?_
  refine ae_janossy_of_step M (P := fun _ N => ∃ k : ℕ, N B = (k : ℝ≥0∞)) (fun _ => ?_) ⟨0, by simp⟩ (fun n N hN => ?_) n
  · have : {N : Config X | ∃ k : ℕ, N B = (k : ℝ≥0∞)} = (fun N : Config X => N B) ⁻¹' range fun k : ℕ => (k : ℝ≥0∞) := by
      ext N
      simp [eq_comm]
    rw [this]
    exact Measure.measurable_coe hB measurableSet_range_natCast
  · obtain ⟨k, hk⟩ := hN
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ B
    · exact ⟨k + 1, by simp [Measure.add_apply, hk, Measure.dirac_apply' _ hB, hx]⟩
    · exact ⟨k, by simp [Measure.add_apply, hk, Measure.dirac_apply' _ hB, hx]⟩

/-- A summable sequence of natural numbers in `ℝ≥0∞` has eventually constant partial sums. -/
lemma exists_forall_sum_eq_tsum {a : ℕ → ℝ≥0∞} (hnat : ∀ j, ∃ k : ℕ, a j = (k : ℝ≥0∞)) (hfin : ∑' j, a j ≠ ⊤) :
    ∃ J₀, ∀ J ≥ J₀, ∑ j ∈ Finset.range J, a j = ∑' j, a j := by
  have hlim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin
  have hev : ∀ᶠ j in atTop, a j < 1 := hlim.eventually (gt_mem_nhds one_pos)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hev
  have hzero : ∀ j ≥ J₀, a j = 0 := fun j hj => by
    obtain ⟨k, hk⟩ := hnat j
    have := hJ₀ j hj
    rw [hk] at this ⊢
    have h1 : k < 1 := by exact_mod_cast this
    simp [Nat.lt_one_iff.1 h1]
  refine ⟨J₀, fun J hJ => ?_⟩
  refine (tsum_eq_sum fun j hj => hzero j ?_).symm
  by_contra hlt
  exact hj (Finset.mem_range.2 (lt_of_lt_of_le (not_le.1 hlt) hJ))

/-- The Poisson probability is continuous in the rate. -/
lemma tendsto_poissonMeasure_singleton {r : ℕ → ℝ≥0} {r₀ : ℝ≥0} (hr : Tendsto r atTop (𝓝 r₀)) (k : ℕ) :
    Tendsto (fun J => poissonMeasure (r J) {k}) atTop (𝓝 (poissonMeasure r₀ {k})) := by
  simp only [poissonMeasure_singleton]
  refine ENNReal.tendsto_ofReal ?_
  have hreal : Tendsto (fun J => ((r J : ℝ≥0) : ℝ)) atTop (𝓝 (r₀ : ℝ)) := NNReal.tendsto_coe.2 hr
  exact (((Real.continuous_exp.tendsto _).comp hreal.neg).mul (hreal.pow k)).div_const _

section Superposition

variable (Mj : ℕ → Measure X) [∀ j, IsFiniteMeasure (Mj j)]

/-- The product law of an independent sequence of finite Poisson processes. -/
noncomputable def seqLaw : Measure (ℕ → Config X) := Measure.infinitePi fun j => finiteLaw (Mj j)

instance : IsProbabilityMeasure (seqLaw Mj) := by
  unfold seqLaw
  infer_instance

/-- The partial superposition. -/
noncomputable def partialSum (J : ℕ) (ω : ℕ → Config X) : Config X := ∑ j ∈ Finset.range J, ω j

lemma measurable_partialSum (J : ℕ) : Measurable (partialSum (X := X) J) := by
  have : MeasurableAdd₂ (Config X) := ⟨measurable_config_add⟩
  unfold partialSum
  exact Finset.measurable_sum _ fun j _ => measurable_pi_apply j

/-- The law of a partial superposition. -/
lemma map_partialSum (J : ℕ) :
    (seqLaw Mj).map (partialSum J) = finiteLaw (∑ j ∈ Finset.range J, Mj j) := by
  have : MeasurableAdd₂ (Config X) := ⟨measurable_config_add⟩
  induction J with
  | zero =>
    have : partialSum (X := X) 0 = fun _ => 0 := by
      funext ω
      simp [partialSum]
    rw [this, Measure.map_const]
    simp [finiteLaw_zero]
  | succ J ih =>
    have hind : iIndepFun (fun (j : ℕ) (ω : ℕ → Config X) => ω j) (seqLaw Mj) :=
      iIndepFun_infinitePi (P := fun j => finiteLaw (Mj j)) (X := fun _ x => x) fun _ => measurable_id
    have hindJ := hind.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j)
      (s := Finset.range J) (i := J) (by simp)
    have hSeq : (∑ j ∈ Finset.range J, fun ω : ℕ → Config X => ω j) = partialSum J := by
      funext ω
      simp [partialSum, Finset.sum_apply]
    rw [hSeq] at hindJ
    have hmJ : Measurable fun ω : ℕ → Config X => ω J := measurable_pi_apply J
    have hS := measurable_partialSum (X := X) J
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hmJ.aemeasurable).1 hindJ
    have heval : (seqLaw Mj).map (fun ω => ω J) = finiteLaw (Mj J) :=
      (measurePreserving_eval_infinitePi (fun j => finiteLaw (Mj j)) J).map_eq
    rw [ih, heval] at hprod
    ext G hG
    have hsplit : partialSum (X := X) (J + 1) = (fun p : Config X × Config X => p.1 + p.2) ∘ fun ω => (partialSum J ω, ω J) := by
      funext ω
      simp [partialSum, Finset.sum_range_succ]
    rw [Measure.map_apply (measurable_partialSum _) hG, hsplit, preimage_comp, ← Measure.map_apply (hS.prodMk hmJ) (measurable_config_add hG), hprod,
      Measure.prod_apply (measurable_config_add hG), Finset.sum_range_succ]
    have hind' := (measurable_one : Measurable (1 : Config X → ℝ≥0∞)).indicator hG
    have h1 := lintegral_finiteLaw_add (∑ j ∈ Finset.range J, Mj j) (Mj J) hind'
    rw [lintegral_indicator_one hG] at h1
    rw [h1]
    refine lintegral_congr fun N₁ => ?_
    rw [← lintegral_indicator_one (measurable_prodMk_left (measurable_config_add hG))]
    refine lintegral_congr fun N₂ => ?_
    by_cases hm : N₁ + N₂ ∈ G
    · rw [indicator_of_mem hm, indicator_of_mem (by simpa using hm)]
      rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (by simpa using hm)]

lemma measurable_measureSum : Measurable fun ω : ℕ → Config X => (Measure.sum ω : Config X) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum fun j => (Measure.measurable_coe hs).comp (measurable_pi_apply j)

/-- **Countable superposition.** -/
theorem isPoissonLaw_sum : IsPoissonLaw (Measure.sum Mj) ((seqLaw Mj).map fun ω => (Measure.sum ω : Config X)) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_measureSum.aemeasurable).2 inferInstance, ?_⟩
  intro n A hA hd hfin
  have hc := measurable_counts (X := X) hA
  rw [Measure.map_map hc measurable_measureSum]
  set c : (ℕ → Config X) → Fin n → ℝ≥0∞ := (fun (N : Config X) (i : Fin n) => N (A i)) ∘ fun ω => Measure.sum ω with hcdef
  have hcapply : ∀ ω i, c ω i = ∑' j, ω j (A i) := fun ω i => Measure.sum_apply _ (hA i)
  have hcm : Measurable c := hc.comp measurable_measureSum
  have hmeval : ∀ j, (seqLaw Mj).map (fun ω => ω j) = finiteLaw (Mj j) := fun j =>
    (measurePreserving_eval_infinitePi (fun j => finiteLaw (Mj j)) j).map_eq
  -- each coordinate count is a natural number
  have hnat : ∀ᵐ ω ∂seqLaw Mj, ∀ (i : Fin n) (j : ℕ), ∃ k : ℕ, ω j (A i) = (k : ℝ≥0∞) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    have h1 := ae_finiteLaw_natCast (Mj j) (hA i)
    rw [← hmeval j] at h1
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h1
  -- the total count is finite
  have hfinite : ∀ᵐ ω ∂seqLaw Mj, ∀ i : Fin n, c ω i ≠ ⊤ := by
    refine ae_all_iff.2 fun i => ?_
    have hmeas : Measurable fun ω => c ω i := (measurable_pi_apply i).comp hcm
    have hint : ∫⁻ ω, c ω i ∂seqLaw Mj = Measure.sum Mj (A i) := by
      simp_rw [hcapply]
      rw [lintegral_tsum (f := fun (j : ℕ) (ω : ℕ → Config X) => ω j (A i))
          fun j => ((Measure.measurable_coe (hA i)).comp (measurable_pi_apply j)).aemeasurable,
        Measure.sum_apply _ (hA i)]
      refine tsum_congr fun j => ?_
      rw [← lintegral_apply_finiteLaw (Mj j) (hA i), ← hmeval j,
        lintegral_map (Measure.measurable_coe (hA i)) (measurable_pi_apply j)]
    exact ae_lt_top hmeas (by rw [hint]; exact hfin i) |>.mono fun ω h => h.ne
  -- the partial counts stabilize
  have hstable : ∀ᵐ ω ∂seqLaw Mj, ∀ i : Fin n, ∃ J₀, ∀ J ≥ J₀, partialSum J ω (A i) = c ω i := by
    filter_upwards [hnat, hfinite] with ω hω₁ hω₂ i
    obtain ⟨J₀, hJ₀⟩ := exists_forall_sum_eq_tsum (hω₁ i) (by rw [← hcapply]; exact hω₂ i)
    refine ⟨J₀, fun J hJ => ?_⟩
    rw [hcapply, ← hJ₀ J hJ, partialSum, Measure.finsetSum_apply]
  -- the probabilities of the events `c = k`
  have hprob : ∀ k : Fin n → ℕ, seqLaw Mj {ω | ∀ i, c ω i = k i} = ∏ i, poissonMeasure (Measure.sum Mj (A i)).toNNReal {k i} := by
    intro k
    set cast : (Fin n → ℕ) → Fin n → ℝ≥0∞ := fun (k : Fin n → ℕ) (i : Fin n) => (k i : ℝ≥0∞) with hcast
    have hcastm : Measurable cast := measurable_pi_iff.2 fun i => measurable_from_nat.comp (measurable_pi_apply i)
    have hcastinj : Function.Injective cast := fun a b hab => by
      funext i
      have := congrFun hab i
      simpa [hcast] using this
    have hS : ∀ J, Measurable ((fun (N : Config X) (i : Fin n) => N (A i)) ∘ partialSum J) := fun J =>
      hc.comp (measurable_partialSum J)
    have hAs : ∀ J, seqLaw Mj {ω | ∀ i, partialSum J ω (A i) = k i} =
        ∏ i, poissonMeasure ((∑ j ∈ Finset.range J, Mj j) (A i)).toNNReal {k i} := by
      intro J
      have hset : {ω : ℕ → Config X | ∀ i, partialSum J ω (A i) = k i} =
          ((fun (N : Config X) (i : Fin n) => N (A i)) ∘ partialSum J) ⁻¹' {cast k} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, Function.comp, mem_singleton_iff, funext_iff, hcast]
      have hmap := map_counts_finiteLaw n (∑ j ∈ Finset.range J, Mj j) A hA hd
      rw [hset, ← Measure.map_apply (hS J) (measurableSet_singleton _), ← Measure.map_map hc (measurable_partialSum J),
        map_partialSum, hmap, Measure.map_apply hcastm (measurableSet_singleton _)]
      have hpre : cast ⁻¹' {cast k} = {k} := by
        ext a
        simp [hcastinj.eq_iff]
      rw [hpre, Measure.pi_singleton]
    have hlim := tendsto_measure_of_ae_tendsto_indicator (μ := seqLaw Mj) (L := atTop)
      (A := {ω | ∀ i, c ω i = k i}) (As := fun J => {ω | ∀ i, partialSum J ω (A i) = k i})
      ?_ ?_ MeasurableSet.univ (measure_ne_top _ _) (Eventually.of_forall fun _ => subset_univ _) ?_
    · have hrate : ∀ i, Tendsto (fun J => ((∑ j ∈ Finset.range J, Mj j) (A i)).toNNReal) atTop
          (𝓝 (Measure.sum Mj (A i)).toNNReal) := by
        intro i
        refine (ENNReal.tendsto_toNNReal (hfin i)).comp ?_
        rw [Measure.sum_apply _ (hA i)]
        have := ENNReal.tendsto_nat_tsum fun j => Mj j (A i)
        simpa [Measure.finsetSum_apply] using this
      have hlim₂ : Tendsto (fun J => ∏ i, poissonMeasure ((∑ j ∈ Finset.range J, Mj j) (A i)).toNNReal {k i}) atTop
          (𝓝 (∏ i, poissonMeasure (Measure.sum Mj (A i)).toNNReal {k i})) :=
        ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => tendsto_poissonMeasure_singleton (hrate i) (k i))
          (fun i _ => measure_ne_top _ _)
      simp_rw [hAs] at hlim
      exact tendsto_nhds_unique hlim hlim₂
    · have : {ω | ∀ i, c ω i = k i} = c ⁻¹' {cast k} := by
        ext ω
        simp [funext_iff, hcast]
      rw [this]
      exact hcm (measurableSet_singleton _)
    · intro J
      have : {ω | ∀ i, partialSum J ω (A i) = k i} = ((fun (N : Config X) (i : Fin n) => N (A i)) ∘ partialSum J) ⁻¹' {cast k} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, Function.comp, mem_singleton_iff, funext_iff, hcast]
      rw [this]
      exact (hS J) (measurableSet_singleton _)
    · filter_upwards [hstable] with ω hω
      choose J₀ hJ₀ using hω
      filter_upwards [eventually_ge_atTop (Finset.univ.sup J₀)] with J hJ
      have hJ' : ∀ i, partialSum J ω (A i) = c ω i := fun i => hJ₀ i J ((Finset.le_sup (Finset.mem_univ i)).trans hJ)
      simp only [hJ']
  -- the integer-valued version
  set τ : (ℕ → Config X) → Fin n → ℕ := fun ω i => ⌊(c ω i).toReal⌋₊ with hτ
  have hτm : Measurable τ := measurable_pi_iff.2 fun i =>
    Nat.measurable_floor.comp (((measurable_pi_apply i).comp hcm).ennreal_toReal)
  have hτc : ∀ᵐ ω ∂seqLaw Mj, ∀ i, c ω i = (τ ω i : ℝ≥0∞) := by
    filter_upwards [hnat, hfinite] with ω hω₁ hω₂ i
    obtain ⟨J₀, hJ₀⟩ := exists_forall_sum_eq_tsum (hω₁ i) (by rw [← hcapply]; exact hω₂ i)
    have hnatsum : ∃ m : ℕ, c ω i = (m : ℝ≥0∞) := by
      rw [hcapply, ← hJ₀ J₀ le_rfl]
      choose g hg using hω₁ i
      exact ⟨∑ j ∈ Finset.range J₀, g j, by simp [hg]⟩
    obtain ⟨m, hm⟩ := hnatsum
    simp [hτ, hm]
  have hmapτ : (seqLaw Mj).map τ = Measure.pi fun i => poissonMeasure (Measure.sum Mj (A i)).toNNReal := by
    refine Measure.ext_iff_singleton.2 fun k => ?_
    rw [Measure.map_apply hτm (measurableSet_singleton k), Measure.pi_singleton, ← hprob k]
    refine measure_congr ?_
    filter_upwards [hτc] with ω hω
    refine propext ?_
    show τ ω = k ↔ ∀ i, c ω i = k i
    simp only [hω, funext_iff, Nat.cast_inj]
  have hcast : Measurable fun (k : Fin n → ℕ) (i : Fin n) => (k i : ℝ≥0∞) :=
    measurable_pi_iff.2 fun i => measurable_from_nat.comp (measurable_pi_apply i)
  rw [← hmapτ, Measure.map_map hcast hτm]
  refine Measure.map_congr ?_
  filter_upwards [hτc] with ω hω
  funext i
  exact hω i

end Superposition

/-- **Existence of the Poisson law** for a σ-finite intensity. -/
theorem exists_isPoissonLaw (M : Measure X) [SigmaFinite M] : ∃ L, IsPoissonLaw M L := by
  have hfin : ∀ j, IsFiniteMeasure (M.restrict (disjointed (spanningSets M) j)) := fun j =>
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (disjointed_subset _ j)).trans_lt (measure_spanningSets_lt_top M j)⟩
  have hsum := isPoissonLaw_sum fun j => M.restrict (disjointed (spanningSets M) j)
  rw [sum_restrict_disjointed_spanningSets] at hsum
  exact ⟨_, hsum⟩

/-- **`pppLaw` is the Poisson law**: statement `pppLaw_spec` of ARCHITECTURE §3.3, item 8. -/
theorem pppLaw_spec (M : Measure X) [SigmaFinite M] :
    IsPoissonLaw M (pppLaw M) ∧ ∀ L, IsPoissonLaw M L → L = pppLaw M := by
  have hex := exists_isPoissonLaw M
  have hp : IsPoissonLaw M (pppLaw M) := by
    simp only [pppLaw, hex, dite_true]
    exact hex.choose_spec
  exact ⟨hp, fun L hL => hL.unique hp⟩

lemma isPoissonLaw_pppLaw (M : Measure X) [SigmaFinite M] : IsPoissonLaw M (pppLaw M) := (pppLaw_spec M).1

/-- The count on one set of finite mass is Poisson. -/
lemma _root_.GMCTilings.IsPoissonLaw.map_apply {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L) {A : Set X}
    (hA : MeasurableSet A) (hfin : M A ≠ ⊤) :
    L.map (fun N => N A) = (poissonMeasure (M A).toNNReal).map fun k : ℕ => (k : ℝ≥0∞) := by
  have hc := h.counts 1 (fun _ => A) (fun _ => hA) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hfin)
  have hev : Measurable fun v : Fin 1 → ℝ≥0∞ => v 0 := measurable_pi_apply 0
  have h1 := congrArg (Measure.map fun v : Fin 1 → ℝ≥0∞ => v 0) hc
  have hm : Measurable fun (N : Config X) (_ : Fin 1) => N A := measurable_pi_iff.2 fun _ => Measure.measurable_coe hA
  have hk : Measurable fun (k : Fin 1 → ℕ) (i : Fin 1) => (k i : ℝ≥0∞) :=
    measurable_pi_iff.2 fun i => measurable_from_nat.comp (measurable_pi_apply i)
  rw [Measure.map_map hev hm, Measure.map_map hev hk] at h1
  have hcomp : ((fun v : Fin 1 → ℝ≥0∞ => v 0) ∘ fun (k : Fin 1 → ℕ) (i : Fin 1) => (k i : ℝ≥0∞)) =
      (fun k : ℕ => (k : ℝ≥0∞)) ∘ fun k : Fin 1 → ℕ => k 0 := rfl
  rw [hcomp, ← Measure.map_map measurable_from_nat (measurable_pi_apply 0)] at h1
  have heval := (measurePreserving_eval (fun _ : Fin 1 => poissonMeasure (M A).toNNReal) 0).map_eq
  rw [show (fun k : Fin 1 → ℕ => k 0) = Function.eval 0 from rfl, heval] at h1
  exact h1

/-- **The void probability** `P(N(A) = 0) = e^{-M(A)}`. -/
theorem _root_.GMCTilings.IsPoissonLaw.void {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L) {A : Set X}
    (hA : MeasurableSet A) (hfin : M A ≠ ⊤) : L {N | N A = 0} = ENNReal.ofReal (Real.exp (-(M A).toReal)) := by
  have h1 : L.map (fun N => N A) {0} = (poissonMeasure (M A).toNNReal).map (fun k : ℕ => (k : ℝ≥0∞)) {0} := by
    rw [h.map_apply hA hfin]
  rw [Measure.map_apply (Measure.measurable_coe hA) (measurableSet_singleton 0),
    Measure.map_apply measurable_from_nat (measurableSet_singleton 0)] at h1
  have hpre : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {0} = {0} := by
    ext k
    simp
  rw [hpre, poissonMeasure_singleton] at h1
  have hset : {N : Config X | N A = 0} = (fun N : Config X => N A) ⁻¹' {0} := rfl
  rw [hset, h1]
  simp [ENNReal.toReal]

/-- Counts on sets of finite mass are almost surely natural numbers. -/
theorem _root_.GMCTilings.IsPoissonLaw.ae_natCast {M : Measure X} {L : Measure (Config X)} (h : IsPoissonLaw M L) {A : Set X}
    (hA : MeasurableSet A) (hfin : M A ≠ ⊤) : ∀ᵐ N ∂L, ∃ k : ℕ, N A = (k : ℝ≥0∞) := by
  have hm : Measurable fun N : Config X => N A := Measure.measurable_coe hA
  have hae : ∀ᵐ v ∂L.map (fun N => N A), v ∈ range fun k : ℕ => (k : ℝ≥0∞) := by
    rw [h.map_apply hA hfin]
    have hnull : (poissonMeasure (M A).toNNReal).map (fun k : ℕ => (k : ℝ≥0∞)) (range fun k : ℕ => (k : ℝ≥0∞))ᶜ = 0 := by
      rw [Measure.map_apply measurable_from_nat measurableSet_range_natCast.compl]
      have : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' (range fun k : ℕ => (k : ℝ≥0∞))ᶜ = ∅ := by
        ext k
        simp
      rw [this, measure_empty]
    have := compl_mem_ae_iff.2 hnull
    rwa [compl_compl] at this
  have := ae_of_ae_map hm.aemeasurable hae
  filter_upwards [this] with N hN
  obtain ⟨k, hk⟩ := hN
  exact ⟨k, hk.symm⟩

end GMCTilings.Poisson
