import ParameterizedWalk.Domain.P3Kernels
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Laws of Markov chains on `E^ℕ` and their continuity (packet PW2-P3; Paper Propositions 9.20, 9.21)

For a Markov kernel `P` on `E` and `x ∈ E`, `markovChainLaw P x` is the law on `E^ℕ` (product topology) of the
time-homogeneous Markov chain with kernel `P` started from `x`: Mathlib's Ionescu–Tulcea measure `Kernel.traj` of the
kernels `(x_0, …, x_n) ↦ P(x_n)` (`chainKernel`), from the initial point `x`. Its law on the first `m + 1` coordinates is
`Kernel.partialTraj`, Mathlib's iterated composition of the kernels (`markovChainLaw_map_frestrictLe`,
`partialTraj_chainKernel_succ_apply`: the law of `(X_0, …, X_{m+1})` is the law of `(X_0, …, X_m)` composed with
`P(X_m)`).

* `weakTendsto_partialTraj_chainKernel`: if `x_n → x` and `P_n(x'_n) → P(x')` whenever `x'_n → x'` ((9.49)), the laws of
  the first `m + 1` states converge, for every `m` (induction on `m` with `weakTendsto_compProd_of_continuous_convergence`,
  which is Proposition 9.19);
* `tendsto_of_forall_tendsto_map_frestrictLe`: on a countable product, convergence of all the laws of the first `m + 1`
  coordinates gives weak convergence (portmanteau with closed sets: a closed `F ⊆ E^ℕ` is the decreasing intersection of
  the cylinders over the closures of its projections);
* `tendsto_markovChainLaw`: Proposition 9.20;
* `tendsto_iSup_levyProkhorovEDist_markovChainLaw`: Proposition 9.21 (compact `E`, uniform convergence in the
  Lévy–Prokhorov distance), for the chain on `E × F` with kernels `P_n ∘ π_E` started from `(z, y)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction TopologicalSpace Preorder
open scoped ENNReal

namespace ParameterizedWalk.P3

variable {E : Type*} [MeasurableSpace E]

/-! ### The law of the chain on `E^ℕ` -/

/-- The kernels of the time-homogeneous chain with kernel `P`, in the form used by Ionescu–Tulcea: the next state has
law `P(x_n)` given the trajectory `(x_0, …, x_n)`. -/
noncomputable def chainKernel (P : Kernel E E) (n : ℕ) : Kernel (Π _ : Finset.Iic n, E) E :=
  P.comap (fun h => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

@[simp] lemma chainKernel_apply (P : Kernel E E) (n : ℕ) (h : Π _ : Finset.Iic n, E) :
    chainKernel P n h = P (h ⟨n, Finset.mem_Iic.2 le_rfl⟩) := rfl

instance (P : Kernel E E) [IsMarkovKernel P] (n : ℕ) : IsMarkovKernel (chainKernel P n) := by
  unfold chainKernel; infer_instance

/-- **The law of the Markov chain with kernel `P` started from `x`**, on `E^ℕ` (coordinate `0` is the initial state). -/
noncomputable def markovChainLaw (P : Kernel E E) [IsMarkovKernel P] (x : E) : Measure (ℕ → E) :=
  Kernel.traj (X := fun _ => E) (chainKernel P) 0 (fun _ => x)

instance (P : Kernel E E) [IsMarkovKernel P] (x : E) : IsProbabilityMeasure (markovChainLaw P x) := by
  unfold markovChainLaw; infer_instance

/-- The law of the first `m + 1` states of the chain. -/
theorem markovChainLaw_map_frestrictLe (P : Kernel E E) [IsMarkovKernel P] (x : E) (m : ℕ) :
    (markovChainLaw P x).map (frestrictLe m) =
      Kernel.partialTraj (X := fun _ => E) (chainKernel P) 0 m (fun _ => x) :=
  Kernel.traj_map_frestrictLe_apply 0 m _

/-- The initial state of the chain is `x`. -/
theorem partialTraj_chainKernel_zero_apply (P : Kernel E E) (x₀ : Π _ : Finset.Iic 0, E) :
    Kernel.partialTraj (X := fun _ => E) (chainKernel P) 0 0 x₀ = Measure.dirac x₀ := by
  rw [Kernel.partialTraj_self, Kernel.id_apply]

/-- **The Markov property in law**: the law of `(X_0, …, X_{m+1})` is the law of `(X_0, …, X_m)` composed with the
kernel `P(X_m)` (with the identification `Π_{i ≤ m+1} = Π_{i ≤ m} × E`). -/
theorem partialTraj_chainKernel_succ_apply (P : Kernel E E) [IsMarkovKernel P] (m : ℕ)
    (x₀ : Π _ : Finset.Iic 0, E) :
    Kernel.partialTraj (X := fun _ => E) (chainKernel P) 0 (m + 1) x₀ =
      ((Kernel.partialTraj (X := fun _ => E) (chainKernel P) 0 m x₀) ⊗ₘ
        ((chainKernel P m).map (MeasurableEquiv.piSingleton (X := fun _ => E) m))).map
        (IicProdIoc (X := fun _ => E) m (m + 1)) := by
  rw [Kernel.partialTraj_succ_of_le (Nat.zero_le m), Kernel.map_apply, Kernel.comp_apply,
    Measure.compProd_eq_comp_prod]
  exact measurable_IicProdIoc

/-! ### Convergence of the laws of the first `m + 1` states -/

section Topology

variable [TopologicalSpace E] [BorelSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E]

omit [BorelSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E] in
/-- The identification `E ≅ Π_{i ∈ (m, m+1]} E` is continuous. -/
theorem continuous_piSingleton (m : ℕ) : Continuous (MeasurableEquiv.piSingleton (X := fun _ => E) m) := by
  refine continuous_pi fun i => ?_
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = m + 1 := Nat.mem_Ioc_succ.1 hi
  exact continuous_id

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E] in
/-- The concatenation `Π_{i ≤ a} E × Π_{i ∈ (a, b]} E → Π_{i ≤ b} E` is continuous. -/
theorem continuous_IicProdIoc (a b : ℕ) : Continuous (IicProdIoc (X := fun _ => E) a b) := by
  refine continuous_pi fun i => ?_
  by_cases h : (i : ℕ) ≤ a
  · have : (fun x : (Π _ : Finset.Iic a, E) × (Π _ : Finset.Ioc a b, E) => IicProdIoc (X := fun _ => E) a b x i) =
        fun x => x.1 ⟨i, Finset.mem_Iic.2 h⟩ := by
      funext x
      simp [IicProdIoc, h]
    rw [this]
    exact (continuous_apply _).comp continuous_fst
  · have : (fun x : (Π _ : Finset.Iic a, E) × (Π _ : Finset.Ioc a b, E) => IicProdIoc (X := fun _ => E) a b x i) =
        fun x => x.2 ⟨i, Finset.mem_Ioc.2 ⟨not_le.1 h, Finset.mem_Iic.1 i.2⟩⟩ := by
      funext x
      simp [IicProdIoc, h]
    rw [this]
    exact (continuous_apply _).comp continuous_snd

/-- **The laws of the first `m + 1` states converge** (induction on `m`; each step is Proposition 9.19,
`weakTendsto_compProd_of_continuous_convergence`): `x_n → x` and (9.49) give
`(X^n_0, …, X^n_m) → (X_0, …, X_m)` in law for the chains with kernels `P_n` from `x_n` and `P` from `x`. -/
theorem weakTendsto_partialTraj_chainKernel {Ps : ℕ → Kernel E E} {P : Kernel E E} [∀ n, IsMarkovKernel (Ps n)]
    [IsMarkovKernel P]
    (hP : ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) → WeakTendsto atTop (fun n => Ps n (xs n)) (P x))
    {xs : ℕ → E} {x : E} (hx : Tendsto xs atTop (𝓝 x)) (m : ℕ) :
    WeakTendsto atTop (fun n => Kernel.partialTraj (X := fun _ => E) (chainKernel (Ps n)) 0 m (fun _ => xs n))
      (Kernel.partialTraj (X := fun _ => E) (chainKernel P) 0 m (fun _ => x)) := by
  induction m with
  | zero =>
    simp only [partialTraj_chainKernel_zero_apply]
    intro g
    simp only [integral_dirac' _ _ g.continuous.stronglyMeasurable]
    have : Tendsto (fun n => (fun _ : Finset.Iic 0 => xs n)) atTop (𝓝 (fun _ => x)) :=
      tendsto_pi_nhds.2 fun _ => hx
    exact (g.continuous.tendsto _).comp this
  | succ m ih =>
    have hmk : ∀ (Q : Kernel E E) [IsMarkovKernel Q],
        IsMarkovKernel ((chainKernel Q m).map (MeasurableEquiv.piSingleton (X := fun _ => E) m)) := fun Q _ =>
      Kernel.IsMarkovKernel.map _ (MeasurableEquiv.piSingleton m).measurable
    have : ∀ n, IsMarkovKernel ((chainKernel (Ps n) m).map (MeasurableEquiv.piSingleton (X := fun _ => E) m)) :=
      fun n => hmk (Ps n)
    have := hmk P
    have hpL : ∀ n, IsProbabilityMeasure
        (Kernel.partialTraj (X := fun _ => E) (chainKernel (Ps n)) 0 m (fun _ => xs n)) := fun n => inferInstance
    simp only [partialTraj_chainKernel_succ_apply]
    refine WeakTendsto.map_of_continuous ?_ (continuous_IicProdIoc m (m + 1))
    refine weakTendsto_compProd_of_continuous_convergence ih ?_
    intro hs h hh
    have hlast : Tendsto (fun n => hs n ⟨m, Finset.mem_Iic.2 le_rfl⟩) atTop
        (𝓝 (h ⟨m, Finset.mem_Iic.2 le_rfl⟩)) := tendsto_pi_nhds.1 hh _
    have hconv := hP _ _ hlast
    have heq : ∀ (Q : Kernel E E) (k : Π _ : Finset.Iic m, E),
        ((chainKernel Q m).map (MeasurableEquiv.piSingleton (X := fun _ => E) m)) k =
          (Q (k ⟨m, Finset.mem_Iic.2 le_rfl⟩)).map (MeasurableEquiv.piSingleton (X := fun _ => E) m) := fun Q k => by
      rw [Kernel.map_apply, chainKernel_apply]
      exact (MeasurableEquiv.piSingleton m).measurable
    simp only [heq]
    exact WeakTendsto.map_of_continuous hconv (continuous_piSingleton m)

end Topology

/-! ### From the first `m + 1` coordinates to `E^ℕ` -/

section Product

variable [TopologicalSpace E] [BorelSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E] in
/-- A closed set of `E^ℕ` (product topology) is the intersection of the cylinders over the closures of its projections
to the first `m + 1` coordinates. -/
theorem eq_iInter_preimage_closure_image_frestrictLe {F : Set (ℕ → E)} (hF : IsClosed F) :
    F = ⋂ m, (frestrictLe (π := fun _ => E) m) ⁻¹' closure (frestrictLe (π := fun _ => E) m '' F) := by
  refine Set.Subset.antisymm (fun ω hω => Set.mem_iInter.2 fun m => subset_closure (Set.mem_image_of_mem _ hω)) ?_
  intro ω hω
  by_contra hωF
  have hnhds : Fᶜ ∈ 𝓝 ω := hF.isOpen_compl.mem_nhds hωF
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hsub⟩ := hnhds
  set m := I.sup id with hm_def
  have hm : ∀ i ∈ I, i ≤ m := fun i hi => Finset.le_sup (f := id) hi
  have hω' := Set.mem_iInter.1 hω m
  rw [Set.mem_preimage, mem_closure_iff_nhds] at hω'
  set V : Set (Π _ : Finset.Iic m, E) :=
    ⋂ i : I, (fun h => h ⟨i, Finset.mem_Iic.2 (hm i i.2)⟩) ⁻¹' t i with hV_def
  have hV : V ∈ 𝓝 (frestrictLe (π := fun _ => E) m ω) := by
    refine Filter.iInter_mem.2 fun i => ?_
    exact (continuous_apply _).continuousAt.preimage_mem_nhds (ht i)
  obtain ⟨_, hhV, ω', hω'F, rfl⟩ := hω' V hV
  refine hsub (fun i hi => ?_) hω'F
  have := Set.mem_iInter.1 hhV ⟨i, hi⟩
  simpa using this

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E] in
/-- The cylinders over the closures of the projections decrease. -/
theorem antitone_preimage_closure_image_frestrictLe (F : Set (ℕ → E)) :
    Antitone fun m => (frestrictLe (π := fun _ => E) m) ⁻¹' closure (frestrictLe (π := fun _ => E) m '' F) := by
  intro m m' hmm' ω hω
  simp only [Set.mem_preimage] at hω ⊢
  have hc : Continuous (frestrictLe₂ (π := fun _ => E) hmm') := continuous_pi fun i => continuous_apply _
  have h := map_mem_closure hc hω (t := frestrictLe (π := fun _ => E) m '' F) (by
    rintro _ ⟨ω'', hω'', rfl⟩
    exact ⟨ω'', hω'', rfl⟩)
  exact h

/-- **Weak convergence on `E^ℕ` from the first `m + 1` coordinates**: if the laws of the first `m + 1` coordinates converge
weakly for every `m`, the laws on `E^ℕ` (product topology) converge weakly. -/
theorem weakTendsto_of_forall_weakTendsto_map_frestrictLe {Qs : ℕ → Measure (ℕ → E)} {Q : Measure (ℕ → E)}
    [∀ n, IsProbabilityMeasure (Qs n)] [IsProbabilityMeasure Q]
    (h : ∀ m, WeakTendsto atTop (fun n => (Qs n).map (frestrictLe (π := fun _ => E) m))
      (Q.map (frestrictLe (π := fun _ => E) m))) :
    WeakTendsto atTop Qs Q := by
  have hPM : @Tendsto ℕ (ProbabilityMeasure (ℕ → E)) (fun n => ⟨Qs n, inferInstance⟩) atTop
      (𝓝 ⟨Q, inferInstance⟩) := by
    refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
    simp only [ProbabilityMeasure.coe_mk]
    have hmeas : ∀ m, MeasurableSet ((frestrictLe (π := fun _ => E) m) ⁻¹'
        closure (frestrictLe (π := fun _ => E) m '' F)) := fun m =>
      (measurable_frestrictLe m) isClosed_closure.measurableSet
    have hbound : ∀ m, limsup (fun n => Qs n F) atTop ≤
        Q ((frestrictLe (π := fun _ => E) m) ⁻¹' closure (frestrictLe (π := fun _ => E) m '' F)) := by
      intro m
      have : ∀ n, IsProbabilityMeasure ((Qs n).map (frestrictLe (π := fun _ => E) m)) := fun n =>
        (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe m).aemeasurable).2 inferInstance
      have : IsProbabilityMeasure (Q.map (frestrictLe (π := fun _ => E) m)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe m).aemeasurable).2 inferInstance
      have hm := (h m).tendsto_probabilityMeasure
      have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hm
        (isClosed_closure (s := frestrictLe (π := fun _ => E) m '' F))
      simp only [ProbabilityMeasure.coe_mk] at hlim
      rw [Measure.map_apply (measurable_frestrictLe m) isClosed_closure.measurableSet] at hlim
      simp_rw [Measure.map_apply (measurable_frestrictLe m) isClosed_closure.measurableSet] at hlim
      refine le_trans (limsup_le_limsup (Eventually.of_forall fun n => measure_mono ?_)) hlim
      exact fun ω hω => subset_closure (Set.mem_image_of_mem _ hω)
    have hlimQ := tendsto_measure_iInter_atTop (μ := Q) (fun m => (hmeas m).nullMeasurableSet)
      (antitone_preimage_closure_image_frestrictLe F) ⟨0, measure_ne_top _ _⟩
    rw [← eq_iInter_preimage_closure_image_frestrictLe hF] at hlimQ
    exact ge_of_tendsto' hlimQ hbound
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPM

/-- **Proposition 9.20 (support form)**: if `P_n(x'_n) → P(x')` whenever `x'_n → x'` ((9.49)), then `x_n → x` implies that the
laws on `E^ℕ` of the chains with kernels `P_n` from `x_n` converge weakly to the law of the chain with kernel `P` from
`x` ((9.50)). -/
theorem weakTendsto_markovChainLaw {Ps : ℕ → Kernel E E} {P : Kernel E E} [∀ n, IsMarkovKernel (Ps n)]
    [IsMarkovKernel P]
    (hP : ∀ (xs : ℕ → E) (x : E), Tendsto xs atTop (𝓝 x) → WeakTendsto atTop (fun n => Ps n (xs n)) (P x))
    {xs : ℕ → E} {x : E} (hx : Tendsto xs atTop (𝓝 x)) :
    WeakTendsto atTop (fun n => markovChainLaw (Ps n) (xs n)) (markovChainLaw P x) := by
  refine weakTendsto_of_forall_weakTendsto_map_frestrictLe fun m => ?_
  simp only [markovChainLaw_map_frestrictLe]
  exact weakTendsto_partialTraj_chainKernel hP hx m

end Product

/-! ### Lévy–Prokhorov distance and weak convergence -/

section LevyProkhorov

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Convergence in the Lévy–Prokhorov distance implies weak convergence. -/
theorem weakTendsto_of_tendsto_levyProkhorovEDist {ι : Type*} {L : Filter ι} {μs : ι → Measure S}
    {μ : Measure S} [hμs : ∀ i, IsProbabilityMeasure (μs i)] [hμ : IsProbabilityMeasure μ]
    (h : Tendsto (fun i => levyProkhorovEDist (μs i) μ) L (𝓝 0)) : WeakTendsto L μs μ := by
  let Ps : ι → ProbabilityMeasure S := fun i => ⟨μs i, hμs i⟩
  let P : ProbabilityMeasure S := ⟨μ, hμ⟩
  have hLP : Tendsto (fun i => LevyProkhorov.ofMeasure (Ps i)) L (𝓝 (LevyProkhorov.ofMeasure P)) :=
    tendsto_iff_edist_tendsto_0.2 h
  have hc := (LevyProkhorov.continuous_toMeasure_probabilityMeasure (Ω := S)).continuousAt.tendsto.comp hLP
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hc

/-- On a separable space, weak convergence implies convergence in the Lévy–Prokhorov distance. -/
theorem tendsto_levyProkhorovEDist_of_weakTendsto [SeparableSpace S] {ι : Type*} {L : Filter ι}
    {μs : ι → Measure S} {μ : Measure S} [hμs : ∀ i, IsProbabilityMeasure (μs i)] [hμ : IsProbabilityMeasure μ]
    (h : WeakTendsto L μs μ) : Tendsto (fun i => levyProkhorovEDist (μs i) μ) L (𝓝 0) := by
  have hLP := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := S)).continuousAt.tendsto.comp
    h.tendsto_probabilityMeasure
  exact tendsto_iff_edist_tendsto_0.1 hLP

end LevyProkhorov

/-! ### Uniform convergence of the chain laws on a compact space (Proposition 9.21) -/

section Uniform

open scoped PiCountable

variable {E F : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [SeparableSpace F] [MeasurableSpace F] [BorelSpace F]

/-- A Markov kernel as a map into the probability measures. -/
noncomputable def kernelPM {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    (x : X) : ProbabilityMeasure Y :=
  ⟨κ x, inferInstance⟩

/-- **Proposition 9.21 (support form)**: for compact `E`, `y ∈ F`, Markov kernels `P_n, P : E → P(E × F)` with `P`
continuous and `sup_z d_Pr(P_n(z), P(z)) → 0`, the laws `Q_n(z)`, `Q(z)` on `(E × F)^ℕ` of the chains with kernels
`P_n ∘ π_E`, `P ∘ π_E` started from `(z, y)` satisfy `sup_z d_Pr(Q_n(z), Q(z)) → 0`, for the Lévy–Prokhorov distance of the
metric `∑_k 2^{-k} min(1, d)`-type product metric `PiCountable` on `(E × F)^ℕ` (it induces the product topology). -/
theorem tendsto_iSup_levyProkhorovEDist_markovChainLaw (y : F) {Ps : ℕ → Kernel E (E × F)} {P : Kernel E (E × F)}
    [∀ n, IsMarkovKernel (Ps n)] [IsMarkovKernel P] (hPc : Continuous (kernelPM P))
    (hunif : Tendsto (fun n => ⨆ z, levyProkhorovEDist (Ps n z) (P z)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ z, levyProkhorovEDist (markovChainLaw ((Ps n).comap Prod.fst measurable_fst) (z, y))
      (markovChainLaw (P.comap Prod.fst measurable_fst) (z, y))) atTop (𝓝 0) := by
  set Q : E → Measure (ℕ → E × F) := fun z => markovChainLaw (P.comap Prod.fst measurable_fst) (z, y) with hQ
  set Qs : ℕ → E → Measure (ℕ → E × F) := fun n z =>
    markovChainLaw ((Ps n).comap Prod.fst measurable_fst) (z, y) with hQs
  -- `P` is continuous for the Lévy–Prokhorov distance
  have hPw : ∀ (ws : ℕ → E) (w : E), Tendsto ws atTop (𝓝 w) → WeakTendsto atTop (fun n => P (ws n)) (P w) :=
    fun ws w hw => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      ((hPc.continuousAt (x := w)).tendsto.comp hw)
  -- continuity of `Q`
  have hQc : ∀ (zs : ℕ → E) (z : E), Tendsto zs atTop (𝓝 z) → WeakTendsto atTop (fun n => Q (zs n)) (Q z) := by
    intro zs z hz
    refine weakTendsto_markovChainLaw (Ps := fun _ => P.comap Prod.fst measurable_fst) ?_
      (hz.prodMk_nhds tendsto_const_nhds)
    intro ws w hw
    simp only [Kernel.comap_apply]
    exact hPw _ _ ((continuous_fst.tendsto w).comp hw)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_le] at hcon
  obtain ⟨ns, hns, hεns⟩ := Filter.extraction_of_frequently_atTop hcon
  have hz : ∀ k, ∃ z, ε < levyProkhorovEDist (Qs (ns k) z) (Q z) := fun k => lt_iSup_iff.1 (hεns k)
  choose zs hzs using hz
  obtain ⟨z, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := zs) (fun _ => Set.mem_univ _)
  set ms : ℕ → ℕ := ns ∘ φ with hms
  have hmsT : Tendsto ms atTop atTop := (hns.comp hφ).tendsto_atTop
  -- the kernels along `ms` satisfy (9.49)
  have hP' : ∀ (ws : ℕ → E × F) (w : E × F), Tendsto ws atTop (𝓝 w) →
      WeakTendsto atTop (fun j => ((Ps (ms j)).comap Prod.fst (measurable_fst : Measurable (Prod.fst : E × F → E)))
        (ws j)) ((P.comap Prod.fst (measurable_fst : Measurable (Prod.fst : E × F → E))) w) := by
    intro ws w hw
    simp only [Kernel.comap_apply]
    have hw1 : Tendsto (fun j => (ws j).1) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hw
    refine weakTendsto_of_tendsto_levyProkhorovEDist ?_
    have h1 : Tendsto (fun j => ⨆ z, levyProkhorovEDist (Ps (ms j) z) (P z)) atTop (𝓝 0) := hunif.comp hmsT
    have h2 : Tendsto (fun j => levyProkhorovEDist (P (ws j).1) (P w.1)) atTop (𝓝 0) :=
      tendsto_levyProkhorovEDist_of_weakTendsto (hPw _ _ hw1)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun j => ?_
    calc levyProkhorovEDist (Ps (ms j) (ws j).1) (P w.1)
        ≤ levyProkhorovEDist (Ps (ms j) (ws j).1) (P (ws j).1) + levyProkhorovEDist (P (ws j).1) (P w.1) :=
          levyProkhorovEDist_triangle _ _ _
      _ ≤ (⨆ z, levyProkhorovEDist (Ps (ms j) z) (P z)) + levyProkhorovEDist (P (ws j).1) (P w.1) := by
          gcongr
          exact le_iSup (fun z => levyProkhorovEDist (Ps (ms j) z) (P z)) _
  have hA : WeakTendsto atTop (fun j => Qs (ms j) (zs (φ j))) (Q z) :=
    weakTendsto_markovChainLaw hP' (hlim.prodMk_nhds tendsto_const_nhds)
  have hB : WeakTendsto atTop (fun j => Q (zs (φ j))) (Q z) := hQc _ _ hlim
  have hA' := tendsto_levyProkhorovEDist_of_weakTendsto hA
  have hB' := tendsto_levyProkhorovEDist_of_weakTendsto hB
  have hsum := hA'.add hB'
  rw [add_zero] at hsum
  obtain ⟨j, hj⟩ := (hsum.eventually (gt_mem_nhds hε)).exists
  refine absurd (hzs (φ j)) (not_lt.2 ?_)
  calc levyProkhorovEDist (Qs (ns (φ j)) (zs (φ j))) (Q (zs (φ j)))
      ≤ levyProkhorovEDist (Qs (ms j) (zs (φ j))) (Q z) + levyProkhorovEDist (Q z) (Q (zs (φ j))) :=
        levyProkhorovEDist_triangle _ _ _
    _ = levyProkhorovEDist (Qs (ms j) (zs (φ j))) (Q z) + levyProkhorovEDist (Q (zs (φ j))) (Q z) := by
        rw [levyProkhorovEDist_comm (Q z)]
    _ ≤ ε := hj.le

end Uniform

end ParameterizedWalk.P3
