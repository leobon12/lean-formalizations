import ThickPoints.HdDefs

/-!
# A walk in independent stationary random environments sees fresh environments: the proof (step H5)

`adapted`: the general fact. `T` acts measurably on environments and preserves the law of each `ξ_i`; the point `x_i`
is measurable for a `σ`-algebra `𝓖_i` independent of `ξ_i`, and the earlier transformed environments are `𝓖_i`-measurable.
Then the `T (x_i) ξ_i` are independent and have the laws of the `ξ_i`. The index set is any linear order.
-/

open MeasureTheory ProbabilityTheory Set
open PositiveQMetric

namespace ThickPoints.Hd

/-- One step: a transformation chosen from independent information does not change the law, and the result is
independent of that information. -/
theorem step {Ω A E : Type*} {𝓖 mΩ : MeasurableSpace Ω} [mA : MeasurableSpace A] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΩ) {T : A → E → E} (hT : Measurable (Function.uncurry T))
    {x : Ω → A} (hx : Measurable[𝓖] x) {ξ : Ω → E} (hξ : Measurable ξ) (hind : Indep 𝓖 (mE.comap ξ) P)
    (hlaw : ∀ a, (P.map ξ).map (T a) = P.map ξ) {B : Set Ω} (hB : MeasurableSet[𝓖] B) {S : Set E} (hS : MeasurableSet S) :
    P (B ∩ (fun ω => T (x ω) (ξ ω)) ⁻¹' S) = P B * P.map ξ S := by
  have hxm : Measurable x := hx.mono h𝓖 le_rfl
  have hY : Measurable (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω, x ω)) :=
    (measurable_const.indicator (h𝓖 _ hB)).prodMk hxm
  have hYG : Measurable[𝓖] (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω, x ω)) :=
    Measurable.prodMk (Measurable.indicator measurable_const hB) hx
  have hi : IndepFun (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω, x ω)) ξ P :=
    indep_of_indep_of_le_left hind hYG.comap_le
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hξ.aemeasurable).1 hi
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω, x ω))) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hg : Measurable (Function.uncurry fun (p : ℝ × A) (f : E) => T p.2 f) :=
    hT.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 := (MeasurePreserving.id (P.map (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω, x ω)))).skew_product
    (μc := P.map ξ) (μd := P.map ξ) hg (Filter.Eventually.of_forall fun p => hlaw p.2)
  have hm : MeasurableSet ((({1} : Set ℝ) ×ˢ (univ : Set A)) ×ˢ S) :=
    ((measurableSet_singleton _).prod MeasurableSet.univ).prod hS
  have h3 := h2.measure_preimage hm.nullMeasurableSet
  rw [← h1, Measure.map_apply (hY.prodMk hξ) (h2.measurable hm), h1, Measure.prod_prod,
    Measure.map_apply hY ((measurableSet_singleton _).prod MeasurableSet.univ)] at h3
  have e : ∀ ω, B.indicator (fun _ => (1 : ℝ)) ω = 1 ↔ ω ∈ B := fun ω => by
    by_cases h : ω ∈ B <;> simp [h]
  convert h3 using 2
  · ext ω; simp [e]
  · congr 1; ext ω; simp [e]

section General
variable {Ω A E ι : Type*} {mΩ : MeasurableSpace Ω} [mA : MeasurableSpace A] [mE : MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The general fact**: adapted transformations of independent environments with invariant laws give independent
environments with the same laws. -/
theorem adapted [LinearOrder ι] {𝓖 : ι → MeasurableSpace Ω} (h𝓖 : ∀ i, 𝓖 i ≤ mΩ) {T : A → E → E}
    (hT : Measurable (Function.uncurry T)) {x : ι → Ω → A} (hx : ∀ i, Measurable[𝓖 i] (x i)) {ξ : ι → Ω → E}
    (hξ : ∀ i, Measurable (ξ i)) (hind : ∀ i, Indep (𝓖 i) (mE.comap (ξ i)) P)
    (hlaw : ∀ i a, (P.map (ξ i)).map (T a) = P.map (ξ i))
    (hpast : ∀ i j, j < i → Measurable[𝓖 i] (fun ω => T (x j ω) (ξ j ω))) :
    iIndepFun (fun i ω => T (x i ω) (ξ i ω)) P ∧ ∀ i, P.map (fun ω => T (x i ω) (ξ i ω)) = P.map (ξ i) := by
  have hm : ∀ i, Measurable (fun ω => T (x i ω) (ξ i ω)) := fun i =>
    hT.comp (((hx i).mono (h𝓖 i) le_rfl).prodMk (hξ i))
  have hl : ∀ i, P.map (fun ω => T (x i ω) (ξ i ω)) = P.map (ξ i) := fun i => by
    ext S hS
    have := step (h𝓖 i) hT (hx i) (hξ i) (hind i) (hlaw i) (@MeasurableSet.univ _ (𝓖 i)) hS
    rw [Measure.map_apply (hm i) hS]
    simpa using this
  refine ⟨?_, hl⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro S _; simp
  | insert a s hs ih =>
    intro S hS
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.prod_insert ha, ← ih fun i hi => hS i (Finset.mem_insert_of_mem hi), Finset.set_biInter_insert, inter_comm,
      step (h𝓖 a) hT (hx a) (hξ a) (hind a) (hlaw a) ?_ (hS a (Finset.mem_insert_self _ _)), ← hl a,
      Measure.map_apply (hm a) (hS a (Finset.mem_insert_self _ _)), mul_comm]
    exact Finset.measurableSet_biInter (m := 𝓖 a) s fun i hi => hpast a i (hs i hi) (hS i (Finset.mem_insert_of_mem hi))

/-- The `σ`-algebra of the environments with index below `i`. -/
@[reducible] def past [LinearOrder ι] (ξ : ι → Ω → E) (i : ι) : MeasurableSpace Ω := ⨆ j ∈ Iio i, mE.comap (ξ j)

lemma measurable_past [LinearOrder ι] {ξ : ι → Ω → E} {i j : ι} (h : j < i) : Measurable[past ξ i] (ξ j) :=
  Measurable.of_comap_le (le_iSup₂_of_le (f := fun j (_ : j ∈ Iio i) => mE.comap (ξ j)) j h le_rfl)

lemma past_mono [LinearOrder ι] (ξ : ι → Ω → E) {i j : ι} (h : i ≤ j) : past ξ i ≤ past ξ j :=
  biSup_mono fun _ hk => lt_of_lt_of_le hk h

lemma past_le [LinearOrder ι] {ξ : ι → Ω → E} (hξ : ∀ i, Measurable (ξ i)) (i : ι) : past ξ i ≤ mΩ :=
  iSup₂_le fun j _ => (hξ j).comap_le

omit [IsProbabilityMeasure P] in
lemma past_indep [LinearOrder ι] {ξ : ι → Ω → E} (hξ : ∀ i, Measurable (ξ i)) (h : iIndepFun ξ P) (i : ι) :
    Indep (past ξ i) (mE.comap (ξ i)) P := by
  have := indep_iSup_of_disjoint (m := fun i => mE.comap (ξ i)) (fun i => (hξ i).comap_le) h
    (S := Iio i) (T := {i}) (by simp)
  simpa [past] using this

/-- The general fact when `x_i` is a function of the environments with index below `i`. -/
theorem predictable [LinearOrder ι] {T : A → E → E} (hT : Measurable (Function.uncurry T)) {ξ : ι → Ω → E}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (hlaw : ∀ i a, (P.map (ξ i)).map (T a) = P.map (ξ i))
    {x : ι → Ω → A} (hx : ∀ i, Measurable[past ξ i] (x i)) :
    iIndepFun (fun i ω => T (x i ω) (ξ i ω)) P ∧ ∀ i, P.map (fun ω => T (x i ω) (ξ i ω)) = P.map (ξ i) :=
  adapted (past_le hξ) hT hx hξ (past_indep hξ hind) hlaw fun _ j h =>
    hT.comp (Measurable.prodMk ((hx j).mono (past_mono ξ h.le) le_rfl) (measurable_past h))

end General

section Walk
variable {X F Ω : Type*} [TopologicalSpace X] [AddMonoid X] [ContinuousAdd X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology F] [MeasurableSpace F]
  [BorelSpace F] in
lemma continuous_shift : Continuous (Function.uncurry (shift : X → C(X, F) → C(X, F))) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : (X × C(X, F)) × X => p.1.2 (p.1.1 + p.2)
  fun_prop

omit [MeasurableSpace F] [BorelSpace F] in
lemma measurable_shift : Measurable (Function.uncurry (shift : X → C(X, F) → C(X, F))) := continuous_shift.measurable

omit [AddMonoid X] [ContinuousAdd X] in
lemma measurable_evalAt : Measurable fun p : X × C(X, F) => p.2 p.1 :=
  (by fun_prop : Continuous fun p : X × C(X, F) => p.2 p.1).measurable

/-- **H5 for finitely many environments**, on every locally compact, second countable additive monoid. -/
theorem walk_fin {N : ℕ} {ξ : Fin N → Ω → C(X, F)} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i z, (P.map (ξ i)).map (shift z) = P.map (ξ i)) (x₀ : X) {s : Fin N → F → X} (hs : ∀ i, Measurable (s i))
    {x : Fin (N + 1) → Ω → X} (h0 : ∀ ω, x 0 ω = x₀)
    (hstep : ∀ i ω, x i.succ ω = x i.castSucc ω + s i (ξ i ω (x i.castSucc ω))) :
    (∀ i, Measurable fun ω => shift (x i.castSucc ω) (ξ i ω)) ∧ iIndepFun (fun i ω => shift (x i.castSucc ω) (ξ i ω)) P ∧
      (∀ i, P.map (fun ω => shift (x i.castSucc ω) (ξ i ω)) = P.map (ξ i)) ∧
      P.map (fun ω i => shift (x i.castSucc ω) (ξ i ω)) = P.map (fun ω i => ξ i ω) := by
  have hx : ∀ (n : ℕ) (hn : n < N), Measurable[past ξ ⟨n, hn⟩] (x (⟨n, hn⟩ : Fin N).castSucc) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have : x (⟨0, hn⟩ : Fin N).castSucc = fun _ => x₀ := funext h0
      rw [this]; exact measurable_const
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      have e : x (⟨n + 1, hn⟩ : Fin N).castSucc = fun ω => x (⟨n, hn'⟩ : Fin N).castSucc ω +
          s ⟨n, hn'⟩ (ξ ⟨n, hn'⟩ ω (x (⟨n, hn'⟩ : Fin N).castSucc ω)) := funext (hstep ⟨n, hn'⟩)
      have hlt : (⟨n, hn'⟩ : Fin N) < ⟨n + 1, hn⟩ := Fin.mk_lt_mk.2 (Nat.lt_succ_self n)
      have h1 := (ih hn').mono (past_mono ξ hlt.le) le_rfl
      rw [e]
      exact Measurable.add h1 ((hs _).comp (measurable_evalAt.comp (Measurable.prodMk h1 (measurable_past hlt))))
  obtain ⟨h1, h2⟩ := predictable measurable_shift hξ hind hlaw (x := fun i => x i.castSucc) fun i => hx i i.2
  have hm : ∀ i, Measurable (fun ω => shift (x i.castSucc ω) (ξ i ω)) := fun i =>
    measurable_shift.comp (((hx i i.2).mono (past_le hξ _) le_rfl).prodMk (hξ i))
  refine ⟨hm, h1, h2, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1 h1,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hξ i).aemeasurable).1 hind]
  simp_rw [h2]

/-- **H5 for a sequence of environments.** -/
theorem walk_nat {ξ : ℕ → Ω → C(X, F)} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hlaw : ∀ i z, (P.map (ξ i)).map (shift z) = P.map (ξ i)) (x₀ : X) {s : ℕ → F → X} (hs : ∀ i, Measurable (s i))
    {x : ℕ → Ω → X} (h0 : ∀ ω, x 0 ω = x₀) (hstep : ∀ i ω, x (i + 1) ω = x i ω + s i (ξ i ω (x i ω))) :
    (∀ i, Measurable fun ω => shift (x i ω) (ξ i ω)) ∧ iIndepFun (fun i ω => shift (x i ω) (ξ i ω)) P ∧ (∀ i, P.map (fun ω => shift (x i ω) (ξ i ω)) = P.map (ξ i)) ∧
      P.map (fun ω i => shift (x i ω) (ξ i ω)) = P.map (fun ω i => ξ i ω) := by
  have hx : ∀ n, Measurable[past ξ n] (x n) := by
    intro n
    induction n with
    | zero => rw [show x 0 = fun _ => x₀ from funext h0]; exact measurable_const
    | succ n ih =>
      have h1 := ih.mono (past_mono ξ n.le_succ) le_rfl
      rw [show x (n + 1) = _ from funext (hstep n)]
      exact Measurable.add h1
        ((hs _).comp (measurable_evalAt.comp (Measurable.prodMk h1 (measurable_past n.lt_succ_self))))
  obtain ⟨h1, h2⟩ := predictable measurable_shift hξ hind hlaw hx
  have hm : ∀ i, Measurable (fun ω => shift (x i ω) (ξ i ω)) := fun i =>
    measurable_shift.comp (((hx i).mono (past_le hξ _) le_rfl).prodMk (hξ i))
  refine ⟨hm, h1, h2, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 h1, (iIndepFun_iff_map_fun_eq_infinitePi_map hξ).1 hind]
  simp_rw [h2]

end Walk

/-- The walk is read off from the environments which it sees: `x_n = x₀ + ∑_{i<n} s_i(ξ̂_i(0))`. -/
theorem walk_eq_sum {X F : Type*} [TopologicalSpace X] [AddCommGroup X] [ContinuousAdd X] [TopologicalSpace F]
    {ξ : ℕ → C(X, F)} {s : ℕ → F → X} {x : ℕ → X} (hstep : ∀ i, x (i + 1) = x i + s i (ξ i (x i))) (n : ℕ) :
    x n = x 0 + ∑ i ∈ Finset.range n, s i (shift (x i) (ξ i) 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, hstep]; simp

/-- **H5 for laws on `C(ℝ^d, F)`.** -/
theorem main_H5C : StH5C := by
  intro d N F _ _ _ _ _ Ω _ P _ ξ hξ hind hlaw x₀ s hs x h0 hstep
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  exact (walk_fin hξ hind hlaw x₀ hs h0 hstep).2.2.2

section Product
variable {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace F]
  [SecondCountableTopology F] [RegularSpace F] [MeasurableSpace F] [BorelSpace F]

/-- The Borel `σ`-algebra of `C(X, F)` is the trace of the product `σ`-algebra. -/
lemma borel_eq_comap : (ContinuousMap.measurableSpace : MeasurableSpace C(X, F)) = MeasurableSpace.pi.comap (fun (f : C(X, F)) x => f x) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  rfl

omit [SecondCountableTopology X] [LocallyCompactSpace X] [SecondCountableTopology F] [RegularSpace F] in
lemma measurable_coe : Measurable (fun (f : C(X, F)) x => f x) :=
  measurable_pi_iff.2 fun x => ContinuousMap.measurable_eval x

/-- A measure on `C(X, F)` is determined by its image on the functions with the product `σ`-algebra. -/
lemma measure_ext {μ ν : Measure C(X, F)} (h : μ.map (fun f x => f x) = ν.map (fun f x => f x)) : μ = ν := by
  ext S hS
  have hS0 := hS
  rw [show ContinuousMap.measurableSpace = _ from borel_eq_comap] at hS0
  obtain ⟨S', hS', rfl⟩ := hS0
  rw [← Measure.map_apply measurable_coe hS', h, Measure.map_apply measurable_coe hS']

end Product

/-- **H5.** -/
theorem main_H5 : StH5 := by
  intro d m N Ω _ P _ ξ hξ hind hlaw s hs X ⟨x₀, h0⟩ hstep
  have hξ' : ∀ i, Measurable (ξ i) := fun i => ContinuousMap.measurable_iff_eval.2 (hξ i)
  have hind' : iIndepFun ξ P := by
    rw [iIndepFun_iff_iIndep] at hind ⊢
    convert hind using 2 with i
    rw [show ContinuousMap.measurableSpace = _ from borel_eq_comap, MeasurableSpace.comap_comp]
    rfl
  have hlaw' : ∀ i z, (P.map (ξ i)).map (shift z) = P.map (ξ i) := fun i z => by
    have hz : Measurable (shift z : C(Space d, ℝ × Space m) → _) := measurable_shift.comp measurable_prodMk_left
    refine measure_ext ?_
    rw [Measure.map_map hz (hξ' i), Measure.map_map measurable_coe (hz.comp (hξ' i)), Measure.map_map measurable_coe (hξ' i)]
    refine Eq.trans ?_ (hlaw i z)
    congr 1
    funext ω x
    simp [add_comm]
  obtain ⟨hx, -, -, h⟩ := walk_fin hξ' hind' hlaw' x₀ hs (x := fun i => X i) h0 fun i ω => hstep i ω
  have hU : Measurable fun (f : Fin N → C(Space d, ℝ × Space m)) (p : Fin N × Space d) => f p.1 p.2 :=
    measurable_pi_iff.2 fun p => (ContinuousMap.measurable_eval p.2).comp (measurable_pi_apply p.1)
  have h' := congrArg (Measure.map fun (f : Fin N → C(Space d, ℝ × Space m)) (p : Fin N × Space d) => f p.1 p.2) h
  rw [Measure.map_map hU (measurable_pi_iff.2 hx), Measure.map_map hU (measurable_pi_iff.2 hξ')] at h'
  exact h'

end ThickPoints.Hd
