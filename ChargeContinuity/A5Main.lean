import ChargeContinuity.A5Met
import ChargeContinuity.A5Arc
import ChargeContinuity.A5Pen

/-!
# `StA5`, main statements

`(Ω, P)` any space with a finite measure, `ι`, `κ` countable (finite in the paper), `S` any measurable space (the random numbers and all other records, `ℝ^l` in the applications).

* `nullMeasurableSet_exists_paths`: `{∃ (P_k)_k, P_k ⊆ F_k, len_{M_{j(k)}} P_k ≤ L_k, (M, η, P) ∈ ℬ}` is null-measurable, for random `LSCMetric`s `M_i`;
* `nullMeasurableSet_exists_codes`: the same with constant-speed codes `(P_k, ℓ_k)`: this is the form for events about curves, see `exists_code`;
* `nullMeasurableSet_exists_paths_lsc`: the same for random elements of `LSC(F_i × F_i)`;
* `measurableSet_quasi`, `measurableSet_quasi_open`: "quasigeodesic in `F'`" for `F'` compact and `F'` open, ALL times;
* `measurableSet_forall_intDist_le`: "`M(P(u),P(v);F'') ≤ c·ℓ(v-u)` for all `u ≤ v`", `F''` compact; `measurableSet_rational_intDist_le`: for times in a countable set, `F''` open.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge StrongConfluence.Tkt
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P] {ι κ : Type*} [Countable ι] [Countable κ]

/-- **`StA5` for random lsc metrics.** `F_k` closed (compactness is not needed), `L_k ∈ [0,∞]`. -/
theorem nullMeasurableSet_exists_paths {M : ι → Ω → LSCMetric (Space d)} (hM : ∀ i, AEMeasurable (M i) P) {η : Ω → S} (hη : AEMeasurable η P) (j : κ → ι) {F : κ → Set (Space d)}
    (hF : ∀ k, IsClosed (F k)) (L : κ → ℝ≥0∞) {B : Set (((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d)))} (hB : MeasurableSet B) :
    NullMeasurableSet {ω | ∃ f : κ → C(I, Space d), (∀ k, (∀ t, f k t ∈ F k) ∧ (M (j k) ω).toExtMetric.len (ext (f k)) 0 1 ≤ L k) ∧ (((fun i => M i ω), η ω), f) ∈ B} P := by
  have hY : AEMeasurable (fun ω => ((fun i => M i ω), η ω)) P := (aemeasurable_pi_iff.2 hM).prodMk hη
  have hf : ∀ k, Measurable fun q : ((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d)) => q.2 k := fun k => (measurable_pi_apply k).comp measurable_snd
  have hm : ∀ k, Measurable fun q : ((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d)) => q.1.1 (j k) := fun k => (measurable_pi_apply (j k)).comp (measurable_fst.comp measurable_fst)
  have h1 : MeasurableSet {q : ((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d)) | ∀ k, (∀ t, q.2 k t ∈ F k) ∧ (q.1.1 (j k)).toExtMetric.len (ext (q.2 k)) 0 1 ≤ L k} := by
    simp only [ofPred_forall]
    refine .iInter fun k => ?_
    have h2 := measurable_cLen (rdist_metric (hm k)) (hf k) (measurable_const (a := (0 : ℝ))) (measurable_const (a := (1 : ℝ)))
    have h3 : Measurable fun q : ((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d)) => (q.1.1 (j k)).toExtMetric.len (ext (q.2 k)) 0 1 := by
      convert h2 using 1
      funext q; exact (cLen_metric _ _ _ _).symm
    exact (measurableSet_mapsTo_closed (hF k) (hf k)).inter (measurableSet_le h3 measurable_const)
  exact nullMeasurableSet_exists hY (h1.inter hB)

/-- **`StA5` with constant-speed codes.** `(f_k, ℓ_k)`: `f_k` has constant speed `ℓ_k` for `M_{j(k)}`; `ℓ_k` is its length. -/
theorem nullMeasurableSet_exists_codes {M : ι → Ω → LSCMetric (Space d)} (hM : ∀ i, AEMeasurable (M i) P) {η : Ω → S} (hη : AEMeasurable η P) (j : κ → ι) {F : κ → Set (Space d)}
    (hF : ∀ k, IsClosed (F k)) (L : κ → ℝ≥0∞) {B : Set (((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d) × ℝ))} (hB : MeasurableSet B) :
    NullMeasurableSet {ω | ∃ f : κ → C(I, Space d) × ℝ, (∀ k, (∀ t, (f k).1 t ∈ F k) ∧ IsCode (fun p => M (j k) ω p) (f k).1 (f k).2 ∧ ENNReal.ofReal (f k).2 ≤ L k) ∧
      (((fun i => M i ω), η ω), f) ∈ B} P := by
  have hY : AEMeasurable (fun ω => ((fun i => M i ω), η ω)) P := (aemeasurable_pi_iff.2 hM).prodMk hη
  have hf : ∀ k, Measurable fun q : ((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d) × ℝ) => q.2 k := fun k => (measurable_pi_apply k).comp measurable_snd
  have hm : ∀ k, Measurable fun q : ((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d) × ℝ) => q.1.1 (j k) := fun k => (measurable_pi_apply (j k)).comp (measurable_fst.comp measurable_fst)
  have h1 : MeasurableSet {q : ((ι → LSCMetric (Space d)) × S) × (κ → C(I, Space d) × ℝ) | ∀ k, (∀ t, (q.2 k).1 t ∈ F k) ∧ IsCode (fun p => q.1.1 (j k) p) (q.2 k).1 (q.2 k).2 ∧
      ENNReal.ofReal (q.2 k).2 ≤ L k} := by
    simp only [ofPred_forall]
    exact .iInter fun k => (measurableSet_mapsTo_closed (hF k) (hf k).fst).inter ((measurableSet_isCode (rdist_metric (hm k)) (hf k).fst (hf k).snd).inter
      (measurableSet_le (hf k).snd.ennreal_ofReal measurable_const))
  have hs : ∀ _ : κ, StandardBorelSpace (C(I, Space d) × ℝ) := fun _ => inferInstance
  have hs' : StandardBorelSpace (κ → C(I, Space d) × ℝ) := @StandardBorelSpace.pi_countable κ _ (fun _ => C(I, Space d) × ℝ) _ hs
  exact nullMeasurableSet_exists hY (h1.inter hB)

/-- **`StA5` for random elements of `LSC(F_i × F_i)`**, paths in `F_i`. -/
theorem nullMeasurableSet_exists_paths_lsc {F : ι → Closeds (Space d)} {e : (i : ι) → Ω → LSCOn (F i)} (he : ∀ i, AEMeasurable (e i) P) {η : Ω → S} (hη : AEMeasurable η P) (j : κ → ι) (L : κ → ℝ≥0∞)
    {B : Set ((((i : ι) → LSCOn (F i)) × S) × ((k : κ) → C(I, F (j k))))} (hB : MeasurableSet B) :
    NullMeasurableSet {ω | ∃ f : (k : κ) → C(I, F (j k)), (∀ k, cLen (fun p => e (j k) ω p) (f k) 0 1 ≤ L k) ∧ (((fun i => e i ω), η ω), f) ∈ B} P := by
  have hc : ∀ k, CompleteSpace (F (j k)) := fun k => (F (j k)).isClosed.completeSpace_coe
  have hY : AEMeasurable (fun ω => ((fun i => e i ω), η ω)) P := (aemeasurable_pi_iff.2 he).prodMk hη
  have hf : ∀ k, Measurable fun q : (((i : ι) → LSCOn (F i)) × S) × ((k : κ) → C(I, F (j k))) => q.2 k := fun k => (measurable_pi_apply k).comp measurable_snd
  have hm : ∀ k, Measurable fun q : (((i : ι) → LSCOn (F i)) × S) × ((k : κ) → C(I, F (j k))) => q.1.1 (j k) := fun k => (measurable_pi_apply (j k)).comp (measurable_fst.comp measurable_fst)
  have h1 : MeasurableSet {q : (((i : ι) → LSCOn (F i)) × S) × ((k : κ) → C(I, F (j k))) | ∀ k, cLen (fun p => q.1.1 (j k) p) (q.2 k) 0 1 ≤ L k} := by
    simp only [ofPred_forall]
    exact .iInter fun k => measurableSet_le (measurable_cLen (rdist_code (hm k)) (hf k) measurable_const measurable_const) measurable_const
  exact nullMeasurableSet_exists hY (h1.inter hB)

/-! ### Comparison of all subarcs with distances -/

section Tests
variable {Z : Type*} [MeasurableSpace Z] {M : Z → LSCMetric (Space d)} {f : Z → C(I, Space d)} {ℓ : Z → ℝ}

theorem lsc_intDist_record {F' : Set (Space d)} (hF' : IsCompact F') : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => intDist p.1.toExtMetric F' p.2.1 p.2.2 :=
  Proofs.lsc_internal_joint hF'

/-- **"`K`-quasigeodesic in the compact set `F'`" is Borel**: every subarc with ends in `F'` has length `≤ K M(ends; F')`. For a code the length of the subarc is `ℓ(v-u)`. -/
theorem measurableSet_quasi (hM : Measurable M) (hf : Measurable f) (hℓ : Measurable ℓ) {K : ℝ≥0∞} (hK : K ≠ ∞) {F' : Set (Space d)} (hF' : IsCompact F') :
    MeasurableSet {z | ∀ u v : I, u ≤ v → f z u ∈ F' → f z v ∈ F' → ENNReal.ofReal (ℓ z * (v - u)) ≤ K * intDist (M z).toExtMetric F' (f z u) (f z v)} := by
  have h := (measurableSet_forall_ge (ι := Unit) (fun _ => lsc_intDist_record hF') hK hF'.isClosed).preimage (hM.prodMk (hf.prodMk hℓ))
  convert h using 1
  ext z
  exact ⟨fun h u v h1 h2 h3 _ => h u v h1 h2 h3, fun h u v h1 h2 h3 => h u v h1 h2 h3 ()⟩

/-- **"`K`-quasigeodesic for comparisons in the open set `U`"**: the Borel set of the test over the exhaustion; for locally regular metrics it is the condition itself (`forall_le_mul_exh_iff`). `A` closed is the set in which the ends are taken (`univ` if the path is in `U`). -/
theorem measurableSet_quasi_open (hM : Measurable M) (hf : Measurable f) (hℓ : Measurable ℓ) {K : ℝ≥0∞} (hK : K ≠ ∞) {U A : Set (Space d)} (hU : IsOpen U) (hA : IsClosed A) :
    MeasurableSet {z | ∀ u v : I, u ≤ v → f z u ∈ A → f z v ∈ A → ∀ n, ENNReal.ofReal (ℓ z * (v - u)) ≤ K * intDist (M z).toExtMetric (exh hU n) (f z u) (f z v)} :=
  (measurableSet_forall_ge (fun n => lsc_intDist_record (isCompact_exh hU n)) hK hA).preimage (hM.prodMk (hf.prodMk hℓ))

theorem forall_le_mul_exh_iff {U : Set (Space d)} (hU : IsOpen U) {D : ExtMetric (Space d)} (hD : Reg D) {K : ℝ≥0∞} (hK : K ≠ ∞) (a : ℝ≥0∞) (x y : Space d) :
    (∀ n, a ≤ K * intDist D (exh hU n) x y) ↔ a ≤ K * intDist D U x y := by
  have h := Monotone.map_ciInf_of_continuousAt (f := fun x => K * x) (g := fun n => intDist D (exh hU n) x y) (ENNReal.continuous_const_mul hK).continuousAt (fun _ _ h => mul_le_mul' le_rfl h) (OrderBot.bddBelow _)
  rw [← iInf_exh hU hD]
  exact (le_iInf_iff (f := fun n => K * intDist D (exh hU n) x y)).symm.trans (by rw [h])

/-- **"`M(f(u),f(v);F'') ≤ c·ℓ(v-u)` for all `u ≤ v`" is Borel**, `F''` compact. -/
theorem measurableSet_forall_intDist_le (hM : Measurable M) (hf : Measurable f) (hℓ : Measurable ℓ) (c : ℝ) {F'' : Set (Space d)} (hF : IsCompact F'') :
    MeasurableSet {z | ∀ u v : I, u ≤ v → intDist (M z).toExtMetric F'' (f z u) (f z v) ≤ ENNReal.ofReal (c * (ℓ z * (v - u)))} :=
  (isClosed_forall_le (lsc_intDist_record hF) c).measurableSet.preimage (hM.prodMk (hf.prodMk hℓ))

/-- **The same for times in a countable set `J`**, `F''` open. -/
theorem measurableSet_rational_intDist_le (hM : Measurable M) (hf : Measurable f) (hℓ : Measurable ℓ) (c : ℝ) {U : Set (Space d)} (hU : IsOpen U) {J : Set I} (hJ : J.Countable) :
    MeasurableSet {z | ∀ u ∈ J, ∀ v ∈ J, u ≤ v → ⨅ n, intDist (M z).toExtMetric (exh hU n) (f z u) (f z v) ≤ ENNReal.ofReal (c * (ℓ z * (v - u)))} := by
  have he : ∀ s : I, Measurable fun z => f z s := fun s => (continuous_eval_const s).measurable.comp hf
  simp only [ofPred_forall]
  exact .biInter hJ fun u _ => .biInter hJ fun v _ => .iInter fun _ => measurableSet_le (measurable_iInf_exh hU hM (he u) (he v)) (by fun_prop)

end Tests

end ChargeContinuity.A5
