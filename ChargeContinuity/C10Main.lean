import ChargeContinuity.C10Tilt
import ChargeContinuity.C10Open
import ChargeContinuity.StatementCheckAssignment

/-!
# Tilting at finite depth

* `tilting`: the general form (any two starting depths `k`, `k'`, any two separated bounded sets with null boundary, any compact `F`). The bound is asked for arbitrarily small `a'` only (a `liminf`).
* `C10.lean`: `stC10 : Skel.StC10 d`, the exact statement for `StC11`.

Proof. `{D(z,z';F) > c}` is exhausted by the open sets `{inf D(x,y;F) > c_j}`, `x ∈ B̄(z,a_j)`, `y ∈ B̄(z',a_j)`. For each `j` the mass of the open set is at most the double `liminf` over two independent depths `m`, `n` (`prod_open_le`).
At finite depths Fubini and Cameron–Martin (`lintegral_two_dens`) shift `X`, the Weyl rule turns the shift into a weight, and off the two holes this weight is `W_β` as soon as `2^{-m}`, `2^{-n}` are small (`shf_eq`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist IsKernelRadius)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.C10

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

omit [NeZero d] in
/-- **`exp(-tβ(C_{X_k}(x,z) + C_{X_{k'}}(x,z')))`** -/
def wgt (K : NoiseKernel d) (t β : ℝ) (k k' : ℕ) (z z' x : Space d) : ℝ := Real.exp (-(t * β * (Skel.Sec3.covX K k x z + Skel.Sec3.covX K k' x z')))

omit [NeZero d] in
theorem wgt_zero (K : NoiseKernel d) (t β : ℝ) (k' : ℕ) (z z' : Space d) : wgt K t β 0 k' z z' = Skel.Sec3.Wb K t β k' z z' := rfl

omit [NeZero d] in
theorem ev_depth (R : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) : ∀ᶠ m : ℕ in atTop, 2 * R * (2 : ℝ) ^ (-(k + m : ℝ)) ≤ a := by
  have h1 : Tendsto (fun m : ℕ => 2 * R * (2 : ℝ)⁻¹ ^ (k + m)) atTop (𝓝 (2 * R * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat k |>.congr fun m => add_comm m k)).const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const ha] with m h
  rwa [A2.half_pow, Nat.cast_add] at h

section Main
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {t χ : ℝ} {D : Distr d → LSCMetric (Space d)} {F B : Set (Space d)}

/-- the pairs of the test, for a metric `M` -/
def tst (F : Set (Space d)) (O : Set (Space d × Space d)) (a : ℝ) (c : ℝ≥0∞) : Set (LSCMetric (Space d) × (Space d × Space d)) := {p | p.2 ∈ O ∧ c < gd F a p.1 p.2}

omit [NeZero d] in
theorem measurableSet_tst (hF : IsCompact F) {O : Set (Space d × Space d)} (hO : MeasurableSet O) (a : ℝ) (c : ℝ≥0∞) : MeasurableSet (tst F O a c) :=
  (measurable_snd hO).inter (measurableSet_lt measurable_const (measurable_gd hF a))

/-- **One pair of points at finite depth.** -/
theorem one_pair (hD : IsMetricAssignment K t χ D) (S : Setup K P) (β : ℝ) (k k' m n : ℕ) (hF : IsCompact F) {R : ℝ} (hR : IsKernelRadius K R) {δ : ℝ} (hδ : 0 < δ) {O : Set (Space d × Space d)}
    (hO : MeasurableSet O) {a : ℝ} (hm : 2 * R * (2 : ℝ) ^ (-(k + m : ℝ)) ≤ a / 2) (hn : 2 * R * (2 : ℝ) ^ (-(k' + n : ℝ)) ≤ a / 2) {c c' p : ℝ≥0∞} (hc : c < c') {q : Space d × Space d} (hq : δ ≤ ‖q.1 - q.2‖)
    (hp : P {ω | c < Skel.Sec3.punD (D (S.Hfine ω)).toExtMetric (wgt K t β k k' q.1 q.2) F q.1 q.2 a} ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (CanHi.densR S β k m q.1 ω) * ENNReal.ofReal (CanHi.densR S β k' n q.2 ω) * (tst F O a c').indicator 1 (D (S.Hfine ω), q) ∂P ≤
      ENNReal.ofReal (Real.exp (β ^ 2 * (Real.log (2 * R) + |Real.log δ|))) * p := by
  have := S.isProbabilityMeasure
  have hG : Measurable fun g : Distr d => (tst F O a c').indicator (1 : LSCMetric (Space d) × (Space d × Space d) → ℝ≥0∞) (D g, q) :=
    (measurable_one.indicator (measurableSet_tst hF hO a c')).comp (hD.measurable.prodMk measurable_const)
  rw [lintegral_two_dens S β k k' m n q.1 q.2 hG]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (cv_le S hR hδ k k' m n hq) (sq_nonneg β)))) (le_trans ?_ hp)
  refine le_trans (lintegral_mono_ae ?_) (lintegral_indicator_one_le _)
  have hX := ST.isAdmissible_X S
  filter_upwards [hD.length P S.Hfine hX, hD.curves P S.Hfine hX, hD.weyl P S.Hfine hX] with ω h1 h2 h3
  by_cases h4 : (D (addF (S.Hfine ω) (shf K β k k' m n q.1 q.2)), q) ∈ tst F O a c'
  swap
  · rw [indicator_of_notMem h4]; exact zero_le
  rw [indicator_of_mem h4, indicator_of_mem, Pi.one_apply, Pi.one_apply]
  refine hc.trans_le (le_punD (f := fun x => t * shf K β k k' m n q.1 q.2 x) (Tkt.Reg.of_curves _ h1 h2) (by fun_prop) (fun x y => h3 _ x y) (fun x hx => ?_) h4.2)
  rw [mem_union, not_or, Metric.mem_ball, Metric.mem_ball, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hx
  rw [shf_eq hR β k k' m n (hm.trans hx.1) (hn.trans hx.2), wgt, Skel.Sec3.covX, Skel.Sec3.covX, Skel.msh, Skel.msh, A2.half_pow, A2.half_pow]
  congr 1; ring

/-- the double integral at finite depth -/
theorem apx_eq (S : Setup K P) (β : ℝ) (k k' m n : ℕ) (hF : IsCompact F) {O : Set (Space d × Space d)} (hO : MeasurableSet O) (a : ℝ) (c : ℝ≥0∞) (ω : Ω) :
    ((CanHi.apxK S β k m ω).prod (CanHi.apxK S β k' n ω)) {q | (D (S.Hfine ω), q) ∈ tst F O a c} =
      ∫⁻ q, ENNReal.ofReal (CanHi.densR S β k m q.1 ω) * ENNReal.ofReal (CanHi.densR S β k' n q.2 ω) * (tst F O a c).indicator 1 (D (S.Hfine ω), q) := by
  have hs : MeasurableSet {q | (D (S.Hfine ω), q) ∈ tst F O a c} := measurable_prodMk_left (measurableSet_tst hF hO a c)
  have h1 : Measurable fun x => ENNReal.ofReal (CanHi.densR S β k m x ω) := (CanHi.continuous_densR' S β k m ω).measurable.ennreal_ofReal
  have h2 : Measurable fun x => ENNReal.ofReal (CanHi.densR S β k' n x ω) := (CanHi.continuous_densR' S β k' n ω).measurable.ennreal_ofReal
  rw [CanHi.apxK, CanHi.apxK, prod_withDensity h1 h2, withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun q => ?_
  by_cases h : (D (S.Hfine ω), q) ∈ tst F O a c
  · rw [indicator_of_mem h, indicator_of_mem (show q ∈ {q | (D (S.Hfine ω), q) ∈ tst F O a c} from h), Pi.one_apply, mul_one]
  · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ {q | (D (S.Hfine ω), q) ∈ tst F O a c} from h), mul_zero]

theorem measurable_integrand (hD : IsMetricAssignment K t χ D) (S : Setup K P) (β : ℝ) (k k' m n : ℕ) (hF : IsCompact F) {O : Set (Space d × Space d)} (hO : MeasurableSet O) (a : ℝ) (c : ℝ≥0∞) :
    Measurable fun x : Ω × (Space d × Space d) => ENNReal.ofReal (CanHi.densR S β k m x.2.1 x.1) * ENNReal.ofReal (CanHi.densR S β k' n x.2.2 x.1) * (tst F O a c).indicator 1 (D (S.Hfine x.1), x.2) := by
  have h1 := ((CanHi.measurable_densR_amb S β k m).comp (measurable_fst.prodMk measurable_snd.fst : Measurable fun x : Ω × (Space d × Space d) => (x.1, x.2.1))).ennreal_ofReal
  have h2 := ((CanHi.measurable_densR_amb S β k' n).comp (measurable_fst.prodMk measurable_snd.snd : Measurable fun x : Ω × (Space d × Space d) => (x.1, x.2.2))).ennreal_ofReal
  have h3 : Measurable fun x : Ω × (Space d × Space d) => (D (S.Hfine x.1), x.2) := (hD.measurable.comp (S.fine.measurable.comp measurable_fst)).prodMk measurable_snd
  exact (h1.mul h2).mul ((measurable_one.indicator (measurableSet_tst hF hO a c)).comp h3)

/-- **Finite depth, integrated.** -/
theorem finite_depth (hD : IsMetricAssignment K t χ D) (S : Setup K P) (β : ℝ) (k k' m n : ℕ) (hF : IsCompact F) {R : ℝ} (hR : IsKernelRadius K R) {δ : ℝ} (hδ : 0 < δ) {O : Set (Space d × Space d)}
    (hO : MeasurableSet O) {a : ℝ} (hm : 2 * R * (2 : ℝ) ^ (-(k + m : ℝ)) ≤ a / 2) (hn : 2 * R * (2 : ℝ) ^ (-(k' + n : ℝ)) ≤ a / 2) {c c' p : ℝ≥0∞} (hc : c < c') (hq : ∀ q ∈ O, δ ≤ ‖q.1 - q.2‖)
    (hp : ∀ q ∈ O, P {ω | c < Skel.Sec3.punD (D (S.Hfine ω)).toExtMetric (wgt K t β k k' q.1 q.2) F q.1 q.2 a} ≤ p) :
    ∫⁻ ω, ((CanHi.apxK S β k m ω).prod (CanHi.apxK S β k' n ω)) {q | (D (S.Hfine ω), q) ∈ tst F O a c'} ∂P ≤
      ENNReal.ofReal (Real.exp (β ^ 2 * (Real.log (2 * R) + |Real.log δ|))) * p * volume O := by
  have := S.isProbabilityMeasure
  simp only [apx_eq S β k k' m n hF hO a c']
  rw [lintegral_lintegral_swap (measurable_integrand hD S β k k' m n hF hO a c').aemeasurable, ← lintegral_indicator_const hO]
  refine lintegral_mono fun q => ?_
  by_cases h : q ∈ O
  · rw [indicator_of_mem h]; exact one_pair hD S β k k' m n hF hR hδ hO hm hn hc (hq q h) (hp q h)
  · rw [indicator_of_notMem h]
    refine (lintegral_congr fun ω => ?_).trans_le (lintegral_zero (μ := P)).le
    rw [indicator_of_notMem fun h1 => h h1.1, mul_zero]

/-- the pairs with `D^X(z,z';F) > c`, jointly in `(ω,(z,z'))`: a Borel set (no completion needed) -/
theorem measurableSet_dist (hD : IsMetricAssignment K t χ D) (S : Setup K P) (hF : IsCompact F) (c : ℝ≥0∞) :
    MeasurableSet {x : Ω × (Space d × Space d) | c < intDist (D (S.Hfine x.1)).toExtMetric F x.2.1 x.2.2} :=
  measurableSet_lt measurable_const ((measurable_intDist hF).comp ((hD.measurable.comp (S.fine.measurable.comp measurable_fst)).prodMk measurable_snd))

/-- the chaos does not charge null sets -/
theorem ae_null (S : Setup K P) {β : ℝ} (hβ : β ^ 2 < 2 * d) (k : ℕ) {N : Set (Space d)} (hN : MeasurableSet N) (h : volume N = 0) : ∀ᵐ ω ∂P, CanHi.chaosK S β k ω N = 0 := by
  have h1 := CanHi.lintegral_chaosK S k.cast_nonneg hβ hN
  rw [h] at h1
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hN).comp (CanHi.measurable_chaosK S β k))).1 h1

/-- **`StC10`, tilting at finite depth, general form.** `C = C(K,β,δ)`; `k`, `k'` are the starting depths of the two chaos measures; the bound `p` is needed along some sequence `a' ↓ 0` only. No sign of `t`, `β`, `χ`. -/
theorem tilting (K : NoiseKernel d) {β : ℝ} (hβ : β ^ 2 < 2 * d) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ {t χ : ℝ} {D : Distr d → LSCMetric (Space d)}, IsMetricAssignment K t χ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k k' : ℕ) {A A' F : Set (Space d)}, Bornology.IsBounded A → Bornology.IsBounded A' → volume (frontier A) = 0 → volume (frontier A') = 0 →
      (∀ z ∈ A, ∀ z' ∈ A', δ ≤ ‖z - z'‖) → IsCompact F → ∀ c p : ℝ≥0∞,
      (∀ a₀ : ℝ, 0 < a₀ → ∃ a ∈ Ioc 0 a₀, ∀ z ∈ A, ∀ z' ∈ A', P {ω | c < Skel.Sec3.punD (D (S.Hfine ω)).toExtMetric (wgt K t β k k' z z') F z z' a} ≤ p) →
      ∫⁻ ω, (((CanHi.chaosK S β k ω).restrict A).prod ((CanHi.chaosK S β k' ω).restrict A')) {q | c < intDist (D (S.Hfine ω)).toExtMetric F q.1 q.2} ∂P ≤
        ENNReal.ofReal C * p * (volume A * volume A') := by
  obtain ⟨R, hR⟩ := NonposCharge.Proofs.exists_isKernelRadius K
  refine ⟨Real.exp (β ^ 2 * (Real.log (2 * R) + |Real.log δ|)), Real.exp_pos _, ?_⟩
  intro t χ D hD Ω _ P S k k' A A' F hA hA' hfA hfA' hsep hF c p hp
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  obtain ⟨cs, -, hcs, hcs'⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.2 hc)
  choose a ha hpa using fun j : ℕ => hp (1 / (j + 1)) (by positivity)
  have ha0 : Tendsto a atTop (𝓝 0) := squeeze_zero (fun j => (ha j).1.le) (fun j => (ha j).2) tendsto_one_div_add_atTop_nhds_zero_nat
  set O : Set (Space d × Space d) := interior A ×ˢ interior A' with hOdef
  have hO : IsOpen O := isOpen_interior.prod isOpen_interior
  have hOb : Bornology.IsBounded O := (hA.subset interior_subset).prod (hA'.subset interior_subset)
  have hmem : ∀ q ∈ O, q.1 ∈ A ∧ q.2 ∈ A' := fun q hq => ⟨interior_subset hq.1, interior_subset hq.2⟩
  set T : ℕ → ℕ → ℕ → Ω → ℝ≥0∞ := fun j m n ω => ((CanHi.apxK S β k m ω).prod (CanHi.apxK S β k' n ω)) {q | (D (S.Hfine ω), q) ∈ tst F O (a j) (cs j)} with hT
  have hTm : ∀ j m n, Measurable (T j m n) := fun j m n => by
    simp only [hT, apx_eq S β k k' m n hF hO.measurableSet]
    exact (measurable_integrand hD S β k k' m n hF hO.measurableSet (a j) (cs j)).lintegral_prod_right'
  have key : ∀ᵐ ω ∂P, (((CanHi.chaosK S β k ω).restrict A).prod ((CanHi.chaosK S β k' ω).restrict A')) {q | c < intDist (D (S.Hfine ω)).toExtMetric F q.1 q.2} ≤
      liminf (fun j => liminf (fun m => liminf (fun n => T j m n ω) atTop) atTop) atTop := by
    filter_upwards [ae_null S hβ k isClosed_frontier.measurableSet hfA, ae_null S hβ k' isClosed_frontier.measurableSet hfA', CanHi.ae_isVagueLimitSeq_apxK S β k, CanHi.ae_isVagueLimitSeq_apxK S β k']
      with ω h1 h2 h3 h4
    set μ := CanHi.chaosK S β k ω
    set ν := CanHi.chaosK S β k' ω
    set M := D (S.Hfine ω)
    have hr : ∀ (κ : Measure (Space d)) (E : Set (Space d)), κ (frontier E) = 0 → κ.restrict E ≤ κ.restrict (interior E) := fun κ E h => by
      refine Measure.restrict_mono_ae (ae_le_set.2 (measure_mono_null (fun x hx => ?_) h))
      exact ⟨subset_closure hx.1, hx.2⟩
    have hr' : (μ.restrict A).prod (ν.restrict A') ≤ (μ.prod ν).restrict O := by
      rw [hOdef, ← Measure.prod_restrict]
      exact Measure.prod_mono (hr μ A h1) (hr ν A' h2)
    have hN : MeasurableSet {q : Space d × Space d | c < intDist M.toExtMetric F q.1 q.2} := measurableSet_lt measurable_const ((measurable_intDist hF).comp measurable_prodMk_left)
    have ho : ∀ j, IsOpen {q | (M, q) ∈ tst F O (a j) (cs j)} := fun j => hO.inter (isOpen_lt_gd hF (a j) M (cs j))
    calc _ ≤ (μ.prod ν) ({q | c < intDist M.toExtMetric F q.1 q.2} ∩ O) := (hr' _).trans_eq (Measure.restrict_apply hN)
      _ = ∫⁻ q, ({q | c < intDist M.toExtMetric F q.1 q.2} ∩ O).indicator 1 q ∂(μ.prod ν) := (lintegral_indicator_one (hN.inter hO.measurableSet)).symm
      _ ≤ ∫⁻ q, liminf (fun j => {q | (M, q) ∈ tst F O (a j) (cs j)}.indicator 1 q) atTop ∂(μ.prod ν) := by
          refine lintegral_mono fun q => ?_
          by_cases hq : q ∈ {q | c < intDist M.toExtMetric F q.1 q.2} ∩ O
          swap
          · rw [indicator_of_notMem hq]; exact zero_le
          rw [indicator_of_mem hq, Pi.one_apply]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [ev_lt_gd hF M ha0 hcs' hq.1] with j hj
          rw [indicator_of_mem (show q ∈ {q | (M, q) ∈ tst F O (a j) (cs j)} from ⟨hq.2, hj⟩), Pi.one_apply]
      _ ≤ liminf (fun j => (μ.prod ν) {q | (M, q) ∈ tst F O (a j) (cs j)}) atTop := by
          refine (lintegral_liminf_le fun j => measurable_one.indicator (ho j).measurableSet).trans_eq ?_
          simp only [lintegral_indicator_one (ho _).measurableSet]
      _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun j => prod_open_le (fun n => inferInstance) (fun n => inferInstance) h3 h4 (ho j) (hOb.subset fun q hq => hq.1))
  have hb : ∀ j, ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∫⁻ ω, T j m n ω ∂P ≤ ENNReal.ofReal (Real.exp (β ^ 2 * (Real.log (2 * R) + |Real.log δ|))) * p * (volume A * volume A') := fun j => by
    filter_upwards [ev_depth R k (half_pos (ha j).1)] with m hm
    filter_upwards [ev_depth R k' (half_pos (ha j).1)] with n hn
    refine (finite_depth hD S β k k' m n hF hR hδ hO.measurableSet hm hn (hcs j).1 (fun q hq => hsep _ (hmem q hq).1 _ (hmem q hq).2) fun q hq => hpa j _ (hmem q hq).1 _ (hmem q hq).2).trans ?_
    refine mul_le_mul_right ?_ _
    rw [hOdef, Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_le_mul' (measure_mono interior_subset) (measure_mono interior_subset)
  calc _ ≤ ∫⁻ ω, liminf (fun j => liminf (fun m => liminf (fun n => T j m n ω) atTop) atTop) atTop ∂P := lintegral_mono_ae key
    _ ≤ liminf (fun j => ∫⁻ ω, liminf (fun m => liminf (fun n => T j m n ω) atTop) atTop ∂P) atTop := lintegral_liminf_le fun j => .liminf fun m => .liminf fun n => hTm j m n
    _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall fun j => ?_).frequently
  refine (lintegral_liminf_le fun m => .liminf fun n => hTm j m n).trans (liminf_le_of_frequently_le' (((hb j).mono fun m hm => ?_).frequently))
  exact (lintegral_liminf_le fun n => hTm j m n).trans (liminf_le_of_frequently_le' hm.frequently)

end Main

end ChargeContinuity.C10
