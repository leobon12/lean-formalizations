import PositiveQMetric.S20.B_Inputs
import PositiveQMetric.S17.B_21_Evaluation
import PositiveQMetric.S17.WorkingEvents
import PositiveQMetric.S21.Inputs
import LQGMetric.Prob.PolishContinuousMap
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# SV-20.22: Borel working relations and completed-local success

Proposition 13.42, paper pp. 93–94, text lines 4941–4952 (“The construction is
measurable from local data … Failure is an analytic projection, so the
universal contract is completed-local measurable”), blueprint SV-20.22.

* A path is coded by a Euclidean-continuous curve `γ : C(unitInterval, X)`.
* A finite nonatomic chronological measure on `[0,1]` is coded by its
  continuous distribution function `F : C(unitInterval, ℝ)` (monotone), with
  interval masses `μ[a,b] = F b - F a`; conversely every monotone continuous
  code is the distribution function of its Stieltjes measure. Both code spaces
  are Polish, so no topology on measures is needed.
* Local admissibility is equivalent to its rational interval tests (outer
  rational intervals and continuity of a finite measure from above).
* Active shortcuts and inactive restorations whose endpoints lie in the
  dominated buffer `U` are equivalent to their rational-time tests, by moving
  the endpoints outward: local length domination plus `E ≤ C·D` makes the path
  locally `E`-rectifiable in `U`, hence internally continuous there (SV-17.20).
* Failure of the universal contract is the projection of one Borel relation,
  hence the success event is universally measurable (Lemma A.8), on the event
  `E ≤ C·D` (Corollary 13.9, almost sure).

The only named input is `S17.WeightedInternalEvaluationInput` (SV-12.13 /
Proposition 12.11: joint Borel measurability of the actual weighted internal
endpoint cost) for the profile weight; the unweighted cost is Borel by the
landed Appendix A.2 theorem for working regions with compact closure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace PositiveQMetric.S20

/-! ### Codes of chronological measures -/

/-- Interval mass of a distribution-function code, at real times through the
clamped extension. -/
def codeMass (F : C(unitInterval, ℝ)) (a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (IccExtend zero_le_one F b - IccExtend zero_le_one F a)

/-- The Stieltjes function of a monotone distribution-function code. -/
def codeStieltjes (F : C(unitInterval, ℝ)) (hF : Monotone F) : StieltjesFunction ℝ where
  toFun := IccExtend zero_le_one F
  mono' := hF.IccExtend _
  right_continuous' := fun _ => F.continuous.Icc_extend'.continuousWithinAt

/-- The chronological measure coded by a monotone distribution function. -/
def codeMeasure (F : C(unitInterval, ℝ)) (hF : Monotone F) : Measure ℝ :=
  (codeStieltjes F hF).measure

theorem codeStieltjes_leftLim (F : C(unitInterval, ℝ)) (hF : Monotone F) (x : ℝ) :
    Function.leftLim (codeStieltjes F hF) x = IccExtend zero_le_one F x :=
  ((codeStieltjes F hF).mono.continuousWithinAt_Iio_iff_leftLim_eq).1
    F.continuous.Icc_extend'.continuousWithinAt

theorem codeMeasure_Icc (F : C(unitInterval, ℝ)) (hF : Monotone F) (a b : ℝ) :
    codeMeasure F hF (Icc a b) = codeMass F a b := by
  rw [codeMeasure, StieltjesFunction.measure_Icc, codeStieltjes_leftLim]
  rfl

instance codeMeasure_nullSingleton (F : C(unitInterval, ℝ)) (hF : Monotone F) :
    NullSingletonClass (codeMeasure F hF) where
  measure_singleton x := by
    rw [codeMeasure, StieltjesFunction.measure_singleton, codeStieltjes_leftLim]
    change ENNReal.ofReal (IccExtend zero_le_one F x - IccExtend zero_le_one F x) = 0
    simp

instance codeMeasure_finite (F : C(unitInterval, ℝ)) (hF : Monotone F) :
    IsFiniteMeasure (codeMeasure F hF) :=
  (codeStieltjes F hF).isFiniteMeasure_of_forall_abs_le (C := ‖F‖) (fun x => by
    change |IccExtend zero_le_one F x| ≤ ‖F‖
    rw [IccExtend_apply]
    exact (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _))

theorem codeMeasure_compl (F : C(unitInterval, ℝ)) (hF : Monotone F) :
    codeMeasure F hF (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hbot : Tendsto (codeStieltjes F hF) atBot (𝓝 (IccExtend zero_le_one F 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    change IccExtend zero_le_one F 0 = IccExtend zero_le_one F x
    rw [IccExtend_of_le_left _ _ hx, IccExtend_of_le_left _ _ le_rfl]
  have htop : Tendsto (codeStieltjes F hF) atTop (𝓝 (IccExtend zero_le_one F 1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    change IccExtend zero_le_one F 1 = IccExtend zero_le_one F x
    rw [IccExtend_of_right_le _ _ hx, IccExtend_of_right_le _ _ le_rfl]
  have hc : (Icc (0 : ℝ) 1)ᶜ = Iio 0 ∪ Ioi 1 := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  rw [hc]
  refine measure_union_null ?_ ?_
  · rw [codeMeasure, StieltjesFunction.measure_Iio _ hbot, codeStieltjes_leftLim]
    simp
  · rw [codeMeasure, StieltjesFunction.measure_Ioi _ htop]
    change ENNReal.ofReal (IccExtend zero_le_one F 1 - IccExtend zero_le_one F 1) = 0
    simp

/-- The distribution function of a measure on the parameter axis. -/
def cdfFun (μ : Measure ℝ) (t : ℝ) : ℝ := (μ (Icc 0 t)).toReal

theorem cdfFun_sub_le (μ : Measure ℝ) [IsFiniteMeasure μ] {s t : ℝ} (hst : s ≤ t) :
    cdfFun μ s ≤ cdfFun μ t ∧ cdfFun μ t - cdfFun μ s ≤ (μ (Icc s t)).toReal := by
  have hsub : Icc 0 t ⊆ Icc 0 s ∪ Icc s t := by
    intro x hx
    by_cases hxs : x ≤ s
    · exact Or.inl ⟨hx.1, hxs⟩
    · exact Or.inr ⟨(lt_of_not_ge hxs).le, hx.2⟩
  have hle : μ (Icc 0 t) ≤ μ (Icc 0 s) + μ (Icc s t) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  constructor
  · exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (Icc_subset_Icc le_rfl hst))
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,
      measure_ne_top μ _⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at this
    unfold cdfFun
    linarith

theorem continuous_cdfFun (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (cdfFun μ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hlim := tendsto_measure_Icc μ x
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  refine ⟨δ / 2, half_pos hδ, fun y hy => ?_⟩
  have hδ2 : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hsmall := hball hδ2
  have hyx : |y - x| < δ / 2 := by rwa [Real.dist_eq] at hy
  have hfin : μ (Icc (x - δ / 2) (x + δ / 2)) ≠ ∞ := measure_ne_top μ _
  have hreal : (μ (Icc (x - δ / 2) (x + δ / 2))).toReal < ε := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hsmall
    rwa [ENNReal.toReal_ofReal hε.le] at this
  rw [Real.dist_eq]
  rcases le_total y x with hyx' | hxy'
  · obtain ⟨hmono, hdiff⟩ := cdfFun_sub_le μ hyx'
    have hsub : Icc y x ⊆ Icc (x - δ / 2) (x + δ / 2) :=
      Icc_subset_Icc (by linarith [(abs_lt.mp hyx).1]) (by linarith)
    have := ENNReal.toReal_mono hfin (measure_mono (μ := μ) hsub)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · obtain ⟨hmono, hdiff⟩ := cdfFun_sub_le μ hxy'
    have hsub : Icc x y ⊆ Icc (x - δ / 2) (x + δ / 2) :=
      Icc_subset_Icc (by linarith) (by linarith [(abs_lt.mp hyx).2])
    have := ENNReal.toReal_mono hfin (measure_mono (μ := μ) hsub)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The distribution-function code of a finite nonatomic measure. -/
def cdfCode (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    C(unitInterval, ℝ) :=
  ⟨fun t => cdfFun μ t, (continuous_cdfFun μ).comp continuous_subtype_val⟩

theorem cdfCode_monotone (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Monotone (cdfCode μ) := fun _ _ h => (cdfFun_sub_le μ h).1

/-- Interval masses of a finite nonatomic measure are increments of its code. -/
theorem measure_Icc_eq_codeMass (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ (Icc a b) = codeMass (cdfCode μ) a b := by
  unfold codeMass
  rw [IccExtend_of_mem _ _ ⟨ha, hab.trans hb⟩, IccExtend_of_mem _ _ ⟨ha.trans hab, hb⟩]
  change μ (Icc a b) = ENNReal.ofReal (cdfFun μ b - cdfFun μ a)
  have hunion : Icc 0 b = Icc 0 a ∪ Ioc a b := (Icc_union_Ioc_eq_Icc ha hab).symm
  have hdisj : Disjoint (Icc 0 a) (Ioc a b) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx'.1)
  have hadd : μ (Icc 0 b) = μ (Icc 0 a) + μ (Ioc a b) := by
    rw [hunion, measure_union hdisj measurableSet_Ioc]
  have hIoc : μ (Ioc a b) = μ (Icc a b) := measure_congr Ioc_ae_eq_Icc
  unfold cdfFun
  rw [hadd, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hIoc,
    add_sub_cancel_left, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Every finite nonatomic measure carried by `[0,1]` agrees on parameter
intervals with the Stieltjes measure of its distribution-function code. -/
theorem measure_Icc_eq_codeMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ (Icc a b) = codeMeasure (cdfCode μ) (cdfCode_monotone μ) (Icc a b) := by
  rw [codeMeasure_Icc, measure_Icc_eq_codeMass μ ha hab hb]

/-- Coded measures are admissible chronological carriers. -/
theorem codeMeasure_carrier (F : C(unitInterval, ℝ)) (hF : Monotone F) :
    IsFiniteMeasure (codeMeasure F hF) ∧ NullSingletonClass (codeMeasure F hF) ∧
      codeMeasure F hF (Icc (0 : ℝ) 1)ᶜ = 0 :=
  ⟨inferInstance, inferInstance, codeMeasure_compl F hF⟩

/-! ### Rational interval tests -/

/-- Rational local length domination for an interval-mass function `M`. -/
def RatDomination {X : Type*} (D : ExtMetric X) (w : X → ℝ) (U : Set X)
    (P : ℝ → X) (M : ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∀ q r : ℚ, 0 ≤ (q : ℝ) → q ≤ r → (r : ℝ) ≤ 1 → MapsTo P (Icc (q : ℝ) r) U →
    D.weightedLen w P q r ≤ M q r

/-- Rational-time local active alternative. -/
def RatLocalActive {X : Type*} (E : ExtMetric X) (w : X → ℝ) (U W : Set X)
    (c b : ℝ) (P : ℝ → X) (M : ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ q < r ∧ (r : ℝ) ≤ 1 ∧ P q ∈ U ∧ P r ∈ U ∧
    ENNReal.ofReal b < M q r ∧
    E.weightedDistOn w W (P q, P r) < ENNReal.ofReal c * M q r ∧
    ∃ u v : ℚ, q ≤ u ∧ u ≤ v ∧ v ≤ r ∧ MapsTo P (Icc (u : ℝ) v) W ∧
      ENNReal.ofReal b < M u v

/-- Rational-time local inactive alternative. The cost is the unit-weight
member of the shared weighted API, equal to the actual internal metric. -/
def RatLocalInactive {X : Type*} (E : ExtMetric X) (U W : Set X) (f : X → ℝ)
    (ε : ℝ) (P : ℝ → X) : Prop :=
  ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ q < r ∧ (r : ℝ) ≤ 1 ∧ P q ∈ U ∧ P r ∈ U ∧
    (∀ s ∈ Icc (0 : ℝ) 1, 0 < f (P s) → s ∈ Icc (q : ℝ) r) ∧
    E.weightedDistOn (fun _ => 1) W (P q, P r) < ENNReal.ofReal ε

theorem internal_eq_weightedDistOn_one {X : Type*} (E : ExtMetric X) (W : Set X)
    {x y : X} (hx : x ∈ W) (hy : y ∈ W) :
    E.internal W (⟨x, hx⟩, ⟨y, hy⟩) = E.weightedDistOn (fun _ => 1) W (x, y) := by
  rw [S17.weightedDistOn_one_eq_restorationEndpointCost]
  rfl

theorem RatLocalActive.toLocal {X : Type*} {E : ExtMetric X} {w : X → ℝ} {U W : Set X}
    {c b : ℝ} {P : ℝ → X} {μ : Measure ℝ}
    (h : RatLocalActive E w U W c b P (fun a t => μ (Icc a t))) :
    LocalActiveWithOwnCharge E w U W c b P μ := by
  obtain ⟨q, r, hq, hqr, hr, hqU, hrU, hmass, hcost, u, v, hqu, huv, hvr, hW, hcharge⟩ := h
  exact ⟨q, r, hq, by exact_mod_cast hqr, hr, hqU, hrU, hmass, hcost, u, v,
    by exact_mod_cast hqu, by exact_mod_cast huv, by exact_mod_cast hvr, hW, hcharge⟩

theorem RatLocalInactive.toLocal {X : Type*} {E : ExtMetric X} {U W : Set X}
    {f : X → ℝ} {ε : ℝ} {P : ℝ → X} (hUW : U ⊆ W)
    (h : RatLocalInactive E U W f ε P) : LocalInactiveRestore E U W f ε P := by
  obtain ⟨q, r, hq, hqr, hr, hqU, hrU, hbr, hcost⟩ := h
  refine ⟨q, r, hq, by exact_mod_cast hqr, hr, hqU, hrU, hUW hqU, hUW hrU, hbr, ?_⟩
  rwa [internal_eq_weightedDistOn_one]

/-- The interval-mass tests depend only on the masses of parameter intervals. -/
theorem ratDomination_congr {X : Type*} {D : ExtMetric X} {w : X → ℝ} {U : Set X}
    {P Q : ℝ → X} {M N : ℝ → ℝ → ℝ≥0∞} (hPQ : EqOn P Q (Icc 0 1))
    (hMN : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → M a b = N a b)
    (h : RatDomination D w U P M) : RatDomination D w U Q N := by
  intro q r hq hqr hr hQU
  have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr
  have hEq : EqOn P Q (Icc (q : ℝ) r) := hPQ.mono (Icc_subset_Icc hq hr)
  have hPU : MapsTo P (Icc (q : ℝ) r) U := fun s hs => (hEq hs).symm ▸ hQU hs
  rw [← hMN q r hq hqr' hr]
  calc D.weightedLen w Q q r = D.weightedLen w P q r := by
        unfold ExtMetric.weightedLen
        exact (HigherDimLQGMetric.weightedLength_congr (fun s hs => by
          simp only [Function.comp_apply, hEq hs])).symm
    _ ≤ M q r := h q r hq hqr hr hPU

theorem ratLocalActive_congr {X : Type*} {E : ExtMetric X} {w : X → ℝ} {U W : Set X}
    {c b : ℝ} {P Q : ℝ → X} {M N : ℝ → ℝ → ℝ≥0∞} (hPQ : EqOn P Q (Icc 0 1))
    (hMN : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → M a b = N a b)
    (h : RatLocalActive E w U W c b P M) : RatLocalActive E w U W c b Q N := by
  obtain ⟨q, r, hq, hqr, hr, hqU, hrU, hmass, hcost, u, v, hqu, huv, hvr, hW, hcharge⟩ := h
  have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
  have hqu' : (q : ℝ) ≤ u := by exact_mod_cast hqu
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hvr' : (v : ℝ) ≤ r := by exact_mod_cast hvr
  have hqI : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq, hqr'.trans hr⟩
  have hrI : (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq.trans hqr', hr⟩
  refine ⟨q, r, hq, hqr, hr, (hPQ hqI) ▸ hqU, (hPQ hrI) ▸ hrU,
    (hMN q r hq hqr' hr) ▸ hmass, ?_, u, v, hqu, huv, hvr, ?_, ?_⟩
  · rw [← hPQ hqI, ← hPQ hrI, ← hMN q r hq hqr' hr]
    exact hcost
  · intro s hs
    rw [← hPQ ⟨hq.trans (hqu'.trans hs.1), hs.2.trans (hvr'.trans hr)⟩]
    exact hW hs
  · rw [← hMN u v (hq.trans hqu') huv' (hvr'.trans hr)]
    exact hcharge

theorem ratLocalInactive_congr {X : Type*} {E : ExtMetric X} {U W : Set X}
    {f : X → ℝ} {ε : ℝ} {P Q : ℝ → X} (hPQ : EqOn P Q (Icc 0 1))
    (h : RatLocalInactive E U W f ε P) : RatLocalInactive E U W f ε Q := by
  obtain ⟨q, r, hq, hqr, hr, hqU, hrU, hbr, hcost⟩ := h
  have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
  have hqI : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq, hqr'.trans hr⟩
  have hrI : (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq.trans hqr', hr⟩
  refine ⟨q, r, hq, hqr, hr, (hPQ hqI) ▸ hqU, (hPQ hrI) ▸ hrU, ?_, ?_⟩
  · intro s hs hfs
    exact hbr s hs (by rwa [hPQ hs])
  · rw [← hPQ hqI, ← hPQ hrI]
    exact hcost

/-! ### Real tests from rational tests -/

/-- A compact parameter interval in an open buffer has rational outer
intervals in the same buffer, arbitrarily close to it. -/
theorem exists_rat_outer_near {X : Type*} [TopologicalSpace X] {P : ℝ → X}
    (hP : Continuous P) {B : Set X} (hB : IsOpen B) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hPB : MapsTo P (Icc a b) B) {l u : ℝ} (hl : l < a) (hu : b < u) :
    ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ a ∧ b ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
      l < q ∧ (r : ℝ) < u ∧ MapsTo P (Icc (q : ℝ) r) B := by
  have hQ : Continuous (fun s : ℝ => (P s, s)) := hP.prodMk continuous_id
  have hQB : MapsTo (fun s : ℝ => (P s, s)) (Icc a b) (B ×ˢ Ioo l u) :=
    fun s hs => ⟨hPB hs, lt_of_lt_of_le hl hs.1, lt_of_le_of_lt hs.2 hu⟩
  obtain ⟨q, r, hq0, hqa, hbr, hr1, hqr⟩ :=
    S17.exists_rational_enclosing_interval hQ (hB.prod isOpen_Ioo) ha hab hb hQB
  have hqr' : (q : ℝ) ≤ r := hqa.trans (hab.trans hbr)
  exact ⟨q, r, hq0, hqa, hbr, hr1, (hqr (left_mem_Icc.mpr hqr')).2.1,
    (hqr (right_mem_Icc.mpr hqr')).2.2, fun s hs => (hqr hs).1⟩

/-- Rational domination implies domination of every real compact interval in
the buffer: outer rational intervals and continuity from above. -/
theorem domination_of_rat {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (w : X → ℝ) {U : Set X} (hU : IsOpen U) {P : ℝ → X} (hP : Continuous P)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : RatDomination D w U P (fun a b => μ (Icc a b))) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) U →
      D.weightedLen w P a b ≤ μ (Icc a b) := by
  intro a b ha hab hb hPU
  let s : ℕ → Set ℝ := fun n => Icc (a - 1 / (n + 1 : ℝ)) (b + 1 / (n + 1 : ℝ))
  have hpos (n : ℕ) : 0 < 1 / (n + 1 : ℝ) := by positivity
  have hbound (n : ℕ) : D.weightedLen w P a b ≤ μ (s n) := by
    obtain ⟨q, r, hq0, hqa, hbr, hr1, hlq, hru, hqrU⟩ := exists_rat_outer_near hP hU ha hab hb
      hPU (show a - 1 / (n + 1 : ℝ) < a by linarith [hpos n])
      (show b < b + 1 / (n + 1 : ℝ) by linarith [hpos n])
    have hqr : q ≤ r := by exact_mod_cast hqa.trans (hab.trans hbr)
    calc D.weightedLen w P a b ≤ D.weightedLen w P q r := by
          unfold ExtMetric.weightedLen
          exact HigherDimLQGMetric.weightedLength_mono_interval hqa hab hbr
      _ ≤ μ (Icc (q : ℝ) r) := h q r hq0 hqr hr1 hqrU
      _ ≤ μ (s n) := measure_mono (Icc_subset_Icc hlq.le hru.le)
  have hanti : Antitone s := by
    intro m n hmn
    have : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hinter : (⋂ n, s n) = Icc a b := by
    ext x
    simp only [mem_iInter, mem_Icc, s]
    constructor
    · intro hx
      constructor
      · by_contra hxa
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hxa))
        linarith [(hx n).1]
      · by_contra hxb
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hxb))
        linarith [(hx n).2]
    · intro hx n
      exact ⟨by linarith [hx.1, hpos n], by linarith [hx.2, hpos n]⟩
  have hlim : Tendsto (fun n => μ (s n)) atTop (𝓝 (μ (Icc a b))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun n => measurableSet_Icc.nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
  exact ge_of_tendsto' hlim hbound

/-- Local length domination by a finite measure, a positive lower weight bound
and the upper comparison `E ≤ C·D` give local `E`-rectifiability in `U`. -/
theorem localRectifiable_of_admissible {X : Type*} (E D : ExtMetric X) {w : X → ℝ}
    {U : Set X} {P : ℝ → X} {μ : Measure ℝ} (hadm : ChronologicalAdmissible D w U P μ)
    {m C : ℝ} (hm : 0 < m) (hmw : ∀ x ∈ U, m ≤ w x)
    (hcmp : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y)) :
    S17.LocalRectifiableIn E U P := by
  intro a b ha hab hb hPU
  have := hadm.1
  have hdom := hadm.2.2.2 a b ha hab hb hPU
  have hlow : ENNReal.ofReal m * D.len P a b ≤ D.weightedLen w P a b :=
    HigherDimLQGMetric.ofReal_mul_curveLength_le_weightedLength hab
      (fun s hs => by simpa using hmw (P s) (hPU hs))
  have hD : D.len P a b < ∞ := by
    by_contra hinf
    rw [not_lt, top_le_iff] at hinf
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hm).ne'] at hlow
    exact (measure_ne_top μ (Icc a b)) (top_le_iff.mp (hlow.trans hdom))
  exact (ExtMetric.len_le_mul_of_dist_le hcmp P a b).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)

/-- Moving both endpoints outward to rational times inside the dominated
buffer changes the weighted internal cost in `W` arbitrarily little. -/
theorem exists_rat_outward {X : Type*} [MetricSpace X] (E : LSCMetric X) (w : X → ℝ)
    {U W : Set X} (hU : IsOpen U) (hUW : U ⊆ W) (hw1 : ∀ x ∈ W, w x ≤ 1)
    {P : ℝ → X} (hP : Continuous P) (hloc : S17.LocalRectifiableIn E.toExtMetric U P)
    {a t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hPa : P a ∈ U) (hPt : P t ∈ U) {K : ℝ≥0∞}
    (hK : E.toExtMetric.weightedDistOn w W (P a, P t) < K) :
    ∃ q r : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < a ∧ t < r ∧ (r : ℝ) ≤ 1 ∧ P q ∈ U ∧ P r ∈ U ∧
      E.toExtMetric.weightedDistOn w W (P q, P r) < K := by
  set cost : ℝ → ℝ → ℝ≥0∞ := fun x y => E.toExtMetric.weightedDistOn w W (P x, P y)
  set rec : ℝ → ℝ → ℝ≥0∞ := fun x y =>
    S17.restorationEndpointCost E.toExtMetric U (P x) (P y)
  have hcost_le (x y : ℝ) : cost x y ≤ rec x y := by
    calc cost x y ≤ E.toExtMetric.weightedDistOn (fun _ => 1) W (P x, P y) :=
          E.toExtMetric.weightedDistOn_mono_weight W hw1 _
      _ ≤ E.toExtMetric.weightedDistOn (fun _ => 1) U (P x, P y) :=
          E.toExtMetric.weightedDistOn_anti _ hUW _
      _ = rec x y := S17.weightedDistOn_one_eq_restorationEndpointCost _ _ _ _
  have htri (x y z : ℝ) : cost x z ≤ cost x y + cost y z :=
    HigherDimLQGMetric.weylDistOn_triangle _ _ _
  obtain ⟨ρ, hρ, hρK⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hK
  have hρ2 : (0 : ℝ≥0∞) < (ρ : ℝ≥0∞) / 2 :=
    ENNReal.half_pos (by exact_mod_cast hρ.ne')
  have hrec0 (x : ℝ) (hx : P x ∈ U) : rec x x = 0 :=
    LQGMetric.MetricGeometry.internalEDist_self ⟨P x, hx, rfl⟩
  -- continuity of the endpoint costs at the diagonal
  have hcontA := S17.continuousAt_restorationEndpointCost_of_localRectifiable E P hP hloc hU
    subset_rfl ha ha hPa hPa
  have hcontT := S17.continuousAt_restorationEndpointCost_of_localRectifiable E P hP hloc hU
    subset_rfl ht ht hPt hPt
  have hlimA : Tendsto (fun x => rec x a) (𝓝 a) (𝓝 0) := by
    have := hcontA.tendsto.comp (Continuous.tendsto (continuous_id.prodMk continuous_const) a)
    simpa [rec, hrec0 a hPa, Function.comp_def] using this
  have hlimT : Tendsto (fun x => rec t x) (𝓝 t) (𝓝 0) := by
    have := hcontT.tendsto.comp (Continuous.tendsto (continuous_const.prodMk continuous_id) t)
    simpa [rec, hrec0 t hPt, Function.comp_def] using this
  have hgoodA : ∀ᶠ x in 𝓝 a, rec x a < (ρ : ℝ≥0∞) / 2 ∧ P x ∈ U ∧ 0 < x :=
    (hlimA.eventually (gt_mem_nhds hρ2)).and
      ((show ∀ᶠ x in 𝓝 a, P x ∈ U from (hU.preimage hP).mem_nhds hPa).and
        (lt_mem_nhds ha.1))
  have hgoodT : ∀ᶠ x in 𝓝 t, rec t x < (ρ : ℝ≥0∞) / 2 ∧ P x ∈ U ∧ x < 1 :=
    (hlimT.eventually (gt_mem_nhds hρ2)).and
      ((show ∀ᶠ x in 𝓝 t, P x ∈ U from (hU.preimage hP).mem_nhds hPt).and
        (gt_mem_nhds ht.2))
  obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff.mp hgoodA
  obtain ⟨δ', hδ', hδT⟩ := Metric.eventually_nhds_iff.mp hgoodT
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - δ < a by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t < t + δ' by linarith)
  have hqd : dist (q : ℝ) a < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hrd : dist (r : ℝ) t < δ' := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨hqrec, hqU, hq0⟩ := hδA hqd
  obtain ⟨hrrec, hrU, hr0⟩ := hδT hrd
  refine ⟨q, r, hq0.le, hq2, hr1, hr0.le, hqU, hrU, ?_⟩
  have hfin : cost a t ≠ ∞ := (hK.trans_le le_top).ne
  have hsmall : cost q a + cost t r < ρ := by
    calc cost q a + cost t r ≤ rec q a + rec t r := add_le_add (hcost_le _ _) (hcost_le _ _)
      _ < (ρ : ℝ≥0∞) / 2 + (ρ : ℝ≥0∞) / 2 := ENNReal.add_lt_add hqrec hrrec
      _ = ρ := ENNReal.add_halves _
  calc cost q r ≤ cost q a + cost a r := htri _ _ _
    _ ≤ cost q a + (cost a t + cost t r) := add_le_add le_rfl (htri _ _ _)
    _ = cost a t + (cost q a + cost t r) := by ring
    _ < cost a t + ρ := ENNReal.add_lt_add_left hfin hsmall
    _ < K := hρK

/-! ### The coded universal contract -/

/-- The universal local contract on curve codes and distribution-function
codes, with countable rational tests only. -/
def CodedContract {X : Type*} [TopologicalSpace X] (E D : ExtMetric X) (w f : X → ℝ)
    (U W : Set X) (c b ε : ℝ) : Prop :=
  ∀ (γ : C(unitInterval, X)) (F : C(unitInterval, ℝ)), Monotone F →
    RatDomination D w U (IccExtend zero_le_one γ) (codeMass F) →
    IccExtend zero_le_one γ 0 ∉ W → IccExtend zero_le_one γ 1 ∉ W →
    (∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s)) →
    RatLocalActive E w U W c b (IccExtend zero_le_one γ) (codeMass F) ∨
      RatLocalInactive E U W f ε (IccExtend zero_le_one γ)

/-- The coded contract implies the literal local contract, for every pair of
an actual path and a finite nonatomic chronological measure. -/
theorem local_of_codedContract {X : Type*} [TopologicalSpace X] {E D : ExtMetric X}
    {w f : X → ℝ} {U W : Set X} (hUW : U ⊆ W) {c b ε : ℝ}
    (h : CodedContract E D w f U W c b ε) : LocalChronologicalContract E D w f U W c b ε := by
  intro P μ hc hadm h0 h1 hvis
  obtain ⟨hfin, hnull, -, hdom⟩ := hadm
  let γ : C(unitInterval, X) := ⟨fun t => P t, continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hEq : EqOn P (IccExtend zero_le_one γ) (Icc 0 1) := fun s hs =>
    (IccExtend_of_mem zero_le_one γ hs).symm
  have hMN : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Icc a b) = codeMass (cdfCode μ) a b :=
    fun a b ha hab hb => measure_Icc_eq_codeMass μ ha hab hb
  have hrat : RatDomination D w U P (fun a b => μ (Icc a b)) :=
    fun q r hq hqr hr hPU => hdom q r hq (by exact_mod_cast hqr) hr hPU
  have h0' : IccExtend zero_le_one γ 0 ∉ W := by
    rw [← hEq ⟨le_rfl, zero_le_one⟩]; exact h0
  have h1' : IccExtend zero_le_one γ 1 ∉ W := by
    rw [← hEq ⟨zero_le_one, le_rfl⟩]; exact h1
  have hvis' : ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s) := by
    obtain ⟨s, hs, hfs⟩ := hvis
    exact ⟨s, hs, by rwa [← hEq hs]⟩
  rcases h γ (cdfCode μ) (cdfCode_monotone μ) (ratDomination_congr hEq hMN hrat)
      h0' h1' hvis' with hA | hI
  · exact Or.inl (ratLocalActive_congr hEq.symm
      (fun a b ha hab hb => (hMN a b ha hab hb).symm) hA).toLocal
  · exact Or.inr ((ratLocalInactive_congr hEq.symm hI).toLocal hUW)

/-- Under `E ≤ C·D`, a positive lower weight bound in `U` and `w ≤ 1` in `W`,
the literal local contract implies its coded rational form. -/
theorem codedContract_of_local {X : Type*} [MetricSpace X] (E D : LSCMetric X)
    {w f : X → ℝ} {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W)
    {m C : ℝ} (hm : 0 < m) (hmw : ∀ x ∈ U, m ≤ w x) (hw1 : ∀ x ∈ W, w x ≤ 1)
    (hcmp : ∀ x y, E.toExtMetric (x, y) ≤ ENNReal.ofReal C * D.toExtMetric (x, y))
    {c b ε : ℝ}
    (h : LocalChronologicalContract E.toExtMetric D.toExtMetric w f U W c b ε) :
    CodedContract E.toExtMetric D.toExtMetric w f U W c b ε := by
  intro γ F hF hdom h0 h1 hvis
  set P : ℝ → X := IccExtend zero_le_one γ with hPdef
  have hP : Continuous P := γ.continuous.Icc_extend'
  set μ : Measure ℝ := codeMeasure F hF with hμdef
  have hμM : ∀ a b, μ (Icc a b) = codeMass F a b := codeMeasure_Icc F hF
  have hdomμ : RatDomination D.toExtMetric w U P (fun a b => μ (Icc a b)) := by
    intro q r hq hqr hr hPU
    change D.toExtMetric.weightedLen w P q r ≤ μ (Icc (q : ℝ) r)
    rw [hμM]
    exact hdom q r hq hqr hr hPU
  have hadm : ChronologicalAdmissible D.toExtMetric w U P μ :=
    ⟨inferInstance, inferInstance, codeMeasure_compl F hF,
      domination_of_rat D.toExtMetric w hU hP μ hdomμ⟩
  have hloc := localRectifiable_of_admissible E.toExtMetric D.toExtMetric hadm hm hmw hcmp
  rcases h P μ hP.continuousOn hadm h0 h1 hvis with hA | hI
  · left
    obtain ⟨a, t, ha, hat, ht, haU, htU, hmass, hcost, u, v, hau, huv, hvt, hWuv, hcharge⟩ := hA
    have ha0 : 0 < a := lt_of_le_of_ne ha (by
      rintro rfl
      exact h0 (hUW haU))
    have ht1 : t < 1 := lt_of_le_of_ne ht (by
      rintro rfl
      exact h1 (hUW htU))
    obtain ⟨q, r, hq0, hqa, htr, hr1, hqU, hrU, hqrcost⟩ := exists_rat_outward E w hU hUW hw1
      hP hloc ⟨ha0, hat.trans ht1⟩ ⟨ha0.trans hat, ht1⟩ haU htU hcost
    have hmono : μ (Icc a t) ≤ μ (Icc (q : ℝ) r) :=
      measure_mono (Icc_subset_Icc hqa.le htr.le)
    obtain ⟨u', v', hu'0, hu'u, hvv', hv'1, hqu', hv'r, hu'v'W⟩ :=
      exists_rat_outer_near hP hW (ha.trans hau) huv (hvt.trans ht) hWuv
        (show (q : ℝ) < u from hqa.trans_le hau) (show v < r from hvt.trans_lt htr)
    refine ⟨q, r, hq0, by exact_mod_cast hqa.trans (hat.trans htr), hr1, hqU, hrU,
      ?_, ?_, u', v', by exact_mod_cast hqu'.le, by exact_mod_cast hu'u.trans (huv.trans hvv'),
      by exact_mod_cast hv'r.le, hu'v'W, ?_⟩
    · rw [← hμM]; exact hmass.trans_le hmono
    · rw [← hμM]; exact hqrcost.trans_le (mul_le_mul' le_rfl hmono)
    · rw [← hμM]
      exact hcharge.trans_le (measure_mono (Icc_subset_Icc hu'u hvv'))
  · right
    obtain ⟨a, t, ha, hat, ht, haU, htU, haW, htW, hbr, hcost⟩ := hI
    rw [internal_eq_weightedDistOn_one] at hcost
    have ha0 : 0 < a := lt_of_le_of_ne ha (by
      rintro rfl
      exact h0 haW)
    have ht1 : t < 1 := lt_of_le_of_ne ht (by
      rintro rfl
      exact h1 htW)
    obtain ⟨q, r, hq0, hqa, htr, hr1, hqU, hrU, hqrcost⟩ := exists_rat_outward E (fun _ => 1)
      hU hUW (fun _ _ => le_rfl) hP hloc ⟨ha0, hat.trans ht1⟩ ⟨ha0.trans hat, ht1⟩ haU htU hcost
    refine ⟨q, r, hq0, by exact_mod_cast hqa.trans (hat.trans htr), hr1, hqU, hrU, ?_, hqrcost⟩
    intro s hs hfs
    exact Icc_subset_Icc hqa.le htr.le (hbr s hs hfs)

/-- SV-20.22, deterministic core: on a sample where `E ≤ C·D`, the universal
local chronological contract is exactly its coded countable form. -/
theorem localContract_iff_coded {X : Type*} [MetricSpace X] (E D : LSCMetric X)
    {w f : X → ℝ} {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W)
    {m C : ℝ} (hm : 0 < m) (hmw : ∀ x ∈ U, m ≤ w x) (hw1 : ∀ x ∈ W, w x ≤ 1)
    (hcmp : ∀ x y, E.toExtMetric (x, y) ≤ ENNReal.ofReal C * D.toExtMetric (x, y))
    (c b ε : ℝ) :
    LocalChronologicalContract E.toExtMetric D.toExtMetric w f U W c b ε ↔
      CodedContract E.toExtMetric D.toExtMetric w f U W c b ε :=
  ⟨codedContract_of_local E D hU hW hUW hm hmw hw1 hcmp, local_of_codedContract hUW⟩

/-! ### Coded baseline crossings -/

/-- A Borel class `K` of Euclidean curve codes, read on real-parameter paths
through their values on `[0,1]`. -/
def CodedCrossing {X : Type*} [TopologicalSpace X] (K : Set C(unitInterval, X))
    (P : ℝ → X) : Prop :=
  ∃ γ ∈ K, EqOn P (IccExtend zero_le_one γ) (Icc 0 1)

theorem insertionGain_codedCrossing_iff {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (w : X → ℝ) (K : Set C(unitInterval, X)) (g : ℝ) :
    InsertionGain D w (CodedCrossing K) g ↔
      ∀ γ ∈ K, D.len (IccExtend zero_le_one γ) 0 1 < ∞ →
        D.weightedLen w (IccExtend zero_le_one γ) 0 1 + ENNReal.ofReal g ≤
          D.len (IccExtend zero_le_one γ) 0 1 := by
  constructor
  · intro h γ hγ hfin
    exact h _ ⟨γ, hγ, fun _ _ => rfl⟩ hfin
  · rintro h P ⟨γ, hγ, hEq⟩ hfin
    have hlen : D.len P 0 1 = D.len (IccExtend zero_le_one γ) 0 1 :=
      LQGMetric.MetricGeometry.curveLength_congr (fun s hs => by
        simp only [Function.comp_apply, hEq hs])
    have hwl : D.weightedLen w P 0 1 = D.weightedLen w (IccExtend zero_le_one γ) 0 1 := by
      unfold ExtMetric.weightedLen
      exact HigherDimLQGMetric.weightedLength_congr (fun s hs => by
        simp only [Function.comp_apply, hEq hs])
    rw [hlen, hwl]
    exact h γ hγ (hlen ▸ hfin)

/-! ### Borel relations on the code spaces -/

theorem isClosed_monotone_code : IsClosed {F : C(unitInterval, ℝ) | Monotone F} := by
  have h : {F : C(unitInterval, ℝ) | Monotone F} =
      ⋂ x : unitInterval, ⋂ y : unitInterval, {F | x ≤ y → F x ≤ F y} := by
    ext F
    simp only [mem_ofPred_eq, mem_iInter]
    rfl
  rw [h]
  refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
  by_cases hxy : x ≤ y
  · simp only [hxy, true_implies]
    exact isClosed_le (continuous_eval_const x) (continuous_eval_const y)
  · simp only [hxy, false_implies, ofPred_true]
    exact isClosed_univ

theorem isOpen_visits {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    IsOpen {γ : C(unitInterval, X) | ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s)} := by
  have h : {γ : C(unitInterval, X) | ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s)} =
      ⋃ s ∈ Icc (0 : ℝ) 1, {γ | 0 < f (γ (projIcc 0 1 zero_le_one s))} := by
    ext γ
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rfl
  rw [h]
  exact isOpen_biUnion fun s _ => isOpen_lt continuous_const
    (hf.comp (continuous_eval_const _))

theorem isClosed_bracket {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (a b : ℝ) :
    IsClosed {γ : C(unitInterval, X) |
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s) → s ∈ Icc a b} := by
  have h : {γ : C(unitInterval, X) |
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one γ s) → s ∈ Icc a b} =
      ⋂ s : ℝ, {γ | s ∈ Icc (0 : ℝ) 1 → 0 < f (γ (projIcc 0 1 zero_le_one s)) →
        s ∈ Icc a b} := by
    ext γ
    simp only [mem_ofPred_eq, mem_iInter]
    rfl
  rw [h]
  refine isClosed_iInter fun s => ?_
  by_cases hs : s ∈ Icc (0 : ℝ) 1 ∧ s ∉ Icc a b
  · have : {γ : C(unitInterval, X) | s ∈ Icc (0 : ℝ) 1 →
        0 < f (γ (projIcc 0 1 zero_le_one s)) → s ∈ Icc a b} =
        {γ | f (γ (projIcc 0 1 zero_le_one s)) ≤ 0} := by
      ext γ
      simp only [mem_ofPred_eq, hs.1, hs.2, true_implies, imp_false, not_lt]
    rw [this]
    exact isClosed_le (hf.comp (continuous_eval_const _)) continuous_const
  · have : {γ : C(unitInterval, X) | s ∈ Icc (0 : ℝ) 1 →
        0 < f (γ (projIcc 0 1 zero_le_one s)) → s ∈ Icc a b} = univ := by
      ext γ
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h0 _
      by_contra hn
      exact hs ⟨h0, hn⟩
    rw [this]
    exact isClosed_univ


section Borel
variable {S X : Type*} [MeasurableSpace S] [MetricSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The code space of a path together with a chronological measure. -/
abbrev ChronoCode (X : Type*) [TopologicalSpace X] := C(unitInterval, X) × C(unitInterval, ℝ)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem measurable_chrono_eval (t : ℝ) :
    Measurable (fun z : S × ChronoCode X => IccExtend zero_le_one z.2.1 t) :=
  (show Continuous (fun γ : C(unitInterval, X) => γ (projIcc 0 1 zero_le_one t))
    from continuous_eval_const _).measurable.comp measurable_snd.fst

omit [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
theorem measurable_chrono_codeMass (a b : ℝ) :
    Measurable (fun z : S × ChronoCode X => codeMass z.2.2 a b) := by
  have hev (t : ℝ) : Measurable (fun z : S × ChronoCode X => IccExtend zero_le_one z.2.2 t) :=
    (show Continuous (fun F : C(unitInterval, ℝ) => F (projIcc 0 1 zero_le_one t))
      from continuous_eval_const _).measurable.comp measurable_snd.snd
  exact ENNReal.measurable_ofReal.comp ((hev b).sub (hev a))

theorem measurable_chrono_weightedLen (D : S → LSCMetric X) (hD : Measurable D)
    (w : C(X, ℝ)) (a b : ℝ) :
    Measurable (fun z : S × ChronoCode X =>
      (D z.1).toExtMetric.weightedLen w (IccExtend zero_le_one z.2.1) a b) := by
  have hdata : Measurable (fun z : S × ChronoCode X => (D z.1, z.2.1)) :=
    (hD.comp measurable_fst).prodMk measurable_snd.fst
  change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
    z.1.toExtMetric.weightedLen w (IccExtend zero_le_one z.2) a b) ∘
      (fun z : S × ChronoCode X => (D z.1, z.2.1)))
  exact (S17.measurable_weightedPathLength w a b).comp hdata

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem measurable_chrono_cost (E : S → LSCMetric X) (w : X → ℝ) (W : Set X)
    (hIE : S17.WeightedInternalEvaluationInput E w W) (a b : ℝ) :
    Measurable (fun z : S × ChronoCode X => (E z.1).toExtMetric.weightedDistOn w W
      (IccExtend zero_le_one z.2.1 a, IccExtend zero_le_one z.2.1 b)) := by
  have hdata : Measurable (fun z : S × ChronoCode X =>
      (z.1, (IccExtend zero_le_one z.2.1 a, IccExtend zero_le_one z.2.1 b))) :=
    measurable_fst.prodMk ((measurable_chrono_eval a).prodMk (measurable_chrono_eval b))
  change Measurable ((fun p : S × (X × X) => (E p.1).toExtMetric.weightedDistOn w W p.2) ∘
    (fun z : S × ChronoCode X =>
      (z.1, (IccExtend zero_le_one z.2.1 a, IccExtend zero_le_one z.2.1 b))))
  exact hIE.comp hdata

/-- The per-code relation `admissible → active ∨ inactive`. -/
def codedRelation (E D : S → LSCMetric X) (w f : X → ℝ) (U W : Set X) (c b ε : ℝ) :
    Set (S × ChronoCode X) :=
  {z | Monotone z.2.2 →
      RatDomination (D z.1).toExtMetric w U (IccExtend zero_le_one z.2.1) (codeMass z.2.2) →
      IccExtend zero_le_one z.2.1 0 ∉ W → IccExtend zero_le_one z.2.1 1 ∉ W →
      (∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one z.2.1 s)) →
      RatLocalActive (E z.1).toExtMetric w U W c b (IccExtend zero_le_one z.2.1)
          (codeMass z.2.2) ∨
        RatLocalInactive (E z.1).toExtMetric U W f ε (IccExtend zero_le_one z.2.1)}

/-- The per-code insertion-gain relation on coded baseline crossings. -/
def insertionRelation (D : S → LSCMetric X) (w : X → ℝ) (K : Set C(unitInterval, X))
    (g : ℝ) : Set (S × C(unitInterval, X)) :=
  {z | z.2 ∈ K → (D z.1).toExtMetric.len (IccExtend zero_le_one z.2) 0 1 < ∞ →
      (D z.1).toExtMetric.weightedLen w (IccExtend zero_le_one z.2) 0 1 + ENNReal.ofReal g ≤
        (D z.1).toExtMetric.len (IccExtend zero_le_one z.2) 0 1}

/-- The coded relation `admissible → active ∨ inactive` is Borel jointly in the
local data and the codes. -/
theorem measurableSet_codedRelation (E D : S → LSCMetric X) (hD : Measurable D)
    (w : C(X, ℝ)) {f : X → ℝ} (hf : Continuous f) {U W : Set X} (hU : IsOpen U)
    (hW : IsOpen W) (hIE : S17.WeightedInternalEvaluationInput E w W)
    (hIE1 : S17.WeightedInternalEvaluationInput E (fun _ => 1) W) (c b ε : ℝ) :
    MeasurableSet (codedRelation E D w f U W c b ε) := by
  have hmono : MeasurableSet {z : S × ChronoCode X | Monotone z.2.2} :=
    isClosed_monotone_code.measurableSet.preimage measurable_snd.snd
  have hinside (V : Set X) (hV : IsOpen V) (a b : ℝ) :
      MeasurableSet {z : S × ChronoCode X |
        MapsTo (IccExtend zero_le_one z.2.1) (Icc a b) V} :=
    (S17.isOpen_pathImageIn hV a b).measurableSet.preimage measurable_snd.fst
  have hpt (V : Set X) (hV : MeasurableSet V) (t : ℝ) :
      MeasurableSet {z : S × ChronoCode X | IccExtend zero_le_one z.2.1 t ∈ V} :=
    hV.preimage (measurable_chrono_eval t)
  have hdom : MeasurableSet {z : S × ChronoCode X |
      RatDomination (D z.1).toExtMetric w U (IccExtend zero_le_one z.2.1) (codeMass z.2.2)} := by
    unfold RatDomination
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun q => ?_
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun r => ?_
    exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp ((MeasurableSet.const _).imp
      ((hinside U hU q r).imp (measurableSet_le (measurable_chrono_weightedLen D hD w q r)
        (measurable_chrono_codeMass q r)))))
  have hvis : MeasurableSet {z : S × ChronoCode X |
      ∃ s ∈ Icc (0 : ℝ) 1, 0 < f (IccExtend zero_le_one z.2.1 s)} :=
    (isOpen_visits hf).measurableSet.preimage measurable_snd.fst
  have hact : MeasurableSet {z : S × ChronoCode X |
      RatLocalActive (E z.1).toExtMetric w U W c b (IccExtend zero_le_one z.2.1)
        (codeMass z.2.2)} := by
    unfold RatLocalActive
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => ?_
    simp only [ofPred_and, ofPred_exists]
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((hpt U hU.measurableSet q).inter
      ((hpt U hU.measurableSet r).inter ((measurableSet_lt measurable_const
        (measurable_chrono_codeMass q r)).inter ((measurableSet_lt
        (measurable_chrono_cost E w W hIE q r)
        (measurable_const.mul (measurable_chrono_codeMass q r))).inter ?_))))))
    refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((hinside W hW u v).inter
        (measurableSet_lt measurable_const (measurable_chrono_codeMass u v)))))
  have hinact : MeasurableSet {z : S × ChronoCode X |
      RatLocalInactive (E z.1).toExtMetric U W f ε (IccExtend zero_le_one z.2.1)} := by
    unfold RatLocalInactive
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => ?_
    simp only [ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((hpt U hU.measurableSet q).inter
      ((hpt U hU.measurableSet r).inter
        (((isClosed_bracket hf q r).measurableSet.preimage measurable_snd.fst).inter
        (measurableSet_lt (measurable_chrono_cost E (fun _ => 1) W hIE1 q r)
          measurable_const))))))
  exact hmono.imp (hdom.imp ((hpt W hW.measurableSet 0).compl.imp
    ((hpt W hW.measurableSet 1).compl.imp (hvis.imp (hact.union hinact)))))

omit [MeasurableSpace S] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem forall_codedRelation_iff (E D : S → LSCMetric X) (w f : X → ℝ) (U W : Set X)
    (c b ε : ℝ) (s : S) :
    (∀ z : ChronoCode X, (s, z) ∈ codedRelation E D w f U W c b ε) ↔
      CodedContract (E s).toExtMetric (D s).toExtMetric w f U W c b ε :=
  ⟨fun h γ F => h (γ, F), fun h z => h z.1 z.2⟩

omit [MeasurableSpace S] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem forall_insertionRelation_iff (D : S → LSCMetric X) (w : X → ℝ)
    (K : Set C(unitInterval, X)) (g : ℝ) (s : S) :
    (∀ γ : C(unitInterval, X), (s, γ) ∈ insertionRelation D w K g) ↔
      InsertionGain (D s).toExtMetric w (CodedCrossing K) g := by
  rw [insertionGain_codedCrossing_iff]
  exact Iff.rfl

end Borel

/-! ### Completed-local success -/

section Success
variable {S X : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- The one-sided comparison event `E ≤ C·D` at every pair (Corollary 13.9
supplies it almost surely). -/
def ComparisonEvent (E D : S → LSCMetric X) (C : ℝ) : Set S :=
  {s | ∀ x y, (E s).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D s).toExtMetric (x, y)}

/-- The working event of one fixed profile weight `w` with support function
`f`: insertion gain on every coded baseline crossing and the universal local
chronological contract. -/
def SuccessEvent (E D : S → LSCMetric X) (w f : X → ℝ) (K : Set C(unitInterval, X))
    (U W : Set X) (g c b ε : ℝ) : Set S :=
  {s | InsertionGain (D s).toExtMetric w (CodedCrossing K) g ∧
    LocalChronologicalContract (E s).toExtMetric (D s).toExtMetric w f U W c b ε}

/-- The comparison event is universally measurable (one coanalytic universal
quantifier over the Polish space of pairs). -/
theorem uMeasurableSet_comparisonEvent (E D : S → LSCMetric X) (hE : Measurable E)
    (hD : Measurable D) (C : ℝ) : LQGMetric.UMeasurableSet (ComparisonEvent E D C) := by
  have hev (G : S → LSCMetric X) (hG : Measurable G) :
      Measurable (fun z : S × (X × X) => (G z.1).toExtMetric z.2) :=
    S17.measurable_lscMetric_eval.comp ((hG.comp measurable_fst).prodMk measurable_snd)
  have hR : MeasurableSet {z : S × (X × X) |
      (E z.1).toExtMetric z.2 ≤ ENNReal.ofReal C * (D z.1).toExtMetric z.2} :=
    measurableSet_le (hev E hE) (measurable_const.mul (hev D hD))
  have heq : ComparisonEvent E D C = {s | ∀ p : X × X, (s, p) ∈ {z : S × (X × X) |
      (E z.1).toExtMetric z.2 ≤ ENNReal.ofReal C * (D z.1).toExtMetric z.2}} := by
    ext s
    simp only [ComparisonEvent, mem_ofPred_eq, Prod.forall]
  rw [heq]
  exact LQGMetric.UMeasurableSet.setOf_forall hR

/-- SV-20.22 on the local metric-data space: on the comparison event the
success event of each fixed profile is universally measurable. Failure of the
contract is one projection of a Borel relation on Polish code spaces. -/
theorem uMeasurableSet_comparison_inter_success (E D : S → LSCMetric X)
    (hE : Measurable E) (hD : Measurable D) (C : ℝ) (w : C(X, ℝ)) {f : X → ℝ}
    (hf : Continuous f) {K : Set C(unitInterval, X)} (hK : MeasurableSet K)
    {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W) {m : ℝ} (hm : 0 < m)
    (hmw : ∀ x ∈ U, m ≤ w x) (hw1 : ∀ x ∈ W, w x ≤ 1)
    (hIE : S17.WeightedInternalEvaluationInput E w W)
    (hIE1 : S17.WeightedInternalEvaluationInput E (fun _ => 1) W) (g c b ε : ℝ) :
    LQGMetric.UMeasurableSet (ComparisonEvent E D C ∩ SuccessEvent E D w f K U W g c b ε) := by
  have : PolishSpace C(unitInterval, X) := LQGMetric.polishSpace_continuousMap unitInterval X
  have : PolishSpace C(unitInterval, ℝ) := LQGMetric.polishSpace_continuousMap unitInterval ℝ
  have hdata : Measurable (fun z : S × C(unitInterval, X) => (D z.1, z.2)) :=
    (hD.comp measurable_fst).prodMk measurable_snd
  have hlen : Measurable (fun z : S × C(unitInterval, X) =>
      (D z.1).toExtMetric.len (IccExtend zero_le_one z.2) 0 1) := by
    change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
      z.1.toExtMetric.len (IccExtend zero_le_one z.2) 0 1) ∘
        (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
    exact (S17.measurable_pathLength 0 1).comp hdata
  have hwl : Measurable (fun z : S × C(unitInterval, X) =>
      (D z.1).toExtMetric.weightedLen w (IccExtend zero_le_one z.2) 0 1) := by
    change Measurable ((fun z : LSCMetric X × C(unitInterval, X) =>
      z.1.toExtMetric.weightedLen w (IccExtend zero_le_one z.2) 0 1) ∘
        (fun z : S × C(unitInterval, X) => (D z.1, z.2)))
    exact (S17.measurable_weightedPathLength w 0 1).comp hdata
  have hIGrel : MeasurableSet (insertionRelation D w K g) :=
    (hK.preimage measurable_snd).imp ((measurableSet_lt hlen measurable_const).imp
      (measurableSet_le (hwl.add measurable_const) hlen))
  have hIG := LQGMetric.UMeasurableSet.setOf_forall hIGrel
  have hCT := LQGMetric.UMeasurableSet.setOf_forall
    (measurableSet_codedRelation E D hD w hf hU hW hIE hIE1 c b ε)
  have hG := uMeasurableSet_comparisonEvent E D hE hD C
  have heq : ComparisonEvent E D C ∩ SuccessEvent E D w f K U W g c b ε =
      ComparisonEvent E D C ∩ ({s | ∀ γ, (s, γ) ∈ insertionRelation D w K g} ∩
        {s | ∀ z, (s, z) ∈ codedRelation E D w f U W c b ε}) := by
    ext s
    rw [mem_inter_iff, mem_inter_iff, mem_inter_iff]
    constructor
    · rintro ⟨hs, hsucc⟩
      exact ⟨hs, (forall_insertionRelation_iff D w K g s).mpr hsucc.1,
        (forall_codedRelation_iff E D w f U W c b ε s).mpr
          ((localContract_iff_coded (E s) (D s) hU hW hUW hm hmw hw1 hs c b ε).mp hsucc.2)⟩
    · rintro ⟨hs, hig, hct⟩
      exact ⟨hs, (forall_insertionRelation_iff D w K g s).mp hig,
        (localContract_iff_coded (E s) (D s) hU hW hUW hm hmw hw1 hs c b ε).mpr
          ((forall_codedRelation_iff E D w f U W c b ε s).mp hct)⟩
  rw [heq]
  exact hG.inter (hIG.inter hCT)

/-- SV-20.22, completed-local measurability: under any finite law of the local
data for which `E ≤ C·D` holds almost surely, each fixed-profile success event
is measurable in the completion. -/
theorem nullMeasurableSet_successEvent (E D : S → LSCMetric X)
    (hE : Measurable E) (hD : Measurable D) (C : ℝ) (w : C(X, ℝ)) {f : X → ℝ}
    (hf : Continuous f) {K : Set C(unitInterval, X)} (hK : MeasurableSet K)
    {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W) {m : ℝ} (hm : 0 < m)
    (hmw : ∀ x ∈ U, m ≤ w x) (hw1 : ∀ x ∈ W, w x ≤ 1)
    (hIE : S17.WeightedInternalEvaluationInput E w W)
    (hIE1 : S17.WeightedInternalEvaluationInput E (fun _ => 1) W) (g c b ε : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω) [IsFiniteMeasure law]
    (localData : Ω → S) (hdata : AEMeasurable localData law)
    (hae : ∀ᵐ ω ∂law, localData ω ∈ ComparisonEvent E D C) :
    NullMeasurableSet (localData ⁻¹' SuccessEvent E D w f K U W g c b ε) law := by
  have hA := (uMeasurableSet_comparison_inter_success E D hE hD C w hf hK hU hW hUW hm hmw
    hw1 hIE hIE1 g c b ε).nullMeasurableSet_preimage hdata
  refine hA.congr ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hae] with ω hω
  simp only [mem_preimage, mem_inter_iff]
  exact ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩

omit [MeasurableSpace S] [StandardBorelSpace S] [LocallyCompactSpace X] [SecondCountableTopology X]
  [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Corollary 13.9 in its existing named form (`S21UpperComparisonInput`, SV-14.21)
supplies the almost-sure comparison event used above. -/
theorem comparisonEvent_ae_of_upperComparison {Ω : Type*} [MeasurableSpace Ω]
    {law : Measure Ω} (E D : S → LSCMetric X) (localData : Ω → S)
    (h : S21UpperComparisonInput law (fun ω => (D (localData ω)).toExtMetric)
      (fun ω => (E (localData ω)).toExtMetric)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂law, localData ω ∈ ComparisonEvent E D C := by
  obtain ⟨C, hC, hae⟩ := h
  exact ⟨C, hC, hae⟩

end Success

/-! ### The profile form consumed by SV-20.24 -/

/-- A pure profile's discount is continuous, at most one, and bounded below by
a positive constant (compact support), for `ξ ≥ 0`. -/
theorem discount_bounds {d : ℕ} {O : Set (Space d)} (f : PureProfile O) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    Continuous (discount ξ f.1) ∧ (∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ discount ξ f.1 x) ∧
      ∀ x, discount ξ f.1 x ≤ 1 := by
  have hcont : Continuous f.1 := f.2.1.1.continuous
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support f.2.1.2.1
  refine ⟨Real.continuous_exp.comp (continuous_const.mul hcont),
    ⟨Real.exp (-ξ * M), Real.exp_pos _, fun x => ?_⟩, fun x => ?_⟩
  · apply Real.exp_le_exp.mpr
    have hx : f.1 x ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM x))
    nlinarith
  · apply Real.exp_le_one_iff.mpr
    nlinarith [f.2.2 x]

/-- SV-20.22 discharges `ProfileSuccessMeasurableInput` for the coded baseline
crossings `K`, on any local probability space whose local metric data map is
a.e. measurable and on which `E ≤ C·D` holds almost surely. The remaining
named input is the weighted intrinsic Borel evaluation of SV-12.13 for the
profile weights. -/
theorem profileSuccessMeasurableInput_of_local {d : ℕ} {S Ω : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace Ω] {O : Set (Space d)} (law : Measure Ω)
    [IsFiniteMeasure law] (E D : S → LSCMetric (Space d)) (hE : Measurable E)
    (hD : Measurable D) (localData : Ω → S) (hdata : AEMeasurable localData law) (C : ℝ)
    (hae : ∀ᵐ ω ∂law, localData ω ∈ ComparisonEvent E D C) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {U W : Set (Space d)} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W)
    (hWc : IsCompact (closure W)) {K : Set C(unitInterval, Space d)} (hK : MeasurableSet K)
    (hIE : ∀ f : PureProfile O, S17.WeightedInternalEvaluationInput E (discount ξ f.1) W) :
    ProfileSuccessMeasurableInput (O := O) law (fun ω => (E (localData ω)).toExtMetric)
      (fun ω => (D (localData ω)).toExtMetric) ξ U W (CodedCrossing K) := by
  intro f g c b ε
  obtain ⟨hcont, ⟨m, hm, hmw⟩, hw1⟩ := discount_bounds f hξ
  let wc : C(Space d, ℝ) := ⟨discount ξ f.1, hcont⟩
  have hIE1 := S17.weightedInternalEvaluationInput_one_of_compactClosure E hE hW hWc
  exact nullMeasurableSet_successEvent E D hE hD C wc f.2.1.1.continuous hK hU hW hUW hm
    (fun x _ => hmw x) (fun x _ => hw1 x) (hIE f) hIE1 g c b ε law localData hdata hae

end PositiveQMetric.S20

#print axioms PositiveQMetric.S20.localContract_iff_coded
#print axioms PositiveQMetric.S20.measurableSet_codedRelation
#print axioms PositiveQMetric.S20.uMeasurableSet_comparison_inter_success
#print axioms PositiveQMetric.S20.nullMeasurableSet_successEvent
#print axioms PositiveQMetric.S20.profileSuccessMeasurableInput_of_local
