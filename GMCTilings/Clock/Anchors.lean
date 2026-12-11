import GMCTilings.Clock.Input

/-!
# The clock of the cone on every probability space; the specification anchors of block E

* `ae_isFullClock_cone'`: `ae_isFullClock_cone` for cones on `Ω : Type*`, through the measurable set of fields `fullFields` (GST-SPEC's request SPEC#1);
* `lbmClock_spec_proof`: anchor 13, `lbmClock_spec`;
* `ae_measurePCAF_eq_pwClock_all`, `ae_targetPath_eq_stopped_lbmPath_proof`: anchors 15, 16, with the hypotheses of `Prototype/Bridges.lean` (no `0 < δ`, no separate local finiteness);
* `isRevuzPCAF_twoRestrict`: the frozen `IsRevuzPCAF` for PW's PCAF of `2ν|_D` (bridge 3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

attribute [local irreducible] mollTest

/-! ### The decay condition -/

/-- Raising the exponent `δ` in the decay condition: for `r < 1`, `r^{d-δ} ≤ r^{d-δ'}`. -/
theorem IsLocallyDecaying.mono (hd : 1 ≤ d) {δ δ' : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν) (hδ : δ ≤ δ') (hδ' : δ' < 1) : IsLocallyDecaying δ' ν := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro R
  obtain ⟨C, h0, h1, hC, hb⟩ := hν R
  refine ⟨C, h0.trans hδ, hδ', hC, fun z hz r hr0 hr1 => (hb z hz r hr0 hr1).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hr0 hr1.le (by linarith) (by linarith)) hC.le

theorem IsLocallyDecaying.isLocallyFiniteMeasure {δ : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν) : IsLocallyFiniteMeasure ν := by
  refine ⟨fun x => ?_⟩
  obtain ⟨C, -, -, -, hb⟩ := hν (‖x‖ + 1)
  refine ⟨ball x (1 / 2), ball_mem_nhds x (by norm_num), ?_⟩
  refine (hb x (by rw [mem_ball_zero_iff]; linarith) (1 / 2) (by norm_num) (by norm_num)).trans_lt ENNReal.ofReal_lt_top

/-- The exponent of the decay condition may be taken positive. -/
theorem IsLocallyDecaying.exists_pos (hd : 1 ≤ d) {δ : ℝ} {ν : Measure (Euc d)} (hν : IsLocallyDecaying δ ν) :
    ∃ δ' : ℝ, 0 < δ' ∧ IsLocallyDecaying δ' ν := by
  obtain ⟨C, h0, h1, -, -⟩ := hν 0
  exact ⟨(δ + 1) / 2, by linarith, hν.mono hd (by linarith) (by linarith)⟩

/-- **Anchor 15**, with the hypotheses of `Prototype/Bridges.lean`. -/
theorem ae_measurePCAF_eq_pwClock_all (hd : 3 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {ν : Measure (Euc d)} {δ : ℝ}
    (hν : IsLocallyDecaying δ ν) {x : Euc d} (hx : x ∈ D) :
    ∀ᵐ ω ∂euclideanWienerLaw d, ∀ s, measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D (startAt x ω) s = pwClock ν D (startAt x ω) s := by
  obtain ⟨δ', hδ', hν'⟩ := hν.exists_pos (by omega)
  have := hν.isLocallyFiniteMeasure
  exact ae_measurePCAF_eq_pwClock' (by omega) hδ' hν' hD hDb hx

/-- **Bridge 3: PW's PCAF of `2ν|_D` satisfies the frozen `IsRevuzPCAF`, with `μ_PW = 2ν|_D`.** -/
theorem isRevuzPCAF_twoRestrict (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {ν : Measure (Euc d)} {δ : ℝ}
    (hν : IsLocallyDecaying δ ν) : IsRevuzPCAF D ((2 : ℝ≥0∞) • ν.restrict D) (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D) := by
  obtain ⟨C, hC⟩ := exists_decayCondition_twoRestrict hν hDb
  exact isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb (twoRestrict_compl hD) hC

/-- **Anchor 16**, with the hypotheses of `Prototype/Bridges.lean`. -/
theorem ae_targetPath_eq_stopped_lbmPath_proof (hd : 3 ≤ d) {U D : Set (Euc d)} (hUD : StandingDomains d U D) (h0 : (0 : Euc d) ∈ D)
    {ν : Measure (Euc d)} {δ : ℝ} (hν : IsLocallyDecaying δ ν)
    (_hfull : HasFullSupport D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D))
    (hcons : ∀ᵐ ω ∂euclideanWienerLaw d, StrictMono (clock ν ω) ∧ Tendsto (clock ν ω) atTop atTop) :
    ∀ᵐ ω ∂euclideanWienerLaw d,
      targetPath U D (measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D) 0 ω = stoppedPath U (lbmPath ν ω).path := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ', hδ', hν'⟩ := hν.exists_pos hd1
  have hlf := hν.isLocallyFiniteMeasure
  filter_upwards [ae_measurePCAF_eq_pwClock_all hd hUD.isOpen_D hUD.bounded_D hν h0, ae_clockExists (by omega) hδ' hν' (0 : Euc d), hcons,
    ae_pathExitTime_ne_top hd1 hUD.bounded_D 0] with w hpw hex hc hτ
  rw [pathFrom_zero] at hex
  have hF : IsFullClock (clock ν (pathFrom 0 w)) := by
    rw [pathFrom_zero]
    exact ⟨hex.clock_zero, hex.continuous, hc.1, hc.2⟩
  have := targetPath_eq_stoppedPath (A := measurePCAF ((2 : ℝ≥0∞) • ν.restrict D) D) hUD.lipschitz.1.1 hUD.isOpen_D
    (subset_closure.trans hUD.closure_subset) hF hτ hpw
  rw [pathFrom_zero] at this
  exact this

/-! ### A measurable set of fields -/

/-- The event that the clock vanishes at a positive rational time, as a measurable set of `(field, start, path)`. -/
def BadStart (β : ℝ) : Set (DistRd d × Euc d × BrownianPath d) :=
  {z | ¬ ∀ q : ℚ, 0 < q → 0 < clockLoc β z.1 (pathFrom z.2.1 z.2.2) (q : ℝ).toNNReal}

/-- The event that the clock is bounded. -/
def BadEnd (β : ℝ) : Set (DistRd d × BrownianPath d) :=
  {p | ¬ ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)}

theorem measurable_triple_path : Measurable fun z : DistRd d × Euc d × BrownianPath d => ((z.1, pathFrom z.2.1 z.2.2) : DistRd d × BrownianPath d) :=
  measurable_fst.prodMk (measurable_pathFrom_uncurry.comp measurable_snd)

theorem measurable_clockLoc_triple (β : ℝ) (t : ℝ≥0) : Measurable fun z : DistRd d × Euc d × BrownianPath d => clockLoc β z.1 (pathFrom z.2.1 z.2.2) t :=
  Measurable.comp (g := fun p : DistRd d × BrownianPath d => clockLoc β p.1 p.2 t)
    (f := fun z : DistRd d × Euc d × BrownianPath d => ((z.1, pathFrom z.2.1 z.2.2) : DistRd d × BrownianPath d))
    (measurable_clockLoc β t) measurable_triple_path

theorem measurableSet_badStart (β : ℝ) : MeasurableSet (BadStart β : Set (DistRd d × Euc d × BrownianPath d)) := by
  have e : {z : DistRd d × Euc d × BrownianPath d | ∀ q : ℚ, 0 < q → 0 < clockLoc β z.1 (pathFrom z.2.1 z.2.2) (q : ℝ).toNNReal} =
      ⋂ q : ℚ, {z | 0 < q → 0 < clockLoc β z.1 (pathFrom z.2.1 z.2.2) (q : ℝ).toNNReal} := by
    ext z
    simp
  have h : MeasurableSet {z : DistRd d × Euc d × BrownianPath d | ∀ q : ℚ, 0 < q → 0 < clockLoc β z.1 (pathFrom z.2.1 z.2.2) (q : ℝ).toNNReal} := by
    rw [e]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 < q
    · simpa [hq] using measurableSet_lt measurable_const (measurable_clockLoc_triple β _)
    · have : {z : DistRd d × Euc d × BrownianPath d | 0 < q → 0 < clockLoc β z.1 (pathFrom z.2.1 z.2.2) (q : ℝ).toNNReal} = univ := by
        ext z
        simp only [mem_setOf_eq, mem_univ, iff_true]
        exact fun h => absurd h hq
      rw [this]
      exact MeasurableSet.univ
  exact h.compl

theorem measurableSet_badEnd (β : ℝ) : MeasurableSet (BadEnd β : Set (DistRd d × BrownianPath d)) := by
  have e : {p : DistRd d × BrownianPath d | ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)} =
      ⋂ n : ℕ, ⋃ m : ℕ, {p | (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)} := by
    ext p
    simp
  have h : MeasurableSet {p : DistRd d × BrownianPath d | ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLoc β p.1 p.2 (m : ℝ≥0)} := by
    rw [e]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => measurableSet_le measurable_const (measurable_clockLoc β _)
  exact h.compl

/-- **The measurable set of fields along which the clock is full from every start.** -/
def fullFields (d : ℕ) (β : ℝ) : Set (DistRd d) :=
  {f | f ∈ gmcGood (d := d) β ((d : ℝ) - 3 / 4) (2 * d + 1) ∧
    ((refLaw d).prod (euclideanWienerLaw d)) (Prod.mk f ⁻¹' (BadStart β : Set (DistRd d × Euc d × BrownianPath d))) = 0 ∧
    euclideanWienerLaw d (Prod.mk f ⁻¹' (BadEnd β : Set (DistRd d × BrownianPath d))) = 0}

theorem measurableSet_fullFields (hd : 3 ≤ d) (β : ℝ) : MeasurableSet (fullFields d β) := by
  have hR : (0 : ℝ) ≤ (d : ℝ) - 3 / 4 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (measurableSet_gmcGood β hR _).inter (MeasurableSet.inter ?_ ?_)
  · have hm := measurable_measure_prodMk_left (ν := (refLaw d).prod (euclideanWienerLaw d)) (measurableSet_badStart (d := d) β)
    exact hm (measurableSet_singleton 0)
  · have hm := measurable_measure_prodMk_left (ν := euclideanWienerLaw d) (measurableSet_badEnd (d := d) β)
    exact hm (measurableSet_singleton 0)

/-- **Along a full field, the clock is full from every start.** -/
theorem forall_ae_isFullClock_of_mem_fullFields (hd : 3 ≤ d) {β : ℝ} {f : DistRd d} (hf : f ∈ fullFields d β) (x : Euc d) :
    ∀ᵐ w ∂euclideanWienerLaw d, ClockExists (gmc β f) (pathFrom x w) ∧ IsFullClock (clock (gmc β f) (pathFrom x w)) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hgood, hS, hE⟩ := hf
  have hg := gmc_isGMCLimit hgood.1
  have hlf : IsLocallyFiniteMeasure (gmc β f : Measure (Euc d)) := hg.1
  have hdec := isLocallyDecaying_of_mem_gmcGood hgood
  have hδ : (0 : ℝ) < 3 / 4 := by norm_num
  have hex : ∀ x : Euc d, ∀ᵐ w ∂euclideanWienerLaw d, ClockExists (gmc β f) (pathFrom x w) := fun x => ae_clockExists hd2 hδ hdec x
  have hpos : ∀ᵐ y ∂refLaw d, ∀ᵐ w ∂euclideanWienerLaw d, ∀ q : ℚ, 0 < q → 0 < clock (gmc β f) (pathFrom y w) (q : ℝ).toNNReal := by
    have h1 := measure_eq_zero_iff_ae_notMem.1 hS
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [h2] with y hy
    filter_upwards [hy, hex y] with w hw hw' q hq
    have h3 : ∀ q : ℚ, 0 < q → 0 < clockLoc β f (pathFrom y w) (q : ℝ).toNNReal := by
      by_contra hcon
      exact hw hcon
    rw [← clockLoc_eq hg hw']
    exact h3 q hq
  have hstrict := strictMono_clock_of_ae_refLaw hex hpos
  have hdiv0 : ∀ᵐ w ∂euclideanWienerLaw d, Tendsto (clock (gmc β f) (pathFrom 0 w)) atTop atTop := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE, hex 0] with w hw hw'
    rw [pathFrom_zero] at hw' ⊢
    have h3 : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ≥0) ≤ clockLoc β f w (m : ℝ≥0) := by
      by_contra hcon
      exact hw hcon
    refine tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge b
    obtain ⟨m, hm⟩ := h3 n
    rw [clockLoc_eq hg hw'] at hm
    exact ⟨(m : ℝ≥0), fun a ha => hn.trans (hm.trans (hw'.monotone ha))⟩
  filter_upwards [hex x, hstrict x, tendsto_clock_of_ae_zero hex hdiv0 x] with w h1 h2 h3
  exact ⟨h1, ⟨h1.clock_zero, h1.continuous, h2, h3⟩⟩

/-- Cones on `Ω : Type` lie in `fullFields`. -/
theorem ae_mem_fullFields_of_type {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ) := by
  filter_upwards [ae_isFullClock_cone hγ H, ae_mem_gmcGood_alpha hγ H] with ω hω hg
  have hg' := gmc_isGMCLimit hg.1
  have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := hg'.1
  refine ⟨hg, ?_, ?_⟩
  · have hset : MeasurableSet (Prod.mk (h ω) ⁻¹' (BadStart (alpha d γ) : Set (DistRd d × Euc d × BrownianPath d))) :=
      (measurable_const.prodMk measurable_id) (measurableSet_badStart _)
    rw [Measure.measure_prod_null hset]
    refine ae_of_all _ fun y => ?_
    have h0 : euclideanWienerLaw d (Prod.mk y ⁻¹' (Prod.mk (h ω) ⁻¹' (BadStart (alpha d γ) : Set (DistRd d × Euc d × BrownianPath d)))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hω y] with w hw hbad
      refine hbad fun q hq => ?_
      rw [clockLoc_eq hg' hw.1]
      have hq' : (0 : ℝ≥0) < (q : ℝ).toNNReal := by simpa using hq
      have := hw.2.strict hq'
      rwa [hw.2.zero] at this
    exact h0
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hω 0] with w hw hbad
    rw [pathFrom_zero] at hw
    refine hbad fun n => ?_
    obtain ⟨T, hT⟩ := (tendsto_atTop.1 hw.2.tendsto (n : ℝ≥0)).exists
    obtain ⟨m, hm⟩ := exists_nat_ge T
    refine ⟨m, ?_⟩
    rw [clockLoc_eq hg' hw.1]
    exact hT.trans (hw.2.strict.monotone hm)

/-- **The clock of the cone from every start, on every probability space.** -/
theorem ae_isFullClock_cone' {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, ∀ x : Euc d, ∀ᵐ w ∂euclideanWienerLaw d,
      ClockExists (gmc (alpha d γ) (h ω)) (pathFrom x w) ∧ IsFullClock (clock (gmc (alpha d γ) (h ω)) (pathFrom x w)) := by
  have hd := hγ.three_le
  have hE := measurableSet_fullFields hd (alpha d γ)
  obtain ⟨Ω₀, m₀, P₀, hP₀, h₀, H₀⟩ := Cone.exists_isAlphaQuantumCone_final (α := alpha d γ) hd hγ.kappa_pos
  have h0 : P₀ (h₀ ⁻¹' (fullFields d (alpha d γ))ᶜ) = 0 := ae_iff.1 (ae_mem_fullFields_of_type hγ H₀)
  have hlaw : P.map h = P₀.map h₀ := Cone.IsAlphaQuantumCone_map_eq_final hd H H₀
  have h1 : (P.map h) (fullFields d (alpha d γ))ᶜ = 0 := by
    rw [hlaw, Measure.map_apply H₀.measurable hE.compl]
    exact h0
  rw [Measure.map_apply H.measurable hE.compl] at h1
  have h2 : ∀ᵐ ω ∂P, h ω ∈ fullFields d (alpha d γ) := ae_iff.2 h1
  filter_upwards [h2] with ω hω x
  exact forall_ae_isFullClock_of_mem_fullFields hd hω x

/-- **Anchor 13, `lbmClock_spec`** (T4 Lemma 5.1 and the identification of the clock). -/
theorem lbmClock_spec_proof {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, ∀ᵐ w ∂euclideanWienerLaw d,
      let F := clock (gmc (alpha d γ) (h ω)) w
      F 0 = 0 ∧ Continuous F ∧ StrictMono F ∧ Tendsto F atTop atTop := by
  filter_upwards [ae_isFullClock_cone' hγ H] with ω hω
  filter_upwards [hω 0] with w hw
  rw [pathFrom_zero] at hw
  exact ⟨hw.2.zero, hw.2.cont, hw.2.strict, hw.2.tendsto⟩

/-- The LBM path of the cone is an a.e. measurable function of the Wiener path, on every probability space. -/
theorem ae_aemeasurable_lbmPath_cone {γ : ℝ} (hγ : InRange d γ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, AEMeasurable (lbmPath (gmc (alpha d γ) (h ω))) (euclideanWienerLaw d) := by
  filter_upwards [ae_isFullClock_cone' hγ H] with ω hω
  have hlf : IsLocallyFiniteMeasure (gmc (alpha d γ) (h ω) : Measure (Euc d)) := isLocallyFiniteMeasure_gmc _ _
  refine aemeasurable_lbmPath_of_ae ?_
  filter_upwards [hω 0] with w hw
  rwa [pathFrom_zero] at hw

end GMCTilings
